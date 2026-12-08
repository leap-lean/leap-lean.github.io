import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04
import Submission.ConwayDiagram.ZeroHandle.Part027

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kst_boundary_cut_edge_sheared_star_realization : ∀ (K_raw : ZHCombMan3) (m_of : Fin K_raw.n → PKSTZ3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ),
      let u_PL : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ v : Fin K_raw.n, w v * u₀ v
      let K₀ := kstCutMan K_raw u₀ c
      let ι_carr := kstIotaCarr K_raw u₀ c
      (K_raw.tets.map zhTetFinset).Nodup →
      (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ zhTetFinset t) →
      (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 ∧
        ∃ (m : PKSTZ3) (k : Fin 6), pkstMapTet m_of t = pkstKuhnTet m k) →
      (∀ v : Fin K_raw.n, u₀ v ≠ c) →
      (∀ v : Fin K_raw.n, c < u₀ v → IsPKSTFullStar24 K_raw m_of v) →
      ∀ v : Fin K₀.n, kstIsCut K_raw u₀ c v = true →
        ∃ (L_v : (Fin K₀.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
          0 < δ ∧
          L_v (Pi.single v 1) = 0 ∧
          Set.InjOn L_v (K₀.closedStar v) ∧
          (∀ t ∈ K₀.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) ∧
          L_v '' K₀.closedStar v ⊆ {x : R3 | 0 ≤ x 2} ∧
          {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K₀.closedStar v ∧
          (∀ w ∈ K₀.closedStar v, (L_v w) 2 = 0 ↔ u_PL (ι_carr w) = c) :=
by
  have hFan :
      ∀ (dk₀ : PKSTZ3 × Fin 6) (qa : PKSTZ3),
        dk₀ ∈ pkstStar24Offsets →
        qa ∈ pkstTetZFinset (pkstKuhnTet dk₀.1 dk₀.2) →
        qa ≠ (0, 0, 0) →
        kstbProj2D qa (0, 0, 0) = (0, 0) ∧
        kstbProj2D qa qa = (0, 0) ∧
        (∀ dk ∈ pkstStar24Offsets, qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) →
          ∀ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∀ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
            q₁ ≠ (0, 0, 0) → q₁ ≠ qa → q₂ ≠ (0, 0, 0) → q₂ ≠ qa → q₁ ≠ q₂ →
            (kstbProj2D qa q₁).1 * (kstbProj2D qa q₂).2 -
              (kstbProj2D qa q₁).2 * (kstbProj2D qa q₂).1 = 1 ∨
            (kstbProj2D qa q₁).1 * (kstbProj2D qa q₂).2 -
              (kstbProj2D qa q₁).2 * (kstbProj2D qa q₂).1 = -1) ∧
        (∀ x₀ x₁ : ℝ,
          ∃ dk ∈ pkstStar24Offsets,
          ∃ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∃ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∃ c₁ c₂ : ℝ,
            qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) ∧
            q₁ ≠ (0, 0, 0) ∧ q₁ ≠ qa ∧ q₂ ≠ (0, 0, 0) ∧ q₂ ≠ qa ∧ q₁ ≠ q₂ ∧
            0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ ≤ 2 * (|x₀| + |x₁|) ∧
            c₁ * ((kstbProj2D qa q₁).1 : ℝ) + c₂ * ((kstbProj2D qa q₂).1 : ℝ) = x₀ ∧
            c₁ * ((kstbProj2D qa q₁).2 : ℝ) + c₂ * ((kstbProj2D qa q₂).2 : ℝ) = x₁) ∧
        (∀ dk ∈ pkstStar24Offsets, ∀ dk' ∈ pkstStar24Offsets,
          qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) →
          qa ∈ pkstTetZFinset (pkstKuhnTet dk'.1 dk'.2) →
          ∀ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∀ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∀ q'₁ ∈ pkstTetZFinset (pkstKuhnTet dk'.1 dk'.2),
          ∀ q'₂ ∈ pkstTetZFinset (pkstKuhnTet dk'.1 dk'.2),
            q₁ ≠ (0, 0, 0) → q₁ ≠ qa → q₂ ≠ (0, 0, 0) → q₂ ≠ qa → q₁ ≠ q₂ →
            q'₁ ≠ (0, 0, 0) → q'₁ ≠ qa → q'₂ ≠ (0, 0, 0) → q'₂ ≠ qa → q'₁ ≠ q'₂ →
            ∀ c₁ c₂ c'₁ c'₂ : ℝ,
              0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c'₁ → 0 ≤ c'₂ →
              c₁ * ((kstbProj2D qa q₁).1 : ℝ) + c₂ * ((kstbProj2D qa q₂).1 : ℝ) =
                c'₁ * ((kstbProj2D qa q'₁).1 : ℝ) + c'₂ * ((kstbProj2D qa q'₂).1 : ℝ) →
              c₁ * ((kstbProj2D qa q₁).2 : ℝ) + c₂ * ((kstbProj2D qa q₂).2 : ℝ) =
                c'₁ * ((kstbProj2D qa q'₁).2 : ℝ) + c'₂ * ((kstbProj2D qa q'₂).2 : ℝ) →
              0 < c₁ →
              (q₁ = q'₁ ∧ c₁ = c'₁) ∨ (q₁ = q'₂ ∧ c₁ = c'₂)) := by
    have hBZero : kstbCheckZeroBool = true := by decide
    have hBDet : kstbCheckDetBool = true := by decide
    have hBInj : kstbCheckInjBool = true := by decide
    have hBFan : kstbCheckFanDichBool = true := by decide

    have hMemZ : ∀ (qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3) (q : PKSTZ3),
        q ∈ pkstTetZFinset qt ↔ q ∈ kstbTetZList qt := by
      intro qt q
      simp [pkstTetZFinset, kstbTetZList]

    have hStar24Eq : pkstStar24Offsets = kstbStar24List := by
      unfold pkstStar24Offsets kstbStar24List
      congr 1
      funext dk
      simp [hMemZ]

    intro dk₀ qa hdk₀ hqa hqa_ne
    rw [hStar24Eq] at hdk₀
    rw [hMemZ] at hqa
    have hqa_act : qa ∈ kstbActiveQas := by
      unfold kstbActiveQas
      rw [List.mem_filter, List.mem_flatMap]
      exact ⟨⟨dk₀, hdk₀, hqa⟩, bne_iff_ne.mpr hqa_ne⟩
    have hZeroQa := (List.all_eq_true.mp hBZero) qa hqa_act
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hZeroQa
    rcases hZeroQa with ⟨h0, hqa0⟩
    have hDetB := (List.all_eq_true.mp hBDet) qa hqa_act
    have hInjB := (List.all_eq_true.mp hBInj) qa hqa_act
    have hFanB := (List.all_eq_true.mp hBFan) qa hqa_act

    let wedges := kstbWedgesOf qa
    have hMemWedges : ∀ dk : PKSTZ3 × Fin 6,
        (dk ∈ pkstStar24Offsets ∧ qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2)) ↔ dk ∈ wedges := by
      intro dk
      simp only [wedges, kstbWedgesOf, hStar24Eq, hMemZ, List.mem_filter, List.contains_iff_mem]

    have hDet : ∀ dk ∈ pkstStar24Offsets, qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) →
        ∀ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
        ∀ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          q₁ ≠ (0, 0, 0) → q₁ ≠ qa → q₂ ≠ (0, 0, 0) → q₂ ≠ qa → q₁ ≠ q₂ →
          (kstbProj2D qa q₁).1 * (kstbProj2D qa q₂).2 -
            (kstbProj2D qa q₁).2 * (kstbProj2D qa q₂).1 = 1 ∨
          (kstbProj2D qa q₁).1 * (kstbProj2D qa q₂).2 -
            (kstbProj2D qa q₁).2 * (kstbProj2D qa q₂).1 = -1 := by
      intro dk hdk hqa_dk q₁ hq₁ q₂ hq₂ h10 h1a h20 h2a h12
      have hdk_w : dk ∈ wedges := (hMemWedges dk).mp ⟨hdk, hqa_dk⟩
      rw [hMemZ] at hq₁ hq₂
      have hb1 := (List.all_eq_true.mp hDetB) dk hdk_w
      have hb2 := (List.all_eq_true.mp hb1) q₁ hq₁
      have hb3 := (List.all_eq_true.mp hb2) q₂ hq₂
      have hcond : ((q₁ != (0, 0, 0)) && (q₁ != qa) && (q₂ != (0, 0, 0)) && (q₂ != qa) && (q₁ != q₂)) = true := by
        simp [bne_iff_ne, h10, h1a, h20, h2a, h12]
      simp only [hcond, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hb3
      exact hb3

    have hLinkInj : ∀ dk₁ ∈ pkstStar24Offsets, ∀ dk₂ ∈ pkstStar24Offsets,
        qa ∈ pkstTetZFinset (pkstKuhnTet dk₁.1 dk₁.2) →
        qa ∈ pkstTetZFinset (pkstKuhnTet dk₂.1 dk₂.2) →
        ∀ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk₁.1 dk₁.2),
        ∀ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk₂.1 dk₂.2),
          q₁ ≠ (0, 0, 0) → q₁ ≠ qa → q₂ ≠ (0, 0, 0) → q₂ ≠ qa →
          kstbProj2D qa q₁ = kstbProj2D qa q₂ → q₁ = q₂ := by
      intro dk₁ hdk₁ dk₂ hdk₂ hqa₁ hqa₂ q₁ hq₁ q₂ hq₂ h10 h1a h20 h2a hEqP
      have hw₁ : dk₁ ∈ wedges := (hMemWedges dk₁).mp ⟨hdk₁, hqa₁⟩
      have hw₂ : dk₂ ∈ wedges := (hMemWedges dk₂).mp ⟨hdk₂, hqa₂⟩
      rw [hMemZ] at hq₁ hq₂
      have hb1 := (List.all_eq_true.mp hInjB) dk₁ hw₁
      have hb2 := (List.all_eq_true.mp hb1) dk₂ hw₂
      have hb3 := (List.all_eq_true.mp hb2) q₁ hq₁
      have hb4 := (List.all_eq_true.mp hb3) q₂ hq₂
      have hcond : ((q₁ != (0, 0, 0)) && (q₁ != qa) && (q₂ != (0, 0, 0)) && (q₂ != qa) &&
          (kstbProj2D qa q₁ == kstbProj2D qa q₂)) = true := by
        simp [bne_iff_ne, h10, h1a, h20, h2a, hEqP]
      simp only [hcond, Bool.not_true, Bool.false_or, beq_iff_eq] at hb4
      exact hb4

    have hUnpackFan : ∀ F : List ((ℤ × ℤ) × (ℤ × ℤ)),
        kstbCheckFanBool qa F = true →
        (∀ P ∈ F, ∃ dk ∈ pkstStar24Offsets,
          qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) ∧
          ∃ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∃ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
            q₁ ≠ (0, 0, 0) ∧ q₁ ≠ qa ∧ q₂ ≠ (0, 0, 0) ∧ q₂ ≠ qa ∧ q₁ ≠ q₂ ∧
            kstbProj2D qa q₁ = P.1 ∧ kstbProj2D qa q₂ = P.2) ∧
        (∀ dk ∈ pkstStar24Offsets, qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) →
          ∀ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∀ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
            q₁ ≠ (0, 0, 0) → q₁ ≠ qa → q₂ ≠ (0, 0, 0) → q₂ ≠ qa → q₁ ≠ q₂ →
            (kstbProj2D qa q₁, kstbProj2D qa q₂) ∈ F ∨
            (kstbProj2D qa q₂, kstbProj2D qa q₁) ∈ F) := by
      intro F hFB
      unfold kstbCheckFanBool at hFB
      rw [Bool.and_eq_true] at hFB
      rcases hFB with ⟨hCovB, hMemB⟩
      refine ⟨?_, ?_⟩
      · intro P hP
        have hb1 := (List.all_eq_true.mp hCovB) P hP
        obtain ⟨dk, hdk_w, hb2⟩ := List.any_eq_true.mp hb1
        obtain ⟨q₁, hq₁, hb3⟩ := List.any_eq_true.mp hb2
        obtain ⟨q₂, hq₂, hb4⟩ := List.any_eq_true.mp hb3
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb4
        rcases hb4 with ⟨⟨⟨⟨⟨⟨h10, h1a⟩, h20⟩, h2a⟩, h12⟩, hr1⟩, hr2⟩
        obtain ⟨hdk, hqa_dk⟩ := (hMemWedges dk).mpr hdk_w
        rw [← hMemZ] at hq₁ hq₂
        exact ⟨dk, hdk, hqa_dk, q₁, hq₁, q₂, hq₂, h10, h1a, h20, h2a, h12, hr1, hr2⟩
      · intro dk hdk hqa_dk q₁ hq₁ q₂ hq₂ h10 h1a h20 h2a h12
        have hdk_w : dk ∈ wedges := (hMemWedges dk).mp ⟨hdk, hqa_dk⟩
        rw [hMemZ] at hq₁ hq₂
        have hb1 := (List.all_eq_true.mp hMemB) dk hdk_w
        have hb2 := (List.all_eq_true.mp hb1) q₁ hq₁
        have hb3 := (List.all_eq_true.mp hb2) q₂ hq₂
        have hcond : ((q₁ != (0, 0, 0)) && (q₁ != qa) && (q₂ != (0, 0, 0)) && (q₂ != qa) && (q₁ != q₂)) = true := by
          simp [bne_iff_ne, h10, h1a, h20, h2a, h12]
        simp only [hcond, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at hb3
        exact hb3

    rw [Bool.or_eq_true] at hFanB
    refine ⟨h0, hqa0, hDet, ?_, ?_⟩
    · 
      intro x₀ x₁
      rcases hFanB with hB4 | hB6
      · obtain ⟨hCov4, _⟩ := hUnpackFan kstbFan4Pairs hB4
        have hEx4 : ∃ P ∈ kstbFan4Pairs, ∃ c₁ c₂ : ℝ,
            0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ ≤ 2 * (|x₀| + |x₁|) ∧
            c₁ * (P.1.1 : ℝ) + c₂ * (P.2.1 : ℝ) = x₀ ∧
            c₁ * (P.1.2 : ℝ) + c₂ * (P.2.2 : ℝ) = x₁ := by
          rcases le_total 0 x₀ with hx₀ | hx₀ <;> rcases le_total 0 x₁ with hx₁ | hx₁
          · refine ⟨((1, 0), (0, 1)), by simp [kstbFan4Pairs], x₀, x₁, hx₀, hx₁, ?_, by norm_num, by norm_num⟩
            linarith [le_abs_self x₀, le_abs_self x₁, abs_nonneg x₀, abs_nonneg x₁]
          · refine ⟨((1, 0), (0, -1)), by simp [kstbFan4Pairs], x₀, -x₁, hx₀, by linarith, ?_, by norm_num, by norm_num⟩
            linarith [le_abs_self x₀, neg_le_abs x₁, abs_nonneg x₀, abs_nonneg x₁]
          · refine ⟨((-1, 0), (0, 1)), by simp [kstbFan4Pairs], -x₀, x₁, by linarith, hx₁, ?_, by norm_num, by norm_num⟩
            linarith [neg_le_abs x₀, le_abs_self x₁, abs_nonneg x₀, abs_nonneg x₁]
          · refine ⟨((-1, 0), (0, -1)), by simp [kstbFan4Pairs], -x₀, -x₁, by linarith, by linarith, ?_, by norm_num, by norm_num⟩
            linarith [neg_le_abs x₀, neg_le_abs x₁, abs_nonneg x₀, abs_nonneg x₁]
        obtain ⟨P, hP, c₁, c₂, hc₁, hc₂, hsum, heq0, heq1⟩ := hEx4
        obtain ⟨dk, hdk, hqa_dk, q₁, hq₁, q₂, hq₂, h10, h1a, h20, h2a, h12, hr₁, hr₂⟩ := hCov4 P hP
        exact ⟨dk, hdk, q₁, hq₁, q₂, hq₂, c₁, c₂, hqa_dk, h10, h1a, h20, h2a, h12,
          hc₁, hc₂, hsum, by simpa [hr₁, hr₂] using heq0, by simpa [hr₁, hr₂] using heq1⟩
      · obtain ⟨hCov6, _⟩ := hUnpackFan kstbFan6Pairs hB6
        have hEx6 : ∃ P ∈ kstbFan6Pairs, ∃ c₁ c₂ : ℝ,
            0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ ≤ 2 * (|x₀| + |x₁|) ∧
            c₁ * (P.1.1 : ℝ) + c₂ * (P.2.1 : ℝ) = x₀ ∧
            c₁ * (P.1.2 : ℝ) + c₂ * (P.2.2 : ℝ) = x₁ := by
          rcases le_total 0 x₀ with hx₀ | hx₀ <;> rcases le_total 0 x₁ with hx₁ | hx₁
          · rcases le_total x₁ x₀ with h10 | h01
            · refine ⟨((1, 0), (1, 1)), by simp [kstbFan6Pairs], x₀ - x₁, x₁,
                by linarith, hx₁, ?_, by norm_num, by norm_num⟩
              linarith [le_abs_self x₀, abs_nonneg x₀, abs_nonneg x₁]
            · refine ⟨((0, 1), (1, 1)), by simp [kstbFan6Pairs], x₁ - x₀, x₀,
                by linarith, hx₀, ?_, by norm_num, by norm_num⟩
              linarith [le_abs_self x₁, abs_nonneg x₀, abs_nonneg x₁]
          · refine ⟨((1, 0), (0, -1)), by simp [kstbFan6Pairs], x₀, -x₁,
              hx₀, by linarith, ?_, by norm_num, by norm_num⟩
            linarith [le_abs_self x₀, neg_le_abs x₁, abs_nonneg x₀, abs_nonneg x₁]
          · refine ⟨((-1, 0), (0, 1)), by simp [kstbFan6Pairs], -x₀, x₁,
              by linarith, hx₁, ?_, by norm_num, by norm_num⟩
            linarith [neg_le_abs x₀, le_abs_self x₁, abs_nonneg x₀, abs_nonneg x₁]
          · rcases le_total x₀ x₁ with h01 | h10
            · refine ⟨((-1, -1), (-1, 0)), by simp [kstbFan6Pairs], -x₁, x₁ - x₀,
                by linarith, by linarith, ?_, by norm_num, by norm_num⟩
              linarith [neg_le_abs x₀, abs_nonneg x₀, abs_nonneg x₁]
            · refine ⟨((-1, -1), (0, -1)), by simp [kstbFan6Pairs], -x₀, x₀ - x₁,
                by linarith, by linarith, ?_, by norm_num, by norm_num⟩
              linarith [neg_le_abs x₁, abs_nonneg x₀, abs_nonneg x₁]
        obtain ⟨P, hP, c₁, c₂, hc₁, hc₂, hsum, heq0, heq1⟩ := hEx6
        obtain ⟨dk, hdk, hqa_dk, q₁, hq₁, q₂, hq₂, h10, h1a, h20, h2a, h12, hr₁, hr₂⟩ := hCov6 P hP
        exact ⟨dk, hdk, q₁, hq₁, q₂, hq₂, c₁, c₂, hqa_dk, h10, h1a, h20, h2a, h12,
          hc₁, hc₂, hsum, by simpa [hr₁, hr₂] using heq0, by simpa [hr₁, hr₂] using heq1⟩
    · 
      intro dk hdk dk' hdk' hqa_dk hqa_dk' q₁ hq₁ q₂ hq₂ q'₁ hq'₁ q'₂ hq'₂
        hq₁0 hq₁a hq₂0 hq₂a hq₁₂ hq'₁0 hq'₁a hq'₂0 hq'₂a hq'₁₂
        c₁ c₂ c'₁ c'₂ hc₁ hc₂ hc'₁ hc'₂ hEq0 hEq1 hc₁_pos
      let r₁ := kstbProj2D qa q₁
      let r₂ := kstbProj2D qa q₂
      let r'₁ := kstbProj2D qa q'₁
      let r'₂ := kstbProj2D qa q'₂
      rcases hFanB with hB4 | hB6
      · obtain ⟨_, hMem4⟩ := hUnpackFan kstbFan4Pairs hB4
        let hat4 : (ℤ × ℤ) → ℝ → ℝ → ℝ := fun r x₀ x₁ =>
          if r = (1, 0) then max 0 x₀
          else if r = (-1, 0) then max 0 (-x₀)
          else if r = (0, 1) then max 0 x₁
          else if r = (0, -1) then max 0 (-x₁)
          else 0
        have hHat4Ord : ∀ P ∈ kstbFan4Pairs, ∀ d₁ d₂ : ℝ, 0 ≤ d₁ → 0 ≤ d₂ →
            ∀ r : ℤ × ℤ,
              hat4 r (d₁ * (P.1.1 : ℝ) + d₂ * (P.2.1 : ℝ)) (d₁ * (P.1.2 : ℝ) + d₂ * (P.2.2 : ℝ)) =
                if r = P.1 then d₁ else if r = P.2 then d₂ else 0 := by
          intro P hP d₁ d₂ hd₁ hd₂ r
          simp only [kstbFan4Pairs, List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl | rfl
          all_goals
            dsimp only [hat4]
            simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg,
              add_zero, zero_add]
            by_cases hA : r = (1, 0)
            · subst hA; simp only [↓reduceIte, Prod.mk.injEq]; norm_num only
              simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, max_def]
              split_ifs <;> linarith
            · by_cases hB : r = (-1, 0)
              · subst hB; simp only [hA, ↓reduceIte, Prod.mk.injEq]; norm_num only
                simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, max_def]
                split_ifs <;> linarith
              · by_cases hC : r = (0, 1)
                · subst hC; simp only [hA, hB, ↓reduceIte, Prod.mk.injEq]; norm_num only
                  simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, max_def]
                  split_ifs <;> linarith
                · by_cases hD : r = (0, -1)
                  · subst hD; simp only [hA, hB, hC, ↓reduceIte, Prod.mk.injEq]; norm_num only
                    simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, max_def]
                    split_ifs <;> linarith
                  · simp [hA, hB, hC, hD]
        have hHat4Symm : ∀ u₁ u₂ : ℤ × ℤ, ((u₁, u₂) ∈ kstbFan4Pairs ∨ (u₂, u₁) ∈ kstbFan4Pairs) →
            ∀ d₁ d₂ : ℝ, 0 ≤ d₁ → 0 ≤ d₂ →
            ∀ r : ℤ × ℤ,
              hat4 r (d₁ * (u₁.1 : ℝ) + d₂ * (u₂.1 : ℝ)) (d₁ * (u₁.2 : ℝ) + d₂ * (u₂.2 : ℝ)) =
                if r = u₁ then d₁ else if r = u₂ then d₂ else 0 := by
          intro u₁ u₂ hMem d₁ d₂ hd₁ hd₂ r
          rcases hMem with h12 | h21
          · exact hHat4Ord (u₁, u₂) h12 d₁ d₂ hd₁ hd₂ r
          · have hne : u₂ ≠ u₁ := by
              simp only [kstbFan4Pairs, List.mem_cons, List.not_mem_nil, or_false] at h21
              rcases h21 with h | h | h | h <;> injection h with ha hb <;> subst ha hb <;> decide
            have hSpec := hHat4Ord (u₂, u₁) h21 d₂ d₁ hd₂ hd₁ r
            dsimp only at hSpec
            rw [add_comm (d₂ * (u₂.1 : ℝ)), add_comm (d₂ * (u₂.2 : ℝ))] at hSpec
            rw [hSpec]
            by_cases hr1 : r = u₁
            · subst hr1; simp [hne.symm]
            · by_cases hr2 : r = u₂
              · subst hr2; simp [hr1]
              · simp [hr1, hr2]
        have hL := hHat4Symm r₁ r₂ (hMem4 dk hdk hqa_dk q₁ hq₁ q₂ hq₂ hq₁0 hq₁a hq₂0 hq₂a hq₁₂)
          c₁ c₂ hc₁ hc₂ r₁
        have hR := hHat4Symm r'₁ r'₂ (hMem4 dk' hdk' hqa_dk' q'₁ hq'₁ q'₂ hq'₂ hq'₁0 hq'₁a hq'₂0 hq'₂a hq'₁₂)
          c'₁ c'₂ hc'₁ hc'₂ r₁
        simp only [↓reduceIte] at hL
        change c₁ * (r₁.1 : ℝ) + c₂ * (r₂.1 : ℝ) = c'₁ * (r'₁.1 : ℝ) + c'₂ * (r'₂.1 : ℝ) at hEq0
        change c₁ * (r₁.2 : ℝ) + c₂ * (r₂.2 : ℝ) = c'₁ * (r'₁.2 : ℝ) + c'₂ * (r'₂.2 : ℝ) at hEq1
        rw [hEq0, hEq1, hR] at hL
        by_cases h1 : r₁ = r'₁
        · simp only [h1, ↓reduceIte] at hL
          exact Or.inl ⟨hLinkInj dk hdk dk' hdk' hqa_dk hqa_dk' q₁ hq₁ q'₁ hq'₁ hq₁0 hq₁a hq'₁0 hq'₁a h1, hL.symm⟩
        · simp only [h1, ↓reduceIte] at hL
          by_cases h2 : r₁ = r'₂
          · simp only [h2, ↓reduceIte] at hL
            exact Or.inr ⟨hLinkInj dk hdk dk' hdk' hqa_dk hqa_dk' q₁ hq₁ q'₂ hq'₂ hq₁0 hq₁a hq'₂0 hq'₂a h2, hL.symm⟩
          · simp only [h2, ↓reduceIte] at hL
            linarith
      · obtain ⟨_, hMem6⟩ := hUnpackFan kstbFan6Pairs hB6
        let hat6 : (ℤ × ℤ) → ℝ → ℝ → ℝ := fun r x₀ x₁ =>
          if r = (1, 1) then max 0 (min x₀ x₁)
          else if r = (-1, -1) then max 0 (min (-x₀) (-x₁))
          else if r = (1, 0) then max 0 (x₀ - max 0 x₁)
          else if r = (0, 1) then max 0 (x₁ - max 0 x₀)
          else if r = (-1, 0) then max 0 (-x₀ - max 0 (-x₁))
          else if r = (0, -1) then max 0 (-x₁ - max 0 (-x₀))
          else 0
        have hHat6Ord : ∀ P ∈ kstbFan6Pairs, ∀ d₁ d₂ : ℝ, 0 ≤ d₁ → 0 ≤ d₂ →
            ∀ r : ℤ × ℤ,
              hat6 r (d₁ * (P.1.1 : ℝ) + d₂ * (P.2.1 : ℝ)) (d₁ * (P.1.2 : ℝ) + d₂ * (P.2.2 : ℝ)) =
                if r = P.1 then d₁ else if r = P.2 then d₂ else 0 := by
          intro P hP d₁ d₂ hd₁ hd₂ r
          simp only [kstbFan6Pairs, List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals
            dsimp only [hat6]
            simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg,
              add_zero, zero_add]
            by_cases h11 : r = (1, 1)
            · subst h11; simp only [↓reduceIte, Prod.mk.injEq]; norm_num only
              simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, min_def, max_def]
              split_ifs <;> linarith
            · by_cases hm11 : r = (-1, -1)
              · subst hm11; simp only [h11, ↓reduceIte, Prod.mk.injEq]; norm_num only
                simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, min_def, max_def]
                split_ifs <;> linarith
              · by_cases h10 : r = (1, 0)
                · subst h10; simp only [h11, hm11, ↓reduceIte, Prod.mk.injEq]; norm_num only
                  simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, max_def]
                  split_ifs <;> linarith
                · by_cases h01 : r = (0, 1)
                  · subst h01; simp only [h11, hm11, h10, ↓reduceIte, Prod.mk.injEq]; norm_num only
                    simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, max_def]
                    split_ifs <;> linarith
                  · by_cases hm10 : r = (-1, 0)
                    · subst hm10; simp only [h11, hm11, h10, h01, ↓reduceIte, Prod.mk.injEq]; norm_num only
                      simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, max_def]
                      split_ifs <;> linarith
                    · by_cases h0m1 : r = (0, -1)
                      · subst h0m1; simp only [h11, hm11, h10, h01, hm10, ↓reduceIte, Prod.mk.injEq]; norm_num only
                        simp only [and_self, and_false, false_and, and_true, true_and, ↓reduceIte, max_def]
                        split_ifs <;> linarith
                      · simp [h11, hm11, h10, h01, hm10, h0m1]
        have hHat6Symm : ∀ u₁ u₂ : ℤ × ℤ, ((u₁, u₂) ∈ kstbFan6Pairs ∨ (u₂, u₁) ∈ kstbFan6Pairs) →
            ∀ d₁ d₂ : ℝ, 0 ≤ d₁ → 0 ≤ d₂ →
            ∀ r : ℤ × ℤ,
              hat6 r (d₁ * (u₁.1 : ℝ) + d₂ * (u₂.1 : ℝ)) (d₁ * (u₁.2 : ℝ) + d₂ * (u₂.2 : ℝ)) =
                if r = u₁ then d₁ else if r = u₂ then d₂ else 0 := by
          intro u₁ u₂ hMem d₁ d₂ hd₁ hd₂ r
          rcases hMem with h12 | h21
          · exact hHat6Ord (u₁, u₂) h12 d₁ d₂ hd₁ hd₂ r
          · have hne : u₂ ≠ u₁ := by
              simp only [kstbFan6Pairs, List.mem_cons, List.not_mem_nil, or_false] at h21
              rcases h21 with h | h | h | h | h | h <;> injection h with ha hb <;> subst ha hb <;> decide
            have hSpec := hHat6Ord (u₂, u₁) h21 d₂ d₁ hd₂ hd₁ r
            dsimp only at hSpec
            rw [add_comm (d₂ * (u₂.1 : ℝ)), add_comm (d₂ * (u₂.2 : ℝ))] at hSpec
            rw [hSpec]
            by_cases hr1 : r = u₁
            · subst hr1; simp [hne.symm]
            · by_cases hr2 : r = u₂
              · subst hr2; simp [hr1]
              · simp [hr1, hr2]
        have hL := hHat6Symm r₁ r₂ (hMem6 dk hdk hqa_dk q₁ hq₁ q₂ hq₂ hq₁0 hq₁a hq₂0 hq₂a hq₁₂)
          c₁ c₂ hc₁ hc₂ r₁
        have hR := hHat6Symm r'₁ r'₂ (hMem6 dk' hdk' hqa_dk' q'₁ hq'₁ q'₂ hq'₂ hq'₁0 hq'₁a hq'₂0 hq'₂a hq'₁₂)
          c'₁ c'₂ hc'₁ hc'₂ r₁
        simp only [↓reduceIte] at hL
        change c₁ * (r₁.1 : ℝ) + c₂ * (r₂.1 : ℝ) = c'₁ * (r'₁.1 : ℝ) + c'₂ * (r'₂.1 : ℝ) at hEq0
        change c₁ * (r₁.2 : ℝ) + c₂ * (r₂.2 : ℝ) = c'₁ * (r'₁.2 : ℝ) + c'₂ * (r'₂.2 : ℝ) at hEq1
        rw [hEq0, hEq1, hR] at hL
        by_cases h1 : r₁ = r'₁
        · simp only [h1, ↓reduceIte] at hL
          exact Or.inl ⟨hLinkInj dk hdk dk' hdk' hqa_dk hqa_dk' q₁ hq₁ q'₁ hq'₁ hq₁0 hq₁a hq'₁0 hq'₁a h1, hL.symm⟩
        · simp only [h1, ↓reduceIte] at hL
          by_cases h2 : r₁ = r'₂
          · simp only [h2, ↓reduceIte] at hL
            exact Or.inr ⟨hLinkInj dk hdk dk' hdk' hqa_dk hqa_dk' q₁ hq₁ q'₂ hq'₂ hq₁0 hq₁a hq'₂0 hq'₂a h2, hL.symm⟩
          · simp only [h2, ↓reduceIte] at hL
            linarith

  have hRaw :
      ∀ (K_raw : ZHCombMan3) (m_of : Fin K_raw.n → PKSTZ3) (u₀ : Fin K_raw.n → ℝ)
        (c : ℝ) (a_star b_star : Fin K_raw.n),
        let u_PL : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ u : Fin K_raw.n, w u * u₀ u
        let qa : PKSTZ3 := ((m_of a_star).1 - (m_of b_star).1,
          (m_of a_star).2.1 - (m_of b_star).2.1, (m_of a_star).2.2 - (m_of b_star).2.2)
        (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4) →
        u₀ a_star < c →
        c < u₀ b_star →
        IsPKSTFullStar24 K_raw m_of b_star →
        (∃ T₀ ∈ K_raw.tets, a_star ∈ zhTetFinset T₀ ∧ b_star ∈ zhTetFinset T₀) →
        kstbProj2D qa (0, 0, 0) = (0, 0) →
        kstbProj2D qa qa = (0, 0) →
        (∀ dk ∈ pkstStar24Offsets, qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) →
          ∀ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∀ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
            q₁ ≠ (0, 0, 0) → q₁ ≠ qa → q₂ ≠ (0, 0, 0) → q₂ ≠ qa → q₁ ≠ q₂ →
            (kstbProj2D qa q₁).1 * (kstbProj2D qa q₂).2 -
              (kstbProj2D qa q₁).2 * (kstbProj2D qa q₂).1 = 1 ∨
            (kstbProj2D qa q₁).1 * (kstbProj2D qa q₂).2 -
              (kstbProj2D qa q₁).2 * (kstbProj2D qa q₂).1 = -1) →
        (∀ x₀ x₁ : ℝ,
          ∃ dk ∈ pkstStar24Offsets,
          ∃ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∃ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∃ c₁ c₂ : ℝ,
            qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) ∧
            q₁ ≠ (0, 0, 0) ∧ q₁ ≠ qa ∧ q₂ ≠ (0, 0, 0) ∧ q₂ ≠ qa ∧ q₁ ≠ q₂ ∧
            0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ ≤ 2 * (|x₀| + |x₁|) ∧
            c₁ * ((kstbProj2D qa q₁).1 : ℝ) + c₂ * ((kstbProj2D qa q₂).1 : ℝ) = x₀ ∧
            c₁ * ((kstbProj2D qa q₁).2 : ℝ) + c₂ * ((kstbProj2D qa q₂).2 : ℝ) = x₁) →
        (∀ dk ∈ pkstStar24Offsets, ∀ dk' ∈ pkstStar24Offsets,
          qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) →
          qa ∈ pkstTetZFinset (pkstKuhnTet dk'.1 dk'.2) →
          ∀ q₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∀ q₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2),
          ∀ q'₁ ∈ pkstTetZFinset (pkstKuhnTet dk'.1 dk'.2),
          ∀ q'₂ ∈ pkstTetZFinset (pkstKuhnTet dk'.1 dk'.2),
            q₁ ≠ (0, 0, 0) → q₁ ≠ qa → q₂ ≠ (0, 0, 0) → q₂ ≠ qa → q₁ ≠ q₂ →
            q'₁ ≠ (0, 0, 0) → q'₁ ≠ qa → q'₂ ≠ (0, 0, 0) → q'₂ ≠ qa → q'₁ ≠ q'₂ →
            ∀ c₁ c₂ c'₁ c'₂ : ℝ,
              0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c'₁ → 0 ≤ c'₂ →
              c₁ * ((kstbProj2D qa q₁).1 : ℝ) + c₂ * ((kstbProj2D qa q₂).1 : ℝ) =
                c'₁ * ((kstbProj2D qa q'₁).1 : ℝ) + c'₂ * ((kstbProj2D qa q'₂).1 : ℝ) →
              c₁ * ((kstbProj2D qa q₁).2 : ℝ) + c₂ * ((kstbProj2D qa q₂).2 : ℝ) =
                c'₁ * ((kstbProj2D qa q'₁).2 : ℝ) + c'₂ * ((kstbProj2D qa q'₂).2 : ℝ) →
              0 < c₁ →
              (q₁ = q'₁ ∧ c₁ = c'₁) ∨ (q₁ = q'₂ ∧ c₁ = c'₂)) →
        ∃ (L_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
          0 < δ ∧
          L_raw (((u₀ b_star - c) / (u₀ b_star - u₀ a_star)) • Pi.single a_star (1 : ℝ) +
            ((c - u₀ a_star) / (u₀ b_star - u₀ a_star)) • Pi.single b_star (1 : ℝ)) = 0 ∧
          (∀ w_raw : Fin K_raw.n → ℝ, ∑ u : Fin K_raw.n, w_raw u = 1 →
            (L_raw w_raw) 2 = (u_PL w_raw - c) / (u₀ b_star - c)) ∧
          (∀ T ∈ K_raw.tets, a_star ∈ zhTetFinset T → b_star ∈ zhTetFinset T →
            pkstTetDetL L_raw T ≠ 0) ∧
          (∀ T₁ ∈ K_raw.tets, ∀ T₂ ∈ K_raw.tets,
            a_star ∈ zhTetFinset T₁ → b_star ∈ zhTetFinset T₁ →
            a_star ∈ zhTetFinset T₂ → b_star ∈ zhTetFinset T₂ →
            ∀ w₁ ∈ zhSimplexCarrier K_raw.n (zhTetFinset T₁),
            ∀ w₂ ∈ zhSimplexCarrier K_raw.n (zhTetFinset T₂),
              L_raw w₁ = L_raw w₂ → w₁ = w₂) ∧
          (∀ y : R3, y ∈ closedCube3 δ → 0 ≤ y 2 →
            ∃ T ∈ K_raw.tets, ∃ w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset T),
              a_star ∈ zhTetFinset T ∧ b_star ∈ zhTetFinset T ∧
              L_raw w_raw = y ∧ c ≤ u_PL w_raw ∧
              ∑ u ∈ (zhTetFinset T \ {a_star, b_star}), w_raw u * |u₀ u - c| <
                min (w_raw a_star * (c - u₀ a_star)) (w_raw b_star * (u₀ b_star - c))) := by
    clear hFan
    let kstbMkR3 : ℝ → ℝ → ℝ → R3 := fun x y z =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        if i.val = 0 then x else if i.val = 1 then y else z)
    intro K_raw m_of u₀ c a_star b_star u_PL qa hCard4 ha_lt hb_gt hStar24 hT₀_ex
      hProj0 hProjQa hFanDet hFanCov hFanUniq

    let p_star : ℝ := c - u₀ a_star
    let q_star : ℝ := u₀ b_star - c
    have hp_pos : 0 < p_star := by dsimp [p_star]; linarith
    have hq_pos : 0 < q_star := by dsimp [q_star]; linarith
    have hpq_pos : 0 < p_star + q_star := by linarith
    have hpq_eq : p_star + q_star = u₀ b_star - u₀ a_star := by dsimp [p_star, q_star]; ring
    have hab_ne : a_star ≠ b_star := by intro h; rw [h] at ha_lt; linarith

    let μ_star : ℝ := p_star * q_star / (p_star + q_star)
    have hμ_pos : 0 < μ_star := div_pos (mul_pos hp_pos hq_pos) hpq_pos
    have hμ_le_p : μ_star ≤ p_star := by
      dsimp [μ_star]
      rw [div_le_iff₀ hpq_pos]
      nlinarith
    have hμ_le_q : μ_star ≤ q_star := by
      dsimp [μ_star]
      rw [div_le_iff₀ hpq_pos]
      nlinarith

    let M_u : ℝ := 1 + ∑ u : Fin K_raw.n, |u₀ u - c|
    have hSumAbs_nn : 0 ≤ ∑ u : Fin K_raw.n, |u₀ u - c| :=
      Finset.sum_nonneg fun u _ => abs_nonneg _
    have hMu_ge1 : 1 ≤ M_u := by dsimp [M_u]; linarith
    have hDen_pos : 0 < 16 * (p_star + q_star + M_u) := by linarith

    let δ : ℝ := μ_star / (16 * (p_star + q_star + M_u))
    have hδ_pos : 0 < δ := div_pos hμ_pos hDen_pos
    have hδ_eq : δ * (16 * (p_star + q_star + M_u)) = μ_star :=
      div_mul_cancel₀ μ_star (ne_of_gt hDen_pos)
    have h16δ_le1 : 16 * δ ≤ 1 := by
      dsimp [δ]
      rw [← mul_div_assoc, div_le_one hDen_pos]
      linarith [hμ_le_p]
    have h4δMu_le : 4 * δ * M_u ≤ (4 / 16 : ℝ) * μ_star := by
      have h1 : 16 * δ * M_u ≤ μ_star := by
        have hpos_δ : 0 ≤ δ := le_of_lt hδ_pos
        nlinarith [hδ_eq]
      linarith

    let Δm : Fin K_raw.n → PKSTZ3 := fun u =>
      ((m_of u).1 - (m_of b_star).1,
       (m_of u).2.1 - (m_of b_star).2.1,
       (m_of u).2.2 - (m_of b_star).2.2)
    have hΔm_b : Δm b_star = (0, 0, 0) := by simp [Δm]
    have hΔm_a : Δm a_star = qa := rfl
    have hΔm_inj : ∀ u₁ u₂ : Fin K_raw.n,
        (∃ t₁ ∈ K_raw.tets, b_star ∈ zhTetFinset t₁ ∧ u₁ ∈ zhTetFinset t₁) →
        (∃ t₂ ∈ K_raw.tets, b_star ∈ zhTetFinset t₂ ∧ u₂ ∈ zhTetFinset t₂) →
        Δm u₁ = Δm u₂ → u₁ = u₂ := by
      intro u₁ u₂ h₁ h₂ hEq
      apply hStar24.1 u₁ u₂ h₁ h₂
      rcases m_u1 : m_of u₁ with ⟨x₁, y₁, z₁⟩
      rcases m_u2 : m_of u₂ with ⟨x₂, y₂, z₂⟩
      simp only [Δm, m_u1, m_u2, Prod.mk.injEq] at hEq ⊢
      omega

    obtain ⟨T₀, hT₀_mem, ha_T₀, hb_T₀⟩ := hT₀_ex
    have hqa_ne0 : qa ≠ (0, 0, 0) := by
      intro h0
      apply hab_ne
      apply hΔm_inj a_star b_star ⟨T₀, hT₀_mem, hb_T₀, ha_T₀⟩ ⟨T₀, hT₀_mem, hb_T₀, hb_T₀⟩
      rw [hΔm_a, hΔm_b, h0]

    have hShiftTet : ∀ (T : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
        (d : PKSTZ3) (k : Fin 6),
        pkstMapTet m_of T = pkstKuhnTet (pkstZAdd (m_of b_star) d) k →
        pkstMapTet Δm T = pkstKuhnTet d k := by
      intro T d k hMap
      rcases T with ⟨t₀, t₁, t₂, t₃⟩
      rcases d with ⟨d₀, d₁, d₂⟩
      rcases k with ⟨kv, hkv⟩
      interval_cases kv <;>
      · simp only [pkstMapTet, pkstKuhnTet, Prod.mk.injEq] at hMap
        rcases hMap with ⟨h0, h1, h2, h3⟩
        simp only [pkstMapTet, pkstKuhnTet, pkstZAdd, Δm, h0, h1, h2, h3, Prod.mk.injEq]
        exact ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
               ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

    have hMapMem : ∀ (T : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
        (qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3),
        pkstMapTet Δm T = qt →
        (∀ u ∈ zhTetFinset T, Δm u ∈ pkstTetZFinset qt) ∧
        (∀ q ∈ pkstTetZFinset qt, ∃ u ∈ zhTetFinset T, Δm u = q) := by
      rintro ⟨t₀, t₁, t₂, t₃⟩ ⟨q₀, q₁, q₂, q₃⟩ hEq
      simp only [pkstMapTet, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [zhTetFinset, pkstTetZFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · intro q hq
        simp only [zhTetFinset, pkstTetZFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨t₀, Or.inl rfl, rfl⟩
        · exact ⟨t₁, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨t₂, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨t₃, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

    let P_sheared : Fin K_raw.n → R3 := fun u =>
      kstbMkR3 ((kstbProj2D qa (Δm u)).1 : ℝ) ((kstbProj2D qa (Δm u)).2 : ℝ) ((u₀ u - c) / q_star)
    let L_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ P_sheared

    have hL_single : ∀ u : Fin K_raw.n, L_raw (Pi.single u (1 : ℝ)) = P_sheared u := by
      intro u
      dsimp [L_raw]
      rw [Fintype.linearCombination_apply_single, one_smul]

    have hMk0 : ∀ x y z : ℝ, (kstbMkR3 x y z) 0 = x := fun x y z => by simp [kstbMkR3]
    have hMk1 : ∀ x y z : ℝ, (kstbMkR3 x y z) 1 = y := fun x y z => by simp [kstbMkR3]
    have hMk2 : ∀ x y z : ℝ, (kstbMkR3 x y z) 2 = z := fun x y z => by simp [kstbMkR3]

    let coordLin : Fin 3 → R3 →ₗ[ℝ] ℝ := fun i =>
      { toFun := fun x => x i
        map_add' := fun x y => by simp only [PiLp.add_apply]
        map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] }

    have hL_coord : ∀ (w : Fin K_raw.n → ℝ) (i : Fin 3),
        (L_raw w) i = ∑ u : Fin K_raw.n, w u * (P_sheared u i) := by
      intro w i
      change coordLin i (Fintype.linearCombination ℝ P_sheared w) = _
      rw [Fintype.linearCombination_apply, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl

    have hPa : P_sheared a_star = kstbMkR3 0 0 (-p_star / q_star) := by
      dsimp [P_sheared, p_star]
      rw [hΔm_a, hProjQa]
      congr 1 <;> ring

    have hPb : P_sheared b_star = kstbMkR3 0 0 1 := by
      dsimp [P_sheared, q_star]
      rw [hΔm_b, hProj0]
      congr 1
      · norm_num
      · norm_num
      · exact div_self (ne_of_gt hq_pos)

    have hZ2 : ∀ w_raw : Fin K_raw.n → ℝ, ∑ u : Fin K_raw.n, w_raw u = 1 →
        (L_raw w_raw) 2 = (u_PL w_raw - c) / (u₀ b_star - c) := by
      intro w_raw hsum
      rw [hL_coord w_raw 2]
      have hterm : ∀ u : Fin K_raw.n,
          w_raw u * (P_sheared u 2) = (w_raw u * u₀ u - w_raw u * c) / q_star := by
        intro u
        dsimp [P_sheared]
        rw [hMk2]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]

    
    let det4 : R3 → R3 → R3 → R3 → ℝ := fun x₀ x₁ x₂ x₃ =>
      det3Vec (x₁ - x₀) (x₂ - x₀) (x₃ - x₀)
    have hSwap01 : ∀ x₀ x₁ x₂ x₃ : R3, |det4 x₁ x₀ x₂ x₃| = |det4 x₀ x₁ x₂ x₃| := by
      intro x₀ x₁ x₂ x₃
      have h : det4 x₁ x₀ x₂ x₃ = -det4 x₀ x₁ x₂ x₃ := by
        dsimp only [det4]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
      rw [h, abs_neg]
    have hSwap12 : ∀ x₀ x₁ x₂ x₃ : R3, |det4 x₀ x₂ x₁ x₃| = |det4 x₀ x₁ x₂ x₃| := by
      intro x₀ x₁ x₂ x₃
      have h : det4 x₀ x₂ x₁ x₃ = -det4 x₀ x₁ x₂ x₃ := by
        dsimp only [det4]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
      rw [h, abs_neg]
    have hSwap23 : ∀ x₀ x₁ x₂ x₃ : R3, |det4 x₀ x₁ x₃ x₂| = |det4 x₀ x₁ x₂ x₃| := by
      intro x₀ x₁ x₂ x₃
      have h' : det4 x₀ x₁ x₃ x₂ = -det4 x₀ x₁ x₂ x₃ := by
        dsimp only [det4]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
      rw [h', abs_neg]

    have hDetPermRaw : ∀ (P : Fin K_raw.n → R3) (t₀ t₁ t₂ t₃ v₀ v₁ v₂ v₃ : Fin K_raw.n),
        ({t₀, t₁, t₂, t₃} : Finset (Fin K_raw.n)) = {v₀, v₁, v₂, v₃} →
        v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        |det4 (P t₀) (P t₁) (P t₂) (P t₃)| = |det4 (P v₀) (P v₁) (P v₂) (P v₃)| := by
      intro P t₀ t₁ t₂ t₃ v₀ v₁ v₂ v₃ hSet h01 h02 h03 h12 h13 h23
      have hStep0 : ∃ b₁ b₂ b₃ : Fin K_raw.n,
          ({v₀, b₁, b₂, b₃} : Finset (Fin K_raw.n)) = {v₀, v₁, v₂, v₃} ∧
          |det4 (P t₀) (P t₁) (P t₂) (P t₃)| = |det4 (P v₀) (P b₁) (P b₂) (P b₃)| := by
        have hv₀_in : v₀ ∈ ({t₀, t₁, t₂, t₃} : Finset (Fin K_raw.n)) := by rw [hSet]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_in
        rcases hv₀_in with rfl | rfl | rfl | rfl
        · exact ⟨t₁, t₂, t₃, hSet, rfl⟩
        · refine ⟨t₀, t₂, t₃, ?_, (hSwap01 _ _ _ _).symm⟩
          rw [← hSet, Finset.insert_comm]
        · refine ⟨t₀, t₁, t₃, ?_, ((hSwap01 _ _ _ _).trans (hSwap12 _ _ _ _)).symm⟩
          rw [← hSet, Finset.insert_comm t₁ v₀, Finset.insert_comm t₀ v₀]
        · refine ⟨t₀, t₁, t₂, ?_, (((hSwap01 _ _ _ _).trans (hSwap12 _ _ _ _)).trans (hSwap23 _ _ _ _)).symm⟩
          rw [← hSet, Finset.pair_comm t₂ v₀, Finset.insert_comm t₁ v₀, Finset.insert_comm t₀ v₀]
      obtain ⟨b₁, b₂, b₃, hSet1, hAbs1⟩ := hStep0
      have hv₁_in : v₁ ∈ ({b₁, b₂, b₃} : Finset (Fin K_raw.n)) := by
        have hm : v₁ ∈ ({v₀, b₁, b₂, b₃} : Finset (Fin K_raw.n)) := by rw [hSet1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h
        · exact absurd h.symm h01
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hStep1 : ∃ c₂ c₃ : Fin K_raw.n,
          ({v₀, v₁, c₂, c₃} : Finset (Fin K_raw.n)) = {v₀, v₁, v₂, v₃} ∧
          |det4 (P v₀) (P b₁) (P b₂) (P b₃)| = |det4 (P v₀) (P v₁) (P c₂) (P c₃)| := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_in
        rcases hv₁_in with rfl | rfl | rfl
        · exact ⟨b₂, b₃, hSet1, rfl⟩
        · refine ⟨b₁, b₃, ?_, (hSwap12 _ _ _ _).symm⟩
          rw [← hSet1, Finset.insert_comm b₁ v₁]
        · refine ⟨b₁, b₂, ?_, ((hSwap12 _ _ _ _).trans (hSwap23 _ _ _ _)).symm⟩
          rw [← hSet1, Finset.pair_comm b₂ v₁, Finset.insert_comm b₁ v₁]
      obtain ⟨c₂, c₃, hSet2, hAbs2⟩ := hStep1
      have hv₂_in : v₂ ∈ ({c₂, c₃} : Finset (Fin K_raw.n)) := by
        have hm : v₂ ∈ ({v₀, v₁, c₂, c₃} : Finset (Fin K_raw.n)) := by rw [hSet2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h
        · exact absurd h.symm h02
        · exact absurd h.symm h12
        · exact Or.inl h
        · exact Or.inr h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂_in
      rcases hv₂_in with rfl | rfl
      · have hc₃ : c₃ = v₃ := by
          have hm : v₃ ∈ ({v₀, v₁, v₂, c₃} : Finset (Fin K_raw.n)) := by rw [hSet2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact absurd h.symm h03
          · exact absurd h.symm h13
          · exact absurd h.symm h23
          · exact h.symm
        subst hc₃
        exact hAbs1.trans hAbs2
      · have hc₂ : c₂ = v₃ := by
          have hm : v₃ ∈ ({v₀, v₁, c₂, v₂} : Finset (Fin K_raw.n)) := by rw [hSet2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact absurd h.symm h03
          · exact absurd h.symm h13
          · exact h.symm
          · exact absurd h.symm h23
        subst hc₂
        exact hAbs1.trans (hAbs2.trans (hSwap23 _ _ _ _))

    
    have hWedgeDecomp : ∀ T ∈ K_raw.tets, a_star ∈ zhTetFinset T → b_star ∈ zhTetFinset T →
        ∃ (dk : PKSTZ3 × Fin 6) (u₁ u₂ : Fin K_raw.n),
          dk ∈ pkstStar24Offsets ∧
          qa ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) ∧
          u₁ ∈ zhTetFinset T ∧ u₂ ∈ zhTetFinset T ∧
          u₁ ≠ a_star ∧ u₁ ≠ b_star ∧ u₂ ≠ a_star ∧ u₂ ≠ b_star ∧ u₁ ≠ u₂ ∧
          zhTetFinset T \ {a_star, b_star} = {u₁, u₂} ∧
          zhTetFinset T = {b_star, a_star, u₁, u₂} ∧
          Δm u₁ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) ∧
          Δm u₂ ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2) ∧
          Δm u₁ ≠ (0, 0, 0) ∧ Δm u₁ ≠ qa ∧
          Δm u₂ ≠ (0, 0, 0) ∧ Δm u₂ ≠ qa ∧
          Δm u₁ ≠ Δm u₂ := by
      intro T hT ha hb
      obtain ⟨dk, hdk, hMapRaw⟩ := hStar24.2.1 T hT hb
      have hMap := hShiftTet T dk.1 dk.2 hMapRaw
      have hMem := (hMapMem T _ hMap).1
      have hab_sub : ({a_star, b_star} : Finset (Fin K_raw.n)) ⊆ zhTetFinset T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hab_card : ({a_star, b_star} : Finset (Fin K_raw.n)).card = 2 :=
        Finset.card_pair hab_ne
      have hsdiff_card : (zhTetFinset T \ {a_star, b_star}).card = 2 := by
        rw [Finset.card_sdiff_of_subset hab_sub, hCard4 T hT, hab_card]
      obtain ⟨u₁, u₂, hu₁₂_ne, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff_card
      have hu₁_sdiff : u₁ ∈ zhTetFinset T \ {a_star, b_star} := by rw [hsdiff_eq]; simp
      have hu₂_sdiff : u₂ ∈ zhTetFinset T \ {a_star, b_star} := by rw [hsdiff_eq]; simp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu₁_sdiff hu₂_sdiff
      rcases hu₁_sdiff with ⟨hu₁_T, hu₁_na, hu₁_nb⟩
      rcases hu₂_sdiff with ⟨hu₂_T, hu₂_na, hu₂_nb⟩
      have hTetEq : zhTetFinset T = {b_star, a_star, u₁, u₂} := by
        ext x
        constructor
        · intro hx
          by_cases hxa : x = a_star
          · subst hxa; simp
          · by_cases hxb : x = b_star
            · subst hxb; simp
            · have hxs : x ∈ zhTetFinset T \ {a_star, b_star} := by
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨hx, not_or.mpr ⟨hxa, hxb⟩⟩
              rw [hsdiff_eq] at hxs
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxs ⊢
              rcases hxs with rfl | rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
      refine ⟨dk, u₁, u₂, hdk, ?_, hu₁_T, hu₂_T, hu₁_na, hu₁_nb, hu₂_na, hu₂_nb, hu₁₂_ne,
        hsdiff_eq, hTetEq, hMem u₁ hu₁_T, hMem u₂ hu₂_T, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hΔm_a]; exact hMem a_star ha
      · intro h0; exact hu₁_nb (hΔm_inj u₁ b_star ⟨T, hT, hb, hu₁_T⟩ ⟨T, hT, hb, hb⟩ (h0.trans hΔm_b.symm))
      · intro hq; exact hu₁_na (hΔm_inj u₁ a_star ⟨T, hT, hb, hu₁_T⟩ ⟨T, hT, hb, ha⟩ (hq.trans hΔm_a.symm))
      · intro h0; exact hu₂_nb (hΔm_inj u₂ b_star ⟨T, hT, hb, hu₂_T⟩ ⟨T, hT, hb, hb⟩ (h0.trans hΔm_b.symm))
      · intro hq; exact hu₂_na (hΔm_inj u₂ a_star ⟨T, hT, hb, hu₂_T⟩ ⟨T, hT, hb, ha⟩ (hq.trans hΔm_a.symm))
      · intro heq; exact hu₁₂_ne (hΔm_inj u₁ u₂ ⟨T, hT, hb, hu₁_T⟩ ⟨T, hT, hb, hu₂_T⟩ heq)

    refine ⟨L_raw, δ, hδ_pos, ?_, hZ2, ?_, ?_, ?_⟩
    · 
      rw [map_add, map_smul, map_smul, hL_single, hL_single, hPa, hPb]
      ext i
      have hden_ne : u₀ b_star - u₀ a_star ≠ 0 := by linarith
      have hq_ne : q_star ≠ 0 := ne_of_gt hq_pos
      fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, kstbMkR3] <;>
        dsimp [p_star, q_star] at * <;>
        field_simp <;>
        ring
    · 
      intro T hT ha hb
      obtain ⟨dk, u₁, u₂, hdk, hqa_dk, _, _, hu₁_na, hu₁_nb, hu₂_na, hu₂_nb, hu₁₂_ne, _, hTetEq,
        hq₁_mem, hq₂_mem, hq₁_0, hq₁_a, hq₂_0, hq₂_a, hq₁₂_ne⟩ := hWedgeDecomp T hT ha hb
      have hAbs := hDetPermRaw P_sheared T.1 T.2.1 T.2.2.1 T.2.2.2 b_star a_star u₁ u₂
        hTetEq hab_ne.symm hu₁_nb.symm hu₂_nb.symm hu₁_na.symm hu₂_na.symm hu₁₂_ne
      have hDetEq : pkstTetDetL L_raw T =
          det4 (P_sheared T.1) (P_sheared T.2.1) (P_sheared T.2.2.1) (P_sheared T.2.2.2) := by
        dsimp [pkstTetDetL, det4]
        rw [hL_single, hL_single, hL_single, hL_single]
      rw [hDetEq, ← abs_ne_zero, hAbs, abs_ne_zero]
      have hExpand : det4 (P_sheared b_star) (P_sheared a_star) (P_sheared u₁) (P_sheared u₂) =
          -((p_star + q_star) / q_star) *
            (((kstbProj2D qa (Δm u₁)).1 : ℝ) * ((kstbProj2D qa (Δm u₂)).2 : ℝ) -
             ((kstbProj2D qa (Δm u₁)).2 : ℝ) * ((kstbProj2D qa (Δm u₂)).1 : ℝ)) := by
        dsimp [det4, det3Vec]
        rw [hPb, hPa]
        dsimp [P_sheared]
        simp only [hMk0, hMk1, hMk2]
        have hq_ne : q_star ≠ 0 := ne_of_gt hq_pos
        field_simp
        ring
      rw [hExpand]
      apply mul_ne_zero
      · exact neg_ne_zero.mpr (ne_of_gt (div_pos hpq_pos hq_pos))
      · have h2d := hFanDet dk hdk hqa_dk (Δm u₁) hq₁_mem (Δm u₂) hq₂_mem
          hq₁_0 hq₁_a hq₂_0 hq₂_a hq₁₂_ne
        rcases h2d with h1 | hm1
        · have h1r : (((kstbProj2D qa (Δm u₁)).1 * (kstbProj2D qa (Δm u₂)).2 -
              (kstbProj2D qa (Δm u₁)).2 * (kstbProj2D qa (Δm u₂)).1 : ℤ) : ℝ) = 1 := by
            exact_mod_cast h1
          push_cast at h1r
          linarith
        · have hm1r : (((kstbProj2D qa (Δm u₁)).1 * (kstbProj2D qa (Δm u₂)).2 -
              (kstbProj2D qa (Δm u₁)).2 * (kstbProj2D qa (Δm u₂)).1 : ℤ) : ℝ) = -1 := by
            exact_mod_cast hm1
          push_cast at hm1r
          linarith
    · 
      intro T₁ hT₁ T₂ hT₂ ha₁ hb₁ ha₂ hb₂ w₁ hw₁ w₂ hw₂ hLeq
      obtain ⟨dk₁, u₁, u₂, hdk₁, hqa_dk₁, hu₁_T₁, hu₂_T₁, hu₁_na, hu₁_nb, hu₂_na, hu₂_nb, hu₁₂_ne,
        _, hTetEq₁, hq₁_mem, hq₂_mem, hq₁_0, hq₁_a, hq₂_0, hq₂_a, hq₁₂_ne⟩ :=
        hWedgeDecomp T₁ hT₁ ha₁ hb₁
      obtain ⟨dk₂, u'₁, u'₂, hdk₂, hqa_dk₂, hu'₁_T₂, hu'₂_T₂, hu'₁_na, hu'₁_nb, hu'₂_na, hu'₂_nb,
        hu'₁₂_ne, _, hTetEq₂, hq'₁_mem, hq'₂_mem, hq'₁_0, hq'₁_a, hq'₂_0, hq'₂_a, hq'₁₂_ne⟩ :=
        hWedgeDecomp T₂ hT₂ ha₂ hb₂
      have hCoordRed : ∀ (w : Fin K_raw.n → ℝ) (v₁ v₂ : Fin K_raw.n),
          w ∈ zhSimplexCarrier K_raw.n ({b_star, a_star, v₁, v₂} : Finset (Fin K_raw.n)) →
          v₁ ≠ a_star → v₁ ≠ b_star → v₂ ≠ a_star → v₂ ≠ b_star → v₁ ≠ v₂ →
          (L_raw w) 0 = w v₁ * ((kstbProj2D qa (Δm v₁)).1 : ℝ) +
                        w v₂ * ((kstbProj2D qa (Δm v₂)).1 : ℝ) ∧
          (L_raw w) 1 = w v₁ * ((kstbProj2D qa (Δm v₁)).2 : ℝ) +
                        w v₂ * ((kstbProj2D qa (Δm v₂)).2 : ℝ) := by
        intro w v₁ v₂ hw hv₁a hv₁b hv₂a hv₂b hv₁₂
        have hSub : ({b_star, a_star, v₁, v₂} : Finset (Fin K_raw.n)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hZeroOut : ∀ i : Fin 3, ∀ u ∈ Finset.univ,
            u ∉ ({b_star, a_star, v₁, v₂} : Finset (Fin K_raw.n)) → w u * (P_sheared u i) = 0 := by
          intro i u _ hu_not
          rw [hw.2.2 u hu_not, zero_mul]
        have hba : b_star ≠ a_star := hab_ne.symm
        have hb_not : b_star ∉ ({a_star, v₁, v₂} : Finset (Fin K_raw.n)) := by
          simp [hba, hv₁b.symm, hv₂b.symm]
        have ha_not : a_star ∉ ({v₁, v₂} : Finset (Fin K_raw.n)) := by
          simp [hv₁a.symm, hv₂a.symm]
        refine ⟨?_, ?_⟩
        · rw [hL_coord w 0, ← Finset.sum_subset hSub (hZeroOut 0),
            Finset.sum_insert hb_not, Finset.sum_insert ha_not, Finset.sum_pair hv₁₂]
          rw [hPb, hPa, hMk0, hMk0, mul_zero, mul_zero, zero_add, zero_add]
          dsimp [P_sheared]; rw [hMk0, hMk0]
        · rw [hL_coord w 1, ← Finset.sum_subset hSub (hZeroOut 1),
            Finset.sum_insert hb_not, Finset.sum_insert ha_not, Finset.sum_pair hv₁₂]
          rw [hPb, hPa, hMk1, hMk1, mul_zero, mul_zero, zero_add, zero_add]
          dsimp [P_sheared]; rw [hMk1, hMk1]
      have hw₁' : w₁ ∈ zhSimplexCarrier K_raw.n {b_star, a_star, u₁, u₂} := hTetEq₁ ▸ hw₁
      have hw₂' : w₂ ∈ zhSimplexCarrier K_raw.n {b_star, a_star, u'₁, u'₂} := hTetEq₂ ▸ hw₂
      obtain ⟨hL₁_0, hL₁_1⟩ := hCoordRed w₁ u₁ u₂ hw₁' hu₁_na hu₁_nb hu₂_na hu₂_nb hu₁₂_ne
      obtain ⟨hL₂_0, hL₂_1⟩ := hCoordRed w₂ u'₁ u'₂ hw₂' hu'₁_na hu'₁_nb hu'₂_na hu'₂_nb hu'₁₂_ne
      have hEq0 : w₁ u₁ * ((kstbProj2D qa (Δm u₁)).1 : ℝ) + w₁ u₂ * ((kstbProj2D qa (Δm u₂)).1 : ℝ) =
          w₂ u'₁ * ((kstbProj2D qa (Δm u'₁)).1 : ℝ) + w₂ u'₂ * ((kstbProj2D qa (Δm u'₂)).1 : ℝ) := by
        rw [← hL₁_0, ← hL₂_0, hLeq]
      have hEq1 : w₁ u₁ * ((kstbProj2D qa (Δm u₁)).2 : ℝ) + w₁ u₂ * ((kstbProj2D qa (Δm u₂)).2 : ℝ) =
          w₂ u'₁ * ((kstbProj2D qa (Δm u'₁)).2 : ℝ) + w₂ u'₂ * ((kstbProj2D qa (Δm u'₂)).2 : ℝ) := by
        rw [← hL₁_1, ← hL₂_1, hLeq]
      have hLinkLe : ∀ u : Fin K_raw.n, u ≠ a_star → u ≠ b_star → w₁ u ≤ w₂ u := by
        intro u hua hub
        rcases eq_or_lt_of_le (hw₁.1 u) with h0 | hpos
        · rw [← h0]; exact hw₂.1 u
        · have hu_mem : u ∈ ({b_star, a_star, u₁, u₂} : Finset (Fin K_raw.n)) := by
            by_contra hnot
            have hz := hw₁'.2.2 u hnot
            linarith
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with hu_eq | hu_eq | hu_eq | hu_eq
          · exact absurd hu_eq hub
          · exact absurd hu_eq hua
          · rw [hu_eq] at hpos ⊢
            have hU := hFanUniq dk₁ hdk₁ dk₂ hdk₂ hqa_dk₁ hqa_dk₂
              (Δm u₁) hq₁_mem (Δm u₂) hq₂_mem (Δm u'₁) hq'₁_mem (Δm u'₂) hq'₂_mem
              hq₁_0 hq₁_a hq₂_0 hq₂_a hq₁₂_ne hq'₁_0 hq'₁_a hq'₂_0 hq'₂_a hq'₁₂_ne
              (w₁ u₁) (w₁ u₂) (w₂ u'₁) (w₂ u'₂)
              (hw₁.1 u₁) (hw₁.1 u₂) (hw₂.1 u'₁) (hw₂.1 u'₂) hEq0 hEq1 hpos
            rcases hU with ⟨hΔ, hc⟩ | ⟨hΔ, hc⟩
            · have heq_u := hΔm_inj u₁ u'₁ ⟨T₁, hT₁, hb₁, hu₁_T₁⟩ ⟨T₂, hT₂, hb₂, hu'₁_T₂⟩ hΔ
              rw [← heq_u] at hc; exact le_of_eq hc
            · have heq_u := hΔm_inj u₁ u'₂ ⟨T₁, hT₁, hb₁, hu₁_T₁⟩ ⟨T₂, hT₂, hb₂, hu'₂_T₂⟩ hΔ
              rw [← heq_u] at hc; exact le_of_eq hc
          · rw [hu_eq] at hpos ⊢
            have hEq0' : w₁ u₂ * ((kstbProj2D qa (Δm u₂)).1 : ℝ) + w₁ u₁ * ((kstbProj2D qa (Δm u₁)).1 : ℝ) =
                w₂ u'₁ * ((kstbProj2D qa (Δm u'₁)).1 : ℝ) + w₂ u'₂ * ((kstbProj2D qa (Δm u'₂)).1 : ℝ) := by
              linarith
            have hEq1' : w₁ u₂ * ((kstbProj2D qa (Δm u₂)).2 : ℝ) + w₁ u₁ * ((kstbProj2D qa (Δm u₁)).2 : ℝ) =
                w₂ u'₁ * ((kstbProj2D qa (Δm u'₁)).2 : ℝ) + w₂ u'₂ * ((kstbProj2D qa (Δm u'₂)).2 : ℝ) := by
              linarith
            have hU := hFanUniq dk₁ hdk₁ dk₂ hdk₂ hqa_dk₁ hqa_dk₂
              (Δm u₂) hq₂_mem (Δm u₁) hq₁_mem (Δm u'₁) hq'₁_mem (Δm u'₂) hq'₂_mem
              hq₂_0 hq₂_a hq₁_0 hq₁_a hq₁₂_ne.symm hq'₁_0 hq'₁_a hq'₂_0 hq'₂_a hq'₁₂_ne
              (w₁ u₂) (w₁ u₁) (w₂ u'₁) (w₂ u'₂)
              (hw₁.1 u₂) (hw₁.1 u₁) (hw₂.1 u'₁) (hw₂.1 u'₂) hEq0' hEq1' hpos
            rcases hU with ⟨hΔ, hc⟩ | ⟨hΔ, hc⟩
            · have heq_u := hΔm_inj u₂ u'₁ ⟨T₁, hT₁, hb₁, hu₂_T₁⟩ ⟨T₂, hT₂, hb₂, hu'₁_T₂⟩ hΔ
              rw [← heq_u] at hc; exact le_of_eq hc
            · have heq_u := hΔm_inj u₂ u'₂ ⟨T₁, hT₁, hb₁, hu₂_T₁⟩ ⟨T₂, hT₂, hb₂, hu'₂_T₂⟩ hΔ
              rw [← heq_u] at hc; exact le_of_eq hc
      have hLinkGe : ∀ u : Fin K_raw.n, u ≠ a_star → u ≠ b_star → w₂ u ≤ w₁ u := by
        intro u hua hub
        rcases eq_or_lt_of_le (hw₂.1 u) with h0 | hpos
        · rw [← h0]; exact hw₁.1 u
        · have hu_mem : u ∈ ({b_star, a_star, u'₁, u'₂} : Finset (Fin K_raw.n)) := by
            by_contra hnot
            have hz := hw₂'.2.2 u hnot
            linarith
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with hu_eq | hu_eq | hu_eq | hu_eq
          · exact absurd hu_eq hub
          · exact absurd hu_eq hua
          · rw [hu_eq] at hpos ⊢
            have hU := hFanUniq dk₂ hdk₂ dk₁ hdk₁ hqa_dk₂ hqa_dk₁
              (Δm u'₁) hq'₁_mem (Δm u'₂) hq'₂_mem (Δm u₁) hq₁_mem (Δm u₂) hq₂_mem
              hq'₁_0 hq'₁_a hq'₂_0 hq'₂_a hq'₁₂_ne hq₁_0 hq₁_a hq₂_0 hq₂_a hq₁₂_ne
              (w₂ u'₁) (w₂ u'₂) (w₁ u₁) (w₁ u₂)
              (hw₂.1 u'₁) (hw₂.1 u'₂) (hw₁.1 u₁) (hw₁.1 u₂) hEq0.symm hEq1.symm hpos
            rcases hU with ⟨hΔ, hc⟩ | ⟨hΔ, hc⟩
            · have heq_u := hΔm_inj u'₁ u₁ ⟨T₂, hT₂, hb₂, hu'₁_T₂⟩ ⟨T₁, hT₁, hb₁, hu₁_T₁⟩ hΔ
              rw [← heq_u] at hc; exact le_of_eq hc
            · have heq_u := hΔm_inj u'₁ u₂ ⟨T₂, hT₂, hb₂, hu'₁_T₂⟩ ⟨T₁, hT₁, hb₁, hu₂_T₁⟩ hΔ
              rw [← heq_u] at hc; exact le_of_eq hc
          · rw [hu_eq] at hpos ⊢
            have hEq0' : w₂ u'₂ * ((kstbProj2D qa (Δm u'₂)).1 : ℝ) + w₂ u'₁ * ((kstbProj2D qa (Δm u'₁)).1 : ℝ) =
                w₁ u₁ * ((kstbProj2D qa (Δm u₁)).1 : ℝ) + w₁ u₂ * ((kstbProj2D qa (Δm u₂)).1 : ℝ) := by
              linarith
            have hEq1' : w₂ u'₂ * ((kstbProj2D qa (Δm u'₂)).2 : ℝ) + w₂ u'₁ * ((kstbProj2D qa (Δm u'₁)).2 : ℝ) =
                w₁ u₁ * ((kstbProj2D qa (Δm u₁)).2 : ℝ) + w₁ u₂ * ((kstbProj2D qa (Δm u₂)).2 : ℝ) := by
              linarith
            have hU := hFanUniq dk₂ hdk₂ dk₁ hdk₁ hqa_dk₂ hqa_dk₁
              (Δm u'₂) hq'₂_mem (Δm u'₁) hq'₁_mem (Δm u₁) hq₁_mem (Δm u₂) hq₂_mem
              hq'₂_0 hq'₂_a hq'₁_0 hq'₁_a hq'₁₂_ne.symm hq₁_0 hq₁_a hq₂_0 hq₂_a hq₁₂_ne
              (w₂ u'₂) (w₂ u'₁) (w₁ u₁) (w₁ u₂)
              (hw₂.1 u'₂) (hw₂.1 u'₁) (hw₁.1 u₁) (hw₁.1 u₂) hEq0' hEq1' hpos
            rcases hU with ⟨hΔ, hc⟩ | ⟨hΔ, hc⟩
            · have heq_u := hΔm_inj u'₂ u₁ ⟨T₂, hT₂, hb₂, hu'₂_T₂⟩ ⟨T₁, hT₁, hb₁, hu₁_T₁⟩ hΔ
              rw [← heq_u] at hc; exact le_of_eq hc
            · have heq_u := hΔm_inj u'₂ u₂ ⟨T₂, hT₂, hb₂, hu'₂_T₂⟩ ⟨T₁, hT₁, hb₁, hu₂_T₁⟩ hΔ
              rw [← heq_u] at hc; exact le_of_eq hc
      have hOffEq : ∀ u : Fin K_raw.n, u ≠ a_star → u ≠ b_star → w₁ u = w₂ u :=
        fun u ha hb => le_antisymm (hLinkLe u ha hb) (hLinkGe u ha hb)
      have hSplitSum : ∀ f : Fin K_raw.n → ℝ,
          ∑ u : Fin K_raw.n, f u = f a_star + f b_star +
            ∑ u ∈ (Finset.univ \ {a_star, b_star}), f u := by
        intro f
        have hab_sub : ({a_star, b_star} : Finset (Fin K_raw.n)) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_sdiff hab_sub, Finset.sum_pair hab_ne, add_comm]
      have hRest1 : ∑ u ∈ (Finset.univ \ {a_star, b_star}), w₁ u =
          ∑ u ∈ (Finset.univ \ {a_star, b_star}), w₂ u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact hOffEq u hu.2.1 hu.2.2
      have hRestU : ∑ u ∈ (Finset.univ \ {a_star, b_star}), w₁ u * u₀ u =
          ∑ u ∈ (Finset.univ \ {a_star, b_star}), w₂ u * u₀ u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [hOffEq u hu.2.1 hu.2.2]
      have hSumAB : w₁ a_star + w₁ b_star = w₂ a_star + w₂ b_star := by
        have hs1 := hw₁.2.1
        have hs2 := hw₂.2.1
        rw [hSplitSum w₁] at hs1
        rw [hSplitSum w₂, ← hRest1] at hs2
        linarith
      have hUplEq : u_PL w₁ = u_PL w₂ := by
        have hz1 := hZ2 w₁ hw₁.2.1
        have hz2 := hZ2 w₂ hw₂.2.1
        rw [hLeq] at hz1
        have hdiv_eq := hz1.symm.trans hz2
        have hq_ne : u₀ b_star - c ≠ 0 := ne_of_gt hq_pos
        linarith [(div_left_inj' hq_ne).mp hdiv_eq]
      have hValAB : w₁ a_star * u₀ a_star + w₁ b_star * u₀ b_star =
          w₂ a_star * u₀ a_star + w₂ b_star * u₀ b_star := by
        dsimp [u_PL] at hUplEq
        rw [hSplitSum (fun u => w₁ u * u₀ u), hSplitSum (fun u => w₂ u * u₀ u), ← hRestU] at hUplEq
        linarith
      have ha_eq : w₁ a_star = w₂ a_star := by
        have hid : (w₁ a_star - w₂ a_star) * (u₀ b_star - u₀ a_star) =
            (w₁ a_star + w₁ b_star - (w₂ a_star + w₂ b_star)) * u₀ b_star -
            (w₁ a_star * u₀ a_star + w₁ b_star * u₀ b_star -
              (w₂ a_star * u₀ a_star + w₂ b_star * u₀ b_star)) := by ring
        rw [hSumAB, hValAB] at hid
        have hdiff : (w₁ a_star - w₂ a_star) * (u₀ b_star - u₀ a_star) = 0 := by linarith [hid]
        rcases mul_eq_zero.mp hdiff with h0 | h0
        · linarith
        · linarith
      have hb_eq : w₁ b_star = w₂ b_star := by linarith [hSumAB, ha_eq]
      ext u
      by_cases hua : u = a_star
      · subst hua; exact ha_eq
      · by_cases hub : u = b_star
        · subst hub; exact hb_eq
        · exact hOffEq u hua hub
    · 
      intro y hy_cube hy_nn
      have hy0_abs : |y 0| ≤ δ := hy_cube 0
      have hy1_abs : |y 1| ≤ δ := hy_cube 1
      have hy2_abs : |y 2| ≤ δ := hy_cube 2
      have hy2_le : y 2 ≤ δ := (abs_le.mp hy2_abs).2
      obtain ⟨dk, hdk, q₁, hq₁, q₂, hq₂, c₁, c₂, hqa_dk, hq₁_0, hq₁_a, hq₂_0, hq₂_a, hq₁₂_ne,
        hc₁_nn, hc₂_nn, hc_sum, hr_eq0, hr_eq1⟩ := hFanCov (y 0) (y 1)
      have hc_sum_4δ : c₁ + c₂ ≤ 4 * δ := by linarith [hy0_abs, hy1_abs]
      obtain ⟨T, hT, hb_T, hMapRaw⟩ := hStar24.2.2 dk hdk
      have hMap := hShiftTet T dk.1 dk.2 hMapRaw
      obtain ⟨hMemFwd, hMemBwd⟩ := hMapMem T _ hMap
      obtain ⟨a', ha'_T, ha'_Δ⟩ := hMemBwd qa hqa_dk
      have ha'_eq : a' = a_star :=
        hΔm_inj a' a_star ⟨T, hT, hb_T, ha'_T⟩ ⟨T₀, hT₀_mem, hb_T₀, ha_T₀⟩ ha'_Δ
      have ha_T : a_star ∈ zhTetFinset T := ha'_eq ▸ ha'_T
      obtain ⟨u₁, hu₁_T, hu₁_Δ⟩ := hMemBwd q₁ hq₁
      obtain ⟨u₂, hu₂_T, hu₂_Δ⟩ := hMemBwd q₂ hq₂
      have hu₁_na : u₁ ≠ a_star := by intro h; subst h; exact hq₁_a hu₁_Δ.symm
      have hu₁_nb : u₁ ≠ b_star := by intro h; subst h; exact hq₁_0 (hu₁_Δ.symm.trans hΔm_b)
      have hu₂_na : u₂ ≠ a_star := by intro h; subst h; exact hq₂_a hu₂_Δ.symm
      have hu₂_nb : u₂ ≠ b_star := by intro h; subst h; exact hq₂_0 (hu₂_Δ.symm.trans hΔm_b)
      have hu₁₂_ne : u₁ ≠ u₂ := by intro h; subst h; exact hq₁₂_ne (hu₁_Δ.symm.trans hu₂_Δ)
      have hsdiff_eq : zhTetFinset T \ {a_star, b_star} = {u₁, u₂} := by
        have hab_sub : ({a_star, b_star} : Finset (Fin K_raw.n)) ⊆ zhTetFinset T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsdiff_card : (zhTetFinset T \ {a_star, b_star}).card = 2 := by
          rw [Finset.card_sdiff_of_subset hab_sub, hCard4 T hT, Finset.card_pair hab_ne]
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          rcases hx with rfl | rfl
          · exact ⟨hu₁_T, not_or.mpr ⟨hu₁_na, hu₁_nb⟩⟩
          · exact ⟨hu₂_T, not_or.mpr ⟨hu₂_na, hu₂_nb⟩⟩
        · rw [hsdiff_card, Finset.card_pair hu₁₂_ne]

      let E : ℝ := c₁ * (u₀ u₁ - c) + c₂ * (u₀ u₂ - c)
      let LHS : ℝ := c₁ * |u₀ u₁ - c| + c₂ * |u₀ u₂ - c|
      let lam_a : ℝ := (q_star * (1 - c₁ - c₂ - y 2) + E) / (p_star + q_star)
      let lam_b : ℝ := (p_star * (1 - c₁ - c₂) + q_star * y 2 - E) / (p_star + q_star)
      let w_raw : Fin K_raw.n → ℝ :=
        lam_a • Pi.single a_star (1 : ℝ) +
        lam_b • Pi.single b_star (1 : ℝ) +
        c₁ • Pi.single u₁ (1 : ℝ) +
        c₂ • Pi.single u₂ (1 : ℝ)

      have hu₁_bd : |u₀ u₁ - c| ≤ M_u := by
        have h1 : |u₀ u₁ - c| ≤ ∑ u : Fin K_raw.n, |u₀ u - c| :=
          Finset.single_le_sum (f := fun u : Fin K_raw.n => |u₀ u - c|)
            (fun u _ => abs_nonneg _) (Finset.mem_univ u₁)
        dsimp [M_u]; linarith
      have hu₂_bd : |u₀ u₂ - c| ≤ M_u := by
        have h1 : |u₀ u₂ - c| ≤ ∑ u : Fin K_raw.n, |u₀ u - c| :=
          Finset.single_le_sum (f := fun u : Fin K_raw.n => |u₀ u - c|)
            (fun u _ => abs_nonneg _) (Finset.mem_univ u₂)
        dsimp [M_u]; linarith
      have hLHS_nn : 0 ≤ LHS :=
        add_nonneg (mul_nonneg hc₁_nn (abs_nonneg _)) (mul_nonneg hc₂_nn (abs_nonneg _))
      have hLHS_le : LHS ≤ (4 / 16 : ℝ) * μ_star := by
        calc LHS = c₁ * |u₀ u₁ - c| + c₂ * |u₀ u₂ - c| := rfl
          _ ≤ c₁ * M_u + c₂ * M_u :=
            add_le_add (mul_le_mul_of_nonneg_left hu₁_bd hc₁_nn)
              (mul_le_mul_of_nonneg_left hu₂_bd hc₂_nn)
          _ = (c₁ + c₂) * M_u := by ring
          _ ≤ 4 * δ * M_u := mul_le_mul_of_nonneg_right hc_sum_4δ (by linarith)
          _ ≤ (4 / 16 : ℝ) * μ_star := h4δMu_le
      have hE_abs : |E| ≤ LHS := by
        calc |c₁ * (u₀ u₁ - c) + c₂ * (u₀ u₂ - c)|
            ≤ |c₁ * (u₀ u₁ - c)| + |c₂ * (u₀ u₂ - c)| := abs_add_le _ _
          _ = c₁ * |u₀ u₁ - c| + c₂ * |u₀ u₂ - c| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hc₁_nn, abs_of_nonneg hc₂_nn]
      have hp_frac_lt1 : p_star / (p_star + q_star) ≤ 1 :=
        (div_le_one hpq_pos).mpr (by linarith)
      have hq_frac_lt1 : q_star / (p_star + q_star) ≤ 1 :=
        (div_le_one hpq_pos).mpr (by linarith)
      have hE_p_lo : -((4 / 16 : ℝ) * μ_star) ≤ (p_star / (p_star + q_star)) * E := by
        have h1 : -(p_star / (p_star + q_star) * |E|) ≤ (p_star / (p_star + q_star)) * E := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le E) (le_of_lt (div_pos hp_pos hpq_pos))
          linarith
        have h2 : (p_star / (p_star + q_star)) * |E| ≤ 1 * |E| :=
          mul_le_mul_of_nonneg_right hp_frac_lt1 (abs_nonneg E)
        linarith [hE_abs, hLHS_le]
      have hE_q_hi : (q_star / (p_star + q_star)) * E ≤ (4 / 16 : ℝ) * μ_star := by
        calc (q_star / (p_star + q_star)) * E
            ≤ (q_star / (p_star + q_star)) * |E| :=
              mul_le_mul_of_nonneg_left (le_abs_self E) (le_of_lt (div_pos hq_pos hpq_pos))
          _ ≤ 1 * |E| := mul_le_mul_of_nonneg_right hq_frac_lt1 (abs_nonneg E)
          _ ≤ (4 / 16 : ℝ) * μ_star := by linarith [hE_abs, hLHS_le]

      have hlam_a_margin : LHS < lam_a * p_star := by
        have h1 : lam_a * p_star = μ_star * (1 - c₁ - c₂ - y 2) + (p_star / (p_star + q_star)) * E := by
          dsimp [lam_a, μ_star]
          have hpq_ne : p_star + q_star ≠ 0 := ne_of_gt hpq_pos
          field_simp
        have h2 : (11 / 16 : ℝ) ≤ 1 - c₁ - c₂ - y 2 := by linarith [hc_sum_4δ, hy2_le, h16δ_le1]
        have h3 : (11 / 16 : ℝ) * μ_star ≤ μ_star * (1 - c₁ - c₂ - y 2) := by
          nlinarith [hμ_pos, h2]
        linarith [h1, h3, hE_p_lo, hLHS_le, hμ_pos]

      have hlam_b_margin : LHS < lam_b * q_star := by
        have h1 : lam_b * q_star =
            μ_star * (1 - c₁ - c₂) + (q_star * q_star / (p_star + q_star)) * y 2 -
              (q_star / (p_star + q_star)) * E := by
          dsimp [lam_b, μ_star]
          have hpq_ne : p_star + q_star ≠ 0 := ne_of_gt hpq_pos
          field_simp
        have h2 : (12 / 16 : ℝ) ≤ 1 - c₁ - c₂ := by linarith [hc_sum_4δ, h16δ_le1]
        have h3 : (12 / 16 : ℝ) * μ_star ≤ μ_star * (1 - c₁ - c₂) := by
          nlinarith [hμ_pos, h2]
        have h4 : 0 ≤ (q_star * q_star / (p_star + q_star)) * y 2 :=
          mul_nonneg (le_of_lt (div_pos (mul_pos hq_pos hq_pos) hpq_pos)) hy_nn
        linarith [h1, h3, h4, hE_q_hi, hLHS_le, hμ_pos]

      have hlam_a_nn : 0 ≤ lam_a := by
        have hpos : 0 < lam_a * p_star := lt_of_le_of_lt hLHS_nn hlam_a_margin
        exact le_of_lt ((mul_pos_iff_of_pos_right hp_pos).mp hpos)
      have hlam_b_nn : 0 ≤ lam_b := by
        have hpos : 0 < lam_b * q_star := lt_of_le_of_lt hLHS_nn hlam_b_margin
        exact le_of_lt ((mul_pos_iff_of_pos_right hq_pos).mp hpos)
      have hlam_sum1 : lam_a + lam_b + c₁ + c₂ = 1 := by
        dsimp [lam_a, lam_b]
        have hpq_ne : p_star + q_star ≠ 0 := ne_of_gt hpq_pos
        field_simp
        ring

      have hw_a : w_raw a_star = lam_a := by
        dsimp [w_raw]
        simp [hab_ne, hu₁_na.symm, hu₂_na.symm]
      have hw_b : w_raw b_star = lam_b := by
        dsimp [w_raw]
        simp [hab_ne.symm, hu₁_nb.symm, hu₂_nb.symm]
      have hw_u₁ : w_raw u₁ = c₁ := by
        dsimp [w_raw]
        simp [hu₁_na, hu₁_nb, hu₁₂_ne]
      have hw_u₂ : w_raw u₂ = c₂ := by
        dsimp [w_raw]
        simp [hu₂_na, hu₂_nb, hu₁₂_ne.symm]

      have hw_carr : w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset T) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          dsimp [w_raw]
          have hs : ∀ z : Fin K_raw.n, 0 ≤ (Pi.single z (1 : ℝ) : Fin K_raw.n → ℝ) i := by
            intro z; simp only [Pi.single_apply]; split_ifs <;> norm_num
          nlinarith [hlam_a_nn, hlam_b_nn, hc₁_nn, hc₂_nn, hs a_star, hs b_star, hs u₁, hs u₂]
        · dsimp [w_raw]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hs1 : ∀ z : Fin K_raw.n, ∑ i : Fin K_raw.n, (Pi.single z (1 : ℝ) : Fin K_raw.n → ℝ) i = 1 :=
            fun z => by simp
          rw [hs1, hs1, hs1, hs1]
          linarith [hlam_sum1]
        · intro i hi
          have hia : i ≠ a_star := fun h => hi (h ▸ ha_T)
          have hib : i ≠ b_star := fun h => hi (h ▸ hb_T)
          have hiu₁ : i ≠ u₁ := fun h => hi (h ▸ hu₁_T)
          have hiu₂ : i ≠ u₂ := fun h => hi (h ▸ hu₂_T)
          dsimp [w_raw]
          simp [hia, hib, hiu₁, hiu₂]

      have hLw_eq : L_raw w_raw = y := by
        dsimp [w_raw]
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          hL_single, hL_single, hL_single, hL_single, hPa, hPb]
        ext i
        have hq_ne : q_star ≠ 0 := ne_of_gt hq_pos
        have hpq_ne : p_star + q_star ≠ 0 := ne_of_gt hpq_pos
        fin_cases i
        · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            P_sheared, hMk0, mul_zero, zero_add]
          rw [hu₁_Δ, hu₂_Δ]
          exact hr_eq0
        · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            P_sheared, hMk1, mul_zero, zero_add]
          rw [hu₁_Δ, hu₂_Δ]
          exact hr_eq1
        · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            P_sheared, hMk2]
          dsimp [lam_a, lam_b, E]
          field_simp
          ring

      have hc_le_upl : c ≤ u_PL w_raw := by
        have hz := hZ2 w_raw hw_carr.2.1
        rw [hLw_eq] at hz
        have hmul : (u_PL w_raw - c) = y 2 * (u₀ b_star - c) :=
          (div_eq_iff (ne_of_gt hq_pos)).mp hz.symm
        have hnn : 0 ≤ y 2 * (u₀ b_star - c) := mul_nonneg hy_nn (le_of_lt hq_pos)
        linarith

      refine ⟨T, hT, w_raw, hw_carr, ha_T, hb_T, hLw_eq, hc_le_upl, ?_⟩
      rw [hsdiff_eq, Finset.sum_pair hu₁₂_ne, hw_u₁, hw_u₂, hw_a, hw_b]
      exact lt_min hlam_a_margin hlam_b_margin

  have hCut :
      ∀ (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ),
        let u_PL : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ u : Fin K_raw.n, w u * u₀ u
        let K₀ := kstCutMan K_raw u₀ c
        let ι_carr := kstIotaCarr K_raw u₀ c
        (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4) →
        (∀ u : Fin K_raw.n, u₀ u ≠ c) →
        ∀ v : Fin K₀.n, kstIsCut K_raw u₀ c v = true →
          ∃ a_star b_star : Fin K_raw.n,
            u₀ a_star < c ∧ c < u₀ b_star ∧
            (∃ T₀ ∈ K_raw.tets, a_star ∈ zhTetFinset T₀ ∧ b_star ∈ zhTetFinset T₀) ∧
            ι_carr (Pi.single v 1) =
              ((u₀ b_star - c) / (u₀ b_star - u₀ a_star)) • (Pi.single a_star (1 : ℝ) : Fin K_raw.n → ℝ) +
              ((c - u₀ a_star) / (u₀ b_star - u₀ a_star)) • (Pi.single b_star (1 : ℝ) : Fin K_raw.n → ℝ) ∧
            (∀ τ ∈ K₀.tets, v ∈ zhTetFinset τ →
              ∃ T ∈ K_raw.tets, τ ∈ kstEmitTets K_raw u₀ c T ∧
                a_star ∈ zhTetFinset T ∧ b_star ∈ zhTetFinset T ∧
                ∀ w ∈ zhSimplexCarrier K₀.n (zhTetFinset τ),
                  ι_carr w ∈ zhSimplexCarrier K_raw.n (zhTetFinset T) ∧ c ≤ u_PL (ι_carr w)) ∧
            Set.InjOn ι_carr (K₀.closedStar v) ∧
            (∀ (L_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] R3)
               (T : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n),
               T ∈ K_raw.tets → a_star ∈ zhTetFinset T → b_star ∈ zhTetFinset T →
               pkstTetDetL L_raw T ≠ 0 →
               ∀ τ ∈ kstEmitTets K_raw u₀ c T, pkstTetDetL (L_raw.comp ι_carr) τ ≠ 0) ∧
            (∀ T ∈ K_raw.tets, a_star ∈ zhTetFinset T → b_star ∈ zhTetFinset T →
              ∀ w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset T),
                c ≤ u_PL w_raw →
                ∑ u ∈ (zhTetFinset T \ {a_star, b_star}), w_raw u * |u₀ u - c| <
                  min (w_raw a_star * (c - u₀ a_star)) (w_raw b_star * (u₀ b_star - c)) →
                ∃ z ∈ K₀.closedStar v, ι_carr z = w_raw) := by
    clear hFan hRaw
    
    have hCutLL : ∀ a b c d : ℝ, a ≤ b → d ≤ c → c ≤ a → max 0 (min a b - max c d) = a - c :=
      fun a b c d h1 h2 h3 => by rw [min_eq_left h1, max_eq_left h2, max_eq_right (sub_nonneg.mpr h3)]
    have hCutLR : ∀ a b c d : ℝ, a ≤ b → c ≤ d → d ≤ a → max 0 (min a b - max c d) = a - d :=
      fun a b c d h1 h2 h3 => by rw [min_eq_left h1, max_eq_right h2, max_eq_right (sub_nonneg.mpr h3)]
    have hCutRL : ∀ a b c d : ℝ, b ≤ a → d ≤ c → c ≤ b → max 0 (min a b - max c d) = b - c :=
      fun a b c d h1 h2 h3 => by rw [min_eq_right h1, max_eq_left h2, max_eq_right (sub_nonneg.mpr h3)]
    have hCutRR : ∀ a b c d : ℝ, b ≤ a → c ≤ d → d ≤ b → max 0 (min a b - max c d) = b - d :=
      fun a b c d h1 h2 h3 => by rw [min_eq_right h1, max_eq_right h2, max_eq_right (sub_nonneg.mpr h3)]
    have hCutZ_ad : ∀ a b c d : ℝ, a ≤ d → max 0 (min a b - max c d) = 0 :=
      fun a b c d h => max_eq_left (sub_nonpos.mpr ((min_le_left a b).trans (h.trans (le_max_right c d))))
    have hCutZ_bc : ∀ a b c d : ℝ, b ≤ c → max 0 (min a b - max c d) = 0 :=
      fun a b c d h => max_eq_left (sub_nonpos.mpr ((min_le_right a b).trans (h.trans (le_max_left c d))))
    have hOrigL : ∀ a b c : ℝ, c ≤ b → b ≤ a → max 0 (a - max b c) = a - b :=
      fun a b c h1 h2 => by rw [max_eq_left h1, max_eq_right (sub_nonneg.mpr h2)]
    have hOrigR : ∀ a b c : ℝ, b ≤ c → c ≤ a → max 0 (a - max b c) = a - c :=
      fun a b c h1 h2 => by rw [max_eq_right h1, max_eq_right (sub_nonneg.mpr h2)]
    have hOrigZ_ac : ∀ a b c : ℝ, a ≤ c → max 0 (a - max b c) = 0 :=
      fun a b c h => max_eq_left (sub_nonpos.mpr (h.trans (le_max_right b c)))

    have hOv13_L1 : ∀ m0 m1 m2 r2 : ℝ, 0 ≤ m0 → 0 ≤ m1 → 0 ≤ m2 → 0 ≤ r2 →
        max 0 (min (m0 + m1 + m2) m0 - max 0 0) = m0 ∧
        max 0 (min (m0 + m1 + m2) (m0 + m1) - max 0 m0) = m1 ∧
        max 0 (min (m0 + m1 + m2) (m0 + m1 + (m2 + r2)) - max 0 (m0 + m1)) = m2 ∧
        max 0 (m0 - max 0 (m0 + m1 + m2)) = 0 ∧
        max 0 (m0 + m1 - max m0 (m0 + m1 + m2)) = 0 ∧
        max 0 (m0 + m1 + (m2 + r2) - max (m0 + m1) (m0 + m1 + m2)) = r2 := by
      intro m0 m1 m2 r2 _ _ _ _
      exact ⟨by rw [hCutRL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutRR _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLR _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             hOrigZ_ac _ _ _ (by linarith),
             hOrigZ_ac _ _ _ (by linarith),
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv13_L2 : ∀ m0 m1 r1 r2 : ℝ, 0 ≤ m0 → 0 ≤ m1 → 0 ≤ r1 → 0 ≤ r2 →
        max 0 (min (m0 + m1) m0 - max 0 0) = m0 ∧
        max 0 (min (m0 + m1) (m0 + (m1 + r1)) - max 0 m0) = m1 ∧
        max 0 (min (m0 + m1) (m0 + (m1 + r1) + r2) - max 0 (m0 + (m1 + r1))) = 0 ∧
        max 0 (m0 - max 0 (m0 + m1)) = 0 ∧
        max 0 (m0 + (m1 + r1) - max m0 (m0 + m1)) = r1 ∧
        max 0 (m0 + (m1 + r1) + r2 - max (m0 + (m1 + r1)) (m0 + m1)) = r2 := by
      intro m0 m1 r1 r2 _ _ _ _
      exact ⟨by rw [hCutRL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLR _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             hCutZ_ad _ _ _ _ (by linarith),
             hOrigZ_ac _ _ _ (by linarith),
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring,
             by rw [hOrigL _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv13_L3 : ∀ m0 r0 r1 r2 : ℝ, 0 ≤ m0 → 0 ≤ r0 → 0 ≤ r1 → 0 ≤ r2 →
        max 0 (min m0 (m0 + r0) - max 0 0) = m0 ∧
        max 0 (min m0 (m0 + r0 + r1) - max 0 (m0 + r0)) = 0 ∧
        max 0 (min m0 (m0 + r0 + r1 + r2) - max 0 (m0 + r0 + r1)) = 0 ∧
        max 0 (m0 + r0 - max 0 m0) = r0 ∧
        max 0 (m0 + r0 + r1 - max (m0 + r0) m0) = r1 ∧
        max 0 (m0 + r0 + r1 + r2 - max (m0 + r0 + r1) m0) = r2 := by
      intro m0 r0 r1 r2 _ _ _ _
      exact ⟨by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             hCutZ_ad _ _ _ _ (by linarith),
             hCutZ_ad _ _ _ _ (by linarith),
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring,
             by rw [hOrigL _ _ _ (by linarith) (by linarith)]; ring,
             by rw [hOrigL _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv13_S1 : ∀ P X0 X1 X2 : ℝ, 0 ≤ P → 0 ≤ X0 → 0 ≤ X1 → 0 ≤ X2 →
        P ≤ X0 + X1 + X2 → P ≤ X0 →
        max 0 (min P (X0 + X1) - max 0 X0) = 0 ∧
        max 0 (min P (X0 + X1 + X2) - max 0 (X0 + X1)) = 0 ∧
        max 0 (min P X0 - max 0 0) = P ∧
        max 0 (X0 - max 0 P) = X0 - P ∧
        max 0 (X0 + X1 - max X0 P) = X1 ∧
        max 0 (X0 + X1 + X2 - max (X0 + X1) P) = X2 := by
      intro P X0 X1 X2 _ _ _ _ _ _
      exact ⟨hCutZ_ad _ _ _ _ (by linarith),
             hCutZ_ad _ _ _ _ (by linarith),
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)],
             by rw [hOrigL _ _ _ (by linarith) (by linarith)]; ring,
             by rw [hOrigL _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv13_S2 : ∀ P X0 X1 X2 : ℝ, 0 ≤ P → 0 ≤ X0 → 0 ≤ X1 → 0 ≤ X2 →
        P ≤ X0 + X1 + X2 → X0 ≤ P → P ≤ X0 + X1 →
        max 0 (min P (X0 + X1 + X2) - max 0 (X0 + X1)) = 0 ∧
        max 0 (X0 - max 0 P) = 0 ∧
        max 0 (min P X0 - max 0 0) = X0 ∧
        max 0 (min P (X0 + X1) - max 0 X0) = P - X0 ∧
        max 0 (X0 + X1 + X2 - max (X0 + X1) P) = X2 ∧
        max 0 (X0 + X1 - max X0 P) = X0 + X1 - P := by
      intro P X0 X1 X2 _ _ _ _ _ _ _
      exact ⟨hCutZ_ad _ _ _ _ (by linarith),
             hOrigZ_ac _ _ _ (by linarith),
             by rw [hCutRL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLR _ _ _ _ (by linarith) (by linarith) (by linarith)],
             by rw [hOrigL _ _ _ (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]⟩

    have hOv13_S3 : ∀ P X0 X1 X2 : ℝ, 0 ≤ P → 0 ≤ X0 → 0 ≤ X1 → 0 ≤ X2 →
        P ≤ X0 + X1 + X2 → X0 ≤ P → X0 + X1 ≤ P →
        max 0 (X0 - max 0 P) = 0 ∧
        max 0 (X0 + X1 - max X0 P) = 0 ∧
        max 0 (min P X0 - max 0 0) = X0 ∧
        max 0 (min P (X0 + X1) - max 0 X0) = X1 ∧
        max 0 (min P (X0 + X1 + X2) - max 0 (X0 + X1)) = P - X0 - X1 ∧
        max 0 (X0 + X1 + X2 - max (X0 + X1) P) = X0 + X1 + X2 - P := by
      intro P X0 X1 X2 _ _ _ _ _ _ _
      exact ⟨hOrigZ_ac _ _ _ (by linarith),
             hOrigZ_ac _ _ _ (by linarith),
             by rw [hCutRL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutRR _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLR _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]⟩

    have hOv22_L1 : ∀ m00 m10 r0 r1 : ℝ, 0 ≤ m00 → 0 ≤ m10 → 0 ≤ r0 → 0 ≤ r1 →
        max 0 (min m00 (m00 + m10 + r0) - max 0 0) = m00 ∧
        max 0 (min (m00 + m10) (m00 + m10 + r0) - max m00 0) = m10 ∧
        max 0 (m00 + m10 + r0 - max 0 (m00 + m10)) = r0 ∧
        max 0 (min m00 (m00 + m10 + r0 + r1) - max 0 (m00 + m10 + r0)) = 0 ∧
        max 0 (min (m00 + m10) (m00 + m10 + r0 + r1) - max m00 (m00 + m10 + r0)) = 0 ∧
        max 0 (m00 + m10 + r0 + r1 - max (m00 + m10 + r0) (m00 + m10)) = r1 := by
      intro m00 m10 r0 r1 _ _ _ _
      exact ⟨by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring,
             hCutZ_ad _ _ _ _ (by linarith),
             hCutZ_ad _ _ _ _ (by linarith),
             by rw [hOrigL _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv22_L2 : ∀ m00 m10 m11 r1 : ℝ, 0 ≤ m00 → 0 ≤ m10 → 0 ≤ m11 → 0 ≤ r1 →
        max 0 (min m00 (m00 + m10) - max 0 0) = m00 ∧
        max 0 (min (m00 + (m10 + m11)) (m00 + m10) - max m00 0) = m10 ∧
        max 0 (m00 + m10 - max 0 (m00 + (m10 + m11))) = 0 ∧
        max 0 (min m00 (m00 + m10 + (m11 + r1)) - max 0 (m00 + m10)) = 0 ∧
        max 0 (min (m00 + (m10 + m11)) (m00 + m10 + (m11 + r1)) - max m00 (m00 + m10)) = m11 ∧
        max 0 (m00 + m10 + (m11 + r1) - max (m00 + m10) (m00 + (m10 + m11))) = r1 := by
      intro m00 m10 m11 r1 _ _ _ _
      exact ⟨by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutRL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             hOrigZ_ac _ _ _ (by linarith),
             hCutZ_ad _ _ _ _ (by linarith),
             by rw [hCutLR _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv22_L3 : ∀ m00 m01 m11 r1 : ℝ, 0 ≤ m00 → 0 ≤ m01 → 0 ≤ m11 → 0 ≤ r1 →
        max 0 (min (m00 + m01) m00 - max 0 0) = m00 ∧
        max 0 (min (m00 + m01 + m11) m00 - max (m00 + m01) 0) = 0 ∧
        max 0 (m00 - max 0 (m00 + m01 + m11)) = 0 ∧
        max 0 (min (m00 + m01) (m00 + (m01 + m11 + r1)) - max 0 m00) = m01 ∧
        max 0 (min (m00 + m01 + m11) (m00 + (m01 + m11 + r1)) - max (m00 + m01) m00) = m11 ∧
        max 0 (m00 + (m01 + m11 + r1) - max m00 (m00 + m01 + m11)) = r1 := by
      intro m00 m01 m11 r1 _ _ _ _
      exact ⟨by rw [hCutRL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             hCutZ_bc _ _ _ _ (by linarith),
             hOrigZ_ac _ _ _ (by linarith),
             by rw [hCutLR _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv22_S1 : ∀ P0 P1 X0 X1 : ℝ, 0 ≤ P0 → 0 ≤ P1 → 0 ≤ X0 → 0 ≤ X1 →
        P0 + P1 ≤ X0 + X1 → X0 ≤ P0 →
        max 0 (min (P0 + P1) X0 - max P0 0) = 0 ∧
        max 0 (X0 - max 0 (P0 + P1)) = 0 ∧
        max 0 (min P0 X0 - max 0 0) = X0 ∧
        max 0 (min P0 (X0 + X1) - max 0 X0) = P0 - X0 ∧
        max 0 (min (P0 + P1) (X0 + X1) - max P0 X0) = P1 ∧
        max 0 (X0 + X1 - max X0 (P0 + P1)) = X0 + X1 - P0 - P1 := by
      intro P0 P1 X0 X1 _ _ _ _ _ _
      exact ⟨hCutZ_bc _ _ _ _ (by linarith),
             hOrigZ_ac _ _ _ (by linarith),
             by rw [hCutRL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLR _ _ _ _ (by linarith) (by linarith) (by linarith)],
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv22_S2 : ∀ P0 P1 X0 X1 : ℝ, 0 ≤ P0 → 0 ≤ P1 → 0 ≤ X0 → 0 ≤ X1 →
        P0 + P1 ≤ X0 + X1 → P0 ≤ X0 → X0 ≤ P0 + P1 →
        max 0 (X0 - max 0 (P0 + P1)) = 0 ∧
        max 0 (min P0 (X0 + X1) - max 0 X0) = 0 ∧
        max 0 (min P0 X0 - max 0 0) = P0 ∧
        max 0 (min (P0 + P1) X0 - max P0 0) = X0 - P0 ∧
        max 0 (X0 + X1 - max X0 (P0 + P1)) = X0 + X1 - P0 - P1 ∧
        max 0 (min (P0 + P1) (X0 + X1) - max P0 X0) = P0 + P1 - X0 := by
      intro P0 P1 X0 X1 _ _ _ _ _ _ _
      exact ⟨hOrigZ_ac _ _ _ (by linarith),
             hCutZ_ad _ _ _ _ (by linarith),
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutRL _ _ _ _ (by linarith) (by linarith) (by linarith)],
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring,
             by rw [hCutLR _ _ _ _ (by linarith) (by linarith) (by linarith)]⟩

    have hOv22_S3 : ∀ P0 P1 X0 X1 : ℝ, 0 ≤ P0 → 0 ≤ P1 → 0 ≤ X0 → 0 ≤ X1 →
        P0 + P1 ≤ X0 + X1 → P0 ≤ X0 → P0 + P1 ≤ X0 →
        max 0 (min P0 (X0 + X1) - max 0 X0) = 0 ∧
        max 0 (min (P0 + P1) (X0 + X1) - max P0 X0) = 0 ∧
        max 0 (min P0 X0 - max 0 0) = P0 ∧
        max 0 (min (P0 + P1) X0 - max P0 0) = P1 ∧
        max 0 (X0 - max 0 (P0 + P1)) = X0 - P0 - P1 ∧
        max 0 (X0 + X1 - max X0 (P0 + P1)) = X1 := by
      intro P0 P1 X0 X1 _ _ _ _ _ _ _
      exact ⟨hCutZ_ad _ _ _ _ (by linarith),
             hCutZ_ad _ _ _ _ (by linarith),
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring,
             by rw [hOrigL _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv31_L1 : ∀ m0 m1 m2 r0 : ℝ, 0 ≤ m0 → 0 ≤ m1 → 0 ≤ m2 → 0 ≤ r0 →
        max 0 (min m0 (m0 + m1 + m2 + r0) - max 0 0) = m0 ∧
        max 0 (min (m0 + m1) (m0 + m1 + m2 + r0) - max m0 0) = m1 ∧
        max 0 (min (m0 + m1 + m2) (m0 + m1 + m2 + r0) - max (m0 + m1) 0) = m2 ∧
        max 0 (m0 + m1 + m2 + r0 - max 0 (m0 + m1 + m2)) = r0 := by
      intro m0 m1 m2 r0 _ _ _ _
      exact ⟨by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOv31_S1 : ∀ P0 P1 P2 X0 : ℝ, 0 ≤ P0 → 0 ≤ P1 → 0 ≤ P2 → 0 ≤ X0 →
        P0 + P1 + P2 ≤ X0 →
        max 0 (min P0 X0 - max 0 0) = P0 ∧
        max 0 (min (P0 + P1) X0 - max P0 0) = P1 ∧
        max 0 (min (P0 + P1 + P2) X0 - max (P0 + P1) 0) = P2 ∧
        max 0 (X0 - max 0 (P0 + P1 + P2)) = X0 - P0 - P1 - P2 := by
      intro P0 P1 P2 X0 _ _ _ _ _
      exact ⟨by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hCutLL _ _ _ _ (by linarith) (by linarith) (by linarith)]; ring,
             by rw [hOrigR _ _ _ (by linarith) (by linarith)]; ring⟩

    have hOrientFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (b : Bool),
        zhTetFinset (kstOrientFix tet b) = zhTetFinset tet := by
      intro N tet b
      cases b
      · simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetFinset]; rw [Finset.pair_comm]
      · rfl

    have hPrismSubVp : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (b : Bool)
        (τ : Fin N × Fin N × Fin N × Fin N),
        τ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) b →
        zhTetFinset τ ⊆ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin N)) := by
      intro N B₀ B₁ B₂ T₀ T₁ T₂ b τ hτ
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl <;>
      · rw [hOrientFinset]; intro i hi
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with rfl | rfl | rfl | rfl <;> simp

    have hDet13_Poly : ∀ (X₀ Y₀ Y₁ Y₂ : R3) (t0 t1 t2 : ℝ),
        let B0 := (1 - t0) • X₀ + t0 • Y₀
        let B1 := (1 - t1) • X₀ + t1 • Y₁
        let B2 := (1 - t2) • X₀ + t2 • Y₂
        det3Vec (B1 - B0) (B2 - B0) (Y₂ - B0) =
          t0 * t1 * (1 - t2) * det3Vec (Y₀ - X₀) (Y₁ - X₀) (Y₂ - X₀) ∧
        det3Vec (B1 - B0) (Y₂ - B0) (Y₁ - B0) =
          t0 * (1 - t1) * det3Vec (Y₀ - X₀) (Y₁ - X₀) (Y₂ - X₀) ∧
        det3Vec (Y₀ - B0) (Y₁ - B0) (Y₂ - B0) =
          (1 - t0) * det3Vec (Y₀ - X₀) (Y₁ - X₀) (Y₂ - X₀) := by
      intro X₀ Y₀ Y₁ Y₂ t0 t1 t2 B0 B1 B2
      dsimp only [B0, B1, B2]; unfold det3Vec
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)

    have hDet22_Poly : ∀ (X₀ X₁ Y₀ Y₁ : R3) (s00 s10 s01 s11 : ℝ),
        let B0 := s00 • X₀ + (1 - s00) • Y₀
        let B1 := s10 • X₁ + (1 - s10) • Y₀
        let T0 := s01 • X₀ + (1 - s01) • Y₁
        let T1 := s11 • X₁ + (1 - s11) • Y₁
        det3Vec (B1 - B0) (Y₀ - B0) (Y₁ - B0) =
          s00 * s10 * det3Vec (X₁ - X₀) (Y₀ - X₀) (Y₁ - X₀) ∧
        det3Vec (B1 - B0) (Y₁ - B0) (T1 - B0) =
          s00 * (1 - s10) * s11 * det3Vec (X₁ - X₀) (Y₀ - X₀) (Y₁ - X₀) ∧
        det3Vec (T0 - B0) (T1 - B0) (Y₁ - B0) =
          (1 - s00) * s01 * s11 * det3Vec (X₁ - X₀) (Y₀ - X₀) (Y₁ - X₀) := by
      intro X₀ X₁ Y₀ Y₁ s00 s10 s01 s11 B0 B1 T0 T1
      dsimp only [B0, B1, T0, T1]; unfold det3Vec
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)

    have hDet31_Poly : ∀ (X₀ X₁ X₂ Y₀ : R3) (s0 s1 s2 : ℝ),
        let E0 := s0 • X₀ + (1 - s0) • Y₀
        let E1 := s1 • X₁ + (1 - s1) • Y₀
        let E2 := s2 • X₂ + (1 - s2) • Y₀
        det3Vec (E1 - E0) (E2 - E0) (Y₀ - E0) =
          s0 * s1 * s2 * det3Vec (X₁ - X₀) (X₂ - X₀) (Y₀ - X₀) := by
      intro X₀ X₁ X₂ Y₀ s0 s1 s2 E0 E1 E2
      dsimp only [E0, E1, E2]; unfold det3Vec
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

    intro K_raw u₀ c u_PL K₀ ι_carr_let hCard4 hc_reg v hv_cut
    dsimp only [K₀, ι_carr_let, kstCutMan, kstIotaCarr] at v hv_cut ⊢
    let ι_carr : (Fin (kstNumVerts K_raw u₀ c) → ℝ) →ₗ[ℝ] (Fin K_raw.n → ℝ) :=
      Fintype.linearCombination ℝ (kstVertCarrier K_raw u₀ c)

    have hCancelCut : ∀ (z p q d : ℝ), p ≠ 0 → q ≠ 0 → d ≠ 0 →
        (d / (p * q)) * (z * (p * q / d)) = z := by
      intro z p q d hp hq hd; field_simp

    have hCancelOrig : ∀ (z q : ℝ), q ≠ 0 → (1 / q) * (z * q) = z := by
      intro z q hq; field_simp

    have hFindSome : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α) (i : Fin l.length),
        kstFindFin l x = some i → l[i.val]'i.isLt = x := by
      intro α _ l x i h
      unfold kstFindFin at h
      simpa using List.find?_some h

    have hFindMem : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α),
        x ∈ l → ∃ i : Fin l.length, kstFindFin l x = some i := by
      intro α _ l x hx
      obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hx
      have hsome : ((List.finRange l.length).find?
          (fun i => l[i.val]'i.isLt == l[idx]'hlt)).isSome := by
        rw [List.find?_isSome]
        exact ⟨⟨idx, hlt⟩, List.mem_finRange _, beq_self_eq_true _⟩
      exact Option.isSome_iff_exists.mp hsome

    have hCutSome : ∀ (ab : Fin K_raw.n × Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)),
        kstCutIdx K_raw u₀ c ab = some z →
        ∃ h : z.val < (kstCutEdges K_raw u₀ c).length, (kstCutEdges K_raw u₀ c)[z.val]'h = ab := by
      intro ab z h
      unfold kstCutIdx at h
      cases hf : kstFindFin (kstCutEdges K_raw u₀ c) ab with
      | none => rw [hf] at h; contradiction
      | some i =>
        rw [hf] at h
        injection h with hz
        subst hz
        exact ⟨i.isLt, hFindSome (kstCutEdges K_raw u₀ c) ab i hf⟩

    have hOrigSome : ∀ (b : Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)),
        kstOrigIdx K_raw u₀ c b = some z →
        ¬ (z.val < (kstCutEdges K_raw u₀ c).length) ∧
          ∃ h : z.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length,
            (kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'h = b := by
      intro b z h
      unfold kstOrigIdx at h
      cases hf : kstFindFin (kstOrigVerts K_raw u₀ c) b with
      | none => rw [hf] at h; contradiction
      | some j =>
        rw [hf] at h
        injection h with hz
        subst hz
        dsimp only
        refine ⟨by omega, ?_⟩
        have hsub : (kstCutEdges K_raw u₀ c).length + j.val - (kstCutEdges K_raw u₀ c).length = j.val :=
          Nat.add_sub_cancel_left _ j.val
        refine ⟨by rw [hsub]; exact j.isLt, ?_⟩
        simpa only [hsub] using hFindSome (kstOrigVerts K_raw u₀ c) b j hf

    have hCutMem : ∀ a b : Fin K_raw.n,
        u₀ a < c → c < u₀ b → (∃ t ∈ K_raw.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
        ∃ z : Fin (kstNumVerts K_raw u₀ c), kstCutIdx K_raw u₀ c (a, b) = some z := by
      intro a b ha hb htet
      have hm : (a, b) ∈ kstCutEdges K_raw u₀ c := by
        unfold kstCutEdges
        rw [List.mem_filter, List.mem_flatMap]
        refine ⟨⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨ha, hb, htet⟩
      obtain ⟨i, hi⟩ := hFindMem (kstCutEdges K_raw u₀ c) (a, b) hm
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, ?_⟩
      unfold kstCutIdx
      rw [hi]

    have hOrigMem : ∀ b : Fin K_raw.n, c < u₀ b →
        ∃ z : Fin (kstNumVerts K_raw u₀ c), kstOrigIdx K_raw u₀ c b = some z := by
      intro b hb
      have hm : b ∈ kstOrigVerts K_raw u₀ c := by
        unfold kstOrigVerts
        rw [List.mem_filter]
        exact ⟨List.mem_finRange b, by simp only [decide_eq_true_eq]; exact hb⟩
      obtain ⟨j, hj⟩ := hFindMem (kstOrigVerts K_raw u₀ c) b hm
      refine ⟨⟨(kstCutEdges K_raw u₀ c).length + j.val, Nat.add_lt_add_left j.isLt _⟩, ?_⟩
      unfold kstOrigIdx
      rw [hj]

    have hCutCarrier : ∀ (a b : Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)),
        kstCutIdx K_raw u₀ c (a, b) = some z →
        kstVertCarrier K_raw u₀ c z =
          ((u₀ b - c) / (u₀ b - u₀ a)) • Pi.single a (1 : ℝ) +
          ((c - u₀ a) / (u₀ b - u₀ a)) • Pi.single b (1 : ℝ) := by
      intro a b z h
      obtain ⟨hz_lt, hab⟩ := hCutSome (a, b) z h
      unfold kstVertCarrier
      rw [dif_pos hz_lt]
      dsimp only
      rw [hab]

    have hOrigCarrier : ∀ (b : Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)),
        kstOrigIdx K_raw u₀ c b = some z →
        kstVertCarrier K_raw u₀ c z = Pi.single b (1 : ℝ) := by
      intro b z h
      obtain ⟨hnot_lt, hlt, hb⟩ := hOrigSome b z h
      unfold kstVertCarrier
      rw [dif_neg hnot_lt]
      exact congrArg (fun u => Pi.single u (1 : ℝ)) hb

    have hCutDisjOrig : ∀ (ab : Fin K_raw.n × Fin K_raw.n) (b : Fin K_raw.n)
        (z₁ z₂ : Fin (kstNumVerts K_raw u₀ c)),
        kstCutIdx K_raw u₀ c ab = some z₁ → kstOrigIdx K_raw u₀ c b = some z₂ → z₁ ≠ z₂ := by
      intro ab b z₁ z₂ h₁ h₂ heq
      subst heq
      obtain ⟨hlt, _⟩ := hCutSome ab z₁ h₁
      obtain ⟨hnlt, _⟩ := hOrigSome b z₁ h₂
      exact hnlt hlt

    have hCutInj : ∀ (ab₁ ab₂ : Fin K_raw.n × Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)),
        kstCutIdx K_raw u₀ c ab₁ = some z → kstCutIdx K_raw u₀ c ab₂ = some z → ab₁ = ab₂ := by
      intro ab₁ ab₂ z h₁ h₂
      obtain ⟨hlt₁, heq₁⟩ := hCutSome ab₁ z h₁
      obtain ⟨_, heq₂⟩ := hCutSome ab₂ z h₂
      exact heq₁.symm.trans heq₂

    have hNodupCut : (kstCutEdges K_raw u₀ c).Nodup := by
      unfold kstCutEdges
      apply List.Nodup.filter
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => (List.nodup_finRange K_raw.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
      apply (List.nodup_finRange K_raw.n).pairwise_of_forall_ne
      intro a₁ _ a₂ _ hne x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      obtain ⟨b₁, _, rfl⟩ := hx₁
      obtain ⟨b₂, _, heq⟩ := hx₂
      exact hne (Prod.mk.inj heq).1.symm

    have hNodupOrig : (kstOrigVerts K_raw u₀ c).Nodup := (List.nodup_finRange K_raw.n).filter _

    have hCutIdxUnique : ∀ (ab : Fin K_raw.n × Fin K_raw.n) (z₁ z₂ : Fin (kstNumVerts K_raw u₀ c)),
        kstCutIdx K_raw u₀ c ab = some z₁ → kstCutIdx K_raw u₀ c ab = some z₂ → z₁ = z₂ := by
      intro ab z₁ z₂ h₁ h₂
      unfold kstCutIdx at h₁ h₂
      rw [h₁] at h₂
      injection h₂

    have hCutIdxGet : ∀ (z : Fin (kstNumVerts K_raw u₀ c)) (hz : z.val < (kstCutEdges K_raw u₀ c).length),
        kstCutIdx K_raw u₀ c ((kstCutEdges K_raw u₀ c)[z.val]'hz) = some z := by
      intro z hz
      obtain ⟨i, hi⟩ := hFindMem (kstCutEdges K_raw u₀ c) ((kstCutEdges K_raw u₀ c)[z.val]'hz)
        (List.getElem_mem hz)
      have hval := hFindSome (kstCutEdges K_raw u₀ c) _ i hi
      have hidx : i.val = z.val := (hNodupCut.getElem_inj_iff).mp hval
      unfold kstCutIdx
      rw [hi]
      exact congrArg some (Fin.ext hidx)

    have hOrigIdxGet : ∀ (z : Fin (kstNumVerts K_raw u₀ c))
        (hn : ¬ (z.val < (kstCutEdges K_raw u₀ c).length))
        (hz : z.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length),
        kstOrigIdx K_raw u₀ c ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz) = some z := by
      intro z hn hz
      obtain ⟨j, hj⟩ := hFindMem (kstOrigVerts K_raw u₀ c)
        ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz) (List.getElem_mem hz)
      have hval := hFindSome (kstOrigVerts K_raw u₀ c) _ j hj
      have hidx : j.val = z.val - (kstCutEdges K_raw u₀ c).length := (hNodupOrig.getElem_inj_iff).mp hval
      unfold kstOrigIdx
      rw [hj]
      apply congrArg some
      apply Fin.ext
      dsimp only
      omega

    
    have hv_lt : v.val < (kstCutEdges K_raw u₀ c).length := by
      unfold kstIsCut at hv_cut
      simpa only [decide_eq_true_eq] using hv_cut
    let ab_star := (kstCutEdges K_raw u₀ c)[v.val]'hv_lt
    let a_star := ab_star.1
    let b_star := ab_star.2
    have hab_mem : (a_star, b_star) ∈ kstCutEdges K_raw u₀ c := List.getElem_mem hv_lt
    have hab_props : u₀ a_star < c ∧ c < u₀ b_star ∧
        ∃ T₀ ∈ K_raw.tets, a_star ∈ zhTetFinset T₀ ∧ b_star ∈ zhTetFinset T₀ := by
      unfold kstCutEdges at hab_mem
      rw [List.mem_filter] at hab_mem
      simpa only [decide_eq_true_eq] using hab_mem.2
    rcases hab_props with ⟨ha_lt, hb_gt, hT₀_ex⟩
    have hv_idx : kstCutIdx K_raw u₀ c (a_star, b_star) = some v := hCutIdxGet v hv_lt
    have hv_iota : ι_carr (Pi.single v 1) =
        ((u₀ b_star - c) / (u₀ b_star - u₀ a_star)) • Pi.single a_star (1 : ℝ) +
        ((c - u₀ a_star) / (u₀ b_star - u₀ a_star)) • Pi.single b_star (1 : ℝ) := by
      dsimp only [ι_carr]
      rw [Fintype.linearCombination_apply_single, one_smul]
      exact hCutCarrier a_star b_star v hv_idx

    
    have hSum4 : ∀ (v₀ v₁ v₂ v₃ : Fin K_raw.n) (w g : Fin K_raw.n → ℝ),
        v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        (∀ u, u ∉ ({v₀, v₁, v₂, v₃} : Finset (Fin K_raw.n)) → w u = 0) →
        ∑ u : Fin K_raw.n, w u * g u =
          w v₀ * g v₀ + w v₁ * g v₁ + w v₂ * g v₂ + w v₃ * g v₃ := by
      intro v₀ v₁ v₂ v₃ w g h01 h02 h03 h12 h13 h23 hw0
      have hSub : ({v₀, v₁, v₂, v₃} : Finset (Fin K_raw.n)) ⊆ Finset.univ := Finset.subset_univ _
      have hZero : ∀ u ∈ Finset.univ, u ∉ ({v₀, v₁, v₂, v₃} : Finset (Fin K_raw.n)) →
          w u * g u = 0 := fun u _ hu => by rw [hw0 u hu, zero_mul]
      have hn0 : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin K_raw.n)) := by simp [h01, h02, h03]
      have hn1 : v₁ ∉ ({v₂, v₃} : Finset (Fin K_raw.n)) := by simp [h12, h13]
      rw [← Finset.sum_subset hSub hZero, Finset.sum_insert hn0, Finset.sum_insert hn1,
        Finset.sum_pair h23]
      ring

    have hIota4 : ∀ (z₀ z₁ z₂ z₃ : Fin (kstNumVerts K_raw u₀ c))
        (z : Fin (kstNumVerts K_raw u₀ c) → ℝ),
        z₀ ≠ z₁ → z₀ ≠ z₂ → z₀ ≠ z₃ → z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
        (∀ i, i ∉ ({z₀, z₁, z₂, z₃} : Finset (Fin (kstNumVerts K_raw u₀ c))) → z i = 0) →
        ι_carr z = z z₀ • kstVertCarrier K_raw u₀ c z₀ +
                   z z₁ • kstVertCarrier K_raw u₀ c z₁ +
                   z z₂ • kstVertCarrier K_raw u₀ c z₂ +
                   z z₃ • kstVertCarrier K_raw u₀ c z₃ := by
      intro z₀ z₁ z₂ z₃ z h01 h02 h03 h12 h13 h23 hz0
      dsimp only [ι_carr]
      rw [Fintype.linearCombination_apply]
      have hSub : ({z₀, z₁, z₂, z₃} : Finset (Fin (kstNumVerts K_raw u₀ c))) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hZero : ∀ i ∈ Finset.univ, i ∉ ({z₀, z₁, z₂, z₃} : Finset (Fin (kstNumVerts K_raw u₀ c))) →
          z i • kstVertCarrier K_raw u₀ c i = 0 := fun i _ hi => by rw [hz0 i hi, zero_smul]
      have hn0 : z₀ ∉ ({z₁, z₂, z₃} : Finset (Fin (kstNumVerts K_raw u₀ c))) := by simp [h01, h02, h03]
      have hn1 : z₁ ∉ ({z₂, z₃} : Finset (Fin (kstNumVerts K_raw u₀ c))) := by simp [h12, h13]
      rw [← Finset.sum_subset hSub hZero, Finset.sum_insert hn0, Finset.sum_insert hn1,
        Finset.sum_pair h23]
      abel

    
    have hVertCarrProps : ∀ z : Fin (kstNumVerts K_raw u₀ c),
        (∀ u : Fin K_raw.n, 0 ≤ kstVertCarrier K_raw u₀ c z u) ∧
        (∑ u : Fin K_raw.n, kstVertCarrier K_raw u₀ c z u = 1) ∧
        c ≤ u_PL (kstVertCarrier K_raw u₀ c z) := by
      intro z
      by_cases hz : z.val < (kstCutEdges K_raw u₀ c).length
      · let ab := (kstCutEdges K_raw u₀ c)[z.val]'hz
        have hab_in : ab ∈ kstCutEdges K_raw u₀ c := List.getElem_mem hz
        unfold kstCutEdges at hab_in
        rw [List.mem_filter] at hab_in
        have hab_dec : u₀ ab.1 < c ∧ c < u₀ ab.2 ∧
            ∃ t ∈ K_raw.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
          simpa only [decide_eq_true_eq] using hab_in.2
        rcases hab_dec with ⟨ha_c, hb_c, _⟩
        have hvc : kstVertCarrier K_raw u₀ c z =
            ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.1 (1 : ℝ) +
            ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.2 (1 : ℝ) :=
          hCutCarrier ab.1 ab.2 z (hCutIdxGet z hz)
        have hden : 0 < u₀ ab.2 - u₀ ab.1 := by linarith
        have hc1 : 0 ≤ (u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1) :=
          div_nonneg (by linarith) (le_of_lt hden)
        have hc2 : 0 ≤ (c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1) :=
          div_nonneg (by linarith) (le_of_lt hden)
        rw [hvc]
        refine ⟨?_, ?_, ?_⟩
        · intro u
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hs : ∀ x : Fin K_raw.n, 0 ≤ (Pi.single x (1 : ℝ) : Fin K_raw.n → ℝ) u := by
            intro x; simp only [Pi.single_apply]; split_ifs <;> norm_num
          nlinarith [hc1, hc2, hs ab.1, hs ab.2]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hs1 : ∀ x : Fin K_raw.n, ∑ u : Fin K_raw.n, (Pi.single x (1 : ℝ) : Fin K_raw.n → ℝ) u = 1 :=
            fun x => by simp
          rw [hs1, hs1, mul_one, mul_one]
          have hden_ne : u₀ ab.2 - u₀ ab.1 ≠ 0 := ne_of_gt hden
          field_simp
          ring
        · dsimp [u_PL]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
          have hsu : ∀ x : Fin K_raw.n,
              ∑ u : Fin K_raw.n, ((Pi.single x (1 : ℝ) : Fin K_raw.n → ℝ) u * u₀ u) = u₀ x := by
            intro x; simp [Pi.single_apply]
          simp_rw [mul_assoc, ← Finset.mul_sum, hsu]
          have heq_c : ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) * u₀ ab.1 +
              ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) * u₀ ab.2 = c := by
            have hden_ne : u₀ ab.2 - u₀ ab.1 ≠ 0 := ne_of_gt hden
            field_simp
            ring
          linarith
      · have hz' : z.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length := by
          have hlt := z.isLt
          unfold kstNumVerts at hlt
          omega
        let b := (kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz'
        have hb_in : b ∈ kstOrigVerts K_raw u₀ c := List.getElem_mem hz'
        unfold kstOrigVerts at hb_in
        rw [List.mem_filter] at hb_in
        have hb_c : c < u₀ b := by simpa only [decide_eq_true_eq] using hb_in.2
        have hvc : kstVertCarrier K_raw u₀ c z = Pi.single b (1 : ℝ) :=
          hOrigCarrier b z (hOrigIdxGet z hz hz')
        rw [hvc]
        refine ⟨?_, by simp, ?_⟩
        · intro u; simp only [Pi.single_apply]; split_ifs <;> norm_num
        · dsimp [u_PL]
          have hsu : ∑ u : Fin K_raw.n, (Pi.single b (1 : ℝ) : Fin K_raw.n → ℝ) u * u₀ u = u₀ b := by
            simp [Pi.single_apply]
          linarith

    have hIotaSum : ∀ z : Fin (kstNumVerts K_raw u₀ c) → ℝ,
        ∑ u : Fin K_raw.n, (ι_carr z) u = ∑ i : Fin (kstNumVerts K_raw u₀ c), z i := by
      intro z
      have hval : ∀ u : Fin K_raw.n,
          (ι_carr z) u = ∑ i : Fin (kstNumVerts K_raw u₀ c), z i * kstVertCarrier K_raw u₀ c i u := by
        intro u
        dsimp only [ι_carr]
        rw [Fintype.linearCombination_apply, Finset.sum_apply]
        rfl
      simp_rw [hval]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, (hVertCarrProps i).2.1, mul_one]

    have hIotaCarrSimplex : ∀ (s₀ : Finset (Fin (kstNumVerts K_raw u₀ c))) (s_raw : Finset (Fin K_raw.n)),
        (∀ z ∈ s₀, ∀ u : Fin K_raw.n, u ∉ s_raw → kstVertCarrier K_raw u₀ c z u = 0) →
        ∀ w ∈ zhSimplexCarrier (kstNumVerts K_raw u₀ c) s₀,
          ι_carr w ∈ zhSimplexCarrier K_raw.n s_raw ∧ c ≤ u_PL (ι_carr w) := by
      intro s₀ s_raw hSupp w hw
      have hval : ∀ u : Fin K_raw.n,
          (ι_carr w) u = ∑ i : Fin (kstNumVerts K_raw u₀ c), w i * kstVertCarrier K_raw u₀ c i u := by
        intro u
        dsimp only [ι_carr]
        rw [Fintype.linearCombination_apply, Finset.sum_apply]
        rfl
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro u
        rw [hval u]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hVertCarrProps i).1 u)
      · rw [hIotaSum w, hw.2.1]
      · intro u hu_not
        rw [hval u]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ s₀
        · rw [hSupp i hi u hu_not, mul_zero]
        · rw [hw.2.2 i hi, zero_mul]
      · have hupl_eq : u_PL (ι_carr w) =
            ∑ i : Fin (kstNumVerts K_raw u₀ c), w i * u_PL (kstVertCarrier K_raw u₀ c i) := by
          dsimp [u_PL]
          simp_rw [hval, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hupl_eq]
        calc c = (∑ i : Fin (kstNumVerts K_raw u₀ c), w i) * c := by rw [hw.2.1, one_mul]
          _ = ∑ i : Fin (kstNumVerts K_raw u₀ c), w i * c := Finset.sum_mul _ _ _
          _ ≤ ∑ i : Fin (kstNumVerts K_raw u₀ c), w i * u_PL (kstVertCarrier K_raw u₀ c i) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hVertCarrProps i).2.2) (hw.1 i)

    
    let P_lt : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ := fun w a =>
      ∑ u : Fin K_raw.n, w u * @ite ℝ (u < a ∧ u₀ u < c) (Classical.propDecidable _) (c - u₀ u) 0
    let P_le : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ := fun w a =>
      P_lt w a + w a * (c - u₀ a)
    let Q_lt : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ := fun w b =>
      ∑ u : Fin K_raw.n, w u * @ite ℝ (u < b ∧ c < u₀ u) (Classical.propDecidable _) (u₀ u - c) 0
    let Q_le : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ := fun w b =>
      Q_lt w b + w b * (u₀ b - c)
    let S_neg : (Fin K_raw.n → ℝ) → ℝ := fun w =>
      ∑ u : Fin K_raw.n, w u * @ite ℝ (u₀ u < c) (Classical.propDecidable _) (c - u₀ u) 0
    let S_pos : (Fin K_raw.n → ℝ) → ℝ := fun w =>
      ∑ u : Fin K_raw.n, w u * @ite ℝ (c < u₀ u) (Classical.propDecidable _) (u₀ u - c) 0

    have hUplDiff : ∀ w : Fin K_raw.n → ℝ, ∑ u : Fin K_raw.n, w u = 1 →
        u_PL w - c = S_pos w - S_neg w := by
      intro w hsum
      have h1 : u_PL w - c = ∑ u : Fin K_raw.n, w u * (u₀ u - c) := by
        dsimp [u_PL]
        calc (∑ u : Fin K_raw.n, w u * u₀ u) - c
            = (∑ u : Fin K_raw.n, w u * u₀ u) - (∑ u : Fin K_raw.n, w u) * c := by rw [hsum, one_mul]
          _ = (∑ u : Fin K_raw.n, w u * u₀ u) - (∑ u : Fin K_raw.n, w u * c) := by rw [Finset.sum_mul]
          _ = ∑ u : Fin K_raw.n, (w u * u₀ u - w u * c) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ u : Fin K_raw.n, w u * (u₀ u - c) :=
              Finset.sum_congr rfl fun u _ => (mul_sub _ _ _).symm
      rw [h1]
      dsimp only [S_pos, S_neg]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rcases lt_or_gt_of_ne (hc_reg u) with hlt | hgt
      · have hng : ¬ (c < u₀ u) := not_lt.mpr (le_of_lt hlt)
        simp only [hlt, hng, ↓reduceIte]; ring
      · have hnl : ¬ (u₀ u < c) := not_lt.mpr (le_of_lt hgt)
        simp only [hgt, hnl, ↓reduceIte]; ring

    have hOrigBound : ∀ (z : Fin (kstNumVerts K_raw u₀ c)),
        ¬ (z.val < (kstCutEdges K_raw u₀ c).length) →
        z.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length := by
      intro z hn
      have hlt := z.isLt
      unfold kstNumVerts at hlt
      omega

    let σ_inv : (Fin K_raw.n → ℝ) → (Fin (kstNumVerts K_raw u₀ c) → ℝ) := fun w z =>
      if hz : z.val < (kstCutEdges K_raw u₀ c).length then
        let ab := (kstCutEdges K_raw u₀ c)[z.val]'hz
        ((u₀ ab.2 - u₀ ab.1) / ((c - u₀ ab.1) * (u₀ ab.2 - c))) *
          max 0 (min (P_le w ab.1) (Q_le w ab.2) - max (P_lt w ab.1) (Q_lt w ab.2))
      else
        let b := (kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'(hOrigBound z hz)
        (1 / (u₀ b - c)) * max 0 (Q_le w b - max (Q_lt w b) (S_neg w))

    have hSigma_nn : ∀ (w : Fin K_raw.n → ℝ) (z : Fin (kstNumVerts K_raw u₀ c)), 0 ≤ σ_inv w z := by
      intro w z
      dsimp only [σ_inv]
      split_ifs with hz
      · let ab := (kstCutEdges K_raw u₀ c)[z.val]'hz
        have hab_in : ab ∈ kstCutEdges K_raw u₀ c := List.getElem_mem hz
        unfold kstCutEdges at hab_in
        rw [List.mem_filter] at hab_in
        have hab_dec : u₀ ab.1 < c ∧ c < u₀ ab.2 ∧
            ∃ t ∈ K_raw.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
          simpa only [decide_eq_true_eq] using hab_in.2
        rcases hab_dec with ⟨ha_c, hb_c, _⟩
        exact mul_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
          (le_max_left 0 _)
      · have hz' := hOrigBound z hz
        let b := (kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz'
        have hb_in : b ∈ kstOrigVerts K_raw u₀ c := List.getElem_mem hz'
        unfold kstOrigVerts at hb_in
        rw [List.mem_filter] at hb_in
        have hb_c : c < u₀ b := by simpa only [decide_eq_true_eq] using hb_in.2
        exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (le_max_left 0 _)

    have hSigma_cut : ∀ (w : Fin K_raw.n → ℝ) (a b : Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)),
        kstCutIdx K_raw u₀ c (a, b) = some z →
        σ_inv w z = ((u₀ b - u₀ a) / ((c - u₀ a) * (u₀ b - c))) *
          max 0 (min (P_le w a) (Q_le w b) - max (P_lt w a) (Q_lt w b)) := by
      intro w a b z h
      obtain ⟨hz_lt, hab⟩ := hCutSome (a, b) z h
      dsimp only [σ_inv]
      rw [dif_pos hz_lt, hab]

    have hSigma_orig : ∀ (w : Fin K_raw.n → ℝ) (b : Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)),
        kstOrigIdx K_raw u₀ c b = some z →
        σ_inv w z = (1 / (u₀ b - c)) * max 0 (Q_le w b - max (Q_lt w b) (S_neg w)) := by
      intro w b z h
      obtain ⟨hnlt, hlt, hb⟩ := hOrigSome b z h
      dsimp only [σ_inv]
      rw [dif_neg hnlt]
      exact congrArg (fun u => (1 / (u₀ u - c)) * max 0 (Q_le w u - max (Q_lt w u) (S_neg w))) hb

    have hSigma_zero_cut_left : ∀ (w : Fin K_raw.n → ℝ) (z : Fin (kstNumVerts K_raw u₀ c))
        (hz : z.val < (kstCutEdges K_raw u₀ c).length),
        w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1 = 0 → σ_inv w z = 0 := by
      intro w z hz hw0
      dsimp only [σ_inv]
      rw [dif_pos hz]
      have hPle : P_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1 =
          P_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1 := by
        dsimp only [P_le]; rw [hw0, zero_mul, add_zero]
      have hle0 : min (P_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1)
            (Q_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2) -
          max (P_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1)
            (Q_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2) ≤ 0 := by
        have h1 := min_le_left (P_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1)
          (Q_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2)
        have h2 := le_max_left (P_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1)
          (Q_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2)
        linarith only [hPle, h1, h2]
      rw [max_eq_left hle0, mul_zero]

    have hSigma_zero_cut_right : ∀ (w : Fin K_raw.n → ℝ) (z : Fin (kstNumVerts K_raw u₀ c))
        (hz : z.val < (kstCutEdges K_raw u₀ c).length),
        w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2 = 0 → σ_inv w z = 0 := by
      intro w z hz hw0
      dsimp only [σ_inv]
      rw [dif_pos hz]
      have hQle : Q_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2 =
          Q_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2 := by
        dsimp only [Q_le]; rw [hw0, zero_mul, add_zero]
      have hle0 : min (P_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1)
            (Q_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2) -
          max (P_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1)
            (Q_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2) ≤ 0 := by
        have h1 := min_le_right (P_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1)
          (Q_le w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2)
        have h2 := le_max_right (P_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).1)
          (Q_lt w ((kstCutEdges K_raw u₀ c)[z.val]'hz).2)
        linarith only [hQle, h1, h2]
      rw [max_eq_left hle0, mul_zero]

    have hSigma_zero_orig : ∀ (w : Fin K_raw.n → ℝ) (z : Fin (kstNumVerts K_raw u₀ c))
        (hn : ¬ (z.val < (kstCutEdges K_raw u₀ c).length))
        (hz : z.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length),
        w ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz) = 0 →
        σ_inv w z = 0 := by
      intro w z hn hz hw0
      dsimp only [σ_inv]
      rw [dif_neg hn]
      have hQle : Q_le w ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz) =
          Q_lt w ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz) := by
        dsimp only [Q_le]; rw [hw0, zero_mul, add_zero]
      have hle0 : Q_le w ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz) -
          max (Q_lt w ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz))
            (S_neg w) ≤ 0 := by
        have h2 := le_max_left
          (Q_lt w ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'hz)) (S_neg w)
        linarith only [hQle, h2]
      rw [max_eq_left hle0, mul_zero]

    
    have hAB_len4 : ∀ T ∈ K_raw.tets,
        let s := zhTetFinset T
        let A := (List.finRange K_raw.n).filter
          (fun u => @decide (u ∈ s ∧ u₀ u < c) (Classical.propDecidable _))
        let Bp := (List.finRange K_raw.n).filter
          (fun u => @decide (u ∈ s ∧ c < u₀ u) (Classical.propDecidable _))
        List.Pairwise (· < ·) A ∧ List.Pairwise (· < ·) Bp ∧ A.length + Bp.length = 4 := by
      intro T hT s A Bp
      have hPA : List.Pairwise (· < ·) A := List.Pairwise.filter _ (List.pairwise_lt_finRange K_raw.n)
      have hPB : List.Pairwise (· < ·) Bp := List.Pairwise.filter _ (List.pairwise_lt_finRange K_raw.n)
      have hNA : A.Nodup := hPA.imp (fun h => ne_of_lt h)
      have hNB : Bp.Nodup := hPB.imp (fun h => ne_of_lt h)
      have hDisj : Disjoint A.toFinset Bp.toFinset := by
        rw [Finset.disjoint_left]
        intro u huA huB
        simp only [List.mem_toFinset, A, Bp, List.mem_filter, decide_eq_true_eq] at huA huB
        linarith [huA.2.2, huB.2.2]
      have hUnion : A.toFinset ∪ Bp.toFinset = s := by
        ext u
        simp only [Finset.mem_union, List.mem_toFinset, A, Bp, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hu
          rcases lt_or_gt_of_ne (hc_reg u) with hlt | hgt
          · exact Or.inl ⟨hu, hlt⟩
          · exact Or.inr ⟨hu, hgt⟩
      have hlen : A.length + Bp.length = 4 := by
        rw [← List.toFinset_card_of_nodup hNA, ← List.toFinset_card_of_nodup hNB,
          ← Finset.card_union_of_disjoint hDisj, hUnion, hCard4 T hT]
      exact ⟨hPA, hPB, hlen⟩

    
    let det4 : R3 → R3 → R3 → R3 → ℝ := fun x₀ x₁ x₂ x₃ =>
      det3Vec (x₁ - x₀) (x₂ - x₀) (x₃ - x₀)
    have hSwap01 : ∀ x₀ x₁ x₂ x₃ : R3, |det4 x₁ x₀ x₂ x₃| = |det4 x₀ x₁ x₂ x₃| := by
      intro x₀ x₁ x₂ x₃
      have h : det4 x₁ x₀ x₂ x₃ = -det4 x₀ x₁ x₂ x₃ := by
        dsimp only [det4]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
      rw [h, abs_neg]
    have hSwap12 : ∀ x₀ x₁ x₂ x₃ : R3, |det4 x₀ x₂ x₁ x₃| = |det4 x₀ x₁ x₂ x₃| := by
      intro x₀ x₁ x₂ x₃
      have h : det4 x₀ x₂ x₁ x₃ = -det4 x₀ x₁ x₂ x₃ := by
        dsimp only [det4]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
      rw [h, abs_neg]
    have hSwap23 : ∀ x₀ x₁ x₂ x₃ : R3, |det4 x₀ x₁ x₃ x₂| = |det4 x₀ x₁ x₂ x₃| := by
      intro x₀ x₁ x₂ x₃
      have h : det4 x₀ x₁ x₃ x₂ = -det4 x₀ x₁ x₂ x₃ := by
        dsimp only [det4]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
      rw [h, abs_neg]

    have hOrientDetNe : ∀ (L : (Fin (kstNumVerts K_raw u₀ c) → ℝ) →ₗ[ℝ] R3)
        (tet : Fin (kstNumVerts K_raw u₀ c) × Fin (kstNumVerts K_raw u₀ c) ×
               Fin (kstNumVerts K_raw u₀ c) × Fin (kstNumVerts K_raw u₀ c)) (b : Bool),
        pkstTetDetL L tet ≠ 0 → pkstTetDetL L (kstOrientFix tet b) ≠ 0 := by
      intro L tet b hne
      cases b
      · intro h0
        apply hne
        have h := hSwap23 (L (Pi.single tet.1 1)) (L (Pi.single tet.2.1 1))
          (L (Pi.single tet.2.2.1 1)) (L (Pi.single tet.2.2.2 1))
        simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, pkstTetDetL] at h0
        dsimp only [det4] at h
        rw [h0, abs_zero, eq_comm, abs_eq_zero] at h
        exact h
      · exact hne

    have hDetPermRaw : ∀ (P : Fin K_raw.n → R3) (t₀ t₁ t₂ t₃ v₀ v₁ v₂ v₃ : Fin K_raw.n),
        ({t₀, t₁, t₂, t₃} : Finset (Fin K_raw.n)) = {v₀, v₁, v₂, v₃} →
        v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        |det4 (P t₀) (P t₁) (P t₂) (P t₃)| = |det4 (P v₀) (P v₁) (P v₂) (P v₃)| := by
      intro P t₀ t₁ t₂ t₃ v₀ v₁ v₂ v₃ hSet h01 h02 h03 h12 h13 h23
      have hStep0 : ∃ b₁ b₂ b₃ : Fin K_raw.n,
          ({v₀, b₁, b₂, b₃} : Finset (Fin K_raw.n)) = {v₀, v₁, v₂, v₃} ∧
          |det4 (P t₀) (P t₁) (P t₂) (P t₃)| = |det4 (P v₀) (P b₁) (P b₂) (P b₃)| := by
        have hv₀_in : v₀ ∈ ({t₀, t₁, t₂, t₃} : Finset (Fin K_raw.n)) := by rw [hSet]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_in
        rcases hv₀_in with rfl | rfl | rfl | rfl
        · exact ⟨t₁, t₂, t₃, hSet, rfl⟩
        · refine ⟨t₀, t₂, t₃, ?_, (hSwap01 _ _ _ _).symm⟩
          rw [← hSet, Finset.insert_comm]
        · refine ⟨t₀, t₁, t₃, ?_, ((hSwap01 _ _ _ _).trans (hSwap12 _ _ _ _)).symm⟩
          rw [← hSet, Finset.insert_comm t₁ v₀, Finset.insert_comm t₀ v₀]
        · refine ⟨t₀, t₁, t₂, ?_, (((hSwap01 _ _ _ _).trans (hSwap12 _ _ _ _)).trans (hSwap23 _ _ _ _)).symm⟩
          rw [← hSet, Finset.pair_comm t₂ v₀, Finset.insert_comm t₁ v₀, Finset.insert_comm t₀ v₀]
      obtain ⟨b₁, b₂, b₃, hSet1, hAbs1⟩ := hStep0
      have hv₁_in : v₁ ∈ ({b₁, b₂, b₃} : Finset (Fin K_raw.n)) := by
        have hm : v₁ ∈ ({v₀, b₁, b₂, b₃} : Finset (Fin K_raw.n)) := by rw [hSet1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h
        · exact absurd h.symm h01
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hStep1 : ∃ c₂ c₃ : Fin K_raw.n,
          ({v₀, v₁, c₂, c₃} : Finset (Fin K_raw.n)) = {v₀, v₁, v₂, v₃} ∧
          |det4 (P v₀) (P b₁) (P b₂) (P b₃)| = |det4 (P v₀) (P v₁) (P c₂) (P c₃)| := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_in
        rcases hv₁_in with rfl | rfl | rfl
        · exact ⟨b₂, b₃, hSet1, rfl⟩
        · refine ⟨b₁, b₃, ?_, (hSwap12 _ _ _ _).symm⟩
          rw [← hSet1, Finset.insert_comm b₁ v₁]
        · refine ⟨b₁, b₂, ?_, ((hSwap12 _ _ _ _).trans (hSwap23 _ _ _ _)).symm⟩
          rw [← hSet1, Finset.pair_comm b₂ v₁, Finset.insert_comm b₁ v₁]
      obtain ⟨c₂, c₃, hSet2, hAbs2⟩ := hStep1
      have hv₂_in : v₂ ∈ ({c₂, c₃} : Finset (Fin K_raw.n)) := by
        have hm : v₂ ∈ ({v₀, v₁, c₂, c₃} : Finset (Fin K_raw.n)) := by rw [hSet2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h
        · exact absurd h.symm h02
        · exact absurd h.symm h12
        · exact Or.inl h
        · exact Or.inr h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂_in
      rcases hv₂_in with rfl | rfl
      · have hc₃ : c₃ = v₃ := by
          have hm : v₃ ∈ ({v₀, v₁, v₂, c₃} : Finset (Fin K_raw.n)) := by rw [hSet2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact absurd h.symm h03
          · exact absurd h.symm h13
          · exact absurd h.symm h23
          · exact h.symm
        subst hc₃
        exact hAbs1.trans hAbs2
      · have hc₂ : c₂ = v₃ := by
          have hm : v₃ ∈ ({v₀, v₁, c₂, v₂} : Finset (Fin K_raw.n)) := by rw [hSet2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact absurd h.symm h03
          · exact absurd h.symm h13
          · exact h.symm
          · exact absurd h.symm h23
        subst hc₂
        exact hAbs1.trans (hAbs2.trans (hSwap23 _ _ _ _))

    
    have hSigmaOutVp : ∀ (s : Finset (Fin K_raw.n))
        (Vp : Finset (Fin (kstNumVerts K_raw u₀ c)))
        (w : Fin K_raw.n → ℝ),
        (∀ u, u ∉ s → w u = 0) →
        (∀ i : Fin (kstNumVerts K_raw u₀ c),
          ((∃ hi : i.val < (kstCutEdges K_raw u₀ c).length,
              ((kstCutEdges K_raw u₀ c)[i.val]'hi).1 ∈ s ∧
              ((kstCutEdges K_raw u₀ c)[i.val]'hi).2 ∈ s) ∨
           (∃ hn : ¬ (i.val < (kstCutEdges K_raw u₀ c).length),
            ∃ hi : i.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length,
              (kstOrigVerts K_raw u₀ c)[i.val - (kstCutEdges K_raw u₀ c).length]'hi ∈ s)) → i ∈ Vp) →
        ∀ i : Fin (kstNumVerts K_raw u₀ c), i ∉ Vp → σ_inv w i = 0 := by
      intro s Vp w hw0 hVp i hi_not
      by_cases hlt : i.val < (kstCutEdges K_raw u₀ c).length
      · by_cases h1 : ((kstCutEdges K_raw u₀ c)[i.val]'hlt).1 ∈ s
        · by_cases h2 : ((kstCutEdges K_raw u₀ c)[i.val]'hlt).2 ∈ s
          · exact absurd (hVp i (Or.inl ⟨hlt, h1, h2⟩)) hi_not
          · exact hSigma_zero_cut_right w i hlt (hw0 _ h2)
        · exact hSigma_zero_cut_left w i hlt (hw0 _ h1)
      · have hz := hOrigBound i hlt
        by_cases hb : (kstOrigVerts K_raw u₀ c)[i.val - (kstCutEdges K_raw u₀ c).length]'hz ∈ s
        · exact absurd (hVp i (Or.inr ⟨hlt, hz, hb⟩)) hi_not
        · exact hSigma_zero_orig w i hlt hz (hw0 _ hb)

    have hCutSupp : ∀ (a b : Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)) (s : Finset (Fin K_raw.n)),
        kstCutIdx K_raw u₀ c (a, b) = some z → a ∈ s → b ∈ s →
        ∀ u : Fin K_raw.n, u ∉ s → kstVertCarrier K_raw u₀ c z u = 0 := by
      intro a b z s hz ha hb u hu_not
      rw [hCutCarrier a b z hz]
      have hua : u ≠ a := fun h => hu_not (h ▸ ha)
      have hub : u ≠ b := fun h => hu_not (h ▸ hb)
      simp [hua, hub]

    have hOrigSupp : ∀ (b : Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)) (s : Finset (Fin K_raw.n)),
        kstOrigIdx K_raw u₀ c b = some z → b ∈ s →
        ∀ u : Fin K_raw.n, u ∉ s → kstVertCarrier K_raw u₀ c z u = 0 := by
      intro b z s hz hb u hu_not
      rw [hOrigCarrier b z hz]
      have hub : u ≠ b := fun h => hu_not (h ▸ hb)
      simp [hub]

    
    have hStarInc : ∀ τ ∈ K_raw.tets.flatMap (kstEmitTets K_raw u₀ c), v ∈ zhTetFinset τ →
        ∃ T ∈ K_raw.tets, τ ∈ kstEmitTets K_raw u₀ c T ∧
          a_star ∈ zhTetFinset T ∧ b_star ∈ zhTetFinset T ∧
          ∀ w ∈ zhSimplexCarrier (kstNumVerts K_raw u₀ c) (zhTetFinset τ),
            ι_carr w ∈ zhSimplexCarrier K_raw.n (zhTetFinset T) ∧ c ≤ u_PL (ι_carr w) := by
      intro τ hτ hv_τ
      rw [List.mem_flatMap] at hτ
      obtain ⟨T, hT, hτ_emit⟩ := hτ
      refine ⟨T, hT, hτ_emit, ?_⟩
      let s := zhTetFinset T
      have hMemA : ∀ u ∈ (List.finRange K_raw.n).filter
          (fun u => @decide (u ∈ s ∧ u₀ u < c) (Classical.propDecidable _)),
          u ∈ s ∧ u₀ u < c := fun u hu => by
        simp only [List.mem_filter, decide_eq_true_eq] at hu; exact hu.2
      have hMemBp : ∀ u ∈ (List.finRange K_raw.n).filter
          (fun u => @decide (u ∈ s ∧ c < u₀ u) (Classical.propDecidable _)),
          u ∈ s ∧ c < u₀ u := fun u hu => by
        simp only [List.mem_filter, decide_eq_true_eq] at hu; exact hu.2
      unfold kstEmitTets at hτ_emit
      dsimp only at hτ_emit
      split at hτ_emit
      · 
        split at hτ_emit
        · simp only [List.mem_singleton] at hτ_emit
          subst hτ_emit
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_τ
          rcases hv_τ with hv_τ | hv_τ | hv_τ | hv_τ <;> subst v
          · exact absurd hv_lt (hOrigSome _ _ ‹_›).1
          · exact absurd hv_lt (hOrigSome _ _ ‹_›).1
          · exact absurd hv_lt (hOrigSome _ _ ‹_›).1
          · exact absurd hv_lt (hOrigSome _ _ ‹_›).1
        · simp at hτ_emit
      · 
        rename_i a₀ a₁ a₂ b hA_eq hBp_eq
        split at hτ_emit
        · rename_i e₀ e₁ e₂ zb he₀ he₁ he₂ hzb
          simp only [List.mem_singleton] at hτ_emit
          subst hτ_emit
          rw [hOrientFinset] at hv_τ
          have ha₀_s := (hMemA a₀ (by rw [hA_eq]; simp)).1
          have ha₁_s := (hMemA a₁ (by rw [hA_eq]; simp)).1
          have ha₂_s := (hMemA a₂ (by rw [hA_eq]; simp)).1
          have hb_s := (hMemBp b (by rw [hBp_eq]; simp)).1
          have hab_in : a_star ∈ s ∧ b_star ∈ s := by
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_τ
            rcases hv_τ with rfl | rfl | rfl | rfl
            · have hEq := hCutInj _ _ _ hv_idx he₀
              injection hEq with h1 h2; exact ⟨h1 ▸ ha₀_s, h2 ▸ hb_s⟩
            · have hEq := hCutInj _ _ _ hv_idx he₁
              injection hEq with h1 h2; exact ⟨h1 ▸ ha₁_s, h2 ▸ hb_s⟩
            · have hEq := hCutInj _ _ _ hv_idx he₂
              injection hEq with h1 h2; exact ⟨h1 ▸ ha₂_s, h2 ▸ hb_s⟩
            · exact absurd hv_lt (hOrigSome _ _ hzb).1
          refine ⟨hab_in.1, hab_in.2, fun w hw => hIotaCarrSimplex _ s ?_ w hw⟩
          intro z hz
          rw [hOrientFinset] at hz
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz <;> subst z
          · exact hCutSupp a₀ b _ s he₀ ha₀_s hb_s
          · exact hCutSupp a₁ b _ s he₁ ha₁_s hb_s
          · exact hCutSupp a₂ b _ s he₂ ha₂_s hb_s
          · exact hOrigSupp b _ s hzb hb_s
        · simp at hτ_emit
      · 
        rename_i a b₀ b₁ b₂ hA_eq hBp_eq
        split at hτ_emit
        · rename_i B₀ B₁ B₂ T₀ T₁ T₂ hB₀ hB₁ hB₂ hT₀ hT₁ hT₂
          have ha_s := (hMemA a (by rw [hA_eq]; simp)).1
          have hb₀_s := (hMemBp b₀ (by rw [hBp_eq]; simp)).1
          have hb₁_s := (hMemBp b₁ (by rw [hBp_eq]; simp)).1
          have hb₂_s := (hMemBp b₂ (by rw [hBp_eq]; simp)).1
          have hSubVp : zhTetFinset τ ⊆ {B₀, B₁, B₂, T₀, T₁, T₂} :=
            hPrismSubVp B₀ B₁ B₂ T₀ T₁ T₂ _ τ hτ_emit
          have hv_vp := hSubVp hv_τ
          have hab_in : a_star ∈ s ∧ b_star ∈ s := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_vp
            rcases hv_vp with rfl | rfl | rfl | rfl | rfl | rfl
            · have hEq := hCutInj _ _ _ hv_idx hB₀; injection hEq with h1 h2; exact ⟨h1 ▸ ha_s, h2 ▸ hb₀_s⟩
            · have hEq := hCutInj _ _ _ hv_idx hB₁; injection hEq with h1 h2; exact ⟨h1 ▸ ha_s, h2 ▸ hb₁_s⟩
            · have hEq := hCutInj _ _ _ hv_idx hB₂; injection hEq with h1 h2; exact ⟨h1 ▸ ha_s, h2 ▸ hb₂_s⟩
            · exact absurd hv_lt (hOrigSome _ _ hT₀).1
            · exact absurd hv_lt (hOrigSome _ _ hT₁).1
            · exact absurd hv_lt (hOrigSome _ _ hT₂).1
          refine ⟨hab_in.1, hab_in.2, fun w hw => hIotaCarrSimplex _ s ?_ w hw⟩
          intro z hz
          have hz_vp := hSubVp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_vp
          rcases hz_vp with hz_vp | hz_vp | hz_vp | hz_vp | hz_vp | hz_vp <;> subst z
          · exact hCutSupp a b₀ _ s hB₀ ha_s hb₀_s
          · exact hCutSupp a b₁ _ s hB₁ ha_s hb₁_s
          · exact hCutSupp a b₂ _ s hB₂ ha_s hb₂_s
          · exact hOrigSupp b₀ _ s hT₀ hb₀_s
          · exact hOrigSupp b₁ _ s hT₁ hb₁_s
          · exact hOrigSupp b₂ _ s hT₂ hb₂_s
        · simp at hτ_emit
      · 
        rename_i a₀ a₁ b₀ b₁ hA_eq hBp_eq
        split at hτ_emit
        · rename_i B₀ B₁ B₂ T₀ T₁ T₂ hB₀ hB₁ hB₂ hT₀ hT₁ hT₂
          have ha₀_s := (hMemA a₀ (by rw [hA_eq]; simp)).1
          have ha₁_s := (hMemA a₁ (by rw [hA_eq]; simp)).1
          have hb₀_s := (hMemBp b₀ (by rw [hBp_eq]; simp)).1
          have hb₁_s := (hMemBp b₁ (by rw [hBp_eq]; simp)).1
          have hSubVp : zhTetFinset τ ⊆ {B₀, B₁, B₂, T₀, T₁, T₂} :=
            hPrismSubVp B₀ B₁ B₂ T₀ T₁ T₂ _ τ hτ_emit
          have hv_vp := hSubVp hv_τ
          have hab_in : a_star ∈ s ∧ b_star ∈ s := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_vp
            rcases hv_vp with rfl | rfl | rfl | rfl | rfl | rfl
            · have hEq := hCutInj _ _ _ hv_idx hB₀; injection hEq with h1 h2; exact ⟨h1 ▸ ha₀_s, h2 ▸ hb₀_s⟩
            · have hEq := hCutInj _ _ _ hv_idx hB₁; injection hEq with h1 h2; exact ⟨h1 ▸ ha₁_s, h2 ▸ hb₀_s⟩
            · exact absurd hv_lt (hOrigSome _ _ hB₂).1
            · have hEq := hCutInj _ _ _ hv_idx hT₀; injection hEq with h1 h2; exact ⟨h1 ▸ ha₀_s, h2 ▸ hb₁_s⟩
            · have hEq := hCutInj _ _ _ hv_idx hT₁; injection hEq with h1 h2; exact ⟨h1 ▸ ha₁_s, h2 ▸ hb₁_s⟩
            · exact absurd hv_lt (hOrigSome _ _ hT₂).1
          refine ⟨hab_in.1, hab_in.2, fun w hw => hIotaCarrSimplex _ s ?_ w hw⟩
          intro z hz
          have hz_vp := hSubVp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_vp
          rcases hz_vp with hz_vp | hz_vp | hz_vp | hz_vp | hz_vp | hz_vp <;> subst z
          · exact hCutSupp a₀ b₀ _ s hB₀ ha₀_s hb₀_s
          · exact hCutSupp a₁ b₀ _ s hB₁ ha₁_s hb₀_s
          · exact hOrigSupp b₀ _ s hB₂ hb₀_s
          · exact hCutSupp a₀ b₁ _ s hT₀ ha₀_s hb₁_s
          · exact hCutSupp a₁ b₁ _ s hT₁ ha₁_s hb₁_s
          · exact hOrigSupp b₁ _ s hT₂ hb₁_s
        · simp at hτ_emit
      · simp at hτ_emit

    have hOrigInj : ∀ (b₁ b₂ : Fin K_raw.n) (z : Fin (kstNumVerts K_raw u₀ c)),
        kstOrigIdx K_raw u₀ c b₁ = some z → kstOrigIdx K_raw u₀ c b₂ = some z → b₁ = b₂ := by
      intro b₁ b₂ z h₁ h₂
      obtain ⟨_, hlt₁, heq₁⟩ := hOrigSome b₁ z h₁
      obtain ⟨_, _, heq₂⟩ := hOrigSome b₂ z h₂
      exact heq₁.symm.trans heq₂

    have hOrigIdxUnique : ∀ (b : Fin K_raw.n) (z₁ z₂ : Fin (kstNumVerts K_raw u₀ c)),
        kstOrigIdx K_raw u₀ c b = some z₁ → kstOrigIdx K_raw u₀ c b = some z₂ → z₁ = z₂ := by
      intro b z₁ z₂ h₁ h₂
      unfold kstOrigIdx at h₁ h₂
      rw [h₁] at h₂
      injection h₂

    have hCompSingle : ∀ (L_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] R3) (z : Fin (kstNumVerts K_raw u₀ c)),
        (L_raw.comp ι_carr) (Pi.single z 1) = L_raw (kstVertCarrier K_raw u₀ c z) := by
      intro L_raw z
      rw [LinearMap.comp_apply]
      dsimp only [ι_carr]
      rw [Fintype.linearCombination_apply_single, one_smul]

    
    have hCutTetAll : ∀ T ∈ K_raw.tets, a_star ∈ zhTetFinset T → b_star ∈ zhTetFinset T →
        (∀ τ ∈ kstEmitTets K_raw u₀ c T,
          ∀ z ∈ zhSimplexCarrier (kstNumVerts K_raw u₀ c) (zhTetFinset τ),
            σ_inv (ι_carr z) = z) ∧
        (∀ w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset T), c ≤ u_PL w_raw →
          ∃ τ ∈ kstEmitTets K_raw u₀ c T,
            σ_inv w_raw ∈ zhSimplexCarrier (kstNumVerts K_raw u₀ c) (zhTetFinset τ) ∧
            ι_carr (σ_inv w_raw) = w_raw) ∧
        (∀ L_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] R3, pkstTetDetL L_raw T ≠ 0 →
          ∀ τ ∈ kstEmitTets K_raw u₀ c T, pkstTetDetL (L_raw.comp ι_carr) τ ≠ 0) := by
      intro T hT ha_T hb_T
      let s := zhTetFinset T
      let A := (List.finRange K_raw.n).filter
        (fun u => @decide (u ∈ s ∧ u₀ u < c) (Classical.propDecidable _))
      let Bp := (List.finRange K_raw.n).filter
        (fun u => @decide (u ∈ s ∧ c < u₀ u) (Classical.propDecidable _))
      have hPart : List.Pairwise (· < ·) A ∧ List.Pairwise (· < ·) Bp ∧ A.length + Bp.length = 4 :=
        hAB_len4 T hT
      rcases hPart with ⟨hPA, hPB, hLen4⟩
      have ha_in_A : a_star ∈ A := by
        simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨ha_T, ha_lt⟩
      have hb_in_Bp : b_star ∈ Bp := by
        simp only [Bp, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨hb_T, hb_gt⟩
      have hA_iff : ∀ u : Fin K_raw.n, u ∈ A ↔ (u ∈ s ∧ u₀ u < c) := fun u => by
        simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      have hBp_iff : ∀ u : Fin K_raw.n, u ∈ Bp ↔ (u ∈ s ∧ c < u₀ u) := fun u => by
        simp only [Bp, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      have hA_pos : 0 < A.length := List.length_pos_of_mem ha_in_A
      have hBp_pos : 0 < Bp.length := List.length_pos_of_mem hb_in_Bp
      
      rcases A_eq : A with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, A_tl⟩⟩⟩⟩
      · rw [A_eq] at hA_pos; simp at hA_pos
      · 
        rcases Bp_eq : Bp with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, Bp_tl⟩⟩⟩⟩
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4
        · 
          have hy_ord : y₀ < y₁ ∧ y₁ < y₂ ∧ y₀ < y₂ := by
            rw [Bp_eq] at hPB
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hPB
            exact ⟨hPB.1.1, hPB.2.1, hPB.1.2⟩
          rcases hy_ord with ⟨hy01, hy12, hy02⟩
          obtain ⟨hx₀_s, hx₀_lt⟩ := (hA_iff x₀).mp (by rw [A_eq]; simp)
          obtain ⟨hy₀_s, hy₀_gt⟩ := (hBp_iff y₀).mp (by rw [Bp_eq]; simp)
          obtain ⟨hy₁_s, hy₁_gt⟩ := (hBp_iff y₁).mp (by rw [Bp_eq]; simp)
          obtain ⟨hy₂_s, hy₂_gt⟩ := (hBp_iff y₂).mp (by rw [Bp_eq]; simp)
          have hs_eq : s = {x₀, y₀, y₁, y₂} := by
            ext u
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hu
              rcases lt_or_gt_of_ne (hc_reg u) with hlt | hgt
              · have hm : u ∈ A := (hA_iff u).mpr ⟨hu, hlt⟩
                rw [A_eq] at hm; simp only [List.mem_singleton] at hm; exact Or.inl hm
              · have hm : u ∈ Bp := (hBp_iff u).mpr ⟨hu, hgt⟩
                rw [Bp_eq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;> simp
            · rintro (rfl | rfl | rfl | rfl) <;> assumption
          have hne_x0y0 : x₀ ≠ y₀ := by intro h; subst h; linarith
          have hne_x0y1 : x₀ ≠ y₁ := by intro h; subst h; linarith
          have hne_x0y2 : x₀ ≠ y₂ := by intro h; subst h; linarith
          have hne_y01 : y₀ ≠ y₁ := ne_of_lt hy01
          have hne_y02 : y₀ ≠ y₂ := ne_of_lt hy02
          have hne_y12 : y₁ ≠ y₂ := ne_of_lt hy12
          obtain ⟨B₀, hB₀⟩ := hCutMem x₀ y₀ hx₀_lt hy₀_gt ⟨T, hT, hx₀_s, hy₀_s⟩
          obtain ⟨B₁, hB₁⟩ := hCutMem x₀ y₁ hx₀_lt hy₁_gt ⟨T, hT, hx₀_s, hy₁_s⟩
          obtain ⟨B₂, hB₂⟩ := hCutMem x₀ y₂ hx₀_lt hy₂_gt ⟨T, hT, hx₀_s, hy₂_s⟩
          obtain ⟨T₀, hT₀⟩ := hOrigMem y₀ hy₀_gt
          obtain ⟨T₁, hT₁⟩ := hOrigMem y₁ hy₁_gt
          obtain ⟨T₂, hT₂⟩ := hOrigMem y₂ hy₂_gt
          let posPar := decide (kstInvCount4 T.1.val T.2.1.val T.2.2.1.val T.2.2.2.val % 2 =
            kstInvCount4 x₀.val y₀.val y₁.val y₂.val % 2)
          have hEmitEq : kstEmitTets K_raw u₀ c T = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar := by
            unfold kstEmitTets
            dsimp only
            rw [show (List.finRange K_raw.n).filter
                  (fun v => @decide (v ∈ zhTetFinset T ∧ u₀ v < c) (Classical.propDecidable _)) = A from rfl,
                show (List.finRange K_raw.n).filter
                  (fun v => @decide (v ∈ zhTetFinset T ∧ c < u₀ v) (Classical.propDecidable _)) = Bp from rfl,
                A_eq, Bp_eq]
            dsimp only
            rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
          have hne_B01 : B₀ ≠ B₁ := fun h => hne_y01 (Prod.mk.inj (hCutInj _ _ _ hB₀ (h ▸ hB₁))).2
          have hne_B02 : B₀ ≠ B₂ := fun h => hne_y02 (Prod.mk.inj (hCutInj _ _ _ hB₀ (h ▸ hB₂))).2
          have hne_B12 : B₁ ≠ B₂ := fun h => hne_y12 (Prod.mk.inj (hCutInj _ _ _ hB₁ (h ▸ hB₂))).2
          have hne_T01 : T₀ ≠ T₁ := fun h => hne_y01 (hOrigInj _ _ _ hT₀ (h ▸ hT₁))
          have hne_T02 : T₀ ≠ T₂ := fun h => hne_y02 (hOrigInj _ _ _ hT₀ (h ▸ hT₂))
          have hne_T12 : T₁ ≠ T₂ := fun h => hne_y12 (hOrigInj _ _ _ hT₁ (h ▸ hT₂))
          let Vp : Finset (Fin (kstNumVerts K_raw u₀ c)) := {B₀, B₁, B₂, T₀, T₁, T₂}
          have hVpCover : ∀ i : Fin (kstNumVerts K_raw u₀ c),
              ((∃ hi : i.val < (kstCutEdges K_raw u₀ c).length,
                  ((kstCutEdges K_raw u₀ c)[i.val]'hi).1 ∈ s ∧
                  ((kstCutEdges K_raw u₀ c)[i.val]'hi).2 ∈ s) ∨
               (∃ hn : ¬ (i.val < (kstCutEdges K_raw u₀ c).length),
                ∃ hi : i.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length,
                  (kstOrigVerts K_raw u₀ c)[i.val - (kstCutEdges K_raw u₀ c).length]'hi ∈ s)) → i ∈ Vp := by
            intro i hcov
            rcases hcov with ⟨hi, h1, h2⟩ | ⟨hn, hi, hb⟩
            · let e_el := (kstCutEdges K_raw u₀ c)[i.val]'hi
              have he_in : e_el ∈ kstCutEdges K_raw u₀ c := List.getElem_mem hi
              unfold kstCutEdges at he_in; rw [List.mem_filter] at he_in
              have hdec : u₀ e_el.1 < c ∧ c < u₀ e_el.2 ∧
                  ∃ t ∈ K_raw.tets, e_el.1 ∈ zhTetFinset t ∧ e_el.2 ∈ zhTetFinset t := by
                simpa only [decide_eq_true_eq] using he_in.2
              rcases hdec with ⟨hu1, hu2, _⟩
              have hm1 : e_el.1 ∈ A := (hA_iff _).mpr ⟨h1, hu1⟩
              have hm2 : e_el.2 ∈ Bp := (hBp_iff _).mpr ⟨h2, hu2⟩
              rw [A_eq] at hm1; rw [Bp_eq] at hm2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
              have hget : kstCutIdx K_raw u₀ c e_el = some i := hCutIdxGet i hi
              rcases hm2 with h_y0 | h_y1 | h_y2
              · have heq : e_el = (x₀, y₀) := Prod.ext hm1 h_y0
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget hB₀]; simp [Vp]
              · have heq : e_el = (x₀, y₁) := Prod.ext hm1 h_y1
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget hB₁]; simp [Vp]
              · have heq : e_el = (x₀, y₂) := Prod.ext hm1 h_y2
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget hB₂]; simp [Vp]
            · let b_el := (kstOrigVerts K_raw u₀ c)[i.val - (kstCutEdges K_raw u₀ c).length]'hi
              have hb_in : b_el ∈ kstOrigVerts K_raw u₀ c := List.getElem_mem hi
              unfold kstOrigVerts at hb_in; rw [List.mem_filter] at hb_in
              have hgt : c < u₀ b_el := by simpa only [decide_eq_true_eq] using hb_in.2
              have hm : b_el ∈ Bp := (hBp_iff _).mpr ⟨hb, hgt⟩
              rw [Bp_eq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              have hget : kstOrigIdx K_raw u₀ c b_el = some i := hOrigIdxGet i hn hi
              rcases hm with h_y0 | h_y1 | h_y2
              · rw [h_y0] at hget; rw [hOrigIdxUnique _ _ _ hget hT₀]; simp [Vp]
              · rw [h_y1] at hget; rw [hOrigIdxUnique _ _ _ hget hT₁]; simp [Vp]
              · rw [h_y2] at hget; rw [hOrigIdxUnique _ _ _ hget hT₂]; simp [Vp]
          
          have hEval13 : ∀ w : Fin K_raw.n → ℝ, (∀ u, u ∉ s → w u = 0) →
              P_lt w x₀ = 0 ∧
              P_le w x₀ = w x₀ * (c - u₀ x₀) ∧
              S_neg w = w x₀ * (c - u₀ x₀) ∧
              S_pos w = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) + w y₂ * (u₀ y₂ - c) ∧
              Q_lt w y₀ = 0 ∧
              Q_le w y₀ = w y₀ * (u₀ y₀ - c) ∧
              Q_lt w y₁ = w y₀ * (u₀ y₀ - c) ∧
              Q_le w y₁ = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) ∧
              Q_lt w y₂ = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) ∧
              Q_le w y₂ = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) + w y₂ * (u₀ y₂ - c) := by
            intro w hw0
            have hw0' : ∀ u, u ∉ ({x₀, y₀, y₁, y₂} : Finset (Fin K_raw.n)) → w u = 0 := by
              rwa [← hs_eq]
            have hPlt : P_lt w x₀ = 0 := by
              dsimp only [P_lt]
              rw [hSum4 x₀ y₀ y₁ y₂ w _ hne_x0y0 hne_x0y1 hne_x0y2 hne_y01 hne_y02 hne_y12 hw0']
              have hn0 : ¬ (u₀ y₀ < c) := not_lt.mpr (le_of_lt hy₀_gt)
              have hn1 : ¬ (u₀ y₁ < c) := not_lt.mpr (le_of_lt hy₁_gt)
              have hn2 : ¬ (u₀ y₂ < c) := not_lt.mpr (le_of_lt hy₂_gt)
              simp [hn0, hn1, hn2]
            have hSn : S_neg w = w x₀ * (c - u₀ x₀) := by
              dsimp only [S_neg]
              rw [hSum4 x₀ y₀ y₁ y₂ w _ hne_x0y0 hne_x0y1 hne_x0y2 hne_y01 hne_y02 hne_y12 hw0']
              have hn0 : ¬ (u₀ y₀ < c) := not_lt.mpr (le_of_lt hy₀_gt)
              have hn1 : ¬ (u₀ y₁ < c) := not_lt.mpr (le_of_lt hy₁_gt)
              have hn2 : ¬ (u₀ y₂ < c) := not_lt.mpr (le_of_lt hy₂_gt)
              simp [hx₀_lt, hn0, hn1, hn2]
            have hSp : S_pos w = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) + w y₂ * (u₀ y₂ - c) := by
              dsimp only [S_pos]
              rw [hSum4 x₀ y₀ y₁ y₂ w _ hne_x0y0 hne_x0y1 hne_x0y2 hne_y01 hne_y02 hne_y12 hw0']
              have hnx : ¬ (c < u₀ x₀) := not_lt.mpr (le_of_lt hx₀_lt)
              simp only [hnx, hy₀_gt, hy₁_gt, hy₂_gt, ↓reduceIte]; ring
            have hQ0 : Q_lt w y₀ = 0 := by
              dsimp only [Q_lt]
              rw [hSum4 x₀ y₀ y₁ y₂ w _ hne_x0y0 hne_x0y1 hne_x0y2 hne_y01 hne_y02 hne_y12 hw0']
              have hnx : ¬ (c < u₀ x₀) := not_lt.mpr (le_of_lt hx₀_lt)
              have hn10 : ¬ (y₁ < y₀) := not_lt.mpr (le_of_lt hy01)
              have hn20 : ¬ (y₂ < y₀) := not_lt.mpr (le_of_lt hy02)
              simp [hnx, hn10, hn20]
            have hQ1 : Q_lt w y₁ = w y₀ * (u₀ y₀ - c) := by
              dsimp only [Q_lt]
              rw [hSum4 x₀ y₀ y₁ y₂ w _ hne_x0y0 hne_x0y1 hne_x0y2 hne_y01 hne_y02 hne_y12 hw0']
              have hnx : ¬ (c < u₀ x₀) := not_lt.mpr (le_of_lt hx₀_lt)
              have hn21 : ¬ (y₂ < y₁) := not_lt.mpr (le_of_lt hy12)
              simp only [hnx, hy01, hy₀_gt, lt_irrefl, hn21, and_self, and_false, false_and, ↓reduceIte]
              ring
            have hQ2 : Q_lt w y₂ = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) := by
              dsimp only [Q_lt]
              rw [hSum4 x₀ y₀ y₁ y₂ w _ hne_x0y0 hne_x0y1 hne_x0y2 hne_y01 hne_y02 hne_y12 hw0']
              have hnx : ¬ (c < u₀ x₀) := not_lt.mpr (le_of_lt hx₀_lt)
              simp only [hnx, hy02, hy12, hy₀_gt, hy₁_gt, lt_irrefl, and_self, and_false, false_and, ↓reduceIte]
              ring
            exact ⟨hPlt, by dsimp only [P_le]; rw [hPlt, zero_add], hSn, hSp,
              hQ0, by dsimp only [Q_le]; rw [hQ0, zero_add],
              hQ1, by dsimp only [Q_le]; rw [hQ1],
              hQ2, by dsimp only [Q_le]; rw [hQ2]⟩
          have hpx0 : 0 < c - u₀ x₀ := by linarith only [hx₀_lt]
          have hqy0 : 0 < u₀ y₀ - c := by linarith only [hy₀_gt]
          have hqy1 : 0 < u₀ y₁ - c := by linarith only [hy₁_gt]
          have hqy2 : 0 < u₀ y₂ - c := by linarith only [hy₂_gt]
          have hd0 : 0 < u₀ y₀ - u₀ x₀ := by linarith only [hx₀_lt, hy₀_gt]
          have hd1 : 0 < u₀ y₁ - u₀ x₀ := by linarith only [hx₀_lt, hy₁_gt]
          have hd2 : 0 < u₀ y₂ - u₀ x₀ := by linarith only [hx₀_lt, hy₂_gt]
          have hp_ne := ne_of_gt hpx0; have hq0_ne := ne_of_gt hqy0
          have hq1_ne := ne_of_gt hqy1; have hq2_ne := ne_of_gt hqy2
          have hd0_ne := ne_of_gt hd0; have hd1_ne := ne_of_gt hd1; have hd2_ne := ne_of_gt hd2
          refine ⟨?_, ?_, ?_⟩
          · 
            intro τ hτ z hz
            have hSubVp : zhTetFinset τ ⊆ Vp :=
              hPrismSubVp B₀ B₁ B₂ T₀ T₁ T₂ posPar τ (hEmitEq ▸ hτ)
            rw [hEmitEq] at hτ
            simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
            have hw_s : ι_carr z ∈ zhSimplexCarrier K_raw.n s := by
              refine (hIotaCarrSimplex _ s ?_ z hz).1
              intro i hi; have hvp := hSubVp hi
              simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hvp
              rcases hvp with hvp | hvp | hvp | hvp | hvp | hvp <;> subst i
              · exact hCutSupp x₀ y₀ _ s hB₀ hx₀_s hy₀_s
              · exact hCutSupp x₀ y₁ _ s hB₁ hx₀_s hy₁_s
              · exact hCutSupp x₀ y₂ _ s hB₂ hx₀_s hy₂_s
              · exact hOrigSupp y₀ _ s hT₀ hy₀_s
              · exact hOrigSupp y₁ _ s hT₁ hy₁_s
              · exact hOrigSupp y₂ _ s hT₂ hy₂_s
            obtain ⟨hPlt, hPle, hSn, _, hQl0, hQle0, hQl1, hQle1, hQl2, hQle2⟩ :=
              hEval13 (ι_carr z) hw_s.2.2
            have hOut : ∀ i ∉ Vp, σ_inv (ι_carr z) i = z i := by
              intro i hi
              rw [hSigmaOutVp s Vp (ι_carr z) hw_s.2.2 hVpCover i hi,
                hz.2.2 i (fun h => hi (hSubVp h))]
            rcases hτ with rfl | rfl | rfl
            · 
              rw [hOrientFinset] at hz
              have hI := hIota4 B₀ B₁ B₂ T₂ z hne_B01 hne_B02 (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                hne_B12 (hCutDisjOrig _ _ _ _ hB₁ hT₂) (hCutDisjOrig _ _ _ _ hB₂ hT₂) hz.2.2
              rw [hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hB₁, hCutCarrier _ _ _ hB₂,
                hOrigCarrier _ _ hT₂] at hI
              have hwx0 : (ι_carr z) x₀ = z B₀ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)) +
                  z B₁ * ((u₀ y₁ - c) / (u₀ y₁ - u₀ x₀)) + z B₂ * ((u₀ y₂ - c) / (u₀ y₂ - u₀ x₀)) := by
                have := congrFun hI x₀
                simpa [Pi.single_apply, hne_x0y0, hne_x0y1, hne_x0y2] using this
              have hwy0 : (ι_carr z) y₀ = z B₀ * ((c - u₀ x₀) / (u₀ y₀ - u₀ x₀)) := by
                have := congrFun hI y₀
                simpa [Pi.single_apply, hne_x0y0.symm, hne_y01, hne_y02] using this
              have hwy1 : (ι_carr z) y₁ = z B₁ * ((c - u₀ x₀) / (u₀ y₁ - u₀ x₀)) := by
                have := congrFun hI y₁
                simpa [Pi.single_apply, hne_x0y1.symm, hne_y01.symm, hne_y12] using this
              have hwy2 : (ι_carr z) y₂ = z B₂ * ((c - u₀ x₀) / (u₀ y₂ - u₀ x₀)) + z T₂ := by
                have := congrFun hI y₂
                simpa [Pi.single_apply, hne_x0y2.symm, hne_y02.symm, hne_y12.symm] using this
              let m0 := z B₀ * ((c - u₀ x₀) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀))
              let m1 := z B₁ * ((c - u₀ x₀) * (u₀ y₁ - c) / (u₀ y₁ - u₀ x₀))
              let m2 := z B₂ * ((c - u₀ x₀) * (u₀ y₂ - c) / (u₀ y₂ - u₀ x₀))
              let r2 := z T₂ * (u₀ y₂ - c)
              have hm0_nn : 0 ≤ m0 := mul_nonneg (hz.1 B₀) (div_nonneg (mul_nonneg hpx0.le hqy0.le) hd0.le)
              have hm1_nn : 0 ≤ m1 := mul_nonneg (hz.1 B₁) (div_nonneg (mul_nonneg hpx0.le hqy1.le) hd1.le)
              have hm2_nn : 0 ≤ m2 := mul_nonneg (hz.1 B₂) (div_nonneg (mul_nonneg hpx0.le hqy2.le) hd2.le)
              have hr2_nn : 0 ≤ r2 := mul_nonneg (hz.1 T₂) hqy2.le
              have hP_val : (ι_carr z) x₀ * (c - u₀ x₀) = m0 + m1 + m2 := by rw [hwx0]; dsimp only [m0, m1, m2]; ring
              have hX0_val : (ι_carr z) y₀ * (u₀ y₀ - c) = m0 := by rw [hwy0]; dsimp only [m0]; ring
              have hX1_val : (ι_carr z) y₁ * (u₀ y₁ - c) = m1 := by rw [hwy1]; dsimp only [m1]; ring
              have hX2_val : (ι_carr z) y₂ * (u₀ y₂ - c) = m2 + r2 := by rw [hwy2]; dsimp only [m2, r2]; ring
              obtain ⟨hov0, hov1, hov2, hov3, hov4, hov5⟩ := hOv13_L1 m0 m1 m2 r2 hm0_nn hm1_nn hm2_nn hr2_nn
              ext i
              by_cases hi : i ∈ Vp
              · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with hi | hi | hi | hi | hi | hi <;> subst i
                · rw [hSigma_cut _ _ _ _ hB₀, hPlt, hPle, hQl0, hQle0, hP_val, hX0_val, hov0]
                  exact hCancelCut _ _ _ _ hp_ne hq0_ne hd0_ne
                · rw [hSigma_cut _ _ _ _ hB₁, hPlt, hPle, hQl1, hQle1, hP_val, hX0_val, hX1_val, hov1]
                  exact hCancelCut _ _ _ _ hp_ne hq1_ne hd1_ne
                · rw [hSigma_cut _ _ _ _ hB₂, hPlt, hPle, hQl2, hQle2, hP_val, hX0_val, hX1_val, hX2_val, hov2]
                  exact hCancelCut _ _ _ _ hp_ne hq2_ne hd2_ne
                · have hz0 : z T₀ = 0 := hz.2.2 T₀ (by
                    simp [zhTetFinset, (hCutDisjOrig _ _ _ _ hB₀ hT₀).symm,
                      (hCutDisjOrig _ _ _ _ hB₁ hT₀).symm, (hCutDisjOrig _ _ _ _ hB₂ hT₀).symm, hne_T02])
                  rw [hz0, hSigma_orig _ _ _ hT₀, hQl0, hQle0, hSn, hP_val, hX0_val, hov3, mul_zero]
                · have hz0 : z T₁ = 0 := hz.2.2 T₁ (by
                    simp [zhTetFinset, (hCutDisjOrig _ _ _ _ hB₀ hT₁).symm,
                      (hCutDisjOrig _ _ _ _ hB₁ hT₁).symm, (hCutDisjOrig _ _ _ _ hB₂ hT₁).symm, hne_T12])
                  rw [hz0, hSigma_orig _ _ _ hT₁, hQl1, hQle1, hSn, hP_val, hX0_val, hX1_val, hov4, mul_zero]
                · rw [hSigma_orig _ _ _ hT₂, hQl2, hQle2, hSn, hP_val, hX0_val, hX1_val, hX2_val, hov5]
                  exact hCancelOrig _ _ hq2_ne
              · exact hOut i hi
            · 
              rw [hOrientFinset] at hz
              have hI := hIota4 B₀ B₁ T₂ T₁ z hne_B01 (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                (hCutDisjOrig _ _ _ _ hB₀ hT₁) (hCutDisjOrig _ _ _ _ hB₁ hT₂)
                (hCutDisjOrig _ _ _ _ hB₁ hT₁) hne_T12.symm hz.2.2
              rw [hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hB₁, hOrigCarrier _ _ hT₂,
                hOrigCarrier _ _ hT₁] at hI
              have hwx0 : (ι_carr z) x₀ = z B₀ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)) +
                  z B₁ * ((u₀ y₁ - c) / (u₀ y₁ - u₀ x₀)) := by
                have := congrFun hI x₀
                simpa [Pi.single_apply, hne_x0y0, hne_x0y1, hne_x0y2] using this
              have hwy0 : (ι_carr z) y₀ = z B₀ * ((c - u₀ x₀) / (u₀ y₀ - u₀ x₀)) := by
                have := congrFun hI y₀
                simpa [Pi.single_apply, hne_x0y0.symm, hne_y01, hne_y02] using this
              have hwy1 : (ι_carr z) y₁ = z B₁ * ((c - u₀ x₀) / (u₀ y₁ - u₀ x₀)) + z T₁ := by
                have := congrFun hI y₁
                simpa [Pi.single_apply, hne_x0y1.symm, hne_y01.symm, hne_y12] using this
              have hwy2 : (ι_carr z) y₂ = z T₂ := by
                have := congrFun hI y₂
                simpa [Pi.single_apply, hne_x0y2.symm, hne_y02.symm, hne_y12.symm] using this
              let m0 := z B₀ * ((c - u₀ x₀) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀))
              let m1 := z B₁ * ((c - u₀ x₀) * (u₀ y₁ - c) / (u₀ y₁ - u₀ x₀))
              let r1 := z T₁ * (u₀ y₁ - c)
              let r2 := z T₂ * (u₀ y₂ - c)
              have hm0_nn : 0 ≤ m0 := mul_nonneg (hz.1 B₀) (div_nonneg (mul_nonneg hpx0.le hqy0.le) hd0.le)
              have hm1_nn : 0 ≤ m1 := mul_nonneg (hz.1 B₁) (div_nonneg (mul_nonneg hpx0.le hqy1.le) hd1.le)
              have hr1_nn : 0 ≤ r1 := mul_nonneg (hz.1 T₁) hqy1.le
              have hr2_nn : 0 ≤ r2 := mul_nonneg (hz.1 T₂) hqy2.le
              have hP_val : (ι_carr z) x₀ * (c - u₀ x₀) = m0 + m1 := by rw [hwx0]; dsimp only [m0, m1]; ring
              have hX0_val : (ι_carr z) y₀ * (u₀ y₀ - c) = m0 := by rw [hwy0]; dsimp only [m0]; ring
              have hX1_val : (ι_carr z) y₁ * (u₀ y₁ - c) = m1 + r1 := by rw [hwy1]; dsimp only [m1, r1]; ring
              have hX2_val : (ι_carr z) y₂ * (u₀ y₂ - c) = r2 := by rw [hwy2]
              obtain ⟨hov0, hov1, hov2, hov3, hov4, hov5⟩ := hOv13_L2 m0 m1 r1 r2 hm0_nn hm1_nn hr1_nn hr2_nn
              ext i
              by_cases hi : i ∈ Vp
              · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with hi | hi | hi | hi | hi | hi <;> subst i
                · rw [hSigma_cut _ _ _ _ hB₀, hPlt, hPle, hQl0, hQle0, hP_val, hX0_val, hov0]
                  exact hCancelCut _ _ _ _ hp_ne hq0_ne hd0_ne
                · rw [hSigma_cut _ _ _ _ hB₁, hPlt, hPle, hQl1, hQle1, hP_val, hX0_val, hX1_val, hov1]
                  exact hCancelCut _ _ _ _ hp_ne hq1_ne hd1_ne
                · have hz0 : z B₂ = 0 := hz.2.2 B₂ (by
                    simp [zhTetFinset, hne_B02.symm, hne_B12.symm, hCutDisjOrig _ _ _ _ hB₂ hT₂,
                      hCutDisjOrig _ _ _ _ hB₂ hT₁])
                  rw [hz0, hSigma_cut _ _ _ _ hB₂, hPlt, hPle, hQl2, hQle2, hP_val, hX0_val, hX1_val, hX2_val, hov2, mul_zero]
                · have hz0 : z T₀ = 0 := hz.2.2 T₀ (by
                    simp [zhTetFinset, (hCutDisjOrig _ _ _ _ hB₀ hT₀).symm,
                      (hCutDisjOrig _ _ _ _ hB₁ hT₀).symm, hne_T02, hne_T01])
                  rw [hz0, hSigma_orig _ _ _ hT₀, hQl0, hQle0, hSn, hP_val, hX0_val, hov3, mul_zero]
                · rw [hSigma_orig _ _ _ hT₁, hQl1, hQle1, hSn, hP_val, hX0_val, hX1_val, hov4]
                  exact hCancelOrig _ _ hq1_ne
                · rw [hSigma_orig _ _ _ hT₂, hQl2, hQle2, hSn, hP_val, hX0_val, hX1_val, hX2_val, hov5]
                  exact hCancelOrig _ _ hq2_ne
              · exact hOut i hi
            · 
              rw [hOrientFinset] at hz
              have hI := hIota4 B₀ T₀ T₁ T₂ z (hCutDisjOrig _ _ _ _ hB₀ hT₀)
                (hCutDisjOrig _ _ _ _ hB₀ hT₁) (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                hne_T01 hne_T02 hne_T12 hz.2.2
              rw [hCutCarrier _ _ _ hB₀, hOrigCarrier _ _ hT₀, hOrigCarrier _ _ hT₁,
                hOrigCarrier _ _ hT₂] at hI
              have hwx0 : (ι_carr z) x₀ = z B₀ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)) := by
                have := congrFun hI x₀
                simpa [Pi.single_apply, hne_x0y0, hne_x0y1, hne_x0y2] using this
              have hwy0 : (ι_carr z) y₀ = z B₀ * ((c - u₀ x₀) / (u₀ y₀ - u₀ x₀)) + z T₀ := by
                have := congrFun hI y₀
                simpa [Pi.single_apply, hne_x0y0.symm, hne_y01, hne_y02] using this
              have hwy1 : (ι_carr z) y₁ = z T₁ := by
                have := congrFun hI y₁
                simpa [Pi.single_apply, hne_x0y1.symm, hne_y01.symm, hne_y12] using this
              have hwy2 : (ι_carr z) y₂ = z T₂ := by
                have := congrFun hI y₂
                simpa [Pi.single_apply, hne_x0y2.symm, hne_y02.symm, hne_y12.symm] using this
              let m0 := z B₀ * ((c - u₀ x₀) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀))
              let r0 := z T₀ * (u₀ y₀ - c)
              let r1 := z T₁ * (u₀ y₁ - c)
              let r2 := z T₂ * (u₀ y₂ - c)
              have hm0_nn : 0 ≤ m0 := mul_nonneg (hz.1 B₀) (div_nonneg (mul_nonneg hpx0.le hqy0.le) hd0.le)
              have hr0_nn : 0 ≤ r0 := mul_nonneg (hz.1 T₀) hqy0.le
              have hr1_nn : 0 ≤ r1 := mul_nonneg (hz.1 T₁) hqy1.le
              have hr2_nn : 0 ≤ r2 := mul_nonneg (hz.1 T₂) hqy2.le
              have hP_val : (ι_carr z) x₀ * (c - u₀ x₀) = m0 := by rw [hwx0]; dsimp only [m0]; ring
              have hX0_val : (ι_carr z) y₀ * (u₀ y₀ - c) = m0 + r0 := by rw [hwy0]; dsimp only [m0, r0]; ring
              have hX1_val : (ι_carr z) y₁ * (u₀ y₁ - c) = r1 := by rw [hwy1]
              have hX2_val : (ι_carr z) y₂ * (u₀ y₂ - c) = r2 := by rw [hwy2]
              obtain ⟨hov0, hov1, hov2, hov3, hov4, hov5⟩ := hOv13_L3 m0 r0 r1 r2 hm0_nn hr0_nn hr1_nn hr2_nn
              ext i
              by_cases hi : i ∈ Vp
              · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with hi | hi | hi | hi | hi | hi <;> subst i
                · rw [hSigma_cut _ _ _ _ hB₀, hPlt, hPle, hQl0, hQle0, hP_val, hX0_val, hov0]
                  exact hCancelCut _ _ _ _ hp_ne hq0_ne hd0_ne
                · have hz0 : z B₁ = 0 := hz.2.2 B₁ (by
                    simp [zhTetFinset, hne_B01.symm, hCutDisjOrig _ _ _ _ hB₁ hT₀,
                      hCutDisjOrig _ _ _ _ hB₁ hT₁, hCutDisjOrig _ _ _ _ hB₁ hT₂])
                  rw [hz0, hSigma_cut _ _ _ _ hB₁, hPlt, hPle, hQl1, hQle1, hP_val, hX0_val, hX1_val, hov1, mul_zero]
                · have hz0 : z B₂ = 0 := hz.2.2 B₂ (by
                    simp [zhTetFinset, hne_B02.symm, hCutDisjOrig _ _ _ _ hB₂ hT₀,
                      hCutDisjOrig _ _ _ _ hB₂ hT₁, hCutDisjOrig _ _ _ _ hB₂ hT₂])
                  rw [hz0, hSigma_cut _ _ _ _ hB₂, hPlt, hPle, hQl2, hQle2, hP_val, hX0_val, hX1_val, hX2_val, hov2, mul_zero]
                · rw [hSigma_orig _ _ _ hT₀, hQl0, hQle0, hSn, hP_val, hX0_val, hov3]
                  exact hCancelOrig _ _ hq0_ne
                · rw [hSigma_orig _ _ _ hT₁, hQl1, hQle1, hSn, hP_val, hX0_val, hX1_val, hov4]
                  exact hCancelOrig _ _ hq1_ne
                · rw [hSigma_orig _ _ _ hT₂, hQl2, hQle2, hSn, hP_val, hX0_val, hX1_val, hX2_val, hov5]
                  exact hCancelOrig _ _ hq2_ne
              · exact hOut i hi
          · 
            intro w hw hcle
            obtain ⟨hPlt, hPle, hSn, hSp, hQl0, hQle0, hQl1, hQle1, hQl2, hQle2⟩ := hEval13 w hw.2.2
            have hDiff := hUplDiff w hw.2.1
            let P := w x₀ * (c - u₀ x₀)
            let X0 := w y₀ * (u₀ y₀ - c)
            let X1 := w y₁ * (u₀ y₁ - c)
            let X2 := w y₂ * (u₀ y₂ - c)
            have hP_nn : 0 ≤ P := mul_nonneg (hw.1 x₀) hpx0.le
            have hX0_nn : 0 ≤ X0 := mul_nonneg (hw.1 y₀) hqy0.le
            have hX1_nn : 0 ≤ X1 := mul_nonneg (hw.1 y₁) hqy1.le
            have hX2_nn : 0 ≤ X2 := mul_nonneg (hw.1 y₂) hqy2.le
            have hP_le_X : P ≤ X0 + X1 + X2 := by
              rw [hSn, hSp] at hDiff; dsimp only [P, X0, X1, X2]; linarith only [hcle, hDiff]
            have hOutVp := hSigmaOutVp s Vp w hw.2.2 hVpCover
            rcases le_total P X0 with hcase1 | hcase1
            · 
              obtain ⟨hovz1, hovz2, hovB0, hovT0, hovT1, hovT2⟩ :=
                hOv13_S1 P X0 X1 X2 hP_nn hX0_nn hX1_nn hX2_nn hP_le_X hcase1
              refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, ?_, ?_⟩
              · rw [hEmitEq]; simp [kstPrism3]
              · have hz_B1 : σ_inv w B₁ = 0 := by
                  rw [hSigma_cut _ _ _ _ hB₁, hPlt, hPle, hQl1, hQle1]
                  change _ * max 0 (min P (X0 + X1) - max 0 X0) = 0
                  rw [hovz1, mul_zero]
                have hz_B2 : σ_inv w B₂ = 0 := by
                  rw [hSigma_cut _ _ _ _ hB₂, hPlt, hPle, hQl2, hQle2]
                  change _ * max 0 (min P (X0 + X1 + X2) - max 0 (X0 + X1)) = 0
                  rw [hovz2, mul_zero]
                have hz_supp : ∀ i, i ∉ ({B₀, T₀, T₁, T₂} : Finset (Fin (kstNumVerts K_raw u₀ c))) → σ_inv w i = 0 := by
                  intro i hi
                  by_cases hvp : i ∈ Vp
                  · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hvp
                    rcases hvp with hvp | hvp | hvp | hvp | hvp | hvp <;> subst i
                    · exact False.elim (hi (by simp))
                    · exact hz_B1
                    · exact hz_B2
                    · exact False.elim (hi (by simp))
                    · exact False.elim (hi (by simp))
                    · exact False.elim (hi (by simp))
                  · exact hOutVp i hvp
                have hIota_eq : ι_carr (σ_inv w) = w := by
                  rw [hIota4 B₀ T₀ T₁ T₂ (σ_inv w) (hCutDisjOrig _ _ _ _ hB₀ hT₀)
                    (hCutDisjOrig _ _ _ _ hB₀ hT₁) (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                    hne_T01 hne_T02 hne_T12 hz_supp,
                    hCutCarrier _ _ _ hB₀, hOrigCarrier _ _ hT₀, hOrigCarrier _ _ hT₁, hOrigCarrier _ _ hT₂,
                    hSigma_cut _ _ _ _ hB₀, hSigma_orig _ _ _ hT₀, hSigma_orig _ _ _ hT₁, hSigma_orig _ _ _ hT₂,
                    hPlt, hPle, hSn, hQl0, hQle0, hQl1, hQle1, hQl2, hQle2]
                  change (_ * max 0 (min P X0 - max 0 0)) • _ +
                    (_ * max 0 (X0 - max 0 P)) • _ +
                    (_ * max 0 (X0 + X1 - max X0 P)) • _ +
                    (_ * max 0 (X0 + X1 + X2 - max (X0 + X1) P)) • _ = w
                  rw [hovB0, hovT0, hovT1, hovT2]
                  ext u
                  by_cases hu : u ∈ s
                  · rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl | rfl
                    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                        ↓reduceIte, hne_x0y0, hne_x0y1, hne_x0y2]; dsimp only [P]; field_simp; ring
                    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                        ↓reduceIte, hne_x0y0.symm, hne_y01, hne_y02]; dsimp only [P, X0]; field_simp; ring
                    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                        ↓reduceIte, hne_x0y1.symm, hne_y01.symm, hne_y12]; dsimp only [X1]; field_simp; ring
                    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                        ↓reduceIte, hne_x0y2.symm, hne_y02.symm, hne_y12.symm]; dsimp only [X2]; field_simp; ring
                  · rw [hw.2.2 u hu]
                    rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                    rcases hu with ⟨hux0, huy0, huy1, huy2⟩
                    simp [hux0, huy0, huy1, huy2]
                refine ⟨⟨hSigma_nn w, ?_, ?_⟩, hIota_eq⟩
                · rw [← hIotaSum, hIota_eq, hw.2.1]
                · rw [hOrientFinset]; exact hz_supp
            · rcases le_total P (X0 + X1) with hcase2 | hcase2
              · 
                obtain ⟨hovz1, hovz2, hovB0, hovB1, hovT2, hovT1⟩ :=
                  hOv13_S2 P X0 X1 X2 hP_nn hX0_nn hX1_nn hX2_nn hP_le_X hcase1 hcase2
                refine ⟨kstOrientFix (B₀, B₁, T₂, T₁) posPar, ?_, ?_⟩
                · rw [hEmitEq]; simp [kstPrism3]
                · have hz_B2 : σ_inv w B₂ = 0 := by
                    rw [hSigma_cut _ _ _ _ hB₂, hPlt, hPle, hQl2, hQle2]
                    change _ * max 0 (min P (X0 + X1 + X2) - max 0 (X0 + X1)) = 0
                    rw [hovz1, mul_zero]
                  have hz_T0 : σ_inv w T₀ = 0 := by
                    rw [hSigma_orig _ _ _ hT₀, hQl0, hQle0, hSn]
                    change _ * max 0 (X0 - max 0 P) = 0
                    rw [hovz2, mul_zero]
                  have hz_supp : ∀ i, i ∉ ({B₀, B₁, T₂, T₁} : Finset (Fin (kstNumVerts K_raw u₀ c))) → σ_inv w i = 0 := by
                    intro i hi
                    by_cases hvp : i ∈ Vp
                    · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hvp
                      rcases hvp with hvp | hvp | hvp | hvp | hvp | hvp <;> subst i
                      · exact False.elim (hi (by simp))
                      · exact False.elim (hi (by simp))
                      · exact hz_B2
                      · exact hz_T0
                      · exact False.elim (hi (by simp))
                      · exact False.elim (hi (by simp))
                    · exact hOutVp i hvp
                  have hIota_eq : ι_carr (σ_inv w) = w := by
                    rw [hIota4 B₀ B₁ T₂ T₁ (σ_inv w) hne_B01 (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                      (hCutDisjOrig _ _ _ _ hB₀ hT₁) (hCutDisjOrig _ _ _ _ hB₁ hT₂)
                      (hCutDisjOrig _ _ _ _ hB₁ hT₁) hne_T12.symm hz_supp,
                      hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hB₁, hOrigCarrier _ _ hT₂, hOrigCarrier _ _ hT₁,
                      hSigma_cut _ _ _ _ hB₀, hSigma_cut _ _ _ _ hB₁, hSigma_orig _ _ _ hT₂, hSigma_orig _ _ _ hT₁,
                      hPlt, hPle, hSn, hQl0, hQle0, hQl1, hQle1, hQl2, hQle2]
                    change (_ * max 0 (min P X0 - max 0 0)) • _ +
                      (_ * max 0 (min P (X0 + X1) - max 0 X0)) • _ +
                      (_ * max 0 (X0 + X1 + X2 - max (X0 + X1) P)) • _ +
                      (_ * max 0 (X0 + X1 - max X0 P)) • _ = w
                    rw [hovB0, hovB1, hovT2, hovT1]
                    ext u
                    by_cases hu : u ∈ s
                    · rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl | rfl
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y0, hne_x0y1, hne_x0y2]; dsimp only [P, X0]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y0.symm, hne_y01, hne_y02]; dsimp only [X0]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y1.symm, hne_y01.symm, hne_y12]; dsimp only [P, X0, X1]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y2.symm, hne_y02.symm, hne_y12.symm]; dsimp only [X2]; field_simp; ring
                    · rw [hw.2.2 u hu]
                      rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                      rcases hu with ⟨hux0, huy0, huy1, huy2⟩
                      simp [hux0, huy0, huy1, huy2]
                  refine ⟨⟨hSigma_nn w, ?_, ?_⟩, hIota_eq⟩
                  · rw [← hIotaSum, hIota_eq, hw.2.1]
                  · rw [hOrientFinset]; exact hz_supp
              · 
                obtain ⟨hovz1, hovz2, hovB0, hovB1, hovB2, hovT2⟩ :=
                  hOv13_S3 P X0 X1 X2 hP_nn hX0_nn hX1_nn hX2_nn hP_le_X hcase1 hcase2
                refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, ?_, ?_⟩
                · rw [hEmitEq]; simp [kstPrism3]
                · have hz_T0 : σ_inv w T₀ = 0 := by
                    rw [hSigma_orig _ _ _ hT₀, hQl0, hQle0, hSn]
                    change _ * max 0 (X0 - max 0 P) = 0
                    rw [hovz1, mul_zero]
                  have hz_T1 : σ_inv w T₁ = 0 := by
                    rw [hSigma_orig _ _ _ hT₁, hQl1, hQle1, hSn]
                    change _ * max 0 (X0 + X1 - max X0 P) = 0
                    rw [hovz2, mul_zero]
                  have hz_supp : ∀ i, i ∉ ({B₀, B₁, B₂, T₂} : Finset (Fin (kstNumVerts K_raw u₀ c))) → σ_inv w i = 0 := by
                    intro i hi
                    by_cases hvp : i ∈ Vp
                    · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hvp
                      rcases hvp with hvp | hvp | hvp | hvp | hvp | hvp <;> subst i
                      · exact False.elim (hi (by simp))
                      · exact False.elim (hi (by simp))
                      · exact False.elim (hi (by simp))
                      · exact hz_T0
                      · exact hz_T1
                      · exact False.elim (hi (by simp))
                    · exact hOutVp i hvp
                  have hIota_eq : ι_carr (σ_inv w) = w := by
                    rw [hIota4 B₀ B₁ B₂ T₂ (σ_inv w) hne_B01 hne_B02 (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                      hne_B12 (hCutDisjOrig _ _ _ _ hB₁ hT₂) (hCutDisjOrig _ _ _ _ hB₂ hT₂) hz_supp,
                      hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hB₁, hCutCarrier _ _ _ hB₂, hOrigCarrier _ _ hT₂,
                      hSigma_cut _ _ _ _ hB₀, hSigma_cut _ _ _ _ hB₁, hSigma_cut _ _ _ _ hB₂, hSigma_orig _ _ _ hT₂,
                      hPlt, hPle, hSn, hQl0, hQle0, hQl1, hQle1, hQl2, hQle2]
                    change (_ * max 0 (min P X0 - max 0 0)) • _ +
                      (_ * max 0 (min P (X0 + X1) - max 0 X0)) • _ +
                      (_ * max 0 (min P (X0 + X1 + X2) - max 0 (X0 + X1))) • _ +
                      (_ * max 0 (X0 + X1 + X2 - max (X0 + X1) P)) • _ = w
                    rw [hovB0, hovB1, hovB2, hovT2]
                    ext u
                    by_cases hu : u ∈ s
                    · rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl | rfl
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y0, hne_x0y1, hne_x0y2]; dsimp only [P, X0, X1]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y0.symm, hne_y01, hne_y02]; dsimp only [X0]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y1.symm, hne_y01.symm, hne_y12]; dsimp only [X1]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y2.symm, hne_y02.symm, hne_y12.symm]; dsimp only [P, X0, X1, X2]; field_simp; ring
                    · rw [hw.2.2 u hu]
                      rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                      rcases hu with ⟨hux0, huy0, huy1, huy2⟩
                      simp [hux0, huy0, huy1, huy2]
                  refine ⟨⟨hSigma_nn w, ?_, ?_⟩, hIota_eq⟩
                  · rw [← hIotaSum, hIota_eq, hw.2.1]
                  · rw [hOrientFinset]; exact hz_supp
          · 
            intro L_raw hDetT τ hτ
            let P_fn : Fin K_raw.n → R3 := fun u => L_raw (Pi.single u 1)
            have hAbs := hDetPermRaw P_fn T.1 T.2.1 T.2.2.1 T.2.2.2 x₀ y₀ y₁ y₂
              hs_eq hne_x0y0 hne_x0y1 hne_x0y2 hne_y01 hne_y02 hne_y12
            have hΔ₀_ne : det4 (P_fn x₀) (P_fn y₀) (P_fn y₁) (P_fn y₂) ≠ 0 := by
              rw [← abs_ne_zero, ← hAbs, abs_ne_zero]; exact hDetT
            let t0 := (c - u₀ x₀) / (u₀ y₀ - u₀ x₀)
            let t1 := (c - u₀ x₀) / (u₀ y₁ - u₀ x₀)
            let t2 := (c - u₀ x₀) / (u₀ y₂ - u₀ x₀)
            have ht0_ne : t0 ≠ 0 := ne_of_gt (div_pos hpx0 hd0)
            have ht1_ne : t1 ≠ 0 := ne_of_gt (div_pos hpx0 hd1)
            have h1t0_ne : 1 - t0 ≠ 0 := by
              have : 1 - t0 = (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀) := by
                dsimp only [t0]; field_simp; ring
              rw [this]; exact ne_of_gt (div_pos hqy0 hd0)
            have h1t1_ne : 1 - t1 ≠ 0 := by
              have : 1 - t1 = (u₀ y₁ - c) / (u₀ y₁ - u₀ x₀) := by
                dsimp only [t1]; field_simp; ring
              rw [this]; exact ne_of_gt (div_pos hqy1 hd1)
            have h1t2_ne : 1 - t2 ≠ 0 := by
              have : 1 - t2 = (u₀ y₂ - c) / (u₀ y₂ - u₀ x₀) := by
                dsimp only [t2]; field_simp; ring
              rw [this]; exact ne_of_gt (div_pos hqy2 hd2)
            have hPB0 : (L_raw.comp ι_carr) (Pi.single B₀ 1) = (1 - t0) • P_fn x₀ + t0 • P_fn y₀ := by
              rw [hCompSingle, hCutCarrier _ _ _ hB₀, map_add, map_smul, map_smul]
              congr 2; dsimp only [t0]; field_simp; ring
            have hPB1 : (L_raw.comp ι_carr) (Pi.single B₁ 1) = (1 - t1) • P_fn x₀ + t1 • P_fn y₁ := by
              rw [hCompSingle, hCutCarrier _ _ _ hB₁, map_add, map_smul, map_smul]
              congr 2; dsimp only [t1]; field_simp; ring
            have hPB2 : (L_raw.comp ι_carr) (Pi.single B₂ 1) = (1 - t2) • P_fn x₀ + t2 • P_fn y₂ := by
              rw [hCompSingle, hCutCarrier _ _ _ hB₂, map_add, map_smul, map_smul]
              congr 2; dsimp only [t2]; field_simp; ring
            have hPT0 : (L_raw.comp ι_carr) (Pi.single T₀ 1) = P_fn y₀ := by
              rw [hCompSingle, hOrigCarrier _ _ hT₀]
            have hPT1 : (L_raw.comp ι_carr) (Pi.single T₁ 1) = P_fn y₁ := by
              rw [hCompSingle, hOrigCarrier _ _ hT₁]
            have hPT2 : (L_raw.comp ι_carr) (Pi.single T₂ 1) = P_fn y₂ := by
              rw [hCompSingle, hOrigCarrier _ _ hT₂]
            obtain ⟨hD1, hD2, hD3⟩ := hDet13_Poly (P_fn x₀) (P_fn y₀) (P_fn y₁) (P_fn y₂) t0 t1 t2
            rw [hEmitEq] at hτ
            simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
            rcases hτ with rfl | rfl | rfl
            · apply hOrientDetNe
              dsimp only [pkstTetDetL]; rw [hPB0, hPB1, hPB2, hPT2, hD1]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht0_ne ht1_ne) h1t2_ne) hΔ₀_ne
            · apply hOrientDetNe
              dsimp only [pkstTetDetL]; rw [hPB0, hPB1, hPT2, hPT1, hD2]
              exact mul_ne_zero (mul_ne_zero ht0_ne h1t1_ne) hΔ₀_ne
            · apply hOrientDetNe
              dsimp only [pkstTetDetL]; rw [hPB0, hPT0, hPT1, hPT2, hD3]
              exact mul_ne_zero h1t0_ne hΔ₀_ne
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4; omega
      · 
        rcases Bp_eq : Bp with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, Bp_tl⟩⟩⟩
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4
        · 
          have hx01 : x₀ < x₁ := by
            rw [A_eq] at hPA
            simpa using hPA
          have hy01 : y₀ < y₁ := by
            rw [Bp_eq] at hPB
            simpa using hPB
          obtain ⟨hx₀_s, hx₀_lt⟩ := (hA_iff x₀).mp (by rw [A_eq]; simp)
          obtain ⟨hx₁_s, hx₁_lt⟩ := (hA_iff x₁).mp (by rw [A_eq]; simp)
          obtain ⟨hy₀_s, hy₀_gt⟩ := (hBp_iff y₀).mp (by rw [Bp_eq]; simp)
          obtain ⟨hy₁_s, hy₁_gt⟩ := (hBp_iff y₁).mp (by rw [Bp_eq]; simp)
          have hs_eq : s = {x₀, x₁, y₀, y₁} := by
            ext u
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hu
              rcases lt_or_gt_of_ne (hc_reg u) with hlt | hgt
              · have hm : u ∈ A := (hA_iff u).mpr ⟨hu, hlt⟩
                rw [A_eq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;> simp
              · have hm : u ∈ Bp := (hBp_iff u).mpr ⟨hu, hgt⟩
                rw [Bp_eq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;> simp
            · rintro (rfl | rfl | rfl | rfl) <;> assumption
          have hne_x01 : x₀ ≠ x₁ := ne_of_lt hx01
          have hne_y01 : y₀ ≠ y₁ := ne_of_lt hy01
          have hne_x0y0 : x₀ ≠ y₀ := by intro h; subst h; linarith
          have hne_x0y1 : x₀ ≠ y₁ := by intro h; subst h; linarith
          have hne_x1y0 : x₁ ≠ y₀ := by intro h; subst h; linarith
          have hne_x1y1 : x₁ ≠ y₁ := by intro h; subst h; linarith
          obtain ⟨B₀, hB₀⟩ := hCutMem x₀ y₀ hx₀_lt hy₀_gt ⟨T, hT, hx₀_s, hy₀_s⟩
          obtain ⟨B₁, hB₁⟩ := hCutMem x₁ y₀ hx₁_lt hy₀_gt ⟨T, hT, hx₁_s, hy₀_s⟩
          obtain ⟨B₂, hB₂⟩ := hOrigMem y₀ hy₀_gt
          obtain ⟨T₀, hT₀⟩ := hCutMem x₀ y₁ hx₀_lt hy₁_gt ⟨T, hT, hx₀_s, hy₁_s⟩
          obtain ⟨T₁, hT₁⟩ := hCutMem x₁ y₁ hx₁_lt hy₁_gt ⟨T, hT, hx₁_s, hy₁_s⟩
          obtain ⟨T₂, hT₂⟩ := hOrigMem y₁ hy₁_gt
          let posPar := decide (kstInvCount4 T.1.val T.2.1.val T.2.2.1.val T.2.2.2.val % 2 =
            kstInvCount4 x₀.val x₁.val y₀.val y₁.val % 2)
          have hEmitEq : kstEmitTets K_raw u₀ c T = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar := by
            unfold kstEmitTets
            dsimp only
            rw [show (List.finRange K_raw.n).filter
                  (fun v => @decide (v ∈ zhTetFinset T ∧ u₀ v < c) (Classical.propDecidable _)) = A from rfl,
                show (List.finRange K_raw.n).filter
                  (fun v => @decide (v ∈ zhTetFinset T ∧ c < u₀ v) (Classical.propDecidable _)) = Bp from rfl,
                A_eq, Bp_eq]
            dsimp only
            rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
          have hne_B0B1 : B₀ ≠ B₁ := fun h => hne_x01 (Prod.mk.inj (hCutInj _ _ _ hB₀ (h ▸ hB₁))).1
          have hne_B0T0 : B₀ ≠ T₀ := fun h => hne_y01 (Prod.mk.inj (hCutInj _ _ _ hB₀ (h ▸ hT₀))).2
          have hne_B0T1 : B₀ ≠ T₁ := fun h => hne_x01 (Prod.mk.inj (hCutInj _ _ _ hB₀ (h ▸ hT₁))).1
          have hne_B1T0 : B₁ ≠ T₀ := fun h => hne_x01.symm (Prod.mk.inj (hCutInj _ _ _ hB₁ (h ▸ hT₀))).1
          have hne_B1T1 : B₁ ≠ T₁ := fun h => hne_y01 (Prod.mk.inj (hCutInj _ _ _ hB₁ (h ▸ hT₁))).2
          have hne_T0T1 : T₀ ≠ T₁ := fun h => hne_x01 (Prod.mk.inj (hCutInj _ _ _ hT₀ (h ▸ hT₁))).1
          have hne_B2T2 : B₂ ≠ T₂ := fun h => hne_y01 (hOrigInj _ _ _ hB₂ (h ▸ hT₂))
          let Vp : Finset (Fin (kstNumVerts K_raw u₀ c)) := {B₀, B₁, B₂, T₀, T₁, T₂}
          have hVpCover : ∀ i : Fin (kstNumVerts K_raw u₀ c),
              ((∃ hi : i.val < (kstCutEdges K_raw u₀ c).length,
                  ((kstCutEdges K_raw u₀ c)[i.val]'hi).1 ∈ s ∧
                  ((kstCutEdges K_raw u₀ c)[i.val]'hi).2 ∈ s) ∨
               (∃ hn : ¬ (i.val < (kstCutEdges K_raw u₀ c).length),
                ∃ hi : i.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length,
                  (kstOrigVerts K_raw u₀ c)[i.val - (kstCutEdges K_raw u₀ c).length]'hi ∈ s)) → i ∈ Vp := by
            intro i hcov
            rcases hcov with ⟨hi, h1, h2⟩ | ⟨hn, hi, hb⟩
            · let e_el := (kstCutEdges K_raw u₀ c)[i.val]'hi
              have he_in : e_el ∈ kstCutEdges K_raw u₀ c := List.getElem_mem hi
              unfold kstCutEdges at he_in; rw [List.mem_filter] at he_in
              have hdec : u₀ e_el.1 < c ∧ c < u₀ e_el.2 ∧
                  ∃ t ∈ K_raw.tets, e_el.1 ∈ zhTetFinset t ∧ e_el.2 ∈ zhTetFinset t := by
                simpa only [decide_eq_true_eq] using he_in.2
              rcases hdec with ⟨hu1, hu2, _⟩
              have hm1 : e_el.1 ∈ A := (hA_iff _).mpr ⟨h1, hu1⟩
              have hm2 : e_el.2 ∈ Bp := (hBp_iff _).mpr ⟨h2, hu2⟩
              rw [A_eq] at hm1; rw [Bp_eq] at hm2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
              have hget : kstCutIdx K_raw u₀ c e_el = some i := hCutIdxGet i hi
              rcases hm1 with h_x0 | h_x1 <;> rcases hm2 with h_y0 | h_y1
              · have heq : e_el = (x₀, y₀) := Prod.ext h_x0 h_y0
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget hB₀]; simp [Vp]
              · have heq : e_el = (x₀, y₁) := Prod.ext h_x0 h_y1
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget hT₀]; simp [Vp]
              · have heq : e_el = (x₁, y₀) := Prod.ext h_x1 h_y0
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget hB₁]; simp [Vp]
              · have heq : e_el = (x₁, y₁) := Prod.ext h_x1 h_y1
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget hT₁]; simp [Vp]
            · let b_el := (kstOrigVerts K_raw u₀ c)[i.val - (kstCutEdges K_raw u₀ c).length]'hi
              have hb_in : b_el ∈ kstOrigVerts K_raw u₀ c := List.getElem_mem hi
              unfold kstOrigVerts at hb_in; rw [List.mem_filter] at hb_in
              have hgt : c < u₀ b_el := by simpa only [decide_eq_true_eq] using hb_in.2
              have hm : b_el ∈ Bp := (hBp_iff _).mpr ⟨hb, hgt⟩
              rw [Bp_eq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              have hget : kstOrigIdx K_raw u₀ c b_el = some i := hOrigIdxGet i hn hi
              rcases hm with h_y0 | h_y1
              · rw [h_y0] at hget; rw [hOrigIdxUnique _ _ _ hget hB₂]; simp [Vp]
              · rw [h_y1] at hget; rw [hOrigIdxUnique _ _ _ hget hT₂]; simp [Vp]
          have hEval22 : ∀ w : Fin K_raw.n → ℝ, (∀ u, u ∉ s → w u = 0) →
              P_lt w x₀ = 0 ∧
              P_le w x₀ = w x₀ * (c - u₀ x₀) ∧
              P_lt w x₁ = w x₀ * (c - u₀ x₀) ∧
              P_le w x₁ = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) ∧
              S_neg w = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) ∧
              S_pos w = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) ∧
              Q_lt w y₀ = 0 ∧
              Q_le w y₀ = w y₀ * (u₀ y₀ - c) ∧
              Q_lt w y₁ = w y₀ * (u₀ y₀ - c) ∧
              Q_le w y₁ = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) := by
            intro w hw0
            have hw0' : ∀ u, u ∉ ({x₀, x₁, y₀, y₁} : Finset (Fin K_raw.n)) → w u = 0 := by rwa [← hs_eq]
            have hny0 : ¬ (u₀ y₀ < c) := not_lt.mpr (le_of_lt hy₀_gt)
            have hny1 : ¬ (u₀ y₁ < c) := not_lt.mpr (le_of_lt hy₁_gt)
            have hnx0 : ¬ (c < u₀ x₀) := not_lt.mpr (le_of_lt hx₀_lt)
            have hnx1 : ¬ (c < u₀ x₁) := not_lt.mpr (le_of_lt hx₁_lt)
            have hPlt0 : P_lt w x₀ = 0 := by
              dsimp only [P_lt]
              rw [hSum4 x₀ x₁ y₀ y₁ w _ hne_x01 hne_x0y0 hne_x0y1 hne_x1y0 hne_x1y1 hne_y01 hw0']
              have hn10 : ¬ (x₁ < x₀) := not_lt.mpr (le_of_lt hx01)
              simp [hn10, hny0, hny1]
            have hPlt1 : P_lt w x₁ = w x₀ * (c - u₀ x₀) := by
              dsimp only [P_lt]
              rw [hSum4 x₀ x₁ y₀ y₁ w _ hne_x01 hne_x0y0 hne_x0y1 hne_x1y0 hne_x1y1 hne_y01 hw0']
              simp only [hx01, hx₀_lt, lt_irrefl, hny0, hny1, and_self, and_false, false_and, ↓reduceIte]
              ring
            have hSn : S_neg w = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) := by
              dsimp only [S_neg]
              rw [hSum4 x₀ x₁ y₀ y₁ w _ hne_x01 hne_x0y0 hne_x0y1 hne_x1y0 hne_x1y1 hne_y01 hw0']
              simp only [hx₀_lt, hx₁_lt, hny0, hny1, ↓reduceIte]; ring
            have hSp : S_pos w = w y₀ * (u₀ y₀ - c) + w y₁ * (u₀ y₁ - c) := by
              dsimp only [S_pos]
              rw [hSum4 x₀ x₁ y₀ y₁ w _ hne_x01 hne_x0y0 hne_x0y1 hne_x1y0 hne_x1y1 hne_y01 hw0']
              simp only [hnx0, hnx1, hy₀_gt, hy₁_gt, ↓reduceIte]; ring
            have hQ0 : Q_lt w y₀ = 0 := by
              dsimp only [Q_lt]
              rw [hSum4 x₀ x₁ y₀ y₁ w _ hne_x01 hne_x0y0 hne_x0y1 hne_x1y0 hne_x1y1 hne_y01 hw0']
              have hn10 : ¬ (y₁ < y₀) := not_lt.mpr (le_of_lt hy01)
              simp [hnx0, hnx1, hn10]
            have hQ1 : Q_lt w y₁ = w y₀ * (u₀ y₀ - c) := by
              dsimp only [Q_lt]
              rw [hSum4 x₀ x₁ y₀ y₁ w _ hne_x01 hne_x0y0 hne_x0y1 hne_x1y0 hne_x1y1 hne_y01 hw0']
              simp only [hnx0, hnx1, hy01, hy₀_gt, lt_irrefl, and_self, and_false, false_and, ↓reduceIte]
              ring
            exact ⟨hPlt0, by dsimp only [P_le]; rw [hPlt0, zero_add],
              hPlt1, by dsimp only [P_le]; rw [hPlt1],
              hSn, hSp,
              hQ0, by dsimp only [Q_le]; rw [hQ0, zero_add],
              hQ1, by dsimp only [Q_le]; rw [hQ1]⟩
          have hpx0 : 0 < c - u₀ x₀ := by linarith only [hx₀_lt]
          have hpx1 : 0 < c - u₀ x₁ := by linarith only [hx₁_lt]
          have hqy0 : 0 < u₀ y₀ - c := by linarith only [hy₀_gt]
          have hqy1 : 0 < u₀ y₁ - c := by linarith only [hy₁_gt]
          have hd00 : 0 < u₀ y₀ - u₀ x₀ := by linarith only [hx₀_lt, hy₀_gt]
          have hd10 : 0 < u₀ y₀ - u₀ x₁ := by linarith only [hx₁_lt, hy₀_gt]
          have hd01 : 0 < u₀ y₁ - u₀ x₀ := by linarith only [hx₀_lt, hy₁_gt]
          have hd11 : 0 < u₀ y₁ - u₀ x₁ := by linarith only [hx₁_lt, hy₁_gt]
          have hp0_ne := ne_of_gt hpx0; have hp1_ne := ne_of_gt hpx1
          have hq0_ne := ne_of_gt hqy0; have hq1_ne := ne_of_gt hqy1
          have hd00_ne := ne_of_gt hd00; have hd10_ne := ne_of_gt hd10
          have hd01_ne := ne_of_gt hd01; have hd11_ne := ne_of_gt hd11
          refine ⟨?_, ?_, ?_⟩
          · 
            intro τ hτ z hz
            have hSubVp : zhTetFinset τ ⊆ Vp :=
              hPrismSubVp B₀ B₁ B₂ T₀ T₁ T₂ posPar τ (hEmitEq ▸ hτ)
            rw [hEmitEq] at hτ
            simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
            have hw_s : ι_carr z ∈ zhSimplexCarrier K_raw.n s := by
              refine (hIotaCarrSimplex _ s ?_ z hz).1
              intro i hi; have hvp := hSubVp hi
              simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hvp
              rcases hvp with hvp | hvp | hvp | hvp | hvp | hvp <;> subst i
              · exact hCutSupp x₀ y₀ _ s hB₀ hx₀_s hy₀_s
              · exact hCutSupp x₁ y₀ _ s hB₁ hx₁_s hy₀_s
              · exact hOrigSupp y₀ _ s hB₂ hy₀_s
              · exact hCutSupp x₀ y₁ _ s hT₀ hx₀_s hy₁_s
              · exact hCutSupp x₁ y₁ _ s hT₁ hx₁_s hy₁_s
              · exact hOrigSupp y₁ _ s hT₂ hy₁_s
            obtain ⟨hPlt0, hPle0, hPlt1, hPle1, hSn, _, hQl0, hQle0, hQl1, hQle1⟩ :=
              hEval22 (ι_carr z) hw_s.2.2
            have hOut : ∀ i ∉ Vp, σ_inv (ι_carr z) i = z i := by
              intro i hi
              rw [hSigmaOutVp s Vp (ι_carr z) hw_s.2.2 hVpCover i hi,
                hz.2.2 i (fun h => hi (hSubVp h))]
            rcases hτ with rfl | rfl | rfl
            · 
              rw [hOrientFinset] at hz
              have hI := hIota4 B₀ B₁ B₂ T₂ z hne_B0B1 (hCutDisjOrig _ _ _ _ hB₀ hB₂)
                (hCutDisjOrig _ _ _ _ hB₀ hT₂) (hCutDisjOrig _ _ _ _ hB₁ hB₂)
                (hCutDisjOrig _ _ _ _ hB₁ hT₂) hne_B2T2 hz.2.2
              rw [hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hB₁, hOrigCarrier _ _ hB₂,
                hOrigCarrier _ _ hT₂] at hI
              have hwx0 : (ι_carr z) x₀ = z B₀ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)) := by
                have := congrFun hI x₀; simpa [Pi.single_apply, hne_x01, hne_x0y0, hne_x0y1] using this
              have hwx1 : (ι_carr z) x₁ = z B₁ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₁)) := by
                have := congrFun hI x₁; simpa [Pi.single_apply, hne_x01.symm, hne_x1y0, hne_x1y1] using this
              have hwy0 : (ι_carr z) y₀ = z B₀ * ((c - u₀ x₀) / (u₀ y₀ - u₀ x₀)) +
                  z B₁ * ((c - u₀ x₁) / (u₀ y₀ - u₀ x₁)) + z B₂ := by
                have := congrFun hI y₀; simpa [Pi.single_apply, hne_x0y0.symm, hne_x1y0.symm, hne_y01] using this
              have hwy1 : (ι_carr z) y₁ = z T₂ := by
                have := congrFun hI y₁; simpa [Pi.single_apply, hne_x0y1.symm, hne_x1y1.symm, hne_y01.symm] using this
              let m00 := z B₀ * ((c - u₀ x₀) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀))
              let m10 := z B₁ * ((c - u₀ x₁) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₁))
              let r0 := z B₂ * (u₀ y₀ - c)
              let r1 := z T₂ * (u₀ y₁ - c)
              have hm00_nn : 0 ≤ m00 := mul_nonneg (hz.1 B₀) (div_nonneg (mul_nonneg hpx0.le hqy0.le) hd00.le)
              have hm10_nn : 0 ≤ m10 := mul_nonneg (hz.1 B₁) (div_nonneg (mul_nonneg hpx1.le hqy0.le) hd10.le)
              have hr0_nn : 0 ≤ r0 := mul_nonneg (hz.1 B₂) hqy0.le
              have hr1_nn : 0 ≤ r1 := mul_nonneg (hz.1 T₂) hqy1.le
              have hP0_v : (ι_carr z) x₀ * (c - u₀ x₀) = m00 := by rw [hwx0]; dsimp only [m00]; ring
              have hP1_v : (ι_carr z) x₁ * (c - u₀ x₁) = m10 := by rw [hwx1]; dsimp only [m10]; ring
              have hX0_v : (ι_carr z) y₀ * (u₀ y₀ - c) = m00 + m10 + r0 := by rw [hwy0]; dsimp only [m00, m10, r0]; ring
              have hX1_v : (ι_carr z) y₁ * (u₀ y₁ - c) = r1 := by rw [hwy1]
              obtain ⟨hov0, hov1, hov2, hov3, hov4, hov5⟩ := hOv22_L1 m00 m10 r0 r1 hm00_nn hm10_nn hr0_nn hr1_nn
              ext i
              by_cases hi : i ∈ Vp
              · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with hi | hi | hi | hi | hi | hi <;> subst i
                · rw [hSigma_cut _ _ _ _ hB₀, hPlt0, hPle0, hQl0, hQle0, hP0_v, hX0_v, hov0]
                  exact hCancelCut _ _ _ _ hp0_ne hq0_ne hd00_ne
                · rw [hSigma_cut _ _ _ _ hB₁, hPlt1, hPle1, hQl0, hQle0, hP0_v, hP1_v, hX0_v, hov1]
                  exact hCancelCut _ _ _ _ hp1_ne hq0_ne hd10_ne
                · rw [hSigma_orig _ _ _ hB₂, hQl0, hQle0, hSn, hP0_v, hP1_v, hX0_v, hov2]
                  exact hCancelOrig _ _ hq0_ne
                · have hz0 : z T₀ = 0 := hz.2.2 T₀ (by
                    simp [zhTetFinset, hne_B0T0.symm, hne_B1T0.symm,
                      hCutDisjOrig _ _ _ _ hT₀ hB₂, hCutDisjOrig _ _ _ _ hT₀ hT₂])
                  rw [hz0, hSigma_cut _ _ _ _ hT₀, hPlt0, hPle0, hQl1, hQle1, hP0_v, hX0_v, hX1_v, hov3, mul_zero]
                · have hz0 : z T₁ = 0 := hz.2.2 T₁ (by
                    simp [zhTetFinset, hne_B0T1.symm, hne_B1T1.symm,
                      hCutDisjOrig _ _ _ _ hT₁ hB₂, hCutDisjOrig _ _ _ _ hT₁ hT₂])
                  rw [hz0, hSigma_cut _ _ _ _ hT₁, hPlt1, hPle1, hQl1, hQle1, hP0_v, hP1_v, hX0_v, hX1_v, hov4, mul_zero]
                · rw [hSigma_orig _ _ _ hT₂, hQl1, hQle1, hSn, hP0_v, hP1_v, hX0_v, hX1_v, hov5]
                  exact hCancelOrig _ _ hq1_ne
              · exact hOut i hi
            · 
              rw [hOrientFinset] at hz
              have hI := hIota4 B₀ B₁ T₂ T₁ z hne_B0B1 (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                hne_B0T1 (hCutDisjOrig _ _ _ _ hB₁ hT₂) hne_B1T1
                (hCutDisjOrig _ _ _ _ hT₁ hT₂).symm hz.2.2
              rw [hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hB₁, hOrigCarrier _ _ hT₂,
                hCutCarrier _ _ _ hT₁] at hI
              have hwx0 : (ι_carr z) x₀ = z B₀ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)) := by
                have := congrFun hI x₀; simpa [Pi.single_apply, hne_x01, hne_x0y0, hne_x0y1] using this
              have hwx1 : (ι_carr z) x₁ = z B₁ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₁)) +
                  z T₁ * ((u₀ y₁ - c) / (u₀ y₁ - u₀ x₁)) := by
                have := congrFun hI x₁; simpa [Pi.single_apply, hne_x01.symm, hne_x1y0, hne_x1y1] using this
              have hwy0 : (ι_carr z) y₀ = z B₀ * ((c - u₀ x₀) / (u₀ y₀ - u₀ x₀)) +
                  z B₁ * ((c - u₀ x₁) / (u₀ y₀ - u₀ x₁)) := by
                have := congrFun hI y₀; simpa [Pi.single_apply, hne_x0y0.symm, hne_x1y0.symm, hne_y01] using this
              have hwy1 : (ι_carr z) y₁ = z T₁ * ((c - u₀ x₁) / (u₀ y₁ - u₀ x₁)) + z T₂ := by
                have htmp : (ι_carr z) y₁ = z T₂ + z T₁ * ((c - u₀ x₁) / (u₀ y₁ - u₀ x₁)) := by
                  have := congrFun hI y₁; simpa [Pi.single_apply, hne_x0y1.symm, hne_x1y1.symm, hne_y01.symm] using this
                linarith only [htmp]
              let m00 := z B₀ * ((c - u₀ x₀) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀))
              let m10 := z B₁ * ((c - u₀ x₁) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₁))
              let m11 := z T₁ * ((c - u₀ x₁) * (u₀ y₁ - c) / (u₀ y₁ - u₀ x₁))
              let r1 := z T₂ * (u₀ y₁ - c)
              have hm00_nn : 0 ≤ m00 := mul_nonneg (hz.1 B₀) (div_nonneg (mul_nonneg hpx0.le hqy0.le) hd00.le)
              have hm10_nn : 0 ≤ m10 := mul_nonneg (hz.1 B₁) (div_nonneg (mul_nonneg hpx1.le hqy0.le) hd10.le)
              have hm11_nn : 0 ≤ m11 := mul_nonneg (hz.1 T₁) (div_nonneg (mul_nonneg hpx1.le hqy1.le) hd11.le)
              have hr1_nn : 0 ≤ r1 := mul_nonneg (hz.1 T₂) hqy1.le
              have hP0_v : (ι_carr z) x₀ * (c - u₀ x₀) = m00 := by rw [hwx0]; dsimp only [m00]; ring
              have hP1_v : (ι_carr z) x₁ * (c - u₀ x₁) = m10 + m11 := by rw [hwx1]; dsimp only [m10, m11]; ring
              have hX0_v : (ι_carr z) y₀ * (u₀ y₀ - c) = m00 + m10 := by rw [hwy0]; dsimp only [m00, m10]; ring
              have hX1_v : (ι_carr z) y₁ * (u₀ y₁ - c) = m11 + r1 := by rw [hwy1]; dsimp only [m11, r1]; ring
              obtain ⟨hov0, hov1, hov2, hov3, hov4, hov5⟩ := hOv22_L2 m00 m10 m11 r1 hm00_nn hm10_nn hm11_nn hr1_nn
              ext i
              by_cases hi : i ∈ Vp
              · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with hi | hi | hi | hi | hi | hi <;> subst i
                · rw [hSigma_cut _ _ _ _ hB₀, hPlt0, hPle0, hQl0, hQle0, hP0_v, hX0_v, hov0]
                  exact hCancelCut _ _ _ _ hp0_ne hq0_ne hd00_ne
                · rw [hSigma_cut _ _ _ _ hB₁, hPlt1, hPle1, hQl0, hQle0, hP0_v, hP1_v, hX0_v, hov1]
                  exact hCancelCut _ _ _ _ hp1_ne hq0_ne hd10_ne
                · have hz0 : z B₂ = 0 := hz.2.2 B₂ (by
                    simp [zhTetFinset, (hCutDisjOrig _ _ _ _ hB₀ hB₂).symm,
                      (hCutDisjOrig _ _ _ _ hB₁ hB₂).symm, hne_B2T2, (hCutDisjOrig _ _ _ _ hT₁ hB₂).symm])
                  rw [hz0, hSigma_orig _ _ _ hB₂, hQl0, hQle0, hSn, hP0_v, hP1_v, hX0_v, hov2, mul_zero]
                · have hz0 : z T₀ = 0 := hz.2.2 T₀ (by
                    simp [zhTetFinset, hne_B0T0.symm, hne_B1T0.symm,
                      hCutDisjOrig _ _ _ _ hT₀ hT₂, hne_T0T1])
                  rw [hz0, hSigma_cut _ _ _ _ hT₀, hPlt0, hPle0, hQl1, hQle1, hP0_v, hX0_v, hX1_v, hov3, mul_zero]
                · rw [hSigma_cut _ _ _ _ hT₁, hPlt1, hPle1, hQl1, hQle1, hP0_v, hP1_v, hX0_v, hX1_v, hov4]
                  exact hCancelCut _ _ _ _ hp1_ne hq1_ne hd11_ne
                · rw [hSigma_orig _ _ _ hT₂, hQl1, hQle1, hSn, hP0_v, hP1_v, hX0_v, hX1_v, hov5]
                  exact hCancelOrig _ _ hq1_ne
              · exact hOut i hi
            · 
              rw [hOrientFinset] at hz
              have hI := hIota4 B₀ T₀ T₁ T₂ z hne_B0T0 hne_B0T1 (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                hne_T0T1 (hCutDisjOrig _ _ _ _ hT₀ hT₂) (hCutDisjOrig _ _ _ _ hT₁ hT₂) hz.2.2
              rw [hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hT₀, hCutCarrier _ _ _ hT₁,
                hOrigCarrier _ _ hT₂] at hI
              have hwx0 : (ι_carr z) x₀ = z B₀ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)) +
                  z T₀ * ((u₀ y₁ - c) / (u₀ y₁ - u₀ x₀)) := by
                have := congrFun hI x₀; simpa [Pi.single_apply, hne_x01, hne_x0y0, hne_x0y1] using this
              have hwx1 : (ι_carr z) x₁ = z T₁ * ((u₀ y₁ - c) / (u₀ y₁ - u₀ x₁)) := by
                have := congrFun hI x₁; simpa [Pi.single_apply, hne_x01.symm, hne_x1y0, hne_x1y1] using this
              have hwy0 : (ι_carr z) y₀ = z B₀ * ((c - u₀ x₀) / (u₀ y₀ - u₀ x₀)) := by
                have := congrFun hI y₀; simpa [Pi.single_apply, hne_x0y0.symm, hne_x1y0.symm, hne_y01] using this
              have hwy1 : (ι_carr z) y₁ = z T₀ * ((c - u₀ x₀) / (u₀ y₁ - u₀ x₀)) +
                  z T₁ * ((c - u₀ x₁) / (u₀ y₁ - u₀ x₁)) + z T₂ := by
                have := congrFun hI y₁; simpa [Pi.single_apply, hne_x0y1.symm, hne_x1y1.symm, hne_y01.symm] using this
              let m00 := z B₀ * ((c - u₀ x₀) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀))
              let m01 := z T₀ * ((c - u₀ x₀) * (u₀ y₁ - c) / (u₀ y₁ - u₀ x₀))
              let m11 := z T₁ * ((c - u₀ x₁) * (u₀ y₁ - c) / (u₀ y₁ - u₀ x₁))
              let r1 := z T₂ * (u₀ y₁ - c)
              have hm00_nn : 0 ≤ m00 := mul_nonneg (hz.1 B₀) (div_nonneg (mul_nonneg hpx0.le hqy0.le) hd00.le)
              have hm01_nn : 0 ≤ m01 := mul_nonneg (hz.1 T₀) (div_nonneg (mul_nonneg hpx0.le hqy1.le) hd01.le)
              have hm11_nn : 0 ≤ m11 := mul_nonneg (hz.1 T₁) (div_nonneg (mul_nonneg hpx1.le hqy1.le) hd11.le)
              have hr1_nn : 0 ≤ r1 := mul_nonneg (hz.1 T₂) hqy1.le
              have hP0_v : (ι_carr z) x₀ * (c - u₀ x₀) = m00 + m01 := by rw [hwx0]; dsimp only [m00, m01]; ring
              have hP1_v : (ι_carr z) x₁ * (c - u₀ x₁) = m11 := by rw [hwx1]; dsimp only [m11]; ring
              have hX0_v : (ι_carr z) y₀ * (u₀ y₀ - c) = m00 := by rw [hwy0]; dsimp only [m00]; ring
              have hX1_v : (ι_carr z) y₁ * (u₀ y₁ - c) = m01 + m11 + r1 := by rw [hwy1]; dsimp only [m01, m11, r1]; ring
              obtain ⟨hov0, hov1, hov2, hov3, hov4, hov5⟩ := hOv22_L3 m00 m01 m11 r1 hm00_nn hm01_nn hm11_nn hr1_nn
              ext i
              by_cases hi : i ∈ Vp
              · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with hi | hi | hi | hi | hi | hi <;> subst i
                · rw [hSigma_cut _ _ _ _ hB₀, hPlt0, hPle0, hQl0, hQle0, hP0_v, hX0_v, hov0]
                  exact hCancelCut _ _ _ _ hp0_ne hq0_ne hd00_ne
                · have hz0 : z B₁ = 0 := hz.2.2 B₁ (by
                    simp [zhTetFinset, hne_B0B1.symm, hne_B1T0, hne_B1T1, hCutDisjOrig _ _ _ _ hB₁ hT₂])
                  rw [hz0, hSigma_cut _ _ _ _ hB₁, hPlt1, hPle1, hQl0, hQle0, hP0_v, hP1_v, hX0_v, hov1, mul_zero]
                · have hz0 : z B₂ = 0 := hz.2.2 B₂ (by
                    simp [zhTetFinset, (hCutDisjOrig _ _ _ _ hB₀ hB₂).symm,
                      (hCutDisjOrig _ _ _ _ hT₀ hB₂).symm, (hCutDisjOrig _ _ _ _ hT₁ hB₂).symm, hne_B2T2])
                  rw [hz0, hSigma_orig _ _ _ hB₂, hQl0, hQle0, hSn, hP0_v, hP1_v, hX0_v, hov2, mul_zero]
                · rw [hSigma_cut _ _ _ _ hT₀, hPlt0, hPle0, hQl1, hQle1, hP0_v, hX0_v, hX1_v, hov3]
                  exact hCancelCut _ _ _ _ hp0_ne hq1_ne hd01_ne
                · rw [hSigma_cut _ _ _ _ hT₁, hPlt1, hPle1, hQl1, hQle1, hP0_v, hP1_v, hX0_v, hX1_v, hov4]
                  exact hCancelCut _ _ _ _ hp1_ne hq1_ne hd11_ne
                · rw [hSigma_orig _ _ _ hT₂, hQl1, hQle1, hSn, hP0_v, hP1_v, hX0_v, hX1_v, hov5]
                  exact hCancelOrig _ _ hq1_ne
              · exact hOut i hi
          · 
            intro w hw hcle
            obtain ⟨hPlt0, hPle0, hPlt1, hPle1, hSn, hSp, hQl0, hQle0, hQl1, hQle1⟩ := hEval22 w hw.2.2
            have hDiff := hUplDiff w hw.2.1
            let P0 := w x₀ * (c - u₀ x₀)
            let P1 := w x₁ * (c - u₀ x₁)
            let X0 := w y₀ * (u₀ y₀ - c)
            let X1 := w y₁ * (u₀ y₁ - c)
            have hP0_nn : 0 ≤ P0 := mul_nonneg (hw.1 x₀) hpx0.le
            have hP1_nn : 0 ≤ P1 := mul_nonneg (hw.1 x₁) hpx1.le
            have hX0_nn : 0 ≤ X0 := mul_nonneg (hw.1 y₀) hqy0.le
            have hX1_nn : 0 ≤ X1 := mul_nonneg (hw.1 y₁) hqy1.le
            have hP_le_X : P0 + P1 ≤ X0 + X1 := by
              rw [hSn, hSp] at hDiff; dsimp only [P0, P1, X0, X1]; linarith only [hcle, hDiff]
            have hOutVp := hSigmaOutVp s Vp w hw.2.2 hVpCover
            rcases le_total X0 P0 with hcase1 | hcase1
            · 
              obtain ⟨hovz1, hovz2, hovB0, hovT0, hovT1, hovT2⟩ :=
                hOv22_S1 P0 P1 X0 X1 hP0_nn hP1_nn hX0_nn hX1_nn hP_le_X hcase1
              refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, ?_, ?_⟩
              · rw [hEmitEq]; simp [kstPrism3]
              · have hz_B1 : σ_inv w B₁ = 0 := by
                  rw [hSigma_cut _ _ _ _ hB₁, hPlt1, hPle1, hQl0, hQle0]
                  change _ * max 0 (min (P0 + P1) X0 - max P0 0) = 0
                  rw [hovz1, mul_zero]
                have hz_B2 : σ_inv w B₂ = 0 := by
                  rw [hSigma_orig _ _ _ hB₂, hQl0, hQle0, hSn]
                  change _ * max 0 (X0 - max 0 (P0 + P1)) = 0
                  rw [hovz2, mul_zero]
                have hz_supp : ∀ i, i ∉ ({B₀, T₀, T₁, T₂} : Finset (Fin (kstNumVerts K_raw u₀ c))) → σ_inv w i = 0 := by
                  intro i hi
                  by_cases hvp : i ∈ Vp
                  · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hvp
                    rcases hvp with hvp | hvp | hvp | hvp | hvp | hvp <;> subst i
                    · exact False.elim (hi (by simp))
                    · exact hz_B1
                    · exact hz_B2
                    · exact False.elim (hi (by simp))
                    · exact False.elim (hi (by simp))
                    · exact False.elim (hi (by simp))
                  · exact hOutVp i hvp
                have hIota_eq : ι_carr (σ_inv w) = w := by
                  rw [hIota4 B₀ T₀ T₁ T₂ (σ_inv w) hne_B0T0 hne_B0T1 (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                    hne_T0T1 (hCutDisjOrig _ _ _ _ hT₀ hT₂) (hCutDisjOrig _ _ _ _ hT₁ hT₂) hz_supp,
                    hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hT₀, hCutCarrier _ _ _ hT₁, hOrigCarrier _ _ hT₂,
                    hSigma_cut _ _ _ _ hB₀, hSigma_cut _ _ _ _ hT₀, hSigma_cut _ _ _ _ hT₁, hSigma_orig _ _ _ hT₂,
                    hPlt0, hPle0, hPlt1, hPle1, hSn, hQl0, hQle0, hQl1, hQle1]
                  change (_ * max 0 (min P0 X0 - max 0 0)) • _ +
                    (_ * max 0 (min P0 (X0 + X1) - max 0 X0)) • _ +
                    (_ * max 0 (min (P0 + P1) (X0 + X1) - max P0 X0)) • _ +
                    (_ * max 0 (X0 + X1 - max X0 (P0 + P1))) • _ = w
                  rw [hovB0, hovT0, hovT1, hovT2]
                  ext u
                  by_cases hu : u ∈ s
                  · rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl | rfl
                    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                        ↓reduceIte, hne_x01, hne_x0y0, hne_x0y1]; dsimp only [P0, X0]; field_simp; ring
                    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                        ↓reduceIte, hne_x01.symm, hne_x1y0, hne_x1y1]; dsimp only [P1]; field_simp; ring
                    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                        ↓reduceIte, hne_x0y0.symm, hne_x1y0.symm, hne_y01]; dsimp only [X0]; field_simp; ring
                    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                        ↓reduceIte, hne_x0y1.symm, hne_x1y1.symm, hne_y01.symm]; dsimp only [P0, P1, X0, X1]; field_simp; ring
                  · rw [hw.2.2 u hu]
                    rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                    rcases hu with ⟨hux0, hux1, huy0, huy1⟩
                    simp [hux0, hux1, huy0, huy1]
                refine ⟨⟨hSigma_nn w, ?_, ?_⟩, hIota_eq⟩
                · rw [← hIotaSum, hIota_eq, hw.2.1]
                · rw [hOrientFinset]; exact hz_supp
            · rcases le_total X0 (P0 + P1) with hcase2 | hcase2
              · 
                obtain ⟨hovz1, hovz2, hovB0, hovB1, hovT2, hovT1⟩ :=
                  hOv22_S2 P0 P1 X0 X1 hP0_nn hP1_nn hX0_nn hX1_nn hP_le_X hcase1 hcase2
                refine ⟨kstOrientFix (B₀, B₁, T₂, T₁) posPar, ?_, ?_⟩
                · rw [hEmitEq]; simp [kstPrism3]
                · have hz_B2 : σ_inv w B₂ = 0 := by
                    rw [hSigma_orig _ _ _ hB₂, hQl0, hQle0, hSn]
                    change _ * max 0 (X0 - max 0 (P0 + P1)) = 0
                    rw [hovz1, mul_zero]
                  have hz_T0 : σ_inv w T₀ = 0 := by
                    rw [hSigma_cut _ _ _ _ hT₀, hPlt0, hPle0, hQl1, hQle1]
                    change _ * max 0 (min P0 (X0 + X1) - max 0 X0) = 0
                    rw [hovz2, mul_zero]
                  have hz_supp : ∀ i, i ∉ ({B₀, B₁, T₂, T₁} : Finset (Fin (kstNumVerts K_raw u₀ c))) → σ_inv w i = 0 := by
                    intro i hi
                    by_cases hvp : i ∈ Vp
                    · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hvp
                      rcases hvp with hvp | hvp | hvp | hvp | hvp | hvp <;> subst i
                      · exact False.elim (hi (by simp))
                      · exact False.elim (hi (by simp))
                      · exact hz_B2
                      · exact hz_T0
                      · exact False.elim (hi (by simp))
                      · exact False.elim (hi (by simp))
                    · exact hOutVp i hvp
                  have hIota_eq : ι_carr (σ_inv w) = w := by
                    rw [hIota4 B₀ B₁ T₂ T₁ (σ_inv w) hne_B0B1 (hCutDisjOrig _ _ _ _ hB₀ hT₂)
                      hne_B0T1 (hCutDisjOrig _ _ _ _ hB₁ hT₂) hne_B1T1
                      (hCutDisjOrig _ _ _ _ hT₁ hT₂).symm hz_supp,
                      hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hB₁, hOrigCarrier _ _ hT₂, hCutCarrier _ _ _ hT₁,
                      hSigma_cut _ _ _ _ hB₀, hSigma_cut _ _ _ _ hB₁, hSigma_orig _ _ _ hT₂, hSigma_cut _ _ _ _ hT₁,
                      hPlt0, hPle0, hPlt1, hPle1, hSn, hQl0, hQle0, hQl1, hQle1]
                    change (_ * max 0 (min P0 X0 - max 0 0)) • _ +
                      (_ * max 0 (min (P0 + P1) X0 - max P0 0)) • _ +
                      (_ * max 0 (X0 + X1 - max X0 (P0 + P1))) • _ +
                      (_ * max 0 (min (P0 + P1) (X0 + X1) - max P0 X0)) • _ = w
                    rw [hovB0, hovB1, hovT2, hovT1]
                    ext u
                    by_cases hu : u ∈ s
                    · rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl | rfl
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x01, hne_x0y0, hne_x0y1]; dsimp only [P0]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x01.symm, hne_x1y0, hne_x1y1]; dsimp only [P0, P1, X0]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y0.symm, hne_x1y0.symm, hne_y01]; dsimp only [P0, X0]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y1.symm, hne_x1y1.symm, hne_y01.symm]; dsimp only [P0, P1, X0, X1]; field_simp; ring
                    · rw [hw.2.2 u hu]
                      rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                      rcases hu with ⟨hux0, hux1, huy0, huy1⟩
                      simp [hux0, hux1, huy0, huy1]
                  refine ⟨⟨hSigma_nn w, ?_, ?_⟩, hIota_eq⟩
                  · rw [← hIotaSum, hIota_eq, hw.2.1]
                  · rw [hOrientFinset]; exact hz_supp
              · 
                obtain ⟨hovz1, hovz2, hovB0, hovB1, hovB2, hovT2⟩ :=
                  hOv22_S3 P0 P1 X0 X1 hP0_nn hP1_nn hX0_nn hX1_nn hP_le_X hcase1 hcase2
                refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, ?_, ?_⟩
                · rw [hEmitEq]; simp [kstPrism3]
                · have hz_T0 : σ_inv w T₀ = 0 := by
                    rw [hSigma_cut _ _ _ _ hT₀, hPlt0, hPle0, hQl1, hQle1]
                    change _ * max 0 (min P0 (X0 + X1) - max 0 X0) = 0
                    rw [hovz1, mul_zero]
                  have hz_T1 : σ_inv w T₁ = 0 := by
                    rw [hSigma_cut _ _ _ _ hT₁, hPlt1, hPle1, hQl1, hQle1]
                    change _ * max 0 (min (P0 + P1) (X0 + X1) - max P0 X0) = 0
                    rw [hovz2, mul_zero]
                  have hz_supp : ∀ i, i ∉ ({B₀, B₁, B₂, T₂} : Finset (Fin (kstNumVerts K_raw u₀ c))) → σ_inv w i = 0 := by
                    intro i hi
                    by_cases hvp : i ∈ Vp
                    · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hvp
                      rcases hvp with hvp | hvp | hvp | hvp | hvp | hvp <;> subst i
                      · exact False.elim (hi (by simp))
                      · exact False.elim (hi (by simp))
                      · exact False.elim (hi (by simp))
                      · exact hz_T0
                      · exact hz_T1
                      · exact False.elim (hi (by simp))
                    · exact hOutVp i hvp
                  have hIota_eq : ι_carr (σ_inv w) = w := by
                    rw [hIota4 B₀ B₁ B₂ T₂ (σ_inv w) hne_B0B1 (hCutDisjOrig _ _ _ _ hB₀ hB₂)
                      (hCutDisjOrig _ _ _ _ hB₀ hT₂) (hCutDisjOrig _ _ _ _ hB₁ hB₂)
                      (hCutDisjOrig _ _ _ _ hB₁ hT₂) hne_B2T2 hz_supp,
                      hCutCarrier _ _ _ hB₀, hCutCarrier _ _ _ hB₁, hOrigCarrier _ _ hB₂, hOrigCarrier _ _ hT₂,
                      hSigma_cut _ _ _ _ hB₀, hSigma_cut _ _ _ _ hB₁, hSigma_orig _ _ _ hB₂, hSigma_orig _ _ _ hT₂,
                      hPlt0, hPle0, hPlt1, hPle1, hSn, hQl0, hQle0, hQl1, hQle1]
                    change (_ * max 0 (min P0 X0 - max 0 0)) • _ +
                      (_ * max 0 (min (P0 + P1) X0 - max P0 0)) • _ +
                      (_ * max 0 (X0 - max 0 (P0 + P1))) • _ +
                      (_ * max 0 (X0 + X1 - max X0 (P0 + P1))) • _ = w
                    rw [hovB0, hovB1, hovB2, hovT2]
                    ext u
                    by_cases hu : u ∈ s
                    · rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl | rfl
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x01, hne_x0y0, hne_x0y1]; dsimp only [P0]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x01.symm, hne_x1y0, hne_x1y1]; dsimp only [P1]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y0.symm, hne_x1y0.symm, hne_y01]; dsimp only [P0, P1, X0]; field_simp; ring
                      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                          ↓reduceIte, hne_x0y1.symm, hne_x1y1.symm, hne_y01.symm]; dsimp only [X1]; field_simp; ring
                    · rw [hw.2.2 u hu]
                      rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                      rcases hu with ⟨hux0, hux1, huy0, huy1⟩
                      simp [hux0, hux1, huy0, huy1]
                  refine ⟨⟨hSigma_nn w, ?_, ?_⟩, hIota_eq⟩
                  · rw [← hIotaSum, hIota_eq, hw.2.1]
                  · rw [hOrientFinset]; exact hz_supp
          · 
            intro L_raw hDetT τ hτ
            let P_fn : Fin K_raw.n → R3 := fun u => L_raw (Pi.single u 1)
            have hAbs := hDetPermRaw P_fn T.1 T.2.1 T.2.2.1 T.2.2.2 x₀ x₁ y₀ y₁
              hs_eq hne_x01 hne_x0y0 hne_x0y1 hne_x1y0 hne_x1y1 hne_y01
            have hΔ₀_ne : det4 (P_fn x₀) (P_fn x₁) (P_fn y₀) (P_fn y₁) ≠ 0 := by
              rw [← abs_ne_zero, ← hAbs, abs_ne_zero]; exact hDetT
            let s00 := (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)
            let s10 := (u₀ y₀ - c) / (u₀ y₀ - u₀ x₁)
            let s01 := (u₀ y₁ - c) / (u₀ y₁ - u₀ x₀)
            let s11 := (u₀ y₁ - c) / (u₀ y₁ - u₀ x₁)
            have hs00_ne : s00 ≠ 0 := ne_of_gt (div_pos hqy0 hd00)
            have hs10_ne : s10 ≠ 0 := ne_of_gt (div_pos hqy0 hd10)
            have hs01_ne : s01 ≠ 0 := ne_of_gt (div_pos hqy1 hd01)
            have hs11_ne : s11 ≠ 0 := ne_of_gt (div_pos hqy1 hd11)
            have h1s00_ne : 1 - s00 ≠ 0 := by
              have : 1 - s00 = (c - u₀ x₀) / (u₀ y₀ - u₀ x₀) := by
                dsimp only [s00]; field_simp; ring
              rw [this]; exact ne_of_gt (div_pos hpx0 hd00)
            have h1s10_ne : 1 - s10 ≠ 0 := by
              have : 1 - s10 = (c - u₀ x₁) / (u₀ y₀ - u₀ x₁) := by
                dsimp only [s10]; field_simp; ring
              rw [this]; exact ne_of_gt (div_pos hpx1 hd10)
            have hPB0 : (L_raw.comp ι_carr) (Pi.single B₀ 1) = s00 • P_fn x₀ + (1 - s00) • P_fn y₀ := by
              rw [hCompSingle, hCutCarrier _ _ _ hB₀, map_add, map_smul, map_smul]
              congr 2; dsimp only [s00]; field_simp; ring
            have hPB1 : (L_raw.comp ι_carr) (Pi.single B₁ 1) = s10 • P_fn x₁ + (1 - s10) • P_fn y₀ := by
              rw [hCompSingle, hCutCarrier _ _ _ hB₁, map_add, map_smul, map_smul]
              congr 2; dsimp only [s10]; field_simp; ring
            have hPB2 : (L_raw.comp ι_carr) (Pi.single B₂ 1) = P_fn y₀ := by
              rw [hCompSingle, hOrigCarrier _ _ hB₂]
            have hPT0 : (L_raw.comp ι_carr) (Pi.single T₀ 1) = s01 • P_fn x₀ + (1 - s01) • P_fn y₁ := by
              rw [hCompSingle, hCutCarrier _ _ _ hT₀, map_add, map_smul, map_smul]
              congr 2; dsimp only [s01]; field_simp; ring
            have hPT1 : (L_raw.comp ι_carr) (Pi.single T₁ 1) = s11 • P_fn x₁ + (1 - s11) • P_fn y₁ := by
              rw [hCompSingle, hCutCarrier _ _ _ hT₁, map_add, map_smul, map_smul]
              congr 2; dsimp only [s11]; field_simp; ring
            have hPT2 : (L_raw.comp ι_carr) (Pi.single T₂ 1) = P_fn y₁ := by
              rw [hCompSingle, hOrigCarrier _ _ hT₂]
            obtain ⟨hD1, hD2, hD3⟩ := hDet22_Poly (P_fn x₀) (P_fn x₁) (P_fn y₀) (P_fn y₁) s00 s10 s01 s11
            rw [hEmitEq] at hτ
            simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
            rcases hτ with rfl | rfl | rfl
            · apply hOrientDetNe
              dsimp only [pkstTetDetL]; rw [hPB0, hPB1, hPB2, hPT2, hD1]
              exact mul_ne_zero (mul_ne_zero hs00_ne hs10_ne) hΔ₀_ne
            · apply hOrientDetNe
              dsimp only [pkstTetDetL]; rw [hPB0, hPB1, hPT2, hPT1, hD2]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs00_ne h1s10_ne) hs11_ne) hΔ₀_ne
            · apply hOrientDetNe
              dsimp only [pkstTetDetL]; rw [hPB0, hPT0, hPT1, hPT2, hD3]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1s00_ne hs01_ne) hs11_ne) hΔ₀_ne
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4; omega
      · 
        rcases Bp_eq : Bp with _ | ⟨y₀, _ | ⟨y₁, Bp_tl⟩⟩
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4
        · 
          have hx_ord : x₀ < x₁ ∧ x₁ < x₂ ∧ x₀ < x₂ := by
            rw [A_eq] at hPA
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hPA
            exact ⟨hPA.1.1, hPA.2.1, hPA.1.2⟩
          rcases hx_ord with ⟨hx01, hx12, hx02⟩
          obtain ⟨hx₀_s, hx₀_lt⟩ := (hA_iff x₀).mp (by rw [A_eq]; simp)
          obtain ⟨hx₁_s, hx₁_lt⟩ := (hA_iff x₁).mp (by rw [A_eq]; simp)
          obtain ⟨hx₂_s, hx₂_lt⟩ := (hA_iff x₂).mp (by rw [A_eq]; simp)
          obtain ⟨hy₀_s, hy₀_gt⟩ := (hBp_iff y₀).mp (by rw [Bp_eq]; simp)
          have hs_eq : s = {x₀, x₁, x₂, y₀} := by
            ext u
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hu
              rcases lt_or_gt_of_ne (hc_reg u) with hlt | hgt
              · have hm : u ∈ A := (hA_iff u).mpr ⟨hu, hlt⟩
                rw [A_eq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;> simp
              · have hm : u ∈ Bp := (hBp_iff u).mpr ⟨hu, hgt⟩
                rw [Bp_eq] at hm; simp only [List.mem_singleton] at hm; exact Or.inr (Or.inr (Or.inr hm))
            · rintro (rfl | rfl | rfl | rfl) <;> assumption
          have hne_x01 : x₀ ≠ x₁ := ne_of_lt hx01
          have hne_x02 : x₀ ≠ x₂ := ne_of_lt hx02
          have hne_x12 : x₁ ≠ x₂ := ne_of_lt hx12
          have hne_x0y0 : x₀ ≠ y₀ := by intro h; subst h; linarith
          have hne_x1y0 : x₁ ≠ y₀ := by intro h; subst h; linarith
          have hne_x2y0 : x₂ ≠ y₀ := by intro h; subst h; linarith
          obtain ⟨e₀, he₀⟩ := hCutMem x₀ y₀ hx₀_lt hy₀_gt ⟨T, hT, hx₀_s, hy₀_s⟩
          obtain ⟨e₁, he₁⟩ := hCutMem x₁ y₀ hx₁_lt hy₀_gt ⟨T, hT, hx₁_s, hy₀_s⟩
          obtain ⟨e₂, he₂⟩ := hCutMem x₂ y₀ hx₂_lt hy₀_gt ⟨T, hT, hx₂_s, hy₀_s⟩
          obtain ⟨zb, hzb⟩ := hOrigMem y₀ hy₀_gt
          let posPar := decide (kstInvCount4 T.1.val T.2.1.val T.2.2.1.val T.2.2.2.val % 2 =
            kstInvCount4 x₀.val x₁.val x₂.val y₀.val % 2)
          have hEmitEq : kstEmitTets K_raw u₀ c T = [kstOrientFix (e₀, e₁, e₂, zb) posPar] := by
            unfold kstEmitTets
            dsimp only
            rw [show (List.finRange K_raw.n).filter
                  (fun v => @decide (v ∈ zhTetFinset T ∧ u₀ v < c) (Classical.propDecidable _)) = A from rfl,
                show (List.finRange K_raw.n).filter
                  (fun v => @decide (v ∈ zhTetFinset T ∧ c < u₀ v) (Classical.propDecidable _)) = Bp from rfl,
                A_eq, Bp_eq]
            dsimp only
            rw [he₀, he₁, he₂, hzb]
          have hne_e01 : e₀ ≠ e₁ := fun h => hne_x01 (Prod.mk.inj (hCutInj _ _ _ he₀ (h ▸ he₁))).1
          have hne_e02 : e₀ ≠ e₂ := fun h => hne_x02 (Prod.mk.inj (hCutInj _ _ _ he₀ (h ▸ he₂))).1
          have hne_e12 : e₁ ≠ e₂ := fun h => hne_x12 (Prod.mk.inj (hCutInj _ _ _ he₁ (h ▸ he₂))).1
          let Vp : Finset (Fin (kstNumVerts K_raw u₀ c)) := {e₀, e₁, e₂, zb}
          have hVpCover : ∀ i : Fin (kstNumVerts K_raw u₀ c),
              ((∃ hi : i.val < (kstCutEdges K_raw u₀ c).length,
                  ((kstCutEdges K_raw u₀ c)[i.val]'hi).1 ∈ s ∧
                  ((kstCutEdges K_raw u₀ c)[i.val]'hi).2 ∈ s) ∨
               (∃ hn : ¬ (i.val < (kstCutEdges K_raw u₀ c).length),
                ∃ hi : i.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length,
                  (kstOrigVerts K_raw u₀ c)[i.val - (kstCutEdges K_raw u₀ c).length]'hi ∈ s)) → i ∈ Vp := by
            intro i hcov
            rcases hcov with ⟨hi, h1, h2⟩ | ⟨hn, hi, hb⟩
            · let e_el := (kstCutEdges K_raw u₀ c)[i.val]'hi
              have he_in : e_el ∈ kstCutEdges K_raw u₀ c := List.getElem_mem hi
              unfold kstCutEdges at he_in; rw [List.mem_filter] at he_in
              have hdec : u₀ e_el.1 < c ∧ c < u₀ e_el.2 ∧
                  ∃ t ∈ K_raw.tets, e_el.1 ∈ zhTetFinset t ∧ e_el.2 ∈ zhTetFinset t := by
                simpa only [decide_eq_true_eq] using he_in.2
              rcases hdec with ⟨hu1, hu2, _⟩
              have hm1 : e_el.1 ∈ A := (hA_iff _).mpr ⟨h1, hu1⟩
              have hm2 : e_el.2 ∈ Bp := (hBp_iff _).mpr ⟨h2, hu2⟩
              rw [A_eq] at hm1; rw [Bp_eq] at hm2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
              have hget : kstCutIdx K_raw u₀ c e_el = some i := hCutIdxGet i hi
              rcases hm1 with h_x0 | h_x1 | h_x2
              · have heq : e_el = (x₀, y₀) := Prod.ext h_x0 hm2
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget he₀]; simp [Vp]
              · have heq : e_el = (x₁, y₀) := Prod.ext h_x1 hm2
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget he₁]; simp [Vp]
              · have heq : e_el = (x₂, y₀) := Prod.ext h_x2 hm2
                rw [heq] at hget; rw [hCutIdxUnique _ _ _ hget he₂]; simp [Vp]
            · let b_el := (kstOrigVerts K_raw u₀ c)[i.val - (kstCutEdges K_raw u₀ c).length]'hi
              have hb_in : b_el ∈ kstOrigVerts K_raw u₀ c := List.getElem_mem hi
              unfold kstOrigVerts at hb_in; rw [List.mem_filter] at hb_in
              have hgt : c < u₀ b_el := by simpa only [decide_eq_true_eq] using hb_in.2
              have hm : b_el ∈ Bp := (hBp_iff _).mpr ⟨hb, hgt⟩
              rw [Bp_eq] at hm; simp only [List.mem_singleton] at hm
              have hget : kstOrigIdx K_raw u₀ c b_el = some i := hOrigIdxGet i hn hi
              rw [hm] at hget; rw [hOrigIdxUnique _ _ _ hget hzb]; simp [Vp]
          have hEval31 : ∀ w : Fin K_raw.n → ℝ, (∀ u, u ∉ s → w u = 0) →
              P_lt w x₀ = 0 ∧
              P_le w x₀ = w x₀ * (c - u₀ x₀) ∧
              P_lt w x₁ = w x₀ * (c - u₀ x₀) ∧
              P_le w x₁ = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) ∧
              P_lt w x₂ = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) ∧
              P_le w x₂ = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) + w x₂ * (c - u₀ x₂) ∧
              S_neg w = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) + w x₂ * (c - u₀ x₂) ∧
              S_pos w = w y₀ * (u₀ y₀ - c) ∧
              Q_lt w y₀ = 0 ∧
              Q_le w y₀ = w y₀ * (u₀ y₀ - c) := by
            intro w hw0
            have hw0' : ∀ u, u ∉ ({x₀, x₁, x₂, y₀} : Finset (Fin K_raw.n)) → w u = 0 := by rwa [← hs_eq]
            have hny0 : ¬ (u₀ y₀ < c) := not_lt.mpr (le_of_lt hy₀_gt)
            have hnx0 : ¬ (c < u₀ x₀) := not_lt.mpr (le_of_lt hx₀_lt)
            have hnx1 : ¬ (c < u₀ x₁) := not_lt.mpr (le_of_lt hx₁_lt)
            have hnx2 : ¬ (c < u₀ x₂) := not_lt.mpr (le_of_lt hx₂_lt)
            have hPlt0 : P_lt w x₀ = 0 := by
              dsimp only [P_lt]
              rw [hSum4 x₀ x₁ x₂ y₀ w _ hne_x01 hne_x02 hne_x0y0 hne_x12 hne_x1y0 hne_x2y0 hw0']
              have hn10 : ¬ (x₁ < x₀) := not_lt.mpr (le_of_lt hx01)
              have hn20 : ¬ (x₂ < x₀) := not_lt.mpr (le_of_lt hx02)
              simp [hn10, hn20, hny0]
            have hPlt1 : P_lt w x₁ = w x₀ * (c - u₀ x₀) := by
              dsimp only [P_lt]
              rw [hSum4 x₀ x₁ x₂ y₀ w _ hne_x01 hne_x02 hne_x0y0 hne_x12 hne_x1y0 hne_x2y0 hw0']
              have hn21 : ¬ (x₂ < x₁) := not_lt.mpr (le_of_lt hx12)
              simp only [hx01, hx₀_lt, lt_irrefl, hn21, hny0, and_self, and_false, false_and, ↓reduceIte]
              ring
            have hPlt2 : P_lt w x₂ = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) := by
              dsimp only [P_lt]
              rw [hSum4 x₀ x₁ x₂ y₀ w _ hne_x01 hne_x02 hne_x0y0 hne_x12 hne_x1y0 hne_x2y0 hw0']
              simp only [hx02, hx12, hx₀_lt, hx₁_lt, lt_irrefl, hny0, and_self, and_false, false_and, ↓reduceIte]
              ring
            have hSn : S_neg w = w x₀ * (c - u₀ x₀) + w x₁ * (c - u₀ x₁) + w x₂ * (c - u₀ x₂) := by
              dsimp only [S_neg]
              rw [hSum4 x₀ x₁ x₂ y₀ w _ hne_x01 hne_x02 hne_x0y0 hne_x12 hne_x1y0 hne_x2y0 hw0']
              simp only [hx₀_lt, hx₁_lt, hx₂_lt, hny0, ↓reduceIte]; ring
            have hSp : S_pos w = w y₀ * (u₀ y₀ - c) := by
              dsimp only [S_pos]
              rw [hSum4 x₀ x₁ x₂ y₀ w _ hne_x01 hne_x02 hne_x0y0 hne_x12 hne_x1y0 hne_x2y0 hw0']
              simp only [hnx0, hnx1, hnx2, hy₀_gt, ↓reduceIte]; ring
            have hQ0 : Q_lt w y₀ = 0 := by
              dsimp only [Q_lt]
              rw [hSum4 x₀ x₁ x₂ y₀ w _ hne_x01 hne_x02 hne_x0y0 hne_x12 hne_x1y0 hne_x2y0 hw0']
              simp [hnx0, hnx1, hnx2]
            exact ⟨hPlt0, by dsimp only [P_le]; rw [hPlt0, zero_add],
              hPlt1, by dsimp only [P_le]; rw [hPlt1],
              hPlt2, by dsimp only [P_le]; rw [hPlt2],
              hSn, hSp, hQ0, by dsimp only [Q_le]; rw [hQ0, zero_add]⟩
          have hpx0 : 0 < c - u₀ x₀ := by linarith only [hx₀_lt]
          have hpx1 : 0 < c - u₀ x₁ := by linarith only [hx₁_lt]
          have hpx2 : 0 < c - u₀ x₂ := by linarith only [hx₂_lt]
          have hqy0 : 0 < u₀ y₀ - c := by linarith only [hy₀_gt]
          have hd0 : 0 < u₀ y₀ - u₀ x₀ := by linarith only [hx₀_lt, hy₀_gt]
          have hd1 : 0 < u₀ y₀ - u₀ x₁ := by linarith only [hx₁_lt, hy₀_gt]
          have hd2 : 0 < u₀ y₀ - u₀ x₂ := by linarith only [hx₂_lt, hy₀_gt]
          have hp0_ne := ne_of_gt hpx0; have hp1_ne := ne_of_gt hpx1; have hp2_ne := ne_of_gt hpx2
          have hq0_ne := ne_of_gt hqy0
          have hd0_ne := ne_of_gt hd0; have hd1_ne := ne_of_gt hd1; have hd2_ne := ne_of_gt hd2
          refine ⟨?_, ?_, ?_⟩
          · 
            intro τ hτ z hz
            rw [hEmitEq, List.mem_singleton] at hτ
            subst hτ
            rw [hOrientFinset] at hz
            have hw_s : ι_carr z ∈ zhSimplexCarrier K_raw.n s := by
              refine (hIotaCarrSimplex _ s ?_ z hz).1
              intro i hi
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with hi | hi | hi | hi <;> subst i
              · exact hCutSupp x₀ y₀ _ s he₀ hx₀_s hy₀_s
              · exact hCutSupp x₁ y₀ _ s he₁ hx₁_s hy₀_s
              · exact hCutSupp x₂ y₀ _ s he₂ hx₂_s hy₀_s
              · exact hOrigSupp y₀ _ s hzb hy₀_s
            obtain ⟨hPlt0, hPle0, hPlt1, hPle1, hPlt2, hPle2, hSn, _, hQl0, hQle0⟩ :=
              hEval31 (ι_carr z) hw_s.2.2
            have hI := hIota4 e₀ e₁ e₂ zb z hne_e01 hne_e02 (hCutDisjOrig _ _ _ _ he₀ hzb)
              hne_e12 (hCutDisjOrig _ _ _ _ he₁ hzb) (hCutDisjOrig _ _ _ _ he₂ hzb) hz.2.2
            rw [hCutCarrier _ _ _ he₀, hCutCarrier _ _ _ he₁, hCutCarrier _ _ _ he₂,
              hOrigCarrier _ _ hzb] at hI
            have hwx0 : (ι_carr z) x₀ = z e₀ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)) := by
              have := congrFun hI x₀; simpa [Pi.single_apply, hne_x01, hne_x02, hne_x0y0] using this
            have hwx1 : (ι_carr z) x₁ = z e₁ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₁)) := by
              have := congrFun hI x₁; simpa [Pi.single_apply, hne_x01.symm, hne_x12, hne_x1y0] using this
            have hwx2 : (ι_carr z) x₂ = z e₂ * ((u₀ y₀ - c) / (u₀ y₀ - u₀ x₂)) := by
              have := congrFun hI x₂; simpa [Pi.single_apply, hne_x02.symm, hne_x12.symm, hne_x2y0] using this
            have hwy0 : (ι_carr z) y₀ = z e₀ * ((c - u₀ x₀) / (u₀ y₀ - u₀ x₀)) +
                z e₁ * ((c - u₀ x₁) / (u₀ y₀ - u₀ x₁)) +
                z e₂ * ((c - u₀ x₂) / (u₀ y₀ - u₀ x₂)) + z zb := by
              have := congrFun hI y₀; simpa [Pi.single_apply, hne_x0y0.symm, hne_x1y0.symm, hne_x2y0.symm] using this
            let m0 := z e₀ * ((c - u₀ x₀) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀))
            let m1 := z e₁ * ((c - u₀ x₁) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₁))
            let m2 := z e₂ * ((c - u₀ x₂) * (u₀ y₀ - c) / (u₀ y₀ - u₀ x₂))
            let r0 := z zb * (u₀ y₀ - c)
            have hm0_nn : 0 ≤ m0 := mul_nonneg (hz.1 e₀) (div_nonneg (mul_nonneg hpx0.le hqy0.le) hd0.le)
            have hm1_nn : 0 ≤ m1 := mul_nonneg (hz.1 e₁) (div_nonneg (mul_nonneg hpx1.le hqy0.le) hd1.le)
            have hm2_nn : 0 ≤ m2 := mul_nonneg (hz.1 e₂) (div_nonneg (mul_nonneg hpx2.le hqy0.le) hd2.le)
            have hr0_nn : 0 ≤ r0 := mul_nonneg (hz.1 zb) hqy0.le
            have hP0_v : (ι_carr z) x₀ * (c - u₀ x₀) = m0 := by rw [hwx0]; dsimp only [m0]; ring
            have hP1_v : (ι_carr z) x₁ * (c - u₀ x₁) = m1 := by rw [hwx1]; dsimp only [m1]; ring
            have hP2_v : (ι_carr z) x₂ * (c - u₀ x₂) = m2 := by rw [hwx2]; dsimp only [m2]; ring
            have hX0_v : (ι_carr z) y₀ * (u₀ y₀ - c) = m0 + m1 + m2 + r0 := by
              rw [hwy0]; dsimp only [m0, m1, m2, r0]; ring
            obtain ⟨hov0, hov1, hov2, hov3⟩ := hOv31_L1 m0 m1 m2 r0 hm0_nn hm1_nn hm2_nn hr0_nn
            ext i
            by_cases hi : i ∈ Vp
            · simp only [Vp, Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with hi | hi | hi | hi <;> subst i
              · rw [hSigma_cut _ _ _ _ he₀, hPlt0, hPle0, hQl0, hQle0, hP0_v, hX0_v, hov0]
                exact hCancelCut _ _ _ _ hp0_ne hq0_ne hd0_ne
              · rw [hSigma_cut _ _ _ _ he₁, hPlt1, hPle1, hQl0, hQle0, hP0_v, hP1_v, hX0_v, hov1]
                exact hCancelCut _ _ _ _ hp1_ne hq0_ne hd1_ne
              · rw [hSigma_cut _ _ _ _ he₂, hPlt2, hPle2, hQl0, hQle0, hP0_v, hP1_v, hP2_v, hX0_v, hov2]
                exact hCancelCut _ _ _ _ hp2_ne hq0_ne hd2_ne
              · rw [hSigma_orig _ _ _ hzb, hQl0, hQle0, hSn, hP0_v, hP1_v, hP2_v, hX0_v, hov3]
                exact hCancelOrig _ _ hq0_ne
            · rw [hSigmaOutVp s Vp (ι_carr z) hw_s.2.2 hVpCover i hi, hz.2.2 i hi]
          · 
            intro w hw hcle
            obtain ⟨hPlt0, hPle0, hPlt1, hPle1, hPlt2, hPle2, hSn, hSp, hQl0, hQle0⟩ := hEval31 w hw.2.2
            have hDiff := hUplDiff w hw.2.1
            let P0 := w x₀ * (c - u₀ x₀)
            let P1 := w x₁ * (c - u₀ x₁)
            let P2 := w x₂ * (c - u₀ x₂)
            let X0 := w y₀ * (u₀ y₀ - c)
            have hP0_nn : 0 ≤ P0 := mul_nonneg (hw.1 x₀) hpx0.le
            have hP1_nn : 0 ≤ P1 := mul_nonneg (hw.1 x₁) hpx1.le
            have hP2_nn : 0 ≤ P2 := mul_nonneg (hw.1 x₂) hpx2.le
            have hX0_nn : 0 ≤ X0 := mul_nonneg (hw.1 y₀) hqy0.le
            have hP_le_X : P0 + P1 + P2 ≤ X0 := by
              rw [hSn, hSp] at hDiff; dsimp only [P0, P1, P2, X0]; linarith only [hcle, hDiff]
            obtain ⟨hove0, hove1, hove2, hovzb⟩ := hOv31_S1 P0 P1 P2 X0 hP0_nn hP1_nn hP2_nn hX0_nn hP_le_X
            have hz_supp : ∀ i, i ∉ ({e₀, e₁, e₂, zb} : Finset (Fin (kstNumVerts K_raw u₀ c))) → σ_inv w i = 0 :=
              hSigmaOutVp s Vp w hw.2.2 hVpCover
            have hIota_eq : ι_carr (σ_inv w) = w := by
              rw [hIota4 e₀ e₁ e₂ zb (σ_inv w) hne_e01 hne_e02 (hCutDisjOrig _ _ _ _ he₀ hzb)
                hne_e12 (hCutDisjOrig _ _ _ _ he₁ hzb) (hCutDisjOrig _ _ _ _ he₂ hzb) hz_supp,
                hCutCarrier _ _ _ he₀, hCutCarrier _ _ _ he₁, hCutCarrier _ _ _ he₂, hOrigCarrier _ _ hzb,
                hSigma_cut _ _ _ _ he₀, hSigma_cut _ _ _ _ he₁, hSigma_cut _ _ _ _ he₂, hSigma_orig _ _ _ hzb,
                hPlt0, hPle0, hPlt1, hPle1, hPlt2, hPle2, hSn, hQl0, hQle0]
              change (_ * max 0 (min P0 X0 - max 0 0)) • _ +
                (_ * max 0 (min (P0 + P1) X0 - max P0 0)) • _ +
                (_ * max 0 (min (P0 + P1 + P2) X0 - max (P0 + P1) 0)) • _ +
                (_ * max 0 (X0 - max 0 (P0 + P1 + P2))) • _ = w
              rw [hove0, hove1, hove2, hovzb]
              ext u
              by_cases hu : u ∈ s
              · rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl
                · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                    ↓reduceIte, hne_x01, hne_x02, hne_x0y0]; dsimp only [P0]; field_simp; ring
                · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                    ↓reduceIte, hne_x01.symm, hne_x12, hne_x1y0]; dsimp only [P1]; field_simp; ring
                · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                    ↓reduceIte, hne_x02.symm, hne_x12.symm, hne_x2y0]; dsimp only [P2]; field_simp; ring
                · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                    ↓reduceIte, hne_x0y0.symm, hne_x1y0.symm, hne_x2y0.symm]; dsimp only [P0, P1, P2, X0]; field_simp; ring
              · rw [hw.2.2 u hu]
                rw [hs_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                rcases hu with ⟨hux0, hux1, hux2, huy0⟩
                simp [hux0, hux1, hux2, huy0]
            refine ⟨kstOrientFix (e₀, e₁, e₂, zb) posPar, by rw [hEmitEq]; simp, ⟨hSigma_nn w, ?_, ?_⟩, hIota_eq⟩
            · rw [← hIotaSum, hIota_eq, hw.2.1]
            · rw [hOrientFinset]; exact hz_supp
          · 
            intro L_raw hDetT τ hτ
            rw [hEmitEq, List.mem_singleton] at hτ
            subst hτ
            apply hOrientDetNe
            let P_fn : Fin K_raw.n → R3 := fun u => L_raw (Pi.single u 1)
            have hAbs := hDetPermRaw P_fn T.1 T.2.1 T.2.2.1 T.2.2.2 x₀ x₁ x₂ y₀
              hs_eq hne_x01 hne_x02 hne_x0y0 hne_x12 hne_x1y0 hne_x2y0
            have hΔ₀_ne : det4 (P_fn x₀) (P_fn x₁) (P_fn x₂) (P_fn y₀) ≠ 0 := by
              rw [← abs_ne_zero, ← hAbs, abs_ne_zero]; exact hDetT
            let s0 := (u₀ y₀ - c) / (u₀ y₀ - u₀ x₀)
            let s1 := (u₀ y₀ - c) / (u₀ y₀ - u₀ x₁)
            let s2 := (u₀ y₀ - c) / (u₀ y₀ - u₀ x₂)
            have hs0_ne : s0 ≠ 0 := ne_of_gt (div_pos hqy0 hd0)
            have hs1_ne : s1 ≠ 0 := ne_of_gt (div_pos hqy0 hd1)
            have hs2_ne : s2 ≠ 0 := ne_of_gt (div_pos hqy0 hd2)
            have hPe0 : (L_raw.comp ι_carr) (Pi.single e₀ 1) = s0 • P_fn x₀ + (1 - s0) • P_fn y₀ := by
              rw [hCompSingle, hCutCarrier _ _ _ he₀, map_add, map_smul, map_smul]
              congr 2; dsimp only [s0]; field_simp; ring
            have hPe1 : (L_raw.comp ι_carr) (Pi.single e₁ 1) = s1 • P_fn x₁ + (1 - s1) • P_fn y₀ := by
              rw [hCompSingle, hCutCarrier _ _ _ he₁, map_add, map_smul, map_smul]
              congr 2; dsimp only [s1]; field_simp; ring
            have hPe2 : (L_raw.comp ι_carr) (Pi.single e₂ 1) = s2 • P_fn x₂ + (1 - s2) • P_fn y₀ := by
              rw [hCompSingle, hCutCarrier _ _ _ he₂, map_add, map_smul, map_smul]
              congr 2; dsimp only [s2]; field_simp; ring
            have hPzb : (L_raw.comp ι_carr) (Pi.single zb 1) = P_fn y₀ := by
              rw [hCompSingle, hOrigCarrier _ _ hzb]
            have hD := hDet31_Poly (P_fn x₀) (P_fn x₁) (P_fn x₂) (P_fn y₀) s0 s1 s2
            dsimp only [pkstTetDetL]; rw [hPe0, hPe1, hPe2, hPzb, hD]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0_ne hs1_ne) hs2_ne) hΔ₀_ne
        · rw [A_eq, Bp_eq] at hLen4; simp at hLen4; omega
      · rw [A_eq] at hLen4; simp at hLen4; omega

    
    refine ⟨a_star, b_star, ha_lt, hb_gt, hT₀_ex, hv_iota, hStarInc, ?_, ?_, ?_⟩
    · 
      rintro w₁ ⟨τ₁, hτ₁, hv₁, hw₁⟩ w₂ ⟨τ₂, hτ₂, hv₂, hw₂⟩ hEq
      obtain ⟨T₁, hT₁, hEmit₁, ha₁, hb₁, _⟩ := hStarInc τ₁ hτ₁ hv₁
      obtain ⟨T₂, hT₂, hEmit₂, ha₂, hb₂, _⟩ := hStarInc τ₂ hτ₂ hv₂
      have hL₁ := (hCutTetAll T₁ hT₁ ha₁ hb₁).1 τ₁ hEmit₁ w₁ hw₁
      have hL₂ := (hCutTetAll T₂ hT₂ ha₂ hb₂).1 τ₂ hEmit₂ w₂ hw₂
      change ι_carr w₁ = ι_carr w₂ at hEq
      rw [← hL₁, ← hL₂, hEq]
    · 
      intro L_raw T hT ha hb hDet τ hτ
      exact (hCutTetAll T hT ha hb).2.2 L_raw hDet τ hτ
    · 
      intro T hT ha hb w_raw hw_raw hc_le hMargin
      obtain ⟨τ, hτ_emit, hz_carr, hIota_eq⟩ := (hCutTetAll T hT ha hb).2.1 w_raw hw_raw hc_le
      have hτ_mem : τ ∈ K_raw.tets.flatMap (kstEmitTets K_raw u₀ c) :=
        List.mem_flatMap.mpr ⟨T, hT, hτ_emit⟩
      
      have hPlt_nn : 0 ≤ P_lt w_raw a_star := by
        dsimp only [P_lt]
        refine Finset.sum_nonneg fun u _ => mul_nonneg (hw_raw.1 u) ?_
        split_ifs with h
        · linarith only [h.2]
        · exact le_rfl
      have hQlt_nn : 0 ≤ Q_lt w_raw b_star := by
        dsimp only [Q_lt]
        refine Finset.sum_nonneg fun u _ => mul_nonneg (hw_raw.1 u) ?_
        split_ifs with h
        · linarith only [h.2]
        · exact le_rfl
      have hPlt_le : P_lt w_raw a_star ≤
          ∑ u ∈ (zhTetFinset T \ {a_star, b_star}), w_raw u * |u₀ u - c| := by
        dsimp only [P_lt]
        have hSub : zhTetFinset T \ {a_star, b_star} ⊆ Finset.univ := Finset.subset_univ _
        have hZero : ∀ u ∈ Finset.univ, u ∉ zhTetFinset T \ {a_star, b_star} →
            w_raw u * @ite ℝ (u < a_star ∧ u₀ u < c) (Classical.propDecidable _) (c - u₀ u) 0 = 0 := by
          intro u _ hu_not
          by_cases hu_T : u ∈ zhTetFinset T
          · have hab_eq : u = a_star ∨ u = b_star := by
              by_contra hne
              exact hu_not (Finset.mem_sdiff.mpr ⟨hu_T, by simp [hne]⟩)
            rcases hab_eq with hab_eq | hab_eq <;> subst u
            · simp
            · have hnb : ¬ (u₀ b_star < c) := not_lt.mpr (le_of_lt hb_gt)
              simp [hnb]
          · rw [hw_raw.2.2 u hu_T, zero_mul]
        rw [← Finset.sum_subset hSub hZero]
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs with h
        · rw [abs_of_neg (by linarith only [h.2])]; ring_nf; exact le_rfl
        · rw [mul_zero]; exact mul_nonneg (hw_raw.1 u) (abs_nonneg _)
      have hQlt_le : Q_lt w_raw b_star ≤
          ∑ u ∈ (zhTetFinset T \ {a_star, b_star}), w_raw u * |u₀ u - c| := by
        dsimp only [Q_lt]
        have hSub : zhTetFinset T \ {a_star, b_star} ⊆ Finset.univ := Finset.subset_univ _
        have hZero : ∀ u ∈ Finset.univ, u ∉ zhTetFinset T \ {a_star, b_star} →
            w_raw u * @ite ℝ (u < b_star ∧ c < u₀ u) (Classical.propDecidable _) (u₀ u - c) 0 = 0 := by
          intro u _ hu_not
          by_cases hu_T : u ∈ zhTetFinset T
          · have hab_eq : u = a_star ∨ u = b_star := by
              by_contra hne
              exact hu_not (Finset.mem_sdiff.mpr ⟨hu_T, by simp [hne]⟩)
            rcases hab_eq with hab_eq | hab_eq <;> subst u
            · have hna : ¬ (c < u₀ a_star) := not_lt.mpr (le_of_lt ha_lt)
              simp [hna]
            · simp
          · rw [hw_raw.2.2 u hu_T, zero_mul]
        rw [← Finset.sum_subset hSub hZero]
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs with h
        · rw [abs_of_pos (by linarith only [h.2])]
        · rw [mul_zero]; exact mul_nonneg (hw_raw.1 u) (abs_nonneg _)
      have hPle_ge : w_raw a_star * (c - u₀ a_star) ≤ P_le w_raw a_star := by
        dsimp only [P_le]; linarith only [hPlt_nn]
      have hQle_ge : w_raw b_star * (u₀ b_star - c) ≤ Q_le w_raw b_star := by
        dsimp only [Q_le]; linarith only [hQlt_nn]
      have hGap_pos : 0 < min (P_le w_raw a_star) (Q_le w_raw b_star) -
          max (P_lt w_raw a_star) (Q_lt w_raw b_star) := by
        have hmax_lt : max (P_lt w_raw a_star) (Q_lt w_raw b_star) <
            min (w_raw a_star * (c - u₀ a_star)) (w_raw b_star * (u₀ b_star - c)) :=
          lt_of_le_of_lt (max_le hPlt_le hQlt_le) hMargin
        have hmin_le : min (w_raw a_star * (c - u₀ a_star)) (w_raw b_star * (u₀ b_star - c)) ≤
            min (P_le w_raw a_star) (Q_le w_raw b_star) :=
          min_le_min hPle_ge hQle_ge
        linarith only [hmax_lt, hmin_le]
      have hzv_pos : 0 < σ_inv w_raw v := by
        rw [hSigma_cut w_raw a_star b_star v hv_idx]
        apply mul_pos
        · exact div_pos (by linarith only [ha_lt, hb_gt])
            (mul_pos (by linarith only [ha_lt]) (by linarith only [hb_gt]))
        · exact lt_max_of_lt_right hGap_pos
      have hv_in_τ : v ∈ zhTetFinset τ := by
        by_contra hv_not
        have h0 := hz_carr.2.2 v hv_not
        linarith only [hzv_pos, h0]
      exact ⟨σ_inv w_raw, ⟨τ, hτ_mem, hv_in_τ, hz_carr⟩, hIota_eq⟩

  
  intro K_raw m_of u₀ c u_PL K₀ ι_carr _hNodup _hNonIso hTet4 hc_reg hFullStar24 v hv_cut
  have hCard4 : ∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 := fun t ht => (hTet4 t ht).1
  obtain ⟨a_star, b_star, ha_lt, hb_gt, hT₀_ex, hv_iota, hStarInc, hInjIota, hDetSub, hLiftMargin⟩ :=
    hCut K_raw u₀ c hCard4 hc_reg v hv_cut
  have hStar24_b : IsPKSTFullStar24 K_raw m_of b_star := hFullStar24 b_star hb_gt
  let qa : PKSTZ3 := ((m_of a_star).1 - (m_of b_star).1,
    (m_of a_star).2.1 - (m_of b_star).2.1, (m_of a_star).2.2 - (m_of b_star).2.2)
  have hqa_info : ∃ dk₀ ∈ pkstStar24Offsets,
      qa ∈ pkstTetZFinset (pkstKuhnTet dk₀.1 dk₀.2) ∧ qa ≠ (0, 0, 0) := by
    obtain ⟨T₀, hT₀_mem, ha_T₀, hb_T₀⟩ := hT₀_ex
    obtain ⟨dk₀, hdk₀_mem, hMapT₀⟩ := hStar24_b.2.1 T₀ hT₀_mem hb_T₀
    have hqa_ne0 : qa ≠ (0, 0, 0) := by
      intro h0
      have hm_eq : m_of a_star = m_of b_star := by
        rcases ma : m_of a_star with ⟨x₁, y₁, z₁⟩
        rcases mb : m_of b_star with ⟨x₂, y₂, z₂⟩
        simp only [qa, ma, mb, Prod.mk.injEq] at h0 ⊢
        omega
      have hab_eq : a_star = b_star :=
        hStar24_b.1 a_star b_star ⟨T₀, hT₀_mem, hb_T₀, ha_T₀⟩ ⟨T₀, hT₀_mem, hb_T₀, hb_T₀⟩ hm_eq
      rw [hab_eq] at ha_lt
      linarith
    refine ⟨dk₀, hdk₀_mem, ?_, hqa_ne0⟩
    rcases T₀ with ⟨t₀, t₁, t₂, t₃⟩
    rcases dk₀ with ⟨⟨d₀, d₁, d₂⟩, ⟨kv, hkv⟩⟩
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at ha_T₀
    interval_cases kv <;>
    · simp only [pkstMapTet, pkstKuhnTet, Prod.mk.injEq] at hMapT₀
      rcases hMapT₀ with ⟨h0, h1, h2, h3⟩
      simp only [pkstTetZFinset, pkstKuhnTet, pkstZAdd, Finset.mem_insert, Finset.mem_singleton]
      rcases ha_T₀ with ha_eq | ha_eq | ha_eq | ha_eq
      · left; simp only [qa, ha_eq, h0, pkstZAdd, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
      · right; left; simp only [qa, ha_eq, h1, pkstZAdd, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
      · right; right; left; simp only [qa, ha_eq, h2, pkstZAdd, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
      · right; right; right; simp only [qa, ha_eq, h3, pkstZAdd, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  obtain ⟨dk₀, hdk₀_mem, hqa_dk₀, hqa_ne0⟩ := hqa_info
  obtain ⟨hProj0, hProjQa, hFanDet, hFanCov, hFanUniq⟩ :=
    hFan dk₀ qa hdk₀_mem hqa_dk₀ hqa_ne0
  obtain ⟨L_raw, δ, hδ_pos, hLraw_v, hLraw_z2, hLraw_det, hLraw_inj, hLraw_cube⟩ :=
    hRaw K_raw m_of u₀ c a_star b_star hCard4 ha_lt hb_gt hStar24_b hT₀_ex
      hProj0 hProjQa hFanDet hFanCov hFanUniq
  let L_v : (Fin K₀.n → ℝ) →ₗ[ℝ] R3 := L_raw.comp ι_carr
  refine ⟨L_v, δ, hδ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show L_raw (ι_carr (Pi.single v 1)) = 0
    rw [hv_iota]
    exact hLraw_v
  · intro w₁ hw₁_star w₂ hw₂_star hEq
    rcases hw₁_star with ⟨τ₁, hτ₁, hv₁, hw₁⟩
    rcases hw₂_star with ⟨τ₂, hτ₂, hv₂, hw₂⟩
    obtain ⟨T₁, hT₁, _, ha₁, hb₁, hMap₁⟩ := hStarInc τ₁ hτ₁ hv₁
    obtain ⟨T₂, hT₂, _, ha₂, hb₂, hMap₂⟩ := hStarInc τ₂ hτ₂ hv₂
    have hIotaEq : ι_carr w₁ = ι_carr w₂ :=
      hLraw_inj T₁ hT₁ T₂ hT₂ ha₁ hb₁ ha₂ hb₂
        (ι_carr w₁) (hMap₁ w₁ hw₁).1 (ι_carr w₂) (hMap₂ w₂ hw₂).1 hEq
    exact hInjIota ⟨τ₁, hτ₁, hv₁, hw₁⟩ ⟨τ₂, hτ₂, hv₂, hw₂⟩ hIotaEq
  · intro τ hτ hv_τ
    obtain ⟨T, hT, hEmit, ha_T, hb_T, _⟩ := hStarInc τ hτ hv_τ
    exact hDetSub L_raw T hT ha_T hb_T (hLraw_det T hT ha_T hb_T) τ hEmit
  · rintro _ ⟨w, ⟨τ, hτ, hv_τ, hw⟩, rfl⟩
    obtain ⟨T, _, _, _, _, hMap⟩ := hStarInc τ hτ hv_τ
    obtain ⟨hw_raw, hc_le⟩ := hMap w hw
    show 0 ≤ (L_raw (ι_carr w)) 2
    rw [hLraw_z2 (ι_carr w) hw_raw.2.1]
    exact div_nonneg (sub_nonneg.mpr hc_le) (sub_nonneg.mpr (le_of_lt hb_gt))
  · rintro y ⟨hy_cube, hy_nn⟩
    obtain ⟨T, hT, w_raw, hw_raw, ha_T, hb_T, hLw_eq, hc_le, hMargin⟩ :=
      hLraw_cube y hy_cube hy_nn
    obtain ⟨z, hz_star, hz_iota⟩ :=
      hLiftMargin T hT ha_T hb_T w_raw hw_raw hc_le hMargin
    refine ⟨z, hz_star, ?_⟩
    show L_raw (ι_carr z) = y
    rw [hz_iota, hLw_eq]
  · rintro w ⟨τ, hτ, hv_τ, hw⟩
    obtain ⟨T, _, _, _, _, hMap⟩ := hStarInc τ hτ hv_τ
    obtain ⟨hw_raw, _⟩ := hMap w hw
    show (L_raw (ι_carr w)) 2 = 0 ↔ u_PL (ι_carr w) = c
    rw [hLraw_z2 (ι_carr w) hw_raw.2.1, div_eq_zero_iff]
    have hq_ne : u₀ b_star - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb_gt)
    dsimp only [u_PL] at *
    constructor
    · rintro (h0 | h0)
      · linarith
      · exact absurd h0 hq_ne
    · intro heq
      left
      linarith


theorem kuhn_superlevel_133_truncation_and_local_stars : ∀ (K_raw : ZHCombMan3) (m_of : Fin K_raw.n → PKSTZ3)
      (u₀ : Fin K_raw.n → ℝ) (c : ℝ)
      (K_col : ZHCombMan3) (m_col : Fin K_col.n → PKSTZ3)
      (Q_col : List (Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n))
      (t₀_col : Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n)
      (ψ_col : R3 → (Fin K_col.n → ℝ))
      (φ_col : (Fin K_col.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (ι_col : Fin K_col.n → Fin K_raw.n),
      let B_col := {w : Fin K_col.n → ℝ | ∃ t ∈ Q_col, w ∈ zhSimplexCarrier K_col.n (zhTetFinset t)}
      let E_col := {w : Fin K_col.n → ℝ | ∃ t ∈ K_col.tets, t ∉ Q_col ∧ w ∈ zhSimplexCarrier K_col.n (zhTetFinset t)}
      let u_PL : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ v : Fin K_raw.n, w v * u₀ v
      (K_raw.tets.map zhTetFinset).Nodup →
      (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ zhTetFinset t) →
      (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 ∧
        ∃ (m : PKSTZ3) (k : Fin 6), pkstMapTet m_of t = pkstKuhnTet m k) →
      (∀ v : Fin K_raw.n, u₀ v ≠ c) →
      (∀ v : Fin K_raw.n, c < u₀ v → IsPKSTFullStar24 K_raw m_of v) →
      Function.Injective m_col →
      (K_col.tets.map zhTetFinset).Nodup →
      (∀ t ∈ Q_col, t ∈ K_col.tets) →
      t₀_col ∈ Q_col →
      IsZHChartPAOn (closedCube3 1) ψ_col →
      ContinuousOn φ_col B_col →
      Set.MapsTo ψ_col (closedCube3 1) B_col →
      Set.MapsTo φ_col B_col (closedCube3 1) →
      (∀ x ∈ closedCube3 1, φ_col (ψ_col x) = x) →
      (∀ w ∈ B_col, ψ_col (φ_col w) = w) →
      B_col ∩ E_col = ψ_col '' (closedCube3 1 \ openCube3 1) →
      Function.Injective A_t0 →
      A_t0 '' stdTetSet3 ⊆ openCube3 (1 / 2) →
      (∀ u ∈ stdTetSet3, ψ_col (A_t0 u) = zhStdTetEmbed K_col.n t₀_col u) →
      Function.Injective ι_col →
      (∀ v : Fin K_col.n, m_of (ι_col v) = m_col v ∧ c < u₀ (ι_col v)) →
      (∀ t ∈ K_col.tets, pbtcMapTet ι_col t ∈ K_raw.tets) →
      (∀ t_raw ∈ K_raw.tets,
        (∃ t_q ∈ Q_col, ∃ v_q ∈ zhTetFinset t_q, ι_col v_q ∈ zhTetFinset t_raw) →
        ∃ t_c ∈ K_col.tets, t_raw = pbtcMapTet ι_col t_c) →
      ∃ (K₀ : ZHCombMan3)
        (ι_col₀ : Fin K_col.n → Fin K₀.n)
        (φ_buf : (Fin K₀.n → ℝ) → R3)
        (ι_carr : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin K_raw.n → ℝ)),
        let Q_buf := Q_col.map (pbtcMapTet ι_col₀)
        let t₀ := pbtcMapTet ι_col₀ t₀_col
        let ψ_buf := pbtcPushLinear ι_col₀ ∘ ψ_col
        K₀.tets ≠ [] ∧
        (K₀.tets.map zhTetFinset).Nodup ∧
        (∀ t ∈ K₀.tets, (zhTetFinset t).card = 4) ∧
        (∀ v : Fin K₀.n, ∃ t ∈ K₀.tets, v ∈ zhTetFinset t) ∧
        (∀ f : Finset (Fin K₀.n), f.card = 3 → (∃ t ∈ K₀.tets, f ⊆ zhTetFinset t) →
          (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
          (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
        (∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, t₁ ≠ t₂ → ∀ a b d : Fin K₀.n,
          ¬ (zhTetHasOrientedFace t₁ a b d = true ∧ zhTetHasOrientedFace t₂ a b d = true)) ∧
        IsPBTCValidBuffer K₀ Q_buf t₀ ψ_buf φ_buf A_t0 ∧
        Function.Injective ι_col₀ ∧
        (∀ w : Fin K_col.n → ℝ, ι_carr (pbtcPushLinear ι_col₀ w) = pbtcPushLinear ι_col w) ∧
        Set.InjOn ι_carr K₀.carrier ∧
        ι_carr '' K₀.carrier = {w ∈ K_raw.carrier | c ≤ u_PL w} ∧
        ι_carr '' K₀.bdryCarrier = {w ∈ K_raw.carrier | u_PL w = c} ∧
        (∀ v : Fin K₀.n,
          ((∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f) →
            ∃ (L_v : (Fin K₀.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
              0 < δ ∧
              L_v (Pi.single v 1) = 0 ∧
              Set.InjOn L_v (K₀.closedStar v) ∧
              (∀ t ∈ K₀.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) ∧
              closedCube3 δ ⊆ L_v '' K₀.closedStar v) ∧
          ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
            ∃ (L_v : (Fin K₀.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
              0 < δ ∧
              L_v (Pi.single v 1) = 0 ∧
              Set.InjOn L_v (K₀.closedStar v) ∧
              (∀ t ∈ K₀.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) ∧
              L_v '' K₀.closedStar v ⊆ {x : R3 | 0 ≤ x 2} ∧
              {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K₀.closedStar v ∧
              K₀.closedStar v ∩ K₀.bdryCarrier = {w ∈ K₀.closedStar v | (L_v w) 2 = 0})) :=
by
  classical
  intro K_raw m_of u₀ c K_col m_col Q_col t₀_col ψ_col φ_col A_t0 ι_col
    B_col E_col u_PL
    hNodup_raw hNoOrph_raw hTets_raw hc_reg hStar24_raw
    _hInj_mcol _hNodup_col hQcol_sub ht₀_col_mem
    hPA_ψcol hCont_φcol hMaps_ψcol hMaps_φcol hLeft_col hRight_col hInter_col
    hInj_At0 hSub_At0 hAt0_embed hInj_ιcol hVert_ιcol hMapTets_col hFull_Qcol

  let K₀ : ZHCombMan3 := kstCutMan K_raw u₀ c
  let ι_carr : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin K_raw.n → ℝ) := kstIotaCarr K_raw u₀ c

  obtain ⟨hNe_K₀, hNodup_K₀, hCard4_K₀, hNoOrph_K₀, hInj_ιcarr, hImgCarr_K₀,
      ι_col₀, φ_buf, hInj_ιcol₀, hPush_comm, hBbuf_gt_c,
      hQbuf_sub, ht₀_mem_Qbuf, hPA_ψbuf, hCont_φbuf, hMaps_ψbuf, hMaps_φbuf,
      hLeft_buf, hRight_buf, hInter_buf, hAt0_buf⟩ :=
    kst_carrier_superlevel_bij_and_buffer K_raw u₀ c K_col Q_col t₀_col ψ_col φ_col A_t0 ι_col
      hNodup_raw hNoOrph_raw (fun t ht => (hTets_raw t ht).1) hc_reg
      hQcol_sub ht₀_col_mem hPA_ψcol hCont_φcol hMaps_ψcol hMaps_φcol
      hLeft_col hRight_col hInter_col hInj_At0 hSub_At0 hAt0_embed
      hInj_ιcol (fun v => (hVert_ιcol v).2) hMapTets_col hFull_Qcol

  obtain ⟨hFaces_K₀, hCut_has_bdry, hImgBdry_K₀⟩ :=
    kst_combinatorial_faces_and_bdry_level K_raw m_of u₀ c
      hNodup_raw hNoOrph_raw hTets_raw hc_reg hStar24_raw

  have hIntStar :=
    kst_interior_orig_star_realization K_raw m_of u₀ c
      hNodup_raw hNoOrph_raw hTets_raw hc_reg hStar24_raw

  have hBdryStar :=
    kst_boundary_cut_edge_sheared_star_realization K_raw m_of u₀ c
      hNodup_raw hNoOrph_raw hTets_raw hc_reg hStar24_raw

  have hFlt_len1_mem : ∀ {α : Type} {p : α → Bool} {l : List α},
      (l.filter p).length = 1 → ∃ x ∈ l, p x = true := by
    intro α p l hlen
    rcases hp : l.filter p with _ | ⟨x, _⟩
    · rw [hp] at hlen; simp at hlen
    · have hx : x ∈ l.filter p := by rw [hp]; simp
      exact ⟨x, (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩

  have hBdry_sub_carr : K₀.bdryCarrier ⊆ K₀.carrier := by
    rintro w ⟨f, ⟨_, hlen1⟩, hw_f⟩
    obtain ⟨t, ht_mem, ht_dec⟩ := hFlt_len1_mem hlen1
    have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_dec
    refine ⟨t, ht_mem, hw_f.1, hw_f.2.1, ?_⟩
    intro i hi_not_t
    exact hw_f.2.2 i (fun hi_f => hi_not_t (hf_sub hi_f))

  let Q_buf := Q_col.map (pbtcMapTet ι_col₀)
  let t₀ := pbtcMapTet ι_col₀ t₀_col
  let ψ_buf := pbtcPushLinear ι_col₀ ∘ ψ_col
  let B_buf := {w : Fin K₀.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)}

  have hDisj_buf_bdry : Disjoint B_buf K₀.bdryCarrier := by
    rw [Set.disjoint_left]
    intro w hwB hwBdry
    have hgt : c < u_PL (ι_carr w) := hBbuf_gt_c w hwB
    have hmem_img : ι_carr w ∈ ι_carr '' K₀.bdryCarrier := Set.mem_image_of_mem ι_carr hwBdry
    rw [hImgBdry_K₀] at hmem_img
    linarith [hmem_img.2]

  have hValidBuf : IsPBTCValidBuffer K₀ Q_buf t₀ ψ_buf φ_buf A_t0 :=
    ⟨hQbuf_sub, ht₀_mem_Qbuf, hDisj_buf_bdry, hPA_ψbuf, hCont_φbuf,
     hMaps_ψbuf, hMaps_φbuf, hLeft_buf, hRight_buf, hInter_buf,
     hInj_At0, hSub_At0, hAt0_buf⟩

  have hFaceMult_K₀ : ∀ f : Finset (Fin K₀.n), f.card = 3 → (∃ t ∈ K₀.tets, f ⊆ zhTetFinset t) →
      (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
      (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 :=
    fun f hcard hex => (hFaces_K₀ f hcard hex).1

  have hOriFace_decomp : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (a b d : Fin K₀.n),
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t a b d = true →
      ∃ q : Fin K₀.n,
        insert q ({a, b, d} : Finset (Fin K₀.n)) = zhTetFinset t ∧
        q ∉ ({a, b, d} : Finset (Fin K₀.n)) ∧
        ({a, b, d} : Finset (Fin K₀.n)).card = 3 ∧
        ∀ (L : (Fin K₀.n → ℝ) →ₗ[ℝ] R3),
          det3Vec (L (Pi.single b 1) - L (Pi.single a 1))
                  (L (Pi.single d 1) - L (Pi.single a 1))
                  (L (Pi.single q 1) - L (Pi.single a 1)) = - pkstTetDetL L t := by
    rintro ⟨v₀, v₁, v₂, v₃⟩ a b d hcard4 hOri
    have h12 : ∃ q : Fin K₀.n,
        insert q ({a, b, d} : Finset (Fin K₀.n)) = zhTetFinset (v₀, v₁, v₂, v₃) ∧
        ∀ (L : (Fin K₀.n → ℝ) →ₗ[ℝ] R3),
          det3Vec (L (Pi.single b 1) - L (Pi.single a 1))
                  (L (Pi.single d 1) - L (Pi.single a 1))
                  (L (Pi.single q 1) - L (Pi.single a 1)) =
            - pkstTetDetL L (v₀, v₁, v₂, v₃) := by
      unfold zhTetHasOrientedFace zhEvenCycle3 at hOri
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hOri
      rcases hOri with ((h1 | h2) | h3) | h4
      · refine ⟨v₀, ?_, fun L => ?_⟩
        · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            { ext x; simp only [Finset.mem_insert, Finset.mem_singleton, zhTetFinset]; try tauto }
        · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            { unfold pkstTetDetL det3Vec; simp only [PiLp.sub_apply]; ring }
      · refine ⟨v₁, ?_, fun L => ?_⟩
        · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            { ext x; simp only [Finset.mem_insert, Finset.mem_singleton, zhTetFinset]; try tauto }
        · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            { unfold pkstTetDetL det3Vec; simp only [PiLp.sub_apply]; ring }
      · refine ⟨v₂, ?_, fun L => ?_⟩
        · rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            { ext x; simp only [Finset.mem_insert, Finset.mem_singleton, zhTetFinset]; try tauto }
        · rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            { unfold pkstTetDetL det3Vec; simp only [PiLp.sub_apply]; ring }
      · refine ⟨v₃, ?_, fun L => ?_⟩
        · rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            { ext x; simp only [Finset.mem_insert, Finset.mem_singleton, zhTetFinset]; try tauto }
        · rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            { unfold pkstTetDetL det3Vec; simp only [PiLp.sub_apply]; ring }
    obtain ⟨q, hins, hdet⟩ := h12
    have hcard_le3 : ({a, b, d} : Finset (Fin K₀.n)).card ≤ 3 := by
      calc ({a, b, d} : Finset (Fin K₀.n)).card
          ≤ ({b, d} : Finset (Fin K₀.n)).card + 1 := Finset.card_insert_le a {b, d}
        _ ≤ ({d} : Finset (Fin K₀.n)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le b {d}
        _ = 3 := by simp
    have hq_not : q ∉ ({a, b, d} : Finset (Fin K₀.n)) := by
      intro hq_mem
      have heq : insert q ({a, b, d} : Finset (Fin K₀.n)) = {a, b, d} :=
        Finset.insert_eq_of_mem hq_mem
      rw [hins] at heq
      have hle : (zhTetFinset (v₀, v₁, v₂, v₃)).card ≤ 3 := heq ▸ hcard_le3
      omega
    have hcard3 : ({a, b, d} : Finset (Fin K₀.n)).card = 3 := by
      have h4 := hcard4
      rw [← hins, Finset.card_insert_of_notMem hq_not] at h4
      omega
    exact ⟨q, hins, hq_not, hcard3, hdet⟩

  have hOri_K₀ : ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, t₁ ≠ t₂ → ∀ a b d : Fin K₀.n,
      ¬ (zhTetHasOrientedFace t₁ a b d = true ∧ zhTetHasOrientedFace t₂ a b d = true) := by
    rintro t₁ ht₁ t₂ ht₂ hne_t a b d ⟨hOri₁, hOri₂⟩
    obtain ⟨q₁, hins₁, hq₁_not, hf_card3, hdet₁⟩ :=
      hOriFace_decomp t₁ a b d (hCard4_K₀ t₁ ht₁) hOri₁
    obtain ⟨q₂, hins₂, _hq₂_not, _, hdet₂⟩ :=
      hOriFace_decomp t₂ a b d (hCard4_K₀ t₂ ht₂) hOri₂
    let f : Finset (Fin K₀.n) := {a, b, d}
    have hf_sub₁ : f ⊆ zhTetFinset t₁ := by
      rw [← hins₁]; exact Finset.subset_insert q₁ f
    have hf_sub₂ : f ⊆ zhTetFinset t₂ := by
      rw [← hins₂]; exact Finset.subset_insert q₂ f
    have hnot_bdry : ¬ K₀.isBdryFace f := by
      rintro ⟨_, hlen1⟩
      have ht₁_flt : t₁ ∈ K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
        List.mem_filter.mpr ⟨ht₁, decide_eq_true hf_sub₁⟩
      have ht₂_flt : t₂ ∈ K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
        List.mem_filter.mpr ⟨ht₂, decide_eq_true hf_sub₂⟩
      rcases hp : K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · rw [hp] at hlen1; simp at hlen1
      · rw [hp] at ht₁_flt ht₂_flt
        simp only [List.mem_singleton] at ht₁_flt ht₂_flt
        exact hne_t (ht₁_flt.trans ht₂_flt.symm)
      · rw [hp] at hlen1; simp at hlen1
    have h_iff_cut := (hFaces_K₀ f hf_card3 ⟨t₁, ht₁, hf_sub₁⟩).2
    have hnot_all_cut : ¬ ∀ v ∈ f, kstIsCut K_raw u₀ c v = true :=
      fun hall => hnot_bdry (h_iff_cut.mpr hall)
    push Not at hnot_all_cut
    obtain ⟨v_star, hv_star_f, hv_star_ncut⟩ := hnot_all_cut
    have hv_star_false : kstIsCut K_raw u₀ c v_star = false :=
      Bool.eq_false_iff.mpr hv_star_ncut
    obtain ⟨L, _δ, _hδ, _hLv0, hL_inj, hL_det, _hL_cube⟩ := hIntStar v_star hv_star_false
    have hpos₁ : 0 < pkstTetDetL L t₁ := hL_det t₁ ht₁ (hf_sub₁ hv_star_f)
    have hpos₂ : 0 < pkstTetDetL L t₂ := hL_det t₂ ht₂ (hf_sub₂ hv_star_f)

    let P : Fin K₀.n → R3 := fun z => L (Pi.single z 1)
    let u₁ : R3 := P b - P a
    let u₂ : R3 := P d - P a
    let m_F : R3 := (1 / 3 : ℝ) • (P a + P b + P d)
    let u₃ : R3 := P q₁ - m_F
    let v_tar : R3 := P q₂ - m_F
    let D₁ : ℝ := det3Vec u₁ u₂ u₃
    let D₂ : ℝ := det3Vec u₁ u₂ v_tar

    have hD₁_eq : D₁ = - pkstTetDetL L t₁ := by
      rw [← hdet₁ L]
      dsimp only [D₁, u₁, u₂, u₃, m_F, P, det3Vec]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hD₂_eq : D₂ = - pkstTetDetL L t₂ := by
      rw [← hdet₂ L]
      dsimp only [D₂, u₁, u₂, v_tar, m_F, P, det3Vec]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hD₁_neg : D₁ < 0 := by linarith
    have hD₂_neg : D₂ < 0 := by linarith
    have hD₁_ne : D₁ ≠ 0 := ne_of_lt hD₁_neg

    let c₁ : ℝ := det3Vec v_tar u₂ u₃ / D₁
    let c₂ : ℝ := det3Vec u₁ v_tar u₃ / D₁
    let c₃ : ℝ := D₂ / D₁
    have hc₃_pos : 0 < c₃ := div_pos_of_neg_of_neg hD₂_neg hD₁_neg

    have hCramer_mul : ∀ i : Fin 3,
        D₁ * v_tar i =
          det3Vec v_tar u₂ u₃ * u₁ i +
          det3Vec u₁ v_tar u₃ * u₂ i +
          D₂ * u₃ i := by
      intro i
      fin_cases i
      · change D₁ * v_tar 0 =
          det3Vec v_tar u₂ u₃ * u₁ 0 + det3Vec u₁ v_tar u₃ * u₂ 0 + D₂ * u₃ 0
        dsimp only [D₁, D₂, det3Vec]; ring
      · change D₁ * v_tar 1 =
          det3Vec v_tar u₂ u₃ * u₁ 1 + det3Vec u₁ v_tar u₃ * u₂ 1 + D₂ * u₃ 1
        dsimp only [D₁, D₂, det3Vec]; ring
      · change D₁ * v_tar 2 =
          det3Vec v_tar u₂ u₃ * u₁ 2 + det3Vec u₁ v_tar u₃ * u₂ 2 + D₂ * u₃ 2
        dsimp only [D₁, D₂, det3Vec]; ring
    have hv_tar_coord : ∀ i : Fin 3,
        v_tar i = c₁ * u₁ i + c₂ * u₂ i + c₃ * u₃ i := by
      intro i
      dsimp only [c₁, c₂, c₃]
      calc v_tar i = (D₁ * v_tar i) / D₁ := (mul_div_cancel_left₀ (v_tar i) hD₁_ne).symm
        _ = (det3Vec v_tar u₂ u₃ * u₁ i + det3Vec u₁ v_tar u₃ * u₂ i + D₂ * u₃ i) / D₁ := by
            rw [hCramer_mul i]
        _ = (det3Vec v_tar u₂ u₃ / D₁) * u₁ i +
            (det3Vec u₁ v_tar u₃ / D₁) * u₂ i +
            (D₂ / D₁) * u₃ i := by ring

    let den : ℝ := 2 * (1 + c₃ + 3 * (|c₁| + |c₂|))
    have hden_pos : 0 < den := by
      dsimp only [den]
      linarith [abs_nonneg c₁, abs_nonneg c₂]
    let η : ℝ := 1 / den
    have hη_pos : 0 < η := one_div_pos.mpr hden_pos
    have hη_den : η * den = 1 := one_div_mul_cancel (ne_of_gt hden_pos)
    have h_expand : 2 * η + 2 * (η * c₃) + 6 * (η * |c₁|) + 6 * (η * |c₂|) = 1 := by
      calc 2 * η + 2 * (η * c₃) + 6 * (η * |c₁|) + 6 * (η * |c₂|)
          = η * den := by dsimp only [den]; ring
        _ = 1 := hη_den
    have h_c1_hi : η * c₁ ≤ η * |c₁| :=
      mul_le_mul_of_nonneg_left (le_abs_self c₁) (le_of_lt hη_pos)
    have h_c1_lo : -(η * |c₁|) ≤ η * c₁ := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le c₁) (le_of_lt hη_pos)
      linarith
    have h_c2_hi : η * c₂ ≤ η * |c₂| :=
      mul_le_mul_of_nonneg_left (le_abs_self c₂) (le_of_lt hη_pos)
    have h_c2_lo : -(η * |c₂|) ≤ η * c₂ := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le c₂) (le_of_lt hη_pos)
      linarith
    have h_ηc1_nn : 0 ≤ η * |c₁| := mul_nonneg (le_of_lt hη_pos) (abs_nonneg c₁)
    have h_ηc2_nn : 0 ≤ η * |c₂| := mul_nonneg (le_of_lt hη_pos) (abs_nonneg c₂)
    have h_ηc3_pos : 0 < η * c₃ := mul_pos hη_pos hc₃_pos

    let α_a : ℝ := (1 - η * c₃) / 3 - η * c₁ - η * c₂
    let α_b : ℝ := (1 - η * c₃) / 3 + η * c₁
    let α_d : ℝ := (1 - η * c₃) / 3 + η * c₂
    let α_q₁ : ℝ := η * c₃
    let β_f : ℝ := (1 - η) / 3
    let β_q₂ : ℝ := η

    have hα_a_nn : 0 ≤ α_a := by dsimp only [α_a]; linarith
    have hα_b_nn : 0 ≤ α_b := by dsimp only [α_b]; linarith
    have hα_d_nn : 0 ≤ α_d := by dsimp only [α_d]; linarith
    have hα_q₁_pos : 0 < α_q₁ := h_ηc3_pos
    have hα_q₁_nn : 0 ≤ α_q₁ := le_of_lt hα_q₁_pos
    have hβ_f_nn : 0 ≤ β_f := by dsimp only [β_f]; linarith
    have hβ_q₂_nn : 0 ≤ β_q₂ := le_of_lt hη_pos

    let w₁ : Fin K₀.n → ℝ :=
      α_a • Pi.single a (1 : ℝ) + α_b • Pi.single b (1 : ℝ) +
      α_d • Pi.single d (1 : ℝ) + α_q₁ • Pi.single q₁ (1 : ℝ)
    let w₂ : Fin K₀.n → ℝ :=
      β_f • Pi.single a (1 : ℝ) + β_f • Pi.single b (1 : ℝ) +
      β_f • Pi.single d (1 : ℝ) + β_q₂ • Pi.single q₂ (1 : ℝ)

    have hSingle_nn : ∀ (z i : Fin K₀.n), (0 : ℝ) ≤ (Pi.single z (1 : ℝ) : Fin K₀.n → ℝ) i := by
      intro z i
      by_cases h : i = z <;> simp [h]
    have hSingle_sum : ∀ z : Fin K₀.n, ∑ i : Fin K₀.n, (Pi.single z (1 : ℝ) : Fin K₀.n → ℝ) i = 1 := by
      intro z
      simp [Pi.single_apply]

    have hw₁_star : w₁ ∈ K₀.closedStar v_star := by
      refine ⟨t₁, ht₁, hf_sub₁ hv_star_f, ?_, ?_, ?_⟩
      · intro i
        dsimp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg hα_a_nn (hSingle_nn a i))
                        (mul_nonneg hα_b_nn (hSingle_nn b i)))
            (mul_nonneg hα_d_nn (hSingle_nn d i)))
          (mul_nonneg hα_q₁_nn (hSingle_nn q₁ i))
      · dsimp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingle_sum, mul_one]
        dsimp only [α_a, α_b, α_d, α_q₁]
        ring
      · intro i hi_not
        rw [← hins₁] at hi_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
        rcases hi_not with ⟨hiq₁, hia, hib, hid⟩
        dsimp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [hiq₁, hia, hib, hid]

    have hw₂_star : w₂ ∈ K₀.closedStar v_star := by
      refine ⟨t₂, ht₂, hf_sub₂ hv_star_f, ?_, ?_, ?_⟩
      · intro i
        dsimp only [w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg hβ_f_nn (hSingle_nn a i))
                        (mul_nonneg hβ_f_nn (hSingle_nn b i)))
            (mul_nonneg hβ_f_nn (hSingle_nn d i)))
          (mul_nonneg hβ_q₂_nn (hSingle_nn q₂ i))
      · dsimp only [w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingle_sum, mul_one]
        dsimp only [β_f, β_q₂]
        ring
      · intro i hi_not
        rw [← hins₂] at hi_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
        rcases hi_not with ⟨hiq₂, hia, hib, hid⟩
        dsimp only [w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [hiq₂, hia, hib, hid]

    have hLw_eq : L w₁ = L w₂ := by
      have hw₁_L : L w₁ = α_a • P a + α_b • P b + α_d • P d + α_q₁ • P q₁ := by
        dsimp only [w₁, P]
        simp only [map_add, map_smul]
      have hw₂_L : L w₂ = β_f • P a + β_f • P b + β_f • P d + β_q₂ • P q₂ := by
        dsimp only [w₂, P]
        simp only [map_add, map_smul]
      rw [hw₁_L, hw₂_L]
      ext i
      have hv_i := hv_tar_coord i
      dsimp only [v_tar, u₁, u₂, u₃, m_F] at hv_i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hv_i ⊢
      have hPq₂ : P q₂ i =
          (1 / 3 : ℝ) * (P a i + P b i + P d i) +
          c₁ * (P b i - P a i) +
          c₂ * (P d i - P a i) +
          c₃ * (P q₁ i - (1 / 3 : ℝ) * (P a i + P b i + P d i)) := by
        linarith [hv_i]
      rw [hPq₂]
      dsimp only [α_a, α_b, α_d, α_q₁, β_f, β_q₂]
      ring

    have hw_eq : w₁ = w₂ := hL_inj hw₁_star hw₂_star hLw_eq
    have hq₁_eq_q₂ : q₁ = q₂ := by
      by_contra hne_q
      have hval := congrFun hw_eq q₁
      have hq₁_ne : q₁ ≠ a ∧ q₁ ≠ b ∧ q₁ ≠ d := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hq₁_not
      rcases hq₁_ne with ⟨hq₁a, hq₁b, hq₁d⟩
      dsimp only [w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
      simp only [Pi.single_apply, hq₁a, hq₁b, hq₁d, hne_q, ↓reduceIte,
        mul_zero, mul_one, zero_add, add_zero] at hval
      linarith [hα_q₁_pos]

    have hFinset_eq : zhTetFinset t₁ = zhTetFinset t₂ := by
      rw [← hins₁, ← hins₂, hq₁_eq_q₂]
    exact hne_t (List.inj_on_of_nodup_map hNodup_K₀ ht₁ ht₂ hFinset_eq)

  have hStars_K₀ : ∀ v : Fin K₀.n,
      ((∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f) →
        ∃ (L_v : (Fin K₀.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
          0 < δ ∧
          L_v (Pi.single v 1) = 0 ∧
          Set.InjOn L_v (K₀.closedStar v) ∧
          (∀ t ∈ K₀.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) ∧
          closedCube3 δ ⊆ L_v '' K₀.closedStar v) ∧
      ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
        ∃ (L_v : (Fin K₀.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
          0 < δ ∧
          L_v (Pi.single v 1) = 0 ∧
          Set.InjOn L_v (K₀.closedStar v) ∧
          (∀ t ∈ K₀.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) ∧
          L_v '' K₀.closedStar v ⊆ {x : R3 | 0 ≤ x 2} ∧
          {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K₀.closedStar v ∧
          K₀.closedStar v ∩ K₀.bdryCarrier = {w ∈ K₀.closedStar v | (L_v w) 2 = 0}) := by
    intro v
    refine ⟨?_, ?_⟩
    · intro hv_int
      have hv_false : kstIsCut K_raw u₀ c v = false := by
        rcases hcut : kstIsCut K_raw u₀ c v with _ | _
        · rfl
        · exfalso
          obtain ⟨f, hf_bdry, hv_f⟩ := hCut_has_bdry v hcut
          exact hv_int f hf_bdry hv_f
      obtain ⟨L_v, δ, hδ, hLv0, hLv_inj, hLv_det, hLv_cube⟩ := hIntStar v hv_false
      exact ⟨L_v, δ, hδ, hLv0, hLv_inj,
        fun t ht hvt => ne_of_gt (hLv_det t ht hvt), hLv_cube⟩
    · rintro ⟨f₀, hf₀_bdry, hv_f₀⟩
      obtain ⟨t₀, ht₀_mem, ht₀_dec⟩ := hFlt_len1_mem hf₀_bdry.2
      have hf₀_sub : f₀ ⊆ zhTetFinset t₀ := of_decide_eq_true ht₀_dec
      have hv_true : kstIsCut K_raw u₀ c v = true :=
        ((hFaces_K₀ f₀ hf₀_bdry.1 ⟨t₀, ht₀_mem, hf₀_sub⟩).2.mp hf₀_bdry) v hv_f₀
      obtain ⟨L_v, δ, hδ, hLv0, hLv_inj, hLv_det, hLv_sub, hLv_hplus, hLv_zero⟩ :=
        hBdryStar v hv_true
      refine ⟨L_v, δ, hδ, hLv0, hLv_inj, hLv_det, hLv_sub, hLv_hplus, ?_⟩
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hw_star, hw_bdry⟩
        refine ⟨hw_star, (hLv_zero w hw_star).mpr ?_⟩
        have hmem_img : ι_carr w ∈ ι_carr '' K₀.bdryCarrier := Set.mem_image_of_mem ι_carr hw_bdry
        rw [hImgBdry_K₀] at hmem_img
        exact hmem_img.2
      · rintro ⟨hw_star, hw_z0⟩
        refine ⟨hw_star, ?_⟩
        have hw_carr : w ∈ K₀.carrier := by
          rcases hw_star with ⟨t, ht, _, hw_simp⟩
          exact ⟨t, ht, hw_simp⟩
        have hw_raw_mem : ι_carr w ∈ ι_carr '' K₀.carrier := Set.mem_image_of_mem ι_carr hw_carr
        rw [hImgCarr_K₀] at hw_raw_mem
        have hu_eq_c : u_PL (ι_carr w) = c := (hLv_zero w hw_star).mp hw_z0
        have hw_in_bdry_img : ι_carr w ∈ ι_carr '' K₀.bdryCarrier := by
          rw [hImgBdry_K₀]
          exact ⟨hw_raw_mem.1, hu_eq_c⟩
        rcases hw_in_bdry_img with ⟨w', hw'_bdry, hw'_eq⟩
        have hw'_carr : w' ∈ K₀.carrier := hBdry_sub_carr hw'_bdry
        have heq_w : w' = w := hInj_ιcarr hw'_carr hw_carr hw'_eq
        rwa [← heq_w]

  exact ⟨K₀, ι_col₀, φ_buf, ι_carr,
    hNe_K₀, hNodup_K₀, hCard4_K₀, hNoOrph_K₀, hFaceMult_K₀, hOri_K₀,
    hValidBuf, hInj_ιcol₀, hPush_comm, hInj_ιcarr,
    hImgCarr_K₀, hImgBdry_K₀, hStars_K₀⟩


theorem upper_half_cube_bdry_filter_and_std_tet_affine : (∀ (planes : List (R3 × ℝ)) (tris : List (R3 × R3 × R3)),
      (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes →
      IsConformingTriList tris →
      surfCarrier tris = plCubeBdry 1 →
      (∀ d ∈ tris, ∃ k : Fin 3, ∃ σ : ℝ,
        (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) →
      (∀ d ∈ tris, ∀ p ∈ planes,
        (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)) →
      ∃ tris_plus : List (R3 × R3 × R3),
        IsConformingTriList tris_plus ∧
        surfCarrier tris_plus = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 2} ∧
        (∀ d ∈ tris_plus, ∃ k : Fin 3, ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) ∧
        (∀ d ∈ tris_plus, ∀ v ∈ surfTriVerts d, 0 ≤ v 2) ∧
        (∀ d ∈ tris_plus, ∀ p ∈ planes,
          (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x))) ∧
    (∃ cells_std : List PolyCell3, IsPolyCellPartition stdTetSet3 cells_std) ∧
    (∀ a₀ a₁ a₂ a₃ : R3,
      det3Vec (a₁ - a₀) (a₂ - a₀) (a₃ - a₀) ≠ 0 →
      ∃ E E_inv : R3 →ᵃ[ℝ] R3,
        (∀ u : R3, E_inv (E u) = u) ∧
        (∀ y : R3, E (E_inv y) = y) ∧
        (∀ u : R3, E u = (1 - u 0 - u 1 - u 2) • a₀ + u 0 • a₁ + u 1 • a₂ + u 2 • a₃)) :=
by
  classical
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hInnerMk : ∀ (c₀ c₁ c₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
    intro c₀ c₁ c₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hVertDist : ∀ (x : R3) (t : ℝ),
      x 2 = 0 → 0 < t → dist (BraidClosure.mkR3 (x 0) (x 1) t) x = t := by
    intro x t hx2 ht
    let w : R3 := BraidClosure.mkR3 (x 0) (x 1) t - x
    rw [dist_eq_norm]
    change ‖w‖ = t
    have hw0 : w 0 = 0 := by
      change (BraidClosure.mkR3 (x 0) (x 1) t) 0 - x 0 = 0
      rw [hMk0, sub_self]
    have hw1 : w 1 = 0 := by
      change (BraidClosure.mkR3 (x 0) (x 1) t) 1 - x 1 = 0
      rw [hMk1, sub_self]
    have hw2 : w 2 = t := by
      change (BraidClosure.mkR3 (x 0) (x 1) t) 2 - x 2 = t
      rw [hMk2, hx2, sub_zero]
    have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖w.ofLp 0‖ ^ 2 = (w 0) ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖w.ofLp 1‖ ^ 2 = (w 1) ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖w.ofLp 2‖ ^ 2 = (w 2) ^ 2 := by simp [Real.norm_eq_abs]
    rw [h0', h1', h2', hw0, hw1, hw2] at hnorm_sq
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith

  have hConj1 : ∀ (planes : List (R3 × ℝ)) (tris : List (R3 × R3 × R3)),
      (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes →
      IsConformingTriList tris →
      surfCarrier tris = plCubeBdry 1 →
      (∀ d ∈ tris, ∃ k : Fin 3, ∃ σ : ℝ,
        (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) →
      (∀ d ∈ tris, ∀ p ∈ planes,
        (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)) →
      ∃ tris_plus : List (R3 × R3 × R3),
        IsConformingTriList tris_plus ∧
        surfCarrier tris_plus = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 2} ∧
        (∀ d ∈ tris_plus, ∃ k : Fin 3, ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) ∧
        (∀ d ∈ tris_plus, ∀ v ∈ surfTriVerts d, 0 ≤ v 2) ∧
        (∀ d ∈ tris_plus, ∀ p ∈ planes,
          (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)) := by
    intro planes tris hPlane0 hConf hCarr hFaces hSign
    have hVert1 : ∀ d : R3 × R3 × R3, d.1 ∈ surfTriVerts d := fun d => by simp [surfTriVerts]
    have hVert2 : ∀ d : R3 × R3 × R3, d.2.1 ∈ surfTriVerts d := fun d => by simp [surfTriVerts]
    have hVert3 : ∀ d : R3 × R3 × R3, d.2.2 ∈ surfTriVerts d := fun d => by simp [surfTriVerts]
    have hNotAllZ2Zero : ∀ d ∈ tris, ¬ (d.1 2 = 0 ∧ d.2.1 2 = 0 ∧ d.2.2 2 = 0) := by
      intro d hd ⟨hz1, hz2, hz3⟩
      have hp_z0 : ∀ p ∈ surfTriVerts d, p 2 = 0 := by
        intro p hp
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact hz1
        · exact hz2
        · exact hz3
      obtain ⟨k, σ, hσ, hFace⟩ := hFaces d hd
      have hd1_k : d.1 k = σ := (hFace d.1 (hVert1 d)).2
      fin_cases k
      · have hCol : Collinear ℝ (surfTriVerts d) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨d.1, BraidClosure.mkR3 0 1 0, ?_⟩
          intro p hp
          refine ⟨p 1 - d.1 1, ?_⟩
          rw [vadd_eq_add]
          have hp0 : p 0 = σ := (hFace p hp).2
          have hd10 : d.1 0 = σ := hd1_k
          have hp2 : p 2 = 0 := hp_z0 p hp
          ext i
          fin_cases i
          · change p 0 = (p 1 - d.1 1) * (BraidClosure.mkR3 0 1 0) 0 + d.1 0
            rw [hMk0, hp0, hd10]; ring
          · change p 1 = (p 1 - d.1 1) * (BraidClosure.mkR3 0 1 0) 1 + d.1 1
            rw [hMk1]; ring
          · change p 2 = (p 1 - d.1 1) * (BraidClosure.mkR3 0 1 0) 2 + d.1 2
            rw [hMk2, hp2, hz1]; ring
        exact hConf.2.1 d hd hCol
      · have hCol : Collinear ℝ (surfTriVerts d) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨d.1, BraidClosure.mkR3 1 0 0, ?_⟩
          intro p hp
          refine ⟨p 0 - d.1 0, ?_⟩
          rw [vadd_eq_add]
          have hp1 : p 1 = σ := (hFace p hp).2
          have hd11 : d.1 1 = σ := hd1_k
          have hp2 : p 2 = 0 := hp_z0 p hp
          ext i
          fin_cases i
          · change p 0 = (p 0 - d.1 0) * (BraidClosure.mkR3 1 0 0) 0 + d.1 0
            rw [hMk0]; ring
          · change p 1 = (p 0 - d.1 0) * (BraidClosure.mkR3 1 0 0) 1 + d.1 1
            rw [hMk1, hp1, hd11]; ring
          · change p 2 = (p 0 - d.1 0) * (BraidClosure.mkR3 1 0 0) 2 + d.1 2
            rw [hMk2, hp2, hz1]; ring
        exact hConf.2.1 d hd hCol
      · have hd12 : d.1 2 = σ := hd1_k
        rw [hz1] at hd12
        rcases hσ with rfl | rfl <;> linarith
    have hInnerE2 : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 1) x = x 2 := by
      intro x
      rw [hInnerMk]
      ring
    have hEquivSign : ∀ d ∈ tris,
        (∀ x ∈ surfTriHull d, x 2 ≤ 0) ∨ (∀ x ∈ surfTriHull d, 0 ≤ x 2) := by
      intro d hd
      rcases hSign d hd (BraidClosure.mkR3 0 0 1, (0 : ℝ)) hPlane0 with hle | hge
      · left
        intro x hx
        have h := hle x hx
        dsimp only at h
        rwa [hInnerE2 x] at h
      · right
        intro x hx
        have h := hge x hx
        dsimp only at h
        rwa [hInnerE2 x] at h
    let keepUpper : R3 × R3 × R3 → Bool := fun d => decide (0 < d.1 2 + d.2.1 2 + d.2.2 2)
    let tris_plus : List (R3 × R3 × R3) := tris.filter keepUpper
    have hHullVert : ∀ d : R3 × R3 × R3, ∀ v ∈ surfTriVerts d, v ∈ surfTriHull d :=
      fun d v hv => subset_convexHull ℝ (surfTriVerts d) hv
    have hPlusHullNonneg : ∀ d ∈ tris_plus, ∀ x ∈ surfTriHull d, 0 ≤ x 2 := by
      intro d hd x hx
      obtain ⟨hd_tris, hd_keep⟩ := List.mem_filter.mp hd
      have hsum_pos : 0 < d.1 2 + d.2.1 2 + d.2.2 2 := of_decide_eq_true hd_keep
      rcases hEquivSign d hd_tris with hle | hge
      · exfalso
        have h1 := hle d.1 (hHullVert d d.1 (hVert1 d))
        have h2 := hle d.2.1 (hHullVert d d.2.1 (hVert2 d))
        have h3 := hle d.2.2 (hHullVert d d.2.2 (hVert3 d))
        linarith
      · exact hge x hx
    have hStrictUpperSub : ∀ z ∈ plCubeBdry 1, 0 < z 2 → z ∈ surfCarrier tris_plus := by
      intro z hz hz_pos
      have hz_carr : z ∈ surfCarrier tris := by rwa [hCarr]
      simp only [surfCarrier, Set.mem_iUnion] at hz_carr ⊢
      obtain ⟨d, hd_tris, hz_hull⟩ := hz_carr
      rcases hEquivSign d hd_tris with hle | hge
      · exfalso
        linarith [hle z hz_hull]
      · have h1 := hge d.1 (hHullVert d d.1 (hVert1 d))
        have h2 := hge d.2.1 (hHullVert d d.2.1 (hVert2 d))
        have h3 := hge d.2.2 (hHullVert d d.2.2 (hVert3 d))
        have hsum_pos : 0 < d.1 2 + d.2.1 2 + d.2.2 2 := by
          by_contra hnot
          have hall0 : d.1 2 = 0 ∧ d.2.1 2 = 0 ∧ d.2.2 2 = 0 :=
            ⟨by linarith, by linarith, by linarith⟩
          exact hNotAllZ2Zero d hd_tris hall0
        have hd_plus : d ∈ tris_plus := List.mem_filter.mpr ⟨hd_tris, decide_eq_true hsum_pos⟩
        exact ⟨d, hd_plus, hz_hull⟩
    have hClosedHull : ∀ d : R3 × R3 × R3, IsClosed (surfTriHull d) := by
      intro d
      have hFin : (surfTriVerts d).Finite :=
        ((Set.finite_singleton d.2.2).insert d.2.1).insert d.1
      exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed
    have hClosedCarrier : ∀ L : List (R3 × R3 × R3), IsClosed (surfCarrier L) := by
      intro L
      induction L with
      | nil =>
          have hEmpty : surfCarrier [] = ∅ := by ext x; simp [surfCarrier]
          rw [hEmpty]
          exact isClosed_empty
      | cons d ds ih =>
          have hCons : surfCarrier (d :: ds) = surfTriHull d ∪ surfCarrier ds := by
            ext x; simp [surfCarrier]
          rw [hCons]
          exact (hClosedHull d).union ih
    have hCarrPlus : surfCarrier tris_plus = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 2} := by
      apply Set.Subset.antisymm
      · intro x hx
        have hx' := hx
        simp only [surfCarrier, Set.mem_iUnion] at hx'
        obtain ⟨d, hd_plus, hx_hull⟩ := hx'
        have hd_tris : d ∈ tris := (List.mem_filter.mp hd_plus).1
        have hx_carr : x ∈ surfCarrier tris := by
          simp only [surfCarrier, Set.mem_iUnion]
          exact ⟨d, hd_tris, hx_hull⟩
        rw [hCarr] at hx_carr
        exact ⟨hx_carr, hPlusHullNonneg d hd_plus x hx_hull⟩
      · rintro x ⟨hx_bdry, hx2⟩
        rcases lt_or_eq_of_le hx2 with hx_pos | hx_zero
        · exact hStrictUpperSub x hx_bdry hx_pos
        · by_contra hx_not
          have hOpenCompl : IsOpen ((surfCarrier tris_plus)ᶜ) :=
            isOpen_compl_iff.mpr (hClosedCarrier tris_plus)
          obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenCompl x hx_not
          let t : ℝ := min (ε / 2) 1
          have ht_pos : 0 < t := lt_min (by linarith) zero_lt_one
          have ht_le1 : t ≤ 1 := min_le_right _ _
          have ht_lt_ε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          let z_t : R3 := BraidClosure.mkR3 (x 0) (x 1) t
          rcases hx_bdry with ⟨hx_cube, hx_not_open⟩
          have hzt_cube : z_t ∈ closedCube3 1 := by
            intro i
            fin_cases i
            · change |z_t 0| ≤ 1; rw [show z_t 0 = x 0 from rfl]; exact hx_cube 0
            · change |z_t 1| ≤ 1; rw [show z_t 1 = x 1 from rfl]; exact hx_cube 1
            · change |z_t 2| ≤ 1; rw [show z_t 2 = t from rfl, abs_of_pos ht_pos]; exact ht_le1
          have hzt_not_open : z_t ∉ openCube3 1 := by
            intro hzt_open
            apply hx_not_open
            intro i
            fin_cases i
            · change |x 0| < 1; exact hzt_open 0
            · change |x 1| < 1; exact hzt_open 1
            · change |x 2| < 1; rw [← hx_zero]; norm_num
          have hzt_mem : z_t ∈ surfCarrier tris_plus :=
            hStrictUpperSub z_t ⟨hzt_cube, hzt_not_open⟩ ht_pos
          have hdist : dist z_t x = t := hVertDist x t hx_zero.symm ht_pos
          have hzt_ball : z_t ∈ Metric.ball x ε := by
            rw [Metric.mem_ball, hdist]
            exact ht_lt_ε
          exact hBall hzt_ball hzt_mem
    have hPlusNeNil : tris_plus ≠ [] := by
      intro hNil
      let z_top : R3 := BraidClosure.mkR3 0 0 1
      have htop_cube : z_top ∈ closedCube3 1 := by
        intro i
        fin_cases i <;> simp [z_top, BraidClosure.mkR3]
      have htop_not_open : z_top ∉ openCube3 1 := by
        intro ho
        have h2 := ho 2
        simp [z_top, BraidClosure.mkR3] at h2
      have htop_mem : z_top ∈ surfCarrier tris_plus := by
        rw [hCarrPlus]
        refine ⟨⟨htop_cube, htop_not_open⟩, ?_⟩
        simp [z_top, BraidClosure.mkR3]
      rw [hNil] at htop_mem
      simp [surfCarrier] at htop_mem
    refine ⟨tris_plus, ?_, hCarrPlus, ?_, ?_, ?_⟩
    · refine ⟨hPlusNeNil, ?_, hConf.2.2.1.filter keepUpper, ?_⟩
      · intro d hd
        exact hConf.2.1 d (List.mem_filter.mp hd).1
      · intro t₁ ht₁ t₂ ht₂
        exact hConf.2.2.2 t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1
    · intro d hd
      exact hFaces d (List.mem_filter.mp hd).1
    · intro d hd v hv
      exact hPlusHullNonneg d hd v (hHullVert d v hv)
    · intro d hd p hp
      exact hSign d (List.mem_filter.mp hd).1 p hp

  have hConj2 : ∃ cells_std : List PolyCell3, IsPolyCellPartition stdTetSet3 cells_std := by
    let H_std : PolyCell3 :=
      [(BraidClosure.mkR3 (-1) 0 0, 0),
       (BraidClosure.mkR3 0 (-1) 0, 0),
       (BraidClosure.mkR3 0 0 (-1), 0),
       (BraidClosure.mkR3 1 1 1, 1)]
    have hCellStdEq : polyCellSet H_std = stdTetSet3 := by
      ext u
      simp only [polyCellSet, stdTetSet3, H_std, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        have h0 := h (BraidClosure.mkR3 (-1) 0 0, 0) (Or.inl rfl)
        have h1 := h (BraidClosure.mkR3 0 (-1) 0, 0) (Or.inr (Or.inl rfl))
        have h2 := h (BraidClosure.mkR3 0 0 (-1), 0) (Or.inr (Or.inr (Or.inl rfl)))
        have h3 := h (BraidClosure.mkR3 1 1 1, 1) (Or.inr (Or.inr (Or.inr rfl)))
        dsimp only at h0 h1 h2 h3
        rw [hInnerMk] at h0 h1 h2 h3
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨hu0, hu1, hu2, husum⟩ p hp
        rcases hp with rfl | rfl | rfl | rfl <;>
        · dsimp only
          rw [hInnerMk]
          linarith
    let U_tet : Set R3 := {u : R3 | 0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ u 0 + u 1 + u 2 < 1}
    have hOpenU : IsOpen U_tet := by
      have hEq : U_tet =
          {u : R3 | 0 < u 0} ∩ {u : R3 | 0 < u 1} ∩
          {u : R3 | 0 < u 2} ∩ {u : R3 | u 0 + u 1 + u 2 < 1} := by
        ext u
        simp only [U_tet, Set.mem_ofPred_eq, Set.mem_inter_iff]
        tauto
      rw [hEq]
      exact (((isOpen_lt continuous_const (hCont_coord 0)).inter
              (isOpen_lt continuous_const (hCont_coord 1))).inter
              (isOpen_lt continuous_const (hCont_coord 2))).inter
              (isOpen_lt (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)) continuous_const)
    have hSubU : U_tet ⊆ polyCellSet H_std := by
      rw [hCellStdEq]
      rintro u ⟨hu0, hu1, hu2, husum⟩
      exact ⟨le_of_lt hu0, le_of_lt hu1, le_of_lt hu2, le_of_lt husum⟩
    have hIntNe : (interior (polyCellSet H_std)).Nonempty := by
      let u_bary : R3 := BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 4)
      have hu_mem : u_bary ∈ U_tet := by
        change 0 < u_bary 0 ∧ 0 < u_bary 1 ∧ 0 < u_bary 2 ∧ u_bary 0 + u_bary 1 + u_bary 2 < 1
        rw [show u_bary 0 = 1 / 4 from rfl, show u_bary 1 = 1 / 4 from rfl,
            show u_bary 2 = 1 / 4 from rfl]
        norm_num
      exact ⟨u_bary, interior_maximal hSubU hOpenU hu_mem⟩
    refine ⟨[H_std], ?_, ?_, ?_⟩
    · intro H hH
      rw [List.mem_singleton.mp hH]
      exact hIntNe
    · intro i j hij
      exfalso
      apply hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact Fin.ext (by omega)
    · ext u
      simp [hCellStdEq]

  have hConj3 : ∀ a₀ a₁ a₂ a₃ : R3,
      det3Vec (a₁ - a₀) (a₂ - a₀) (a₃ - a₀) ≠ 0 →
      ∃ E E_inv : R3 →ᵃ[ℝ] R3,
        (∀ u : R3, E_inv (E u) = u) ∧
        (∀ y : R3, E (E_inv y) = y) ∧
        (∀ u : R3, E u = (1 - u 0 - u 1 - u 2) • a₀ + u 0 • a₁ + u 1 • a₂ + u 2 • a₃) := by
    intro a₀ a₁ a₂ a₃ hD
    let v₁ : R3 := a₁ - a₀
    let v₂ : R3 := a₂ - a₀
    let v₃ : R3 := a₃ - a₀
    let D : ℝ := det3Vec v₁ v₂ v₃
    have hD' : D ≠ 0 := hD
    let n₁ : R3 := crossR3 v₂ v₃
    let n₂ : R3 := crossR3 v₃ v₁
    let n₃ : R3 := crossR3 v₁ v₂
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let L_fwd : R3 →ₗ[ℝ] R3 := {
      toFun := fun u => u 0 • v₁ + u 1 • v₂ + u 2 • v₃
      map_add' := fun x y => by
        ext i
        change (x 0 + y 0) * v₁ i + (x 1 + y 1) * v₂ i + (x 2 + y 2) * v₃ i =
          (x 0 * v₁ i + x 1 * v₂ i + x 2 * v₃ i) + (y 0 * v₁ i + y 1 * v₂ i + y 2 * v₃ i)
        ring
      map_smul' := fun r x => by
        ext i
        change (r * x 0) * v₁ i + (r * x 1) * v₂ i + (r * x 2) * v₃ i =
          r * (x 0 * v₁ i + x 1 * v₂ i + x 2 * v₃ i)
        ring
    }
    let E : R3 →ᵃ[ℝ] R3 := L_fwd.toAffineMap + AffineMap.const ℝ R3 a₀
    let L_inv : R3 →ₗ[ℝ] R3 := {
      toFun := fun z =>
        (inner ℝ n₁ z / D) • e₀ + (inner ℝ n₂ z / D) • e₁ + (inner ℝ n₃ z / D) • e₂
      map_add' := fun x y => by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add]
    }
    let E_inv : R3 →ᵃ[ℝ] R3 := L_inv.toAffineMap + AffineMap.const ℝ R3 (-L_inv a₀)
    have hE_apply : ∀ u : R3, E u = L_fwd u + a₀ := fun _ => rfl
    have hEinv_apply : ∀ y : R3, E_inv y = L_inv (y - a₀) := by
      intro y
      change L_inv y + -L_inv a₀ = L_inv (y - a₀)
      rw [map_sub, sub_eq_add_neg]
    have hLinv0 : ∀ z : R3, (L_inv z) 0 = inner ℝ n₁ z / D := by
      intro z
      change (inner ℝ n₁ z / D) * e₀ 0 + (inner ℝ n₂ z / D) * e₁ 0 + (inner ℝ n₃ z / D) * e₂ 0 = _
      rw [show e₀ 0 = 1 from rfl, show e₁ 0 = 0 from rfl, show e₂ 0 = 0 from rfl]
      ring
    have hLinv1 : ∀ z : R3, (L_inv z) 1 = inner ℝ n₂ z / D := by
      intro z
      change (inner ℝ n₁ z / D) * e₀ 1 + (inner ℝ n₂ z / D) * e₁ 1 + (inner ℝ n₃ z / D) * e₂ 1 = _
      rw [show e₀ 1 = 0 from rfl, show e₁ 1 = 1 from rfl, show e₂ 1 = 0 from rfl]
      ring
    have hLinv2 : ∀ z : R3, (L_inv z) 2 = inner ℝ n₃ z / D := by
      intro z
      change (inner ℝ n₁ z / D) * e₀ 2 + (inner ℝ n₂ z / D) * e₁ 2 + (inner ℝ n₃ z / D) * e₂ 2 = _
      rw [show e₀ 2 = 0 from rfl, show e₁ 2 = 0 from rfl, show e₂ 2 = 1 from rfl]
      ring
    have hCrossInner : ∀ p q z : R3, inner ℝ (crossR3 p q) z = det3Vec z p q := by
      intro p q z
      dsimp only [crossR3, det3Vec]
      rw [hInnerMk]
      ring
    refine ⟨E, E_inv, ?_, ?_, ?_⟩
    · intro u
      rw [hE_apply u, hEinv_apply, add_sub_cancel_right]
      have h1 : inner ℝ n₁ (L_fwd u) = u 0 * D := by
        rw [hCrossInner]
        dsimp only [det3Vec, D]
        change (u 0 * v₁ 0 + u 1 * v₂ 0 + u 2 * v₃ 0) * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) -
            (u 0 * v₁ 1 + u 1 * v₂ 1 + u 2 * v₃ 1) * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) +
            (u 0 * v₁ 2 + u 1 * v₂ 2 + u 2 * v₃ 2) * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0) =
          u 0 * (v₁ 0 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) -
            v₁ 1 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) +
            v₁ 2 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0))
        ring
      have h2 : inner ℝ n₂ (L_fwd u) = u 1 * D := by
        rw [hCrossInner]
        dsimp only [det3Vec, D]
        change (u 0 * v₁ 0 + u 1 * v₂ 0 + u 2 * v₃ 0) * (v₃ 1 * v₁ 2 - v₃ 2 * v₁ 1) -
            (u 0 * v₁ 1 + u 1 * v₂ 1 + u 2 * v₃ 1) * (v₃ 0 * v₁ 2 - v₃ 2 * v₁ 0) +
            (u 0 * v₁ 2 + u 1 * v₂ 2 + u 2 * v₃ 2) * (v₃ 0 * v₁ 1 - v₃ 1 * v₁ 0) =
          u 1 * (v₁ 0 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) -
            v₁ 1 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) +
            v₁ 2 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0))
        ring
      have h3 : inner ℝ n₃ (L_fwd u) = u 2 * D := by
        rw [hCrossInner]
        dsimp only [det3Vec, D]
        change (u 0 * v₁ 0 + u 1 * v₂ 0 + u 2 * v₃ 0) * (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) -
            (u 0 * v₁ 1 + u 1 * v₂ 1 + u 2 * v₃ 1) * (v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0) +
            (u 0 * v₁ 2 + u 1 * v₂ 2 + u 2 * v₃ 2) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) =
          u 2 * (v₁ 0 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) -
            v₁ 1 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) +
            v₁ 2 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0))
        ring
      ext i
      fin_cases i
      · change (L_inv (L_fwd u)) 0 = u 0
        rw [hLinv0, h1, mul_div_cancel_right₀ _ hD']
      · change (L_inv (L_fwd u)) 1 = u 1
        rw [hLinv1, h2, mul_div_cancel_right₀ _ hD']
      · change (L_inv (L_fwd u)) 2 = u 2
        rw [hLinv2, h3, mul_div_cancel_right₀ _ hD']
    · intro y
      let z : R3 := y - a₀
      rw [hEinv_apply y, hE_apply]
      change L_fwd (L_inv z) + a₀ = y
      have hCramer : ∀ i : Fin 3,
          det3Vec z v₂ v₃ * v₁ i + det3Vec z v₃ v₁ * v₂ i + det3Vec z v₁ v₂ * v₃ i = z i * D := by
        intro i
        fin_cases i
        · change det3Vec z v₂ v₃ * v₁ 0 + det3Vec z v₃ v₁ * v₂ 0 + det3Vec z v₁ v₂ * v₃ 0 = z 0 * D
          dsimp only [det3Vec, D]; ring
        · change det3Vec z v₂ v₃ * v₁ 1 + det3Vec z v₃ v₁ * v₂ 1 + det3Vec z v₁ v₂ * v₃ 1 = z 1 * D
          dsimp only [det3Vec, D]; ring
        · change det3Vec z v₂ v₃ * v₁ 2 + det3Vec z v₃ v₁ * v₂ 2 + det3Vec z v₁ v₂ * v₃ 2 = z 2 * D
          dsimp only [det3Vec, D]; ring
      ext i
      change ((L_inv z) 0 * v₁ i + (L_inv z) 1 * v₂ i + (L_inv z) 2 * v₃ i) + a₀ i = y i
      rw [hLinv0, hLinv1, hLinv2, hCrossInner, hCrossInner, hCrossInner]
      have hdiv : (det3Vec z v₂ v₃ / D) * v₁ i + (det3Vec z v₃ v₁ / D) * v₂ i +
          (det3Vec z v₁ v₂ / D) * v₃ i = z i := by
        calc (det3Vec z v₂ v₃ / D) * v₁ i + (det3Vec z v₃ v₁ / D) * v₂ i +
              (det3Vec z v₁ v₂ / D) * v₃ i
            = (det3Vec z v₂ v₃ * v₁ i + det3Vec z v₃ v₁ * v₂ i + det3Vec z v₁ v₂ * v₃ i) / D := by
                ring
          _ = (z i * D) / D := by rw [hCramer i]
          _ = z i := mul_div_cancel_right₀ _ hD'
      rw [hdiv]
      change (y i - a₀ i) + a₀ i = y i
      ring
    · intro u
      rw [hE_apply u]
      ext i
      change (u 0 * (a₁ i - a₀ i) + u 1 * (a₂ i - a₀ i) + u 2 * (a₃ i - a₀ i)) + a₀ i =
        (1 - u 0 - u 1 - u 2) * a₀ i + u 0 * a₁ i + u 1 * a₂ i + u 2 * a₃ i
      ring

  exact ⟨hConj1, hConj2, hConj3⟩


theorem simplicial_star_cone_normals_and_ray_uniqueness : ∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3),
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      L_v (Pi.single v 1) = 0 →
      Set.InjOn L_v (K.closedStar v) →
      (∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) →
      ∃ conePlanes : List (R3 × ℝ),
        (∀ t ∈ K.tets, ∀ u ∈ stdTetSet3,
          zhStdTetEmbed K.n t u ∈ zhSimplexCarrier K.n (zhTetFinset t)) ∧
        (∀ w ∈ K.closedStar v, L_v w ≠ 0 →
          w v < 1 ∧
          ∃ w₀ ∈ K.closedStar v, w₀ v = 0 ∧ L_v w = (1 - w v) • L_v w₀) ∧
        (∀ q : R3, q ≠ 0 → (∃ c : ℝ, 0 < c ∧ c • q ∈ L_v '' K.closedStar v) →
          ∃! tw : ℝ × (Fin K.n → ℝ),
            0 < tw.1 ∧ tw.2 ∈ K.closedStar v ∧ tw.2 v = 0 ∧ L_v tw.2 = tw.1 • q) ∧
        (∀ d : R3 × R3 × R3,
          ¬ Collinear ℝ (surfTriVerts d) →
          (∃ k : Fin 3, ∃ σ : ℝ,
            (σ = 1 ∨ σ = -1) ∧ ∀ q ∈ surfTriVerts d, q ∈ closedCube3 1 ∧ q k = σ) →
          (∃ c : ℝ, 0 < c ∧
            c • ((1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2) ∈
              L_v '' K.closedStar v) →
          (∀ p ∈ conePlanes,
            (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)) →
          ∃ t ∈ K.tets, v ∈ zhTetFinset t ∧
            ∀ q ∈ surfTriVerts d,
              ∃ τ : ℝ, ∃ w : Fin K.n → ℝ,
                0 < τ ∧
                w ∈ zhSimplexCarrier K.n (zhTetFinset t) ∧
                w v = 0 ∧
                L_v w = τ • q) :=
by
  classical
  intro K v L_v hCard4 hLv0 hInjLv hDetLv

  
  have hSingleMemSimp : ∀ {s : Finset (Fin K.n)} {i : Fin K.n},
      i ∈ s → Pi.single i (1 : ℝ) ∈ zhSimplexCarrier K.n s := by
    intro s i hi
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    · exact Fintype.sum_pi_single' i (1 : ℝ)
    · intro k hk
      have hne : k ≠ i := fun h => hk (h ▸ hi)
      exact Pi.single_eq_of_ne hne 1

  have hComb2Simp : ∀ {s : Finset (Fin K.n)} {w₁ w₂ : Fin K.n → ℝ} {a b : ℝ},
      w₁ ∈ zhSimplexCarrier K.n s →
      w₂ ∈ zhSimplexCarrier K.n s →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      a • w₁ + b • w₂ ∈ zhSimplexCarrier K.n s := by
    intro s w₁ w₂ a b hw₁ hw₂ ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro k
      change 0 ≤ a * w₁ k + b * w₂ k
      exact add_nonneg (mul_nonneg ha (hw₁.1 k)) (mul_nonneg hb (hw₂.1 k))
    · have hsum_eq : (∑ k : Fin K.n, (a • w₁ + b • w₂) k) =
          a * (∑ k : Fin K.n, w₁ k) + b * (∑ k : Fin K.n, w₂ k) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      rw [hsum_eq, hw₁.2.1, hw₂.2.1]
      linarith
    · intro k hk
      change a * w₁ k + b * w₂ k = 0
      rw [hw₁.2.2 k hk, hw₂.2.2 k hk]
      ring

  have hComb4Simp : ∀ {s : Finset (Fin K.n)} {w₀ w₁ w₂ w₃ : Fin K.n → ℝ}
      {c₀ c₁ c₂ c₃ : ℝ},
      w₀ ∈ zhSimplexCarrier K.n s →
      w₁ ∈ zhSimplexCarrier K.n s →
      w₂ ∈ zhSimplexCarrier K.n s →
      w₃ ∈ zhSimplexCarrier K.n s →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
      c₀ + c₁ + c₂ + c₃ = 1 →
      c₀ • w₀ + c₁ • w₁ + c₂ • w₂ + c₃ • w₃ ∈ zhSimplexCarrier K.n s := by
    intro s w₀ w₁ w₂ w₃ c₀ c₁ c₂ c₃ hw₀ hw₁ hw₂ hw₃ hc₀ hc₁ hc₂ hc₃ hcsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change 0 ≤ c₀ * w₀ i + c₁ * w₁ i + c₂ * w₂ i + c₃ * w₃ i
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hc₀ (hw₀.1 i))
        (mul_nonneg hc₁ (hw₁.1 i))) (mul_nonneg hc₂ (hw₂.1 i))) (mul_nonneg hc₃ (hw₃.1 i))
    · have hsum_eq : (∑ i : Fin K.n, (c₀ • w₀ + c₁ • w₁ + c₂ • w₂ + c₃ • w₃) i) =
          c₀ * (∑ i : Fin K.n, w₀ i) + c₁ * (∑ i : Fin K.n, w₁ i) +
          c₂ * (∑ i : Fin K.n, w₂ i) + c₃ * (∑ i : Fin K.n, w₃ i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      rw [hsum_eq, hw₀.2.1, hw₁.2.1, hw₂.2.1, hw₃.2.1]
      linarith
    · intro i hi
      change c₀ * w₀ i + c₁ * w₁ i + c₂ * w₂ i + c₃ * w₃ i = 0
      rw [hw₀.2.2 i hi, hw₁.2.2 i hi, hw₂.2.2 i hi, hw₃.2.2 i hi]
      ring

  have hStdMem : ∀ t ∈ K.tets, ∀ u ∈ stdTetSet3,
      zhStdTetEmbed K.n t u ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
    intro t _ht u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    change (1 - u 0 - u 1 - u 2) • Pi.single t.1 (1 : ℝ) +
      u 0 • Pi.single t.2.1 (1 : ℝ) +
      u 1 • Pi.single t.2.2.1 (1 : ℝ) +
      u 2 • Pi.single t.2.2.2 (1 : ℝ) ∈ zhSimplexCarrier K.n (zhTetFinset t)
    exact hComb4Simp
      (hSingleMemSimp (by simp [zhTetFinset]))
      (hSingleMemSimp (by simp [zhTetFinset]))
      (hSingleMemSimp (by simp [zhTetFinset]))
      (hSingleMemSimp (by simp [zhTetFinset]))
      (by linarith) hu0 hu1 hu2 (by ring)

  
  have hLinkProj : ∀ w ∈ K.closedStar v, L_v w ≠ 0 →
      w v < 1 ∧ ∃ w₀ ∈ K.closedStar v, w₀ v = 0 ∧ L_v w = (1 - w v) • L_v w₀ := by
    rintro w ⟨t, ht, hv_t, hw_simp⟩ hLw_ne
    have hw_le1 : w v ≤ 1 := by
      rw [← hw_simp.2.1]
      exact Finset.single_le_sum (fun i _ => hw_simp.1 i) (Finset.mem_univ v)
    have hw_lt1 : w v < 1 := by
      by_contra hnot
      have hw_eq1 : w v = 1 := by linarith
      have hw_single : w = Pi.single v (1 : ℝ) := by
        ext i
        by_cases hi : i = v
        · subst hi
          rw [Pi.single_eq_same]
          exact hw_eq1
        · rw [Pi.single_eq_of_ne hi]
          have hpair_le : ∑ k ∈ ({v, i} : Finset (Fin K.n)), w k ≤ ∑ k : Fin K.n, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hw_simp.1 k)
          rw [Finset.sum_pair (Ne.symm hi), hw_simp.2.1, hw_eq1] at hpair_le
          have hwi_nonneg : 0 ≤ w i := hw_simp.1 i
          linarith
      apply hLw_ne
      rw [hw_single, hLv0]
    have h1wv_pos : 0 < 1 - w v := by linarith
    have h1wv_ne : 1 - w v ≠ 0 := ne_of_gt h1wv_pos
    let w₀ : Fin K.n → ℝ := fun i => if i = v then 0 else (1 - w v)⁻¹ * w i
    have hw₀_v0 : w₀ v = 0 := by
      dsimp only [w₀]
      simp only [↓reduceIte]
    have hw_decomp : w = w v • Pi.single v (1 : ℝ) + (1 - w v) • w₀ := by
      ext i
      dsimp only [w₀]
      by_cases hi : i = v
      · subst hi
        simp [Pi.single_eq_same]
      · simp only [hi, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hi, mul_zero, zero_add, ← mul_assoc,
          mul_inv_cancel₀ h1wv_ne, one_mul]
    have hLw_eq : L_v w = (1 - w v) • L_v w₀ := by
      conv_lhs => rw [hw_decomp]
      rw [map_add, map_smul, map_smul, hLv0, smul_zero, zero_add]
    have hw₀_simp : w₀ ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [w₀]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1wv_pos)) (hw_simp.1 i)
      · have hsum_w : (∑ i : Fin K.n, w i) =
            w v * (∑ i : Fin K.n, (Pi.single v (1 : ℝ) : Fin K.n → ℝ) i) +
            (1 - w v) * (∑ i : Fin K.n, w₀ i) := by
          conv_lhs => rw [hw_decomp]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [hw_simp.2.1, Fintype.sum_pi_single' v (1 : ℝ), mul_one] at hsum_w
        have hmul_zero : (1 - w v) * ((∑ i : Fin K.n, w₀ i) - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul_zero with hbad | hgood
        · exact False.elim (h1wv_ne hbad)
        · linarith
      · intro i hi
        dsimp only [w₀]
        split_ifs
        · rfl
        · rw [hw_simp.2.2 i hi, mul_zero]
    exact ⟨hw_lt1, w₀, ⟨t, ht, hv_t, hw₀_simp⟩, hw₀_v0, hLw_eq⟩

  
  have hRayUniq : ∀ q : R3, q ≠ 0 → (∃ c : ℝ, 0 < c ∧ c • q ∈ L_v '' K.closedStar v) →
      ∃! tw : ℝ × (Fin K.n → ℝ),
        0 < tw.1 ∧ tw.2 ∈ K.closedStar v ∧ tw.2 v = 0 ∧ L_v tw.2 = tw.1 • q := by
    rintro q hq ⟨c, hc_pos, ⟨w_hit, hw_hit_star, hLw_hit⟩⟩
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hcq_ne : c • q ≠ 0 := smul_ne_zero hc_ne hq
    have hLw_ne : L_v w_hit ≠ 0 := fun h0 => hcq_ne (hLw_hit.symm.trans h0)
    obtain ⟨hw_lt1, w₀, hw₀_star, hw₀_v0, hLw_proj⟩ := hLinkProj w_hit hw_hit_star hLw_ne
    have h1wv_pos : 0 < 1 - w_hit v := by linarith
    have h1wv_ne : 1 - w_hit v ≠ 0 := ne_of_gt h1wv_pos
    let τ : ℝ := c / (1 - w_hit v)
    have hτ_pos : 0 < τ := div_pos hc_pos h1wv_pos
    have hLw₀_eq : L_v w₀ = τ • q := by
      calc L_v w₀
          = (1 - w_hit v)⁻¹ • ((1 - w_hit v) • L_v w₀) := by
              rw [smul_smul, inv_mul_cancel₀ h1wv_ne, one_smul]
        _ = (1 - w_hit v)⁻¹ • L_v w_hit := by rw [← hLw_proj]
        _ = (1 - w_hit v)⁻¹ • (c • q) := by rw [hLw_hit]
        _ = τ • q := by
              dsimp only [τ]
              rw [smul_smul, inv_mul_eq_div]
    have hEx : 0 < τ ∧ w₀ ∈ K.closedStar v ∧ w₀ v = 0 ∧ L_v w₀ = τ • q :=
      ⟨hτ_pos, hw₀_star, hw₀_v0, hLw₀_eq⟩
    have hUniqLe : ∀ {τ₁ τ₂ : ℝ} {w₁ w₂ : Fin K.n → ℝ},
        (0 < τ₁ ∧ w₁ ∈ K.closedStar v ∧ w₁ v = 0 ∧ L_v w₁ = τ₁ • q) →
        (0 < τ₂ ∧ w₂ ∈ K.closedStar v ∧ w₂ v = 0 ∧ L_v w₂ = τ₂ • q) →
        τ₁ ≤ τ₂ → τ₁ = τ₂ ∧ w₁ = w₂ := by
      rintro τ₁ τ₂ w₁ w₂ ⟨hτ₁, hw₁_star, hw₁_v0, hLw₁⟩ ⟨hτ₂, ⟨t₂, ht₂, hv_t₂, hw₂_simp⟩, hw₂_v0, hLw₂⟩ hle
      have hτ₂_ne : τ₂ ≠ 0 := ne_of_gt hτ₂
      let θ : ℝ := τ₁ / τ₂
      have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hτ₁) (le_of_lt hτ₂)
      have hθ1 : θ ≤ 1 := (div_le_one hτ₂).mpr hle
      let w₂' : Fin K.n → ℝ := (1 - θ) • Pi.single v (1 : ℝ) + θ • w₂
      have hw₂'_simp : w₂' ∈ zhSimplexCarrier K.n (zhTetFinset t₂) :=
        hComb2Simp (hSingleMemSimp hv_t₂) hw₂_simp (by linarith) hθ0 (by ring)
      have hw₂'_star : w₂' ∈ K.closedStar v := ⟨t₂, ht₂, hv_t₂, hw₂'_simp⟩
      have hLw₂' : L_v w₂' = L_v w₁ := by
        dsimp only [w₂', θ]
        rw [map_add, map_smul, map_smul, hLv0, hLw₂, smul_zero, zero_add, smul_smul,
          div_mul_cancel₀ τ₁ hτ₂_ne, hLw₁]
      have hw_eq : w₂' = w₁ := hInjLv hw₂'_star hw₁_star hLw₂'
      have hv_eval : w₂' v = w₁ v := congrFun hw_eq v
      change (1 - θ) * (Pi.single v (1 : ℝ) : Fin K.n → ℝ) v + θ * w₂ v = w₁ v at hv_eval
      rw [Pi.single_eq_same, hw₂_v0, hw₁_v0] at hv_eval
      have hθ_eq1 : θ = 1 := by linarith
      have hτ_eq : τ₁ = τ₂ := (div_eq_one_iff_eq hτ₂_ne).mp hθ_eq1
      have hw_eq12 : w₁ = w₂ := by
        rw [← hw_eq]
        dsimp only [w₂']
        rw [hθ_eq1]
        simp
      exact ⟨hτ_eq, hw_eq12⟩
    refine ⟨(τ, w₀), hEx, ?_⟩
    rintro ⟨τ', w'⟩ htw'
    rcases le_total τ' τ with hle | hge
    · obtain ⟨h1, h2⟩ := hUniqLe htw' hEx hle
      exact Prod.ext h1 h2
    · obtain ⟨h1, h2⟩ := hUniqLe hEx htw' hge
      exact Prod.ext h1.symm h2.symm

  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  have hInnerMk : ∀ (a b c : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
    intro a b c y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change y 0 * (BraidClosure.mkR3 a b c) 0 +
        y 1 * (BraidClosure.mkR3 a b c) 1 +
        y 2 * (BraidClosure.mkR3 a b c) 2 =
      a * y 0 + b * y 1 + c * y 2
    rw [hMk0, hMk1, hMk2]
    ring

  have hInnerCross : ∀ (u w y : R3), inner ℝ (crossR3 u w) y = det3Vec y u w := by
    intro u w y
    unfold crossR3 det3Vec
    rw [hInnerMk]
    ring

  have hCramer1 : ∀ (p₁ p₂ p₃ : R3),
      inner ℝ (crossR3 p₂ p₃) p₁ = det3Vec p₁ p₂ p₃ ∧
      inner ℝ (crossR3 p₂ p₃) p₂ = 0 ∧
      inner ℝ (crossR3 p₂ p₃) p₃ = 0 := by
    intro p₁ p₂ p₃
    rw [hInnerCross, hInnerCross, hInnerCross]
    unfold det3Vec
    refine ⟨rfl, by ring, by ring⟩

  have hCramer2 : ∀ (p₁ p₂ p₃ : R3),
      inner ℝ (crossR3 p₃ p₁) p₁ = 0 ∧
      inner ℝ (crossR3 p₃ p₁) p₂ = det3Vec p₁ p₂ p₃ ∧
      inner ℝ (crossR3 p₃ p₁) p₃ = 0 := by
    intro p₁ p₂ p₃
    rw [hInnerCross, hInnerCross, hInnerCross]
    unfold det3Vec
    refine ⟨by ring, by ring, by ring⟩

  have hCramer3 : ∀ (p₁ p₂ p₃ : R3),
      inner ℝ (crossR3 p₁ p₂) p₁ = 0 ∧
      inner ℝ (crossR3 p₁ p₂) p₂ = 0 ∧
      inner ℝ (crossR3 p₁ p₂) p₃ = det3Vec p₁ p₂ p₃ := by
    intro p₁ p₂ p₃
    rw [hInnerCross, hInnerCross, hInnerCross]
    unfold det3Vec
    refine ⟨by ring, by ring, by ring⟩

  have hCramerPoly : ∀ (p₁ p₂ p₃ y : R3),
      inner ℝ (crossR3 p₂ p₃) y • p₁ +
      inner ℝ (crossR3 p₃ p₁) y • p₂ +
      inner ℝ (crossR3 p₁ p₂) y • p₃ =
      det3Vec p₁ p₂ p₃ • y := by
    intro p₁ p₂ p₃ y
    ext i
    fin_cases i
    · change inner ℝ (crossR3 p₂ p₃) y * p₁ 0 +
          inner ℝ (crossR3 p₃ p₁) y * p₂ 0 +
          inner ℝ (crossR3 p₁ p₂) y * p₃ 0 =
        det3Vec p₁ p₂ p₃ * y 0
      rw [hInnerCross, hInnerCross, hInnerCross]
      unfold det3Vec
      ring
    · change inner ℝ (crossR3 p₂ p₃) y * p₁ 1 +
          inner ℝ (crossR3 p₃ p₁) y * p₂ 1 +
          inner ℝ (crossR3 p₁ p₂) y * p₃ 1 =
        det3Vec p₁ p₂ p₃ * y 1
      rw [hInnerCross, hInnerCross, hInnerCross]
      unfold det3Vec
      ring
    · change inner ℝ (crossR3 p₂ p₃) y * p₁ 2 +
          inner ℝ (crossR3 p₃ p₁) y * p₂ 2 +
          inner ℝ (crossR3 p₁ p₂) y * p₃ 2 =
        det3Vec p₁ p₂ p₃ * y 2
      rw [hInnerCross, hInnerCross, hInnerCross]
      unfold det3Vec
      ring

  
  let p : Fin K.n → R3 := fun i => L_v (Pi.single i 1)
  have hp_v : p v = 0 := hLv0

  let linkTripleRaw : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      (Fin K.n × Fin K.n × Fin K.n) := fun t =>
    if v = t.1 then (t.2.1, t.2.2.1, t.2.2.2)
    else if v = t.2.1 then (t.1, t.2.2.1, t.2.2.2)
    else if v = t.2.2.1 then (t.1, t.2.1, t.2.2.2)
    else (t.1, t.2.1, t.2.2.1)

  let orientLink : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      (Fin K.n × Fin K.n × Fin K.n) := fun t =>
    let z := linkTripleRaw t
    if 0 < det3Vec (p z.1) (p z.2.1) (p z.2.2) then z else (z.1, z.2.2, z.2.1)

  let conePlanes : List (R3 × ℝ) :=
    K.tets.flatMap (fun t =>
      let z := orientLink t
      [(crossR3 (p z.2.1) (p z.2.2), (0 : ℝ)),
       (crossR3 (p z.2.2) (p z.1), (0 : ℝ)),
       (crossR3 (p z.1) (p z.2.1), (0 : ℝ))])

  have hCard3_le : ∀ a b c : Fin K.n, ({a, b, c} : Finset (Fin K.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin K.n)).card
        ≤ ({b, c} : Finset (Fin K.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin K.n)).card + 1 + 1 := by
          linarith [Finset.card_insert_le b ({c} : Finset (Fin K.n))]
      _ = 3 := by rw [Finset.card_singleton]

  have hTetDistinct : ∀ t ∈ K.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hc4 : (zhTetFinset t).card = 4 := hCard4 t ht
    have hne : ∀ (a b c : Fin K.n), zhTetFinset t = {a, b, c} → False := by
      intro a b c hEq
      have hle : (zhTetFinset t).card ≤ 3 := hEq ▸ hCard3_le a b c
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hne t.2.1 t.2.2.1 t.2.2.2 (by ext k; simp [zhTetFinset, h])
    · intro h; exact hne t.2.1 t.2.2.1 t.2.2.2 (by ext k; simp [zhTetFinset, h])
    · intro h; exact hne t.2.1 t.2.2.1 t.2.2.2 (by ext k; simp [zhTetFinset, h])
    · intro h; exact hne t.1 t.2.2.1 t.2.2.2 (by ext k; simp [zhTetFinset, h])
    · intro h; exact hne t.1 t.2.2.1 t.2.2.2 (by ext k; simp [zhTetFinset, h])
    · intro h; exact hne t.1 t.2.1 t.2.2.2 (by ext k; simp [zhTetFinset, h])

  have hSubR3 : ∀ (u w : R3) (i : Fin 3), (u - w) i = u i - w i := fun _ _ _ => rfl
  have hZeroR3 : ∀ (i : Fin 3), (0 : R3) i = 0 := fun _ => rfl

  have hSlot0 : ∀ A B C : R3, det3Vec (A - 0) (B - 0) (C - 0) = det3Vec A B C := by
    intro A B C; unfold det3Vec; simp only [hSubR3, hZeroR3]; ring
  have hSlot1 : ∀ A B C : R3, det3Vec (0 - A) (B - A) (C - A) = - det3Vec A B C := by
    intro A B C; unfold det3Vec; simp only [hSubR3, hZeroR3]; ring
  have hSlot2 : ∀ A B C : R3, det3Vec (B - A) (0 - A) (C - A) = det3Vec A B C := by
    intro A B C; unfold det3Vec; simp only [hSubR3, hZeroR3]; ring
  have hSlot3 : ∀ A B C : R3, det3Vec (B - A) (C - A) (0 - A) = - det3Vec A B C := by
    intro A B C; unfold det3Vec; simp only [hSubR3, hZeroR3]; ring
  have hDetSwap : ∀ A B C : R3, det3Vec A C B = - det3Vec A B C := by
    intro A B C; unfold det3Vec; ring

  have hOrientSpec : ∀ t ∈ K.tets, v ∈ zhTetFinset t →
      let z := orientLink t
      (v ≠ z.1 ∧ v ≠ z.2.1 ∧ v ≠ z.2.2 ∧ z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2) ∧
      zhTetFinset t = {v, z.1, z.2.1, z.2.2} ∧
      0 < det3Vec (p z.1) (p z.2.1) (p z.2.2) := by
    intro t ht hv_t
    rcases hTetDistinct t ht with ⟨h01, h02, h03, h12, h13, h23⟩
    have hDet_ne : det3Vec (p t.2.1 - p t.1) (p t.2.2.1 - p t.1) (p t.2.2.2 - p t.1) ≠ 0 :=
      hDetLv t ht hv_t
    have hv_cases : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2.1 ∨ v = t.2.2.2 := by
      simpa [zhTetFinset] using hv_t
    let r := linkTripleRaw t
    have hRaw :
        (v ≠ r.1 ∧ v ≠ r.2.1 ∧ v ≠ r.2.2 ∧ r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2) ∧
        zhTetFinset t = {v, r.1, r.2.1, r.2.2} ∧
        det3Vec (p r.1) (p r.2.1) (p r.2.2) ≠ 0 := by
      dsimp only [r, linkTripleRaw]
      split_ifs with hv0 hv1 hv2
      · refine ⟨⟨hv0 ▸ h01, hv0 ▸ h02, hv0 ▸ h03, h12, h13, h23⟩, ?_, ?_⟩
        · ext k; simp [zhTetFinset, hv0]
        · have hEq : det3Vec (p t.2.1 - p t.1) (p t.2.2.1 - p t.1) (p t.2.2.2 - p t.1) =
              det3Vec (p t.2.1) (p t.2.2.1) (p t.2.2.2) := by
            rw [← hv0, hp_v]; exact hSlot0 _ _ _
          exact hEq ▸ hDet_ne
      · refine ⟨⟨hv0, hv1 ▸ h12, hv1 ▸ h13, h02, h03, h23⟩, ?_, ?_⟩
        · ext k; simp [zhTetFinset, hv1]; tauto
        · have hEq : det3Vec (p t.2.1 - p t.1) (p t.2.2.1 - p t.1) (p t.2.2.2 - p t.1) =
              - det3Vec (p t.1) (p t.2.2.1) (p t.2.2.2) := by
            rw [← hv1, hp_v]; exact hSlot1 _ _ _
          intro h0
          apply hDet_ne
          rw [hEq, h0, neg_zero]
      · refine ⟨⟨hv0, hv1, hv2 ▸ h23, h01, h03, h13⟩, ?_, ?_⟩
        · ext k; simp [zhTetFinset, hv2]; tauto
        · have hEq : det3Vec (p t.2.1 - p t.1) (p t.2.2.1 - p t.1) (p t.2.2.2 - p t.1) =
              det3Vec (p t.1) (p t.2.1) (p t.2.2.2) := by
            rw [← hv2, hp_v]; exact hSlot2 _ _ _
          exact hEq ▸ hDet_ne
      · have hv3 : v = t.2.2.2 := by
          rcases hv_cases with h | h | h | h
          · exact False.elim (hv0 h)
          · exact False.elim (hv1 h)
          · exact False.elim (hv2 h)
          · exact h
        refine ⟨⟨hv0, hv1, hv2, h01, h02, h12⟩, ?_, ?_⟩
        · ext k; simp [zhTetFinset, hv3]; tauto
        · have hEq : det3Vec (p t.2.1 - p t.1) (p t.2.2.1 - p t.1) (p t.2.2.2 - p t.1) =
              - det3Vec (p t.1) (p t.2.1) (p t.2.2.1) := by
            rw [← hv3, hp_v]; exact hSlot3 _ _ _
          intro h0
          apply hDet_ne
          rw [hEq, h0, neg_zero]
    rcases hRaw with ⟨⟨hrv1, hrv2, hrv3, hr12, hr13, hr23⟩, hrSet, hrDetNe⟩
    change (let z := if 0 < det3Vec (p r.1) (p r.2.1) (p r.2.2) then r else (r.1, r.2.2, r.2.1)
      (v ≠ z.1 ∧ v ≠ z.2.1 ∧ v ≠ z.2.2 ∧ z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2) ∧
      zhTetFinset t = {v, z.1, z.2.1, z.2.2} ∧
      0 < det3Vec (p z.1) (p z.2.1) (p z.2.2))
    split_ifs with hpos
    · exact ⟨⟨hrv1, hrv2, hrv3, hr12, hr13, hr23⟩, hrSet, hpos⟩
    · refine ⟨⟨hrv1, hrv3, hrv2, hr13, hr12, Ne.symm hr23⟩, ?_, ?_⟩
      · rw [hrSet]; ext k; simp; tauto
      · have hneg : det3Vec (p r.1) (p r.2.1) (p r.2.2) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hrDetNe
        rw [hDetSwap]
        linarith

  
  have hTriSingleCone : ∀ d : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts d) →
      (∃ k : Fin 3, ∃ σ : ℝ,
        (σ = 1 ∨ σ = -1) ∧ ∀ q ∈ surfTriVerts d, q ∈ closedCube3 1 ∧ q k = σ) →
      (∃ c : ℝ, 0 < c ∧
        c • ((1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2) ∈
          L_v '' K.closedStar v) →
      (∀ pl ∈ conePlanes,
        (∀ x ∈ surfTriHull d, inner ℝ pl.1 x ≤ pl.2) ∨
        (∀ x ∈ surfTriHull d, pl.2 ≤ inner ℝ pl.1 x)) →
      ∃ t ∈ K.tets, v ∈ zhTetFinset t ∧
        ∀ q ∈ surfTriVerts d,
          ∃ τ : ℝ, ∃ w : Fin K.n → ℝ,
            0 < τ ∧
            w ∈ zhSimplexCarrier K.n (zhTetFinset t) ∧
            w v = 0 ∧
            L_v w = τ • q := by
    rintro d _hNotCol ⟨k_face, σ_face, hσ_face, hFace⟩
      ⟨c, hc_pos, ⟨w_c, ⟨t, ht, hv_t, hw_c_simp⟩, hLw_c⟩⟩ hSignDef
    refine ⟨t, ht, hv_t, ?_⟩
    let q_c : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
    let z := orientLink t
    let z₁ := z.1
    let z₂ := z.2.1
    let z₃ := z.2.2
    let p₁ : R3 := p z₁
    let p₂ : R3 := p z₂
    let p₃ : R3 := p z₃
    let n₁ : R3 := crossR3 p₂ p₃
    let n₂ : R3 := crossR3 p₃ p₁
    let n₃ : R3 := crossR3 p₁ p₂
    let D : ℝ := det3Vec p₁ p₂ p₃
    have hOri :
        (v ≠ z₁ ∧ v ≠ z₂ ∧ v ≠ z₃ ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃) ∧
        zhTetFinset t = {v, z₁, z₂, z₃} ∧
        0 < D := hOrientSpec t ht hv_t
    rcases hOri with ⟨⟨hv1, hv2, hv3, h12, h13, h23⟩, hSet_t, hD_pos⟩
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos

    
    have hw_c_eq : w_c =
        w_c v • Pi.single v (1 : ℝ) +
        w_c z₁ • Pi.single z₁ (1 : ℝ) +
        w_c z₂ • Pi.single z₂ (1 : ℝ) +
        w_c z₃ • Pi.single z₃ (1 : ℝ) := by
      ext i
      change w_c i =
        w_c v * (Pi.single v (1 : ℝ) : Fin K.n → ℝ) i +
        w_c z₁ * (Pi.single z₁ (1 : ℝ) : Fin K.n → ℝ) i +
        w_c z₂ * (Pi.single z₂ (1 : ℝ) : Fin K.n → ℝ) i +
        w_c z₃ * (Pi.single z₃ (1 : ℝ) : Fin K.n → ℝ) i
      simp only [Pi.single_apply]
      by_cases hi0 : i = v
      · rw [hi0]; simp [hv1, hv2, hv3]
      · by_cases hi1 : i = z₁
        · rw [hi1]; simp [Ne.symm hv1, h12, h13]
        · by_cases hi2 : i = z₂
          · rw [hi2]; simp [Ne.symm hv2, Ne.symm h12, h23]
          · by_cases hi3 : i = z₃
            · rw [hi3]; simp [Ne.symm hv3, Ne.symm h13, Ne.symm h23]
            · have hnot : i ∉ zhTetFinset t := by
                rw [hSet_t]
                simp [hi0, hi1, hi2, hi3]
              rw [hw_c_simp.2.2 i hnot]
              simp [hi0, hi1, hi2, hi3]

    have hcq_eq : c • q_c = w_c z₁ • p₁ + w_c z₂ • p₂ + w_c z₃ • p₃ := by
      rw [← hLw_c]
      conv_lhs => rw [hw_c_eq]
      simp only [map_add, map_smul, hLv0, smul_zero, zero_add]
      rfl

    
    obtain ⟨hc11, hc12, hc13⟩ := hCramer1 p₁ p₂ p₃
    obtain ⟨hc21, hc22, hc23⟩ := hCramer2 p₁ p₂ p₃
    obtain ⟨hc31, hc32, hc33⟩ := hCramer3 p₁ p₂ p₃

    have hqc_n1 : 0 ≤ inner ℝ n₁ q_c := by
      have hmul : 0 ≤ c * inner ℝ n₁ q_c := by
        calc 0 ≤ w_c z₁ * D := mul_nonneg (hw_c_simp.1 z₁) (le_of_lt hD_pos)
          _ = w_c z₁ * inner ℝ n₁ p₁ + w_c z₂ * inner ℝ n₁ p₂ + w_c z₃ * inner ℝ n₁ p₃ := by
                rw [hc11, hc12, hc13]; ring
          _ = inner ℝ n₁ (w_c z₁ • p₁ + w_c z₂ • p₂ + w_c z₃ • p₃) := by
                simp only [inner_add_right, real_inner_smul_right]
          _ = inner ℝ n₁ (c • q_c) := by rw [← hcq_eq]
          _ = c * inner ℝ n₁ q_c := real_inner_smul_right n₁ q_c c
      exact (mul_nonneg_iff_of_pos_left hc_pos).mp hmul

    have hqc_n2 : 0 ≤ inner ℝ n₂ q_c := by
      have hmul : 0 ≤ c * inner ℝ n₂ q_c := by
        calc 0 ≤ w_c z₂ * D := mul_nonneg (hw_c_simp.1 z₂) (le_of_lt hD_pos)
          _ = w_c z₁ * inner ℝ n₂ p₁ + w_c z₂ * inner ℝ n₂ p₂ + w_c z₃ * inner ℝ n₂ p₃ := by
                rw [hc21, hc22, hc23]; ring
          _ = inner ℝ n₂ (w_c z₁ • p₁ + w_c z₂ • p₂ + w_c z₃ • p₃) := by
                simp only [inner_add_right, real_inner_smul_right]
          _ = inner ℝ n₂ (c • q_c) := by rw [← hcq_eq]
          _ = c * inner ℝ n₂ q_c := real_inner_smul_right n₂ q_c c
      exact (mul_nonneg_iff_of_pos_left hc_pos).mp hmul

    have hqc_n3 : 0 ≤ inner ℝ n₃ q_c := by
      have hmul : 0 ≤ c * inner ℝ n₃ q_c := by
        calc 0 ≤ w_c z₃ * D := mul_nonneg (hw_c_simp.1 z₃) (le_of_lt hD_pos)
          _ = w_c z₁ * inner ℝ n₃ p₁ + w_c z₂ * inner ℝ n₃ p₂ + w_c z₃ * inner ℝ n₃ p₃ := by
                rw [hc31, hc32, hc33]; ring
          _ = inner ℝ n₃ (w_c z₁ • p₁ + w_c z₂ • p₂ + w_c z₃ • p₃) := by
                simp only [inner_add_right, real_inner_smul_right]
          _ = inner ℝ n₃ (c • q_c) := by rw [← hcq_eq]
          _ = c * inner ℝ n₃ q_c := real_inner_smul_right n₃ q_c c
      exact (mul_nonneg_iff_of_pos_left hc_pos).mp hmul

    
    have hSignTransfer : ∀ n : R3, (n, (0 : ℝ)) ∈ conePlanes → 0 ≤ inner ℝ n q_c →
        ∀ q ∈ surfTriVerts d, 0 ≤ inner ℝ n q := by
      intro n hmem hqc_nonneg q hq
      have hd1 : d.1 ∈ surfTriHull d :=
        subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
      have hd2 : d.2.1 ∈ surfTriHull d :=
        subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
      have hd3 : d.2.2 ∈ surfTriHull d :=
        subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
      have hqc_expand : inner ℝ n q_c =
          (1 / 3 : ℝ) * inner ℝ n d.1 +
          (1 / 3 : ℝ) * inner ℝ n d.2.1 +
          (1 / 3 : ℝ) * inner ℝ n d.2.2 := by
        dsimp only [q_c]
        simp only [inner_add_right, real_inner_smul_right]
      rcases hSignDef (n, 0) hmem with hLe | hGe
      · have h1 : inner ℝ n d.1 ≤ 0 := hLe d.1 hd1
        have h2 : inner ℝ n d.2.1 ≤ 0 := hLe d.2.1 hd2
        have h3 : inner ℝ n d.2.2 ≤ 0 := hLe d.2.2 hd3
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;> linarith
      · exact hGe q (subset_convexHull ℝ (surfTriVerts d) hq)

    have hn1_mem : (n₁, (0 : ℝ)) ∈ conePlanes :=
      List.mem_flatMap.mpr ⟨t, ht, by simp [n₁, p₂, p₃, z₂, z₃, z]⟩
    have hn2_mem : (n₂, (0 : ℝ)) ∈ conePlanes :=
      List.mem_flatMap.mpr ⟨t, ht, by simp [n₂, p₃, p₁, z₃, z₁, z]⟩
    have hn3_mem : (n₃, (0 : ℝ)) ∈ conePlanes :=
      List.mem_flatMap.mpr ⟨t, ht, by simp [n₃, p₁, p₂, z₁, z₂, z]⟩

    
    intro q hq
    have hqn1 : 0 ≤ inner ℝ n₁ q := hSignTransfer n₁ hn1_mem hqc_n1 q hq
    have hqn2 : 0 ≤ inner ℝ n₂ q := hSignTransfer n₂ hn2_mem hqc_n2 q hq
    have hqn3 : 0 ≤ inner ℝ n₃ q := hSignTransfer n₃ hn3_mem hqc_n3 q hq

    have hq_ne : q ≠ 0 := by
      have hqk : q k_face = σ_face := (hFace q hq).2
      rintro rfl
      have h0 : (0 : ℝ) = σ_face := hqk
      rcases hσ_face with rfl | rfl <;> norm_num at h0

    let b₁ : ℝ := inner ℝ n₁ q / D
    let b₂ : ℝ := inner ℝ n₂ q / D
    let b₃ : ℝ := inner ℝ n₃ q / D
    have hb₁ : 0 ≤ b₁ := div_nonneg hqn1 (le_of_lt hD_pos)
    have hb₂ : 0 ≤ b₂ := div_nonneg hqn2 (le_of_lt hD_pos)
    have hb₃ : 0 ≤ b₃ := div_nonneg hqn3 (le_of_lt hD_pos)

    have hb_eq : b₁ • p₁ + b₂ • p₂ + b₃ • p₃ = q := by
      have hpoly : D⁻¹ • (inner ℝ n₁ q • p₁ + inner ℝ n₂ q • p₂ + inner ℝ n₃ q • p₃) =
          D⁻¹ • (D • q) :=
        congrArg (fun u : R3 => D⁻¹ • u) (hCramerPoly p₁ p₂ p₃ q)
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ hD_ne, one_smul, inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div] at hpoly
      exact hpoly

    let S : ℝ := b₁ + b₂ + b₃
    have hS_pos : 0 < S := by
      by_contra hnot
      have hb10 : b₁ = 0 := by dsimp only [S] at hnot; linarith
      have hb20 : b₂ = 0 := by dsimp only [S] at hnot; linarith
      have hb30 : b₃ = 0 := by dsimp only [S] at hnot; linarith
      apply hq_ne
      rw [← hb_eq, hb10, hb20, hb30]
      simp

    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    let τ : ℝ := S⁻¹
    have hτ_pos : 0 < τ := inv_pos.mpr hS_pos
    let w : Fin K.n → ℝ :=
      (0 : ℝ) • Pi.single v (1 : ℝ) +
      (τ * b₁) • Pi.single z₁ (1 : ℝ) +
      (τ * b₂) • Pi.single z₂ (1 : ℝ) +
      (τ * b₃) • Pi.single z₃ (1 : ℝ)

    have hw_simp : w ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
      refine hComb4Simp
        (hSingleMemSimp hv_t)
        (hSingleMemSimp (by rw [hSet_t]; simp))
        (hSingleMemSimp (by rw [hSet_t]; simp))
        (hSingleMemSimp (by rw [hSet_t]; simp))
        le_rfl
        (mul_nonneg (le_of_lt hτ_pos) hb₁)
        (mul_nonneg (le_of_lt hτ_pos) hb₂)
        (mul_nonneg (le_of_lt hτ_pos) hb₃) ?_
      calc 0 + τ * b₁ + τ * b₂ + τ * b₃
          = S⁻¹ * S := by dsimp only [τ, S]; ring
        _ = 1 := inv_mul_cancel₀ hS_ne

    have hw_v0 : w v = 0 := by
      change 0 * (Pi.single v (1 : ℝ) : Fin K.n → ℝ) v +
        (τ * b₁) * (Pi.single z₁ (1 : ℝ) : Fin K.n → ℝ) v +
        (τ * b₂) * (Pi.single z₂ (1 : ℝ) : Fin K.n → ℝ) v +
        (τ * b₃) * (Pi.single z₃ (1 : ℝ) : Fin K.n → ℝ) v = 0
      simp [hv1, hv2, hv3]

    have hLw : L_v w = τ • q := by
      dsimp only [w]
      simp only [map_add, map_smul, hLv0, smul_zero, zero_add]
      change (τ * b₁) • p₁ + (τ * b₂) • p₂ + (τ * b₃) • p₃ = τ • q
      rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, hb_eq]

    exact ⟨τ, w, hτ_pos, hw_simp, hw_v0, hLw⟩

  exact ⟨conePlanes, hStdMem, hLinkProj, hRayUniq, hTriSingleCone⟩

