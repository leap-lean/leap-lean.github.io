import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part14

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem std_meridian_to_frame6_isotopy (hAvoidIso : AvoidPLChainIsoProp) (B_init : Knot)
    (hB_avoid : Disjoint (Set.range B_init.curve) rbgInitAvoid3)
    (hB_corr : Disjoint (Set.range B_init.curve) meridianCorridor3) :
    ∃ G_init G₆ : Knot,
      IsStdMeridian G_init ∧
      G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ) ∧
      Disjoint (Set.range G₆.curve) rInTorus3 ∧
      RBGAnnulusChain B_init 0 G_init 0 B_init 0 G₆ 0 :=
by
  have hPart1 :
      (∀ (avoid : Set R3), IsClosed avoid →
        ∀ (Γ : ℝ → ℝ → R3), IsSmoothKnotFamily Γ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ t)) avoid) →
        ∃ Ψ : AmbientIsotopy,
          (∀ t : ℝ, ∀ x ∈ avoid, Ψ.H t x = x) ∧
          Ψ.H 1 '' Set.range (Γ 0) = Set.range (Γ 1)) ∧
      (∃ (meridianSqCWVerts : List R3) (G_sq G₆ : Knot) (Γ₂ : ℝ → ℝ → R3),
        meridianSqCWVerts = ([(48, 0, 16), (80, 0, 16), (80, 0, -16), (48, 0, -16)] :
          List (ℤ × ℤ × ℤ)).map q64ToR3 ∧
        IsSimplePoly meridianSqCWVerts ∧
        ValidRoundingRadius meridianSqCWVerts (1 / 1024 : ℝ) ∧
        G_sq.curve = smoothCornerRound meridianSqCWVerts (1 / 1024 : ℝ) ∧
        G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ) ∧
        Disjoint (Set.range G₆.curve) rInTorus3 ∧
        IsSmoothKnotFamily Γ₂ ∧
        Set.range (Γ₂ 0) = Set.range G_sq.curve ∧
        Set.range (Γ₂ 1) = Set.range G₆.curve ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Disjoint (Set.range (Γ₂ t)) rbgTorus3 ∧
          Set.range (Γ₂ t) ⊆ meridianCorridor3) := by
    have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    have hConvLo : ∀ (lo u v α β : ℝ),
        0 ≤ α → 0 ≤ β → α + β = 1 → lo ≤ u → lo ≤ v → lo ≤ α * u + β * v := by
      intro lo u v α β hα hβ hαβ hu hv
      calc lo = (α + β) * lo := by rw [hαβ, one_mul]
        _ = α * lo + β * lo := by ring
        _ ≤ α * u + β * v :=
          add_le_add (mul_le_mul_of_nonneg_left hu hα) (mul_le_mul_of_nonneg_left hv hβ)
    have hConvHi : ∀ (hi u v α β : ℝ),
        0 ≤ α → 0 ≤ β → α + β = 1 → u ≤ hi → v ≤ hi → α * u + β * v ≤ hi := by
      intro hi u v α β hα hβ hαβ hu hv
      calc α * u + β * v ≤ α * hi + β * hi :=
          add_le_add (mul_le_mul_of_nonneg_left hu hα) (mul_le_mul_of_nonneg_left hv hβ)
        _ = (α + β) * hi := by ring
        _ = hi := by rw [hαβ, one_mul]
    refine ⟨?_, ?_⟩
    · intro avoid hClosed Γ hFam hAvoid
      let AmbIsoFixing : Set R3 → Set R3 → Prop := fun A B =>
        ∃ Ψ : AmbientIsotopy, (∀ t : ℝ, ∀ x ∈ avoid, Ψ.H t x = x) ∧ Ψ.H 1 '' A = B
      have hSymm : ∀ {A B : Set R3}, AmbIsoFixing A B → AmbIsoFixing B A := by
        rintro A B ⟨Ψ, hFix, hImg⟩
        refine ⟨{
          H := Ψ.Hinv
          Hinv := Ψ.H
          smooth := Ψ.smooth_inv
          smooth_inv := Ψ.smooth
          inv_left := Ψ.inv_right
          inv_right := Ψ.inv_left
          start := by
            funext x
            calc Ψ.Hinv 0 x = Ψ.Hinv 0 (Ψ.H 0 x) := by rw [Ψ.start]; rfl
              _ = x := Ψ.inv_left 0 x
        }, ?_, ?_⟩
        · intro t x hx
          calc Ψ.Hinv t x = Ψ.Hinv t (Ψ.H t x) := by rw [hFix t x hx]
            _ = x := Ψ.inv_left t x
        · change Ψ.Hinv 1 '' B = A
          rw [← hImg, Set.image_image]
          simp only [Ψ.inv_left 1, Set.image_id']
      have hTrans : ∀ {A B C : Set R3},
          AmbIsoFixing A B → AmbIsoFixing B C → AmbIsoFixing A C := by
        rintro A B C ⟨Ψ₁, hFix₁, hImg₁⟩ ⟨Ψ₂, hFix₂, hImg₂⟩
        refine ⟨{
          H := fun t x => Ψ₂.H t (Ψ₁.H t x)
          Hinv := fun t x => Ψ₁.Hinv t (Ψ₂.Hinv t x)
          smooth := by
            have heq : Function.uncurry (fun t x => Ψ₂.H t (Ψ₁.H t x)) =
                (Function.uncurry Ψ₂.H) ∘
                  (fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₁.H p)) := rfl
            rw [heq]
            exact Ψ₂.smooth.comp (contDiff_fst.prodMk Ψ₁.smooth)
          smooth_inv := by
            have heq : Function.uncurry (fun t x => Ψ₁.Hinv t (Ψ₂.Hinv t x)) =
                (Function.uncurry Ψ₁.Hinv) ∘
                  (fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₂.Hinv p)) := rfl
            rw [heq]
            exact Ψ₁.smooth_inv.comp (contDiff_fst.prodMk Ψ₂.smooth_inv)
          inv_left := fun t x => by
            rw [Ψ₂.inv_left t (Ψ₁.H t x), Ψ₁.inv_left t x]
          inv_right := fun t x => by
            rw [Ψ₁.inv_right t (Ψ₂.Hinv t x), Ψ₂.inv_right t x]
          start := by
            funext x
            change Ψ₂.H 0 (Ψ₁.H 0 x) = x
            rw [Ψ₁.start, Ψ₂.start]
            rfl
        }, ?_, ?_⟩
        · intro t x hx
          change Ψ₂.H t (Ψ₁.H t x) = x
          rw [hFix₁ t x hx, hFix₂ t x hx]
        · change (fun x => Ψ₂.H 1 (Ψ₁.H 1 x)) '' A = C
          rw [← Set.image_image, hImg₁, hImg₂]
      have hLocal : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
          ∃ δ_t : ℝ, 0 < δ_t ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ_t →
              AmbIsoFixing (Set.range (Γ t₀)) (Set.range (Γ t)) := by
        intro t₀ ht₀
        let K₀ : Knot := {
          curve := Γ t₀
          smooth := hFam.1.comp (contDiff_const.prodMk contDiff_id)
          periodic := hFam.2.1 t₀ ht₀
          injOn := hFam.2.2.1 t₀ ht₀
          immersion := hFam.2.2.2 t₀ ht₀
        }
        obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
          knot_solid_torus_tubular_nhd K₀
        have hCore_img : Φ '' stdUnitCircle = Set.range (Γ t₀) := by
          unfold stdUnitCircle
          rw [← Set.range_comp]
          ext y
          simp only [Set.mem_range, Function.comp_apply]
          constructor
          · rintro ⟨θ, rfl⟩; exact ⟨θ, (hΦ_core θ).symm⟩
          · rintro ⟨θ, rfl⟩; exact ⟨θ, hΦ_core θ⟩
        obtain ⟨r₁, hr₁_pos, hr₁_le, hDisj_r₁, hSec⟩ :=
          knot_family_avoiding_tubular_sections avoid hClosed Γ hFam t₀ ht₀ (hAvoid t₀ ht₀)
            r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff hΦ_core
        obtain ⟨δ_sec, hδ_sec_pos, hIso⟩ :=
          supported_solid_torus_section_isotopy r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff
            r₁ hr₁_pos hr₁_le
        obtain ⟨δ_t, hδ_t_pos, hSec_δ⟩ := hSec δ_sec hδ_sec_pos
        refine ⟨δ_t, hδ_t_pos, ?_⟩
        intro t ht h_lt
        obtain ⟨ξ, hξ_diff, hξ_per, hξ_bd, hξ_img⟩ := hSec_δ t ht h_lt
        obtain ⟨Ψ, hΨ_supp, hΨ_img⟩ := hIso ξ hξ_diff hξ_per hξ_bd
        refine ⟨Ψ, ?_, ?_⟩
        · intro t' x hx
          exact hΨ_supp t' x (Set.disjoint_right.mp hDisj_r₁ hx)
        · rw [← hCore_img, hΨ_img, hξ_img]
      classical
      let δ : ℝ → ℝ := fun s =>
        if hs : s ∈ Set.Icc (0 : ℝ) 1 then (hLocal s hs).choose else 1
      have hδ_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < δ s := by
        intro s hs; simp only [δ, dif_pos hs]; exact (hLocal s hs).choose_spec.1
      have hδ_spec : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1),
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - s| < δ s →
            AmbIsoFixing (Set.range (Γ s)) (Set.range (Γ t)) := by
        intro s hs t ht hlt
        simp only [δ, dif_pos hs] at hlt
        exact (hLocal s hs).choose_spec.2 t ht hlt
      let S : Set ℝ :=
        {s ∈ Set.Icc (0 : ℝ) 1 | AmbIsoFixing (Set.range (Γ 0)) (Set.range (Γ s))}
      let U : Set ℝ := ⋃ s ∈ S, Metric.ball s (δ s)
      let V : Set ℝ := ⋃ s ∈ Set.Icc (0 : ℝ) 1 \ S, Metric.ball s (δ s)
      have hOpenU : IsOpen U := isOpen_biUnion fun s _ => Metric.isOpen_ball
      have hOpenV : IsOpen V := isOpen_biUnion fun s _ => Metric.isOpen_ball
      have hCov : Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
        intro t ht
        by_cases htS : t ∈ S
        · exact Or.inl (Set.mem_biUnion htS (Metric.mem_ball_self (hδ_pos t ht)))
        · exact Or.inr (Set.mem_biUnion ⟨ht, htS⟩ (Metric.mem_ball_self (hδ_pos t ht)))
      have hDisjUV : Set.Icc (0 : ℝ) 1 ∩ (U ∩ V) = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ht, hU, hV⟩
        rcases Set.mem_iUnion₂.mp hU with ⟨s₁, hs₁, hball₁⟩
        rcases Set.mem_iUnion₂.mp hV with ⟨s₂, hs₂, hball₂⟩
        rw [Metric.mem_ball, Real.dist_eq] at hball₁ hball₂
        have h0_t : AmbIsoFixing (Set.range (Γ 0)) (Set.range (Γ t)) :=
          hTrans hs₁.2 (hδ_spec s₁ hs₁.1 t ht hball₁)
        have ht_s₂ : AmbIsoFixing (Set.range (Γ t)) (Set.range (Γ s₂)) :=
          hSymm (hδ_spec s₂ hs₂.1 t ht hball₂)
        exact hs₂.2 ⟨hs₂.1, hTrans h0_t ht_s₂⟩
      have hConn := (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc)
        U V hOpenU hOpenV hCov hDisjUV
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hSubU : Set.Icc (0 : ℝ) 1 ⊆ U := by
        rcases hConn with hU | hV
        · exact hU
        · exfalso
          rcases Set.mem_iUnion₂.mp (hV h0_mem) with ⟨s₂, hs₂, hball₂⟩
          rw [Metric.mem_ball, Real.dist_eq] at hball₂
          exact hs₂.2 ⟨hs₂.1, hSymm (hδ_spec s₂ hs₂.1 0 h0_mem hball₂)⟩
      rcases Set.mem_iUnion₂.mp (hSubU h1_mem) with ⟨s₁, hs₁, hball₁⟩
      rw [Metric.mem_ball, Real.dist_eq] at hball₁
      exact hTrans hs₁.2 (hδ_spec s₁ hs₁.1 1 h1_mem hball₁)
    · have hPl4 : ∀ (a b c d : R3),
          (∀ s ∈ Set.Ico (0 : ℝ) 1, plCurve [a, b, c, d] s = (1 - s) • a + s • b) ∧
          (∀ s ∈ Set.Ico (1 : ℝ) 2, plCurve [a, b, c, d] s = (2 - s) • b + (s - 1) • c) ∧
          (∀ s ∈ Set.Ico (2 : ℝ) 3, plCurve [a, b, c, d] s = (3 - s) • c + (s - 2) • d) ∧
          (∀ s ∈ Set.Ico (3 : ℝ) 4, plCurve [a, b, c, d] s = (4 - s) • d + (s - 3) • a) ∧
          (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
            plCurve [a, b, c, d] (-ε) = ε • d + (1 - ε) • a) := by
        intro a b c d
        have hlen : ([a, b, c, d] : List R3).length = 4 := rfl
        have hne : ([a, b, c, d] : List R3).length ≠ 0 := by simp
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          have hf1 : Int.floor (s / 4) = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
          have hs' : s - (4 : ℝ) * (Int.floor (s / 4) : ℝ) = s := by rw [hf1]; ring
          have hf2 : Int.floor s = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
          unfold plCurve
          rw [dif_neg hne]
          simp only [hlen, Nat.cast_ofNat, hs', hf2]
          dsimp; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
        · intro s hs
          have hf1 : Int.floor (s / 4) = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
          have hs' : s - (4 : ℝ) * (Int.floor (s / 4) : ℝ) = s := by rw [hf1]; ring
          have hf2 : Int.floor s = 1 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
          unfold plCurve
          rw [dif_neg hne]
          simp only [hlen, Nat.cast_ofNat, hs', hf2]
          dsimp; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
        · intro s hs
          have hf1 : Int.floor (s / 4) = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
          have hs' : s - (4 : ℝ) * (Int.floor (s / 4) : ℝ) = s := by rw [hf1]; ring
          have hf2 : Int.floor s = 2 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
          unfold plCurve
          rw [dif_neg hne]
          simp only [hlen, Nat.cast_ofNat, hs', hf2]
          dsimp; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
        · intro s hs
          have hf1 : Int.floor (s / 4) = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
          have hs' : s - (4 : ℝ) * (Int.floor (s / 4) : ℝ) = s := by rw [hf1]; ring
          have hf2 : Int.floor s = 3 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
          unfold plCurve
          rw [dif_neg hne]
          simp only [hlen, Nat.cast_ofNat, hs', hf2]
          dsimp; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
        · intro ε hpos hle
          have hf1 : Int.floor (-ε / 4) = -1 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          have hs' : -ε - (4 : ℝ) * (Int.floor (-ε / 4) : ℝ) = 4 - ε := by rw [hf1]; norm_num; ring
          have hf2 : Int.floor (4 - ε) = 3 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          unfold plCurve
          rw [dif_neg hne]
          simp only [hlen, Nat.cast_ofNat, hs', hf2]
          dsimp; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
      have hRectSimpleValid : ∀ (a b c d : R3),
          a 2 = b 2 → 1 / 4 ≤ a 2 → a 2 ≤ 1 / 2 →
          c 2 = -1 / 4 → d 2 = -1 / 4 →
          b 0 = c 0 → 5 / 4 ≤ b 0 → b 0 ≤ 2 →
          0 ≤ a 0 → a 0 ≤ 3 / 4 →
          0 ≤ d 0 → d 0 ≤ 3 / 4 →
          IsSimplePoly [a, b, c, d] ∧
          ValidRoundingRadius [a, b, c, d] (1 / 1024 : ℝ) ∧
          (∀ k : Fin ([a, b, c, d] : List R3).length,
            ∀ x ∈ cornerTri [a, b, c, d] (1 / 1024 : ℝ) k, 3 / 16 ≤ |x 2|) := by
        intro a b c d hab2 ha2_lo ha2_hi hc2 hd2 hbc0 hb0_lo hb0_hi ha0_lo ha0_hi hd0_lo hd0_hi
        obtain ⟨h0, h1, h2, h3, hneg⟩ := hPl4 a b c d
        have hSimp : IsSimplePoly [a, b, c, d] := by
          refine ⟨by simp, ?_⟩
          intro s₁ hs₁ s₂ hs₂ heq
          change s₁ ∈ Set.Ico (0 : ℝ) 4 at hs₁
          change s₂ ∈ Set.Ico (0 : ℝ) 4 at hs₂
          have h_part : ∀ s ∈ Set.Ico (0 : ℝ) 4,
              s ∈ Set.Ico (0 : ℝ) 1 ∨ s ∈ Set.Ico (1 : ℝ) 2 ∨
              s ∈ Set.Ico (2 : ℝ) 3 ∨ s ∈ Set.Ico (3 : ℝ) 4 := by
            intro s hs
            by_cases h_1 : s < 1
            · exact Or.inl ⟨hs.1, h_1⟩
            · by_cases h_2 : s < 2
              · exact Or.inr (Or.inl ⟨not_lt.mp h_1, h_2⟩)
              · by_cases h_3 : s < 3
                · exact Or.inr (Or.inr (Or.inl ⟨not_lt.mp h_2, h_3⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨not_lt.mp h_3, hs.2⟩))
          have heq0 : (plCurve [a, b, c, d] s₁) 0 = (plCurve [a, b, c, d] s₂) 0 :=
            congr_arg (fun v : R3 => v 0) heq
          have heq2 : (plCurve [a, b, c, d] s₁) 2 = (plCurve [a, b, c, d] s₂) 2 :=
            congr_arg (fun v : R3 => v 2) heq
          rcases h_part s₁ hs₁ with h1_0 | h1_1 | h1_2 | h1_3 <;>
            rcases h_part s₂ hs₂ with h2_0 | h2_1 | h2_2 | h2_3
          · rw [h0 s₁ h1_0, h0 s₂ h2_0] at heq0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0
            nlinarith
          · rw [h0 s₁ h1_0, h1 s₂ h2_1] at heq0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0
            nlinarith [h1_0.1, h1_0.2]
          · rw [h0 s₁ h1_0, h2 s₂ h2_2] at heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq2
            nlinarith [h1_0.1, h1_0.2, h2_2.1, h2_2.2]
          · rw [h0 s₁ h1_0, h3 s₂ h2_3] at heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq2
            nlinarith [h1_0.1, h1_0.2, h2_3.1, h2_3.2]
          · rw [h1 s₁ h1_1, h0 s₂ h2_0] at heq0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0
            nlinarith [h2_0.1, h2_0.2]
          · rw [h1 s₁ h1_1, h1 s₂ h2_1] at heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq2
            nlinarith
          · rw [h1 s₁ h1_1, h2 s₂ h2_2] at heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq2
            nlinarith [h1_1.1, h1_1.2, h2_2.1, h2_2.2]
          · rw [h1 s₁ h1_1, h3 s₂ h2_3] at heq0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0
            nlinarith [h1_1.1, h1_1.2, h2_3.1, h2_3.2]
          · rw [h2 s₁ h1_2, h0 s₂ h2_0] at heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq2
            nlinarith [h1_2.1, h1_2.2, h2_0.1, h2_0.2]
          · rw [h2 s₁ h1_2, h1 s₂ h2_1] at heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq2
            nlinarith [h1_2.1, h1_2.2, h2_1.1, h2_1.2]
          · rw [h2 s₁ h1_2, h2 s₂ h2_2] at heq0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0
            nlinarith
          · rw [h2 s₁ h1_2, h3 s₂ h2_3] at heq0 heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0 heq2
            have hs2_eq : s₂ = 3 := by nlinarith [h1_2.1, h1_2.2, h2_3.1, h2_3.2]
            subst hs2_eq
            nlinarith [h1_2.1, h1_2.2]
          · rw [h3 s₁ h1_3, h0 s₂ h2_0] at heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq2
            nlinarith [h1_3.1, h1_3.2, h2_0.1, h2_0.2]
          · rw [h3 s₁ h1_3, h1 s₂ h2_1] at heq0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0
            nlinarith [h1_3.1, h1_3.2, h2_1.1, h2_1.2]
          · rw [h3 s₁ h1_3, h2 s₂ h2_2] at heq0 heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq0 heq2
            have hs1_eq : s₁ = 3 := by nlinarith [h1_3.1, h1_3.2, h2_2.1, h2_2.2]
            subst hs1_eq
            nlinarith [h2_2.1, h2_2.2]
          · rw [h3 s₁ h1_3, h3 s₂ h2_3] at heq2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq2
            nlinarith
        let ε₀ : ℝ := 1 / 1024
        have hConvBox : ∀ (x_lo x_hi z_lo z_hi : ℝ),
            Convex ℝ {x : R3 | x_lo ≤ x 0 ∧ x 0 ≤ x_hi ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi} := by
          intro x_lo x_hi z_lo z_hi x hx y hy α β hα hβ hαβ
          change _ ∧ _ ∧ _ ∧ _ at hx hy ⊢
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact ⟨hConvLo _ _ _ _ _ hα hβ hαβ hx.1 hy.1,
                 hConvHi _ _ _ _ _ hα hβ hαβ hx.2.1 hy.2.1,
                 hConvLo _ _ _ _ _ hα hβ hαβ hx.2.2.1 hy.2.2.1,
                 hConvHi _ _ _ _ _ hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
        let k0 : Fin ([a, b, c, d] : List R3).length := ⟨0, by simp⟩
        let k1 : Fin ([a, b, c, d] : List R3).length := ⟨1, by simp⟩
        let k2 : Fin ([a, b, c, d] : List R3).length := ⟨2, by simp⟩
        let k3 : Fin ([a, b, c, d] : List R3).length := ⟨3, by simp⟩
        have hc0 : cornerTri [a, b, c, d] ε₀ k0 ⊆
            {x : R3 | -1 ≤ x 0 ∧ x 0 ≤ 7 / 8 ∧ 3 / 16 ≤ x 2 ∧ x 2 ≤ 1} := by
          apply convexHull_min _ (hConvBox _ _ _ _)
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with hp | hp | hp <;> rw [hp]
          · have heval : plCurve [a, b, c, d] ((k0.val : ℝ) - ε₀) = ε₀ • d + (1 - ε₀) • a := by
              simpa [k0] using hneg ε₀ (by norm_num [ε₀]) (by norm_num [ε₀])
            rw [heval]
            change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · change a ∈ _
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have heval : plCurve [a, b, c, d] ((k0.val : ℝ) + ε₀) = (1 - ε₀) • a + ε₀ • b := by
              simpa [k0] using h0 ε₀ ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
            rw [heval]
            change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hc1 : cornerTri [a, b, c, d] ε₀ k1 ⊆
            {x : R3 | 9 / 8 ≤ x 0 ∧ x 0 ≤ 3 ∧ 3 / 16 ≤ x 2 ∧ x 2 ≤ 1} := by
          apply convexHull_min _ (hConvBox _ _ _ _)
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with hp | hp | hp <;> rw [hp]
          · have heval : plCurve [a, b, c, d] ((k1.val : ℝ) - ε₀) = ε₀ • a + (1 - ε₀) • b := by
              have := h0 (1 - ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              simpa [k1, sub_sub_cancel] using this
            rw [heval]
            change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · change b ∈ _
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have heval : plCurve [a, b, c, d] ((k1.val : ℝ) + ε₀) = (1 - ε₀) • b + ε₀ • c := by
              have := h1 (1 + ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h21 : (2 - (1 + ε₀)) = 1 - ε₀ := by ring
              have h11 : (1 + ε₀ - 1) = ε₀ := by ring
              rw [h21, h11] at this
              simpa [k1] using this
            rw [heval]
            change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hc2 : cornerTri [a, b, c, d] ε₀ k2 ⊆
            {x : R3 | 9 / 8 ≤ x 0 ∧ x 0 ≤ 3 ∧ -1 ≤ x 2 ∧ x 2 ≤ -3 / 16} := by
          apply convexHull_min _ (hConvBox _ _ _ _)
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with hp | hp | hp <;> rw [hp]
          · have heval : plCurve [a, b, c, d] ((k2.val : ℝ) - ε₀) = ε₀ • b + (1 - ε₀) • c := by
              have := h1 (2 - ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h21 : (2 - (2 - ε₀)) = ε₀ := by ring
              have h11 : (2 - ε₀ - 1) = 1 - ε₀ := by ring
              rw [h21, h11] at this
              simpa [k2] using this
            rw [heval]
            change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · change c ∈ _
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have heval : plCurve [a, b, c, d] ((k2.val : ℝ) + ε₀) = (1 - ε₀) • c + ε₀ • d := by
              have := h2 (2 + ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h32 : (3 - (2 + ε₀)) = 1 - ε₀ := by ring
              have h22 : (2 + ε₀ - 2) = ε₀ := by ring
              rw [h32, h22] at this
              simpa [k2] using this
            rw [heval]
            change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hc3 : cornerTri [a, b, c, d] ε₀ k3 ⊆
            {x : R3 | -1 ≤ x 0 ∧ x 0 ≤ 7 / 8 ∧ -1 ≤ x 2 ∧ x 2 ≤ -3 / 16} := by
          apply convexHull_min _ (hConvBox _ _ _ _)
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with hp | hp | hp <;> rw [hp]
          · have heval : plCurve [a, b, c, d] ((k3.val : ℝ) - ε₀) = ε₀ • c + (1 - ε₀) • d := by
              have := h2 (3 - ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h32 : (3 - (3 - ε₀)) = ε₀ := by ring
              have h22 : (3 - ε₀ - 2) = 1 - ε₀ := by ring
              rw [h32, h22] at this
              simpa [k3] using this
            rw [heval]
            change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · change d ∈ _
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have heval : plCurve [a, b, c, d] ((k3.val : ℝ) + ε₀) = (1 - ε₀) • d + ε₀ • a := by
              have := h3 (3 + ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h43 : (4 - (3 + ε₀)) = 1 - ε₀ := by ring
              have h33 : (3 + ε₀ - 3) = ε₀ := by ring
              rw [h43, h33] at this
              simpa [k3] using this
            rw [heval]
            change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have ht0 : truncSeg [a, b, c, d] ε₀ k0 ⊆
            {x : R3 | -1 ≤ x 0 ∧ x 0 ≤ 3 ∧ 3 / 16 ≤ x 2 ∧ x 2 ≤ 1} := by
          apply (hConvBox _ _ _ _).segment_subset
          · have heval : plCurve [a, b, c, d] ((k0.val : ℝ) + ε₀) = (1 - ε₀) • a + ε₀ • b := by
              simpa [k0] using h0 ε₀ ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
            rw [heval]; change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have heval : plCurve [a, b, c, d] ((k0.val : ℝ) + 1 - ε₀) = ε₀ • a + (1 - ε₀) • b := by
              have := h0 (1 - ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              simpa [k0, sub_sub_cancel] using this
            rw [heval]; change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have ht1 : truncSeg [a, b, c, d] ε₀ k1 ⊆
            {x : R3 | 9 / 8 ≤ x 0 ∧ x 0 ≤ 3 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1} := by
          apply (hConvBox _ _ _ _).segment_subset
          · have heval : plCurve [a, b, c, d] ((k1.val : ℝ) + ε₀) = (1 - ε₀) • b + ε₀ • c := by
              have := h1 (1 + ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h21 : (2 - (1 + ε₀)) = 1 - ε₀ := by ring
              have h11 : (1 + ε₀ - 1) = ε₀ := by ring
              rw [h21, h11] at this; simpa [k1] using this
            rw [heval]; change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have heval : plCurve [a, b, c, d] ((k1.val : ℝ) + 1 - ε₀) = ε₀ • b + (1 - ε₀) • c := by
              have := h1 (2 - ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h21 : (2 - (2 - ε₀)) = ε₀ := by ring
              have h11 : (2 - ε₀ - 1) = 1 - ε₀ := by ring
              have hk1_arg : (k1.val : ℝ) + 1 - ε₀ = 2 - ε₀ := by simp [k1]; ring
              rw [h21, h11] at this; rw [hk1_arg]; exact this
            rw [heval]; change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have ht2 : truncSeg [a, b, c, d] ε₀ k2 ⊆
            {x : R3 | -1 ≤ x 0 ∧ x 0 ≤ 3 ∧ -1 ≤ x 2 ∧ x 2 ≤ -3 / 16} := by
          apply (hConvBox _ _ _ _).segment_subset
          · have heval : plCurve [a, b, c, d] ((k2.val : ℝ) + ε₀) = (1 - ε₀) • c + ε₀ • d := by
              have := h2 (2 + ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h32 : (3 - (2 + ε₀)) = 1 - ε₀ := by ring
              have h22 : (2 + ε₀ - 2) = ε₀ := by ring
              have hk2_arg : (k2.val : ℝ) + ε₀ = 2 + ε₀ := by simp [k2]
              rw [h32, h22] at this; rw [hk2_arg]; exact this
            rw [heval]; change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have heval : plCurve [a, b, c, d] ((k2.val : ℝ) + 1 - ε₀) = ε₀ • c + (1 - ε₀) • d := by
              have := h2 (3 - ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h32 : (3 - (3 - ε₀)) = ε₀ := by ring
              have h22 : (3 - ε₀ - 2) = 1 - ε₀ := by ring
              have hk2_arg : (k2.val : ℝ) + 1 - ε₀ = 3 - ε₀ := by simp [k2]; ring
              rw [h32, h22] at this; rw [hk2_arg]; exact this
            rw [heval]; change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have ht3 : truncSeg [a, b, c, d] ε₀ k3 ⊆
            {x : R3 | -1 ≤ x 0 ∧ x 0 ≤ 7 / 8 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1} := by
          apply (hConvBox _ _ _ _).segment_subset
          · have heval : plCurve [a, b, c, d] ((k3.val : ℝ) + ε₀) = (1 - ε₀) • d + ε₀ • a := by
              have := h3 (3 + ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h43 : (4 - (3 + ε₀)) = 1 - ε₀ := by ring
              have h33 : (3 + ε₀ - 3) = ε₀ := by ring
              have hk3_arg : (k3.val : ℝ) + ε₀ = 3 + ε₀ := by simp [k3]
              rw [h43, h33] at this; rw [hk3_arg]; exact this
            rw [heval]; change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have heval : plCurve [a, b, c, d] ((k3.val : ℝ) + 1 - ε₀) = ε₀ • d + (1 - ε₀) • a := by
              have := h3 (4 - ε₀) ⟨by norm_num [ε₀], by norm_num [ε₀]⟩
              have h43 : (4 - (4 - ε₀)) = ε₀ := by ring
              have h33 : (4 - ε₀ - 3) = 1 - ε₀ := by ring
              have hk3_arg : (k3.val : ℝ) + 1 - ε₀ = 4 - ε₀ := by simp [k3]; ring
              rw [h43, h33] at this; rw [hk3_arg]; exact this
            rw [heval]; change _ ∧ _ ∧ _ ∧ _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ε₀]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hVal : ValidRoundingRadius [a, b, c, d] ε₀ := by
          refine ⟨by simp, by norm_num [ε₀], by norm_num [ε₀], ?_, ?_⟩
          · intro i j hij
            rw [Set.disjoint_left]
            intro x hxi hxj
            fin_cases i <;> fin_cases j
            · exact hij rfl
            · have hi := hc0 hxi; have hj := hc1 hxj; linarith [hi.2.1, hj.1]
            · have hi := hc0 hxi; have hj := hc2 hxj; linarith [hi.2.1, hj.1]
            · have hi := hc0 hxi; have hj := hc3 hxj; linarith [hi.2.2.1, hj.2.2.2]
            · have hi := hc1 hxi; have hj := hc0 hxj; linarith [hi.1, hj.2.1]
            · exact hij rfl
            · have hi := hc1 hxi; have hj := hc2 hxj; linarith [hi.2.2.1, hj.2.2.2]
            · have hi := hc1 hxi; have hj := hc3 hxj; linarith [hi.1, hj.2.1]
            · have hi := hc2 hxi; have hj := hc0 hxj; linarith [hi.1, hj.2.1]
            · have hi := hc2 hxi; have hj := hc1 hxj; linarith [hi.2.2.2, hj.2.2.1]
            · exact hij rfl
            · have hi := hc2 hxi; have hj := hc3 hxj; linarith [hi.1, hj.2.1]
            · have hi := hc3 hxi; have hj := hc0 hxj; linarith [hi.2.2.2, hj.2.2.1]
            · have hi := hc3 hxi; have hj := hc1 hxj; linarith [hi.2.1, hj.1]
            · have hi := hc3 hxi; have hj := hc2 hxj; linarith [hi.2.1, hj.1]
            · exact hij rfl
          · intro k j hjk hj1k
            rw [Set.disjoint_left]
            intro x hxk hxj
            fin_cases k <;> fin_cases j
            · exact hjk (by simp)
            · have hk := hc0 hxk; have hj := ht1 hxj; linarith [hk.2.1, hj.1]
            · have hk := hc0 hxk; have hj := ht2 hxj; linarith [hk.2.2.1, hj.2.2.2]
            · exact hj1k (by simp)
            · exact hj1k (by simp)
            · exact hjk (by simp)
            · have hk := hc1 hxk; have hj := ht2 hxj; linarith [hk.2.2.1, hj.2.2.2]
            · have hk := hc1 hxk; have hj := ht3 hxj; linarith [hk.1, hj.2.1]
            · have hk := hc2 hxk; have hj := ht0 hxj; linarith [hk.2.2.2, hj.2.2.1]
            · exact hj1k (by simp)
            · exact hjk (by simp)
            · have hk := hc2 hxk; have hj := ht3 hxj; linarith [hk.1, hj.2.1]
            · have hk := hc3 hxk; have hj := ht0 hxj; linarith [hk.2.2.2, hj.2.2.1]
            · have hk := hc3 hxk; have hj := ht1 hxj; linarith [hk.2.1, hj.1]
            · exact hj1k (by simp)
            · exact hjk (by simp)
        have hAbsZ : ∀ k : Fin ([a, b, c, d] : List R3).length,
            ∀ x ∈ cornerTri [a, b, c, d] ε₀ k, 3 / 16 ≤ |x 2| := by
          intro k x hx
          fin_cases k
          · have hk := hc0 hx; exact le_trans (by linarith [hk.2.2.1]) (le_abs_self _)
          · have hk := hc1 hx; exact le_trans (by linarith [hk.2.2.1]) (le_abs_self _)
          · have hk := hc2 hx; exact le_trans (by linarith [hk.2.2.2]) (neg_le_abs _)
          · have hk := hc3 hx; exact le_trans (by linarith [hk.2.2.2]) (neg_le_abs _)
        exact ⟨hSimp, hVal, hAbsZ⟩
      let meridianSqCWQ64 : List (ℤ × ℤ × ℤ) :=
        [(48, 0, 16), (80, 0, 16), (80, 0, -16), (48, 0, -16)]
      let meridianSqCWVerts : List R3 := meridianSqCWQ64.map q64ToR3
      let v0 : ℝ → R3 := fun t => (1 - t) • q64ToR3 (48, 0, 16) + t • q64ToR3 (37, -4, 32)
      let v1 : ℝ → R3 := fun t => (1 - t) • q64ToR3 (80, 0, 16) + t • q64ToR3 (81, -2, 32)
      let v2 : ℝ → R3 := fun t => (1 - t) • q64ToR3 (80, 0, -16) + t • q64ToR3 (81, -2, -16)
      let v3 : ℝ → R3 := fun t => (1 - t) • q64ToR3 (48, 0, -16) + t • q64ToR3 (41, -3, -16)
      let V : ℝ → List R3 := fun t => [v0 t, v1 t, v2 t, v3 t]
      have hV0 : V 0 = meridianSqCWVerts := by
        simp only [V, v0, v1, v2, v3, meridianSqCWVerts, meridianSqCWQ64, List.map,
          sub_zero, one_smul, zero_smul, add_zero]
      have hV1 : V 1 = frame6GreenVerts := by
        simp only [V, v0, v1, v2, v3, frame6GreenVerts, frame6GreenQ64, List.map,
          sub_self, zero_smul, one_smul, zero_add]
      have hV_props : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsSimplePoly (V t) ∧
          ValidRoundingRadius (V t) (1 / 1024 : ℝ) ∧
          (∀ k : Fin (V t).length,
            ∀ x ∈ cornerTri (V t) (1 / 1024 : ℝ) k, 3 / 16 ≤ |x 2|) := by
        intro t ht
        apply hRectSimpleValid (v0 t) (v1 t) (v2 t) (v3 t)
        all_goals
          simp only [v0, v1, v2, v3, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hmk0, hmk2]
          try norm_num
          try linarith [ht.1, ht.2]
      have hLenV : ∀ t : ℝ, (V t).length = 4 := fun _ => rfl
      have hSmoothV : ∀ i : Fin 4,
          ContDiff ℝ (⊤ : ℕ∞) (fun t => (V t)[i.val]'(by rw [hLenV t]; exact i.isLt)) := by
        intro i
        have hLin : ∀ (p q : R3), ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (1 - t) • p + t • q) :=
          fun p q => ((contDiff_const.sub contDiff_id).smul contDiff_const).add
            (contDiff_id.smul contDiff_const)
        fin_cases i
        · exact hLin _ _
        · exact hLin _ _
        · exact hLin _ _
        · exact hLin _ _
      have hSliceKnot : ∀ (F : ℝ → ℝ → R3) (t₀ : ℝ),
          IsSmoothKnotFamily F → t₀ ∈ Set.Icc (0 : ℝ) 1 →
          ∃ K : Knot, K.curve = F t₀ := by
        intro F t₀ hF ht₀
        have h_pair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (t₀, θ)) :=
          contDiff_const.prodMk contDiff_id
        exact ⟨{
          curve := F t₀
          smooth := hF.1.comp h_pair
          periodic := hF.2.1 t₀ ht₀
          injOn := hF.2.2.1 t₀ ht₀
          immersion := hF.2.2.2 t₀ ht₀
        }, rfl⟩
      obtain ⟨Γ₂, hΓ₂_eq, hFam₂⟩ :
          ∃ F : ℝ → ℝ → R3,
            F = (fun t θ => smoothCornerRound (V t) (1 / 1024 : ℝ) θ) ∧
            IsSmoothKnotFamily F :=
        ⟨_, rfl, parametric_corner_round_knot_family 4 V (fun _ => (1 / 1024 : ℝ))
          hLenV hSmoothV contDiff_const
          (fun _ => ⟨by norm_num, by norm_num⟩)
          (fun t ht => (hV_props t ht).1)
          (fun t ht => (hV_props t ht).2.1)⟩
      obtain ⟨G_sq, hG_sq_eq⟩ := hSliceKnot Γ₂ 0 hFam₂ ⟨le_rfl, zero_le_one⟩
      obtain ⟨G₆, hG₆_eq⟩ := hSliceKnot Γ₂ 1 hFam₂ ⟨zero_le_one, le_rfl⟩
      have hG_sq_curve : G_sq.curve = smoothCornerRound meridianSqCWVerts (1 / 1024 : ℝ) := by
        rw [hG_sq_eq, hΓ₂_eq]; dsimp only; rw [hV0]
      have hG₆_curve : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ) := by
        rw [hG₆_eq, hΓ₂_eq]; dsimp only; rw [hV1]
      have hBoxCorrConv : Convex ℝ
          {x : R3 | 36 / 64 ≤ x 0 ∧ x 0 ≤ 82 / 64 ∧
                    -5 / 64 ≤ x 1 ∧ x 1 ≤ 1 / 64 ∧
                    -17 / 64 ≤ x 2 ∧ x 2 ≤ 33 / 64} := by
        intro x hx y hy α β hα hβ hαβ
        change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hx hy ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact ⟨hConvLo _ _ _ _ _ hα hβ hαβ hx.1 hy.1,
               hConvHi _ _ _ _ _ hα hβ hαβ hx.2.1 hy.2.1,
               hConvLo _ _ _ _ _ hα hβ hαβ hx.2.2.1 hy.2.2.1,
               hConvHi _ _ _ _ _ hα hβ hαβ hx.2.2.2.1 hy.2.2.2.1,
               hConvLo _ _ _ _ _ hα hβ hαβ hx.2.2.2.2.1 hy.2.2.2.2.1,
               hConvHi _ _ _ _ _ hα hβ hαβ hx.2.2.2.2.2 hy.2.2.2.2.2⟩
      have hPlSubCorr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          plPolyImage (V t) ⊆
            {x : R3 | 36 / 64 ≤ x 0 ∧ x 0 ≤ 82 / 64 ∧
                      -5 / 64 ≤ x 1 ∧ x 1 ≤ 1 / 64 ∧
                      -17 / 64 ≤ x 2 ∧ x 2 ≤ 33 / 64} := by
        intro t ht x hx
        rcases hx with ⟨s, hs, rfl⟩
        change s ∈ Set.Ico (0 : ℝ) 4 at hs
        obtain ⟨h0, h1, h2, h3, _⟩ := hPl4 (v0 t) (v1 t) (v2 t) (v3 t)
        have hv_in : ∀ w ∈ ({v0 t, v1 t, v2 t, v3 t} : Set R3),
            w ∈ {x : R3 | 36 / 64 ≤ x 0 ∧ x 0 ≤ 82 / 64 ∧
                          -5 / 64 ≤ x 1 ∧ x 1 ≤ 1 / 64 ∧
                          -17 / 64 ≤ x 2 ∧ x 2 ≤ 33 / 64} := by
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl | rfl
          all_goals
            change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            simp only [v0, v1, v2, v3, q64ToR3,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk0, hmk1, hmk2]
            exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2],
                   by linarith [ht.1, ht.2], by linarith [ht.1, ht.2],
                   by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
        by_cases hs1 : s < 1
        · change plCurve [v0 t, v1 t, v2 t, v3 t] s ∈ _
          rw [h0 s ⟨hs.1, hs1⟩]
          exact hBoxCorrConv (hv_in _ (by simp)) (hv_in _ (by simp))
            (by linarith) hs.1 (by ring)
        · by_cases hs2 : s < 2
          · change plCurve [v0 t, v1 t, v2 t, v3 t] s ∈ _
            rw [h1 s ⟨not_lt.mp hs1, hs2⟩]
            exact hBoxCorrConv (hv_in _ (by simp)) (hv_in _ (by simp))
              (by linarith) (by linarith) (by ring)
          · by_cases hs3 : s < 3
            · change plCurve [v0 t, v1 t, v2 t, v3 t] s ∈ _
              rw [h2 s ⟨not_lt.mp hs2, hs3⟩]
              exact hBoxCorrConv (hv_in _ (by simp)) (hv_in _ (by simp))
                (by linarith) (by linarith) (by ring)
            · change plCurve [v0 t, v1 t, v2 t, v3 t] s ∈ _
              rw [h3 s ⟨not_lt.mp hs3, hs.2⟩]
              exact hBoxCorrConv (hv_in _ (by simp)) (hv_in _ (by simp))
                (by linarith [hs.2]) (by linarith) (by ring)
      have hΓ₂_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Disjoint (Set.range (Γ₂ t)) rbgTorus3 ∧
          Set.range (Γ₂ t) ⊆ meridianCorridor3 := by
        intro t ht
        have hEnv : Set.range (Γ₂ t) ⊆
            plPolyImage (V t) ∪ ⋃ k : Fin (V t).length, cornerTri (V t) (1 / 1024 : ℝ) k := by
          rw [hΓ₂_eq]
          exact corner_round_avoidance_and_radius_tools.1 (V t) (1 / 1024 : ℝ)
            (by rw [hLenV]; decide) (by norm_num) (by norm_num)
        refine ⟨?_, ?_⟩
        · rw [Set.disjoint_left]
          intro x hx htor
          rcases hEnv hx with hpl | htri
          · rcases hpl with ⟨s, hs, rfl⟩
            change s ∈ Set.Ico (0 : ℝ) 4 at hs
            obtain ⟨h0, h1, h2, h3, _⟩ := hPl4 (v0 t) (v1 t) (v2 t) (v3 t)
            by_cases hs1 : s < 1
            · change plCurve [v0 t, v1 t, v2 t, v3 t] s ∈ rbgTorus3 at htor
              rw [h0 s ⟨hs.1, hs1⟩] at htor
              have hz : 1 / 4 ≤ ((1 - s) • v0 t + s • v1 t) 2 := by
                simp only [v0, v1, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
                nlinarith [hs.1, hs1, ht.1, ht.2]
              linarith [htor.2.2, le_abs_self (((1 - s) • v0 t + s • v1 t) 2)]
            · by_cases hs2 : s < 2
              · change plCurve [v0 t, v1 t, v2 t, v3 t] s ∈ rbgTorus3 at htor
                rw [h1 s ⟨not_lt.mp hs1, hs2⟩] at htor
                have hx0 : 5 / 4 ≤ ((2 - s) • v1 t + (s - 1) • v2 t) 0 := by
                  simp only [v1, v2, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk0]
                  nlinarith [hs1, hs2, ht.1, ht.2]
                nlinarith [htor.2.1, sq_nonneg (((2 - s) • v1 t + (s - 1) • v2 t) 1)]
              · by_cases hs3 : s < 3
                · change plCurve [v0 t, v1 t, v2 t, v3 t] s ∈ rbgTorus3 at htor
                  rw [h2 s ⟨not_lt.mp hs2, hs3⟩] at htor
                  have hz : ((3 - s) • v2 t + (s - 2) • v3 t) 2 = -1 / 4 := by
                    simp only [v2, v3, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
                    ring
                  have habs := htor.2.2
                  rw [hz] at habs; norm_num at habs
                · change plCurve [v0 t, v1 t, v2 t, v3 t] s ∈ rbgTorus3 at htor
                  rw [h3 s ⟨not_lt.mp hs3, hs.2⟩] at htor
                  have hx0_lo : 0 ≤ ((4 - s) • v3 t + (s - 3) • v0 t) 0 := by
                    simp only [v3, v0, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk0]
                    nlinarith [hs3, hs.2, ht.1, ht.2]
                  have hx0_hi : ((4 - s) • v3 t + (s - 3) • v0 t) 0 ≤ 3 / 4 := by
                    simp only [v3, v0, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk0]
                    nlinarith [hs3, hs.2, ht.1, ht.2]
                  have hx1_lo : -1 / 16 ≤ ((4 - s) • v3 t + (s - 3) • v0 t) 1 := by
                    simp only [v3, v0, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk1]
                    nlinarith [hs3, hs.2, ht.1, ht.2]
                  have hx1_hi : ((4 - s) • v3 t + (s - 3) • v0 t) 1 ≤ 0 := by
                    simp only [v3, v0, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk1]
                    nlinarith [hs3, hs.2, ht.1, ht.2]
                  nlinarith [htor.1]
          · rcases Set.mem_iUnion.mp htri with ⟨k, hxk⟩
            have hz := (hV_props t ht).2.2 k x hxk
            linarith [htor.2.2]
        · intro x hx
          rcases hEnv hx with hpl | htri
          · exact Set.subset_union_right (hPlSubCorr t ht hpl)
          · rcases Set.mem_iUnion.mp htri with ⟨k, hxk⟩
            apply Set.subset_union_right
            refine convexHull_min ?_ hBoxCorrConv hxk
            intro p hp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            have hmod_pl : ∀ r : ℝ, plCurve (V t) r ∈ plPolyImage (V t) := by
              intro r
              let s := r - (4 : ℝ) * (Int.floor (r / 4) : ℝ)
              have hs0 : 0 ≤ s := by
                have := Int.floor_le (r / 4); linarith
              have hs4 : s < 4 := by
                have := Int.lt_floor_add_one (r / 4); linarith
              refine ⟨s, ⟨hs0, hs4⟩, ?_⟩
              have hfl_s : Int.floor (s / 4) = 0 :=
                Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
              unfold plCurve
              have hne : (V t).length ≠ 0 := by rw [hLenV]; decide
              rw [dif_neg hne, dif_neg hne]
              simp only [hLenV, Nat.cast_ofNat, hfl_s, Int.cast_zero, mul_zero, sub_zero]
              rfl
            rcases hp with hp | hp | hp <;> rw [hp]
            · exact hPlSubCorr t ht (hmod_pl _)
            · have hk_eq : (V t)[k.val]'k.isLt = plCurve (V t) (k.val : ℝ) := by
                have hk_lt4 : k.val < 4 := by rw [← hLenV t]; exact k.isLt
                have hfl1 : Int.floor ((k.val : ℝ) / 4) = 0 :=
                  Int.floor_eq_iff.mpr ⟨by norm_num; positivity,
                    by push_cast; have hk_r : (k.val : ℝ) < 4 := Nat.cast_lt.mpr hk_lt4; linarith⟩
                unfold plCurve
                have hne : (V t).length ≠ 0 := by rw [hLenV]; decide
                rw [dif_neg hne]
                simp only [hLenV, Nat.cast_ofNat, hfl1, Int.cast_zero, mul_zero, sub_zero,
                  Int.floor_natCast, Int.toNat_natCast, sub_self, zero_smul, add_zero, one_smul]
                congr 1
                exact (Nat.mod_eq_of_lt hk_lt4).symm
              rw [hk_eq]
              exact hPlSubCorr t ht (hmod_pl _)
            · exact hPlSubCorr t ht (hmod_pl _)
      have hG₆_rin : Disjoint (Set.range G₆.curve) rInTorus3 := by
        have hEnv : Set.range G₆.curve ⊆
            plPolyImage (V 1) ∪ ⋃ k : Fin (V 1).length, cornerTri (V 1) (1 / 1024 : ℝ) k := by
          rw [hG₆_eq, hΓ₂_eq]
          exact corner_round_avoidance_and_radius_tools.1 (V 1) (1 / 1024 : ℝ)
            (by rw [hLenV]; decide) (by norm_num) (by norm_num)
        rw [Set.disjoint_left]
        intro x hx hrin
        rcases hEnv hx with hpl | htri
        · rcases hpl with ⟨s, hs, rfl⟩
          change s ∈ Set.Ico (0 : ℝ) 4 at hs
          obtain ⟨h0, h1, h2, h3, _⟩ := hPl4 (v0 1) (v1 1) (v2 1) (v3 1)
          by_cases hs1 : s < 1
          · change plCurve [v0 1, v1 1, v2 1, v3 1] s ∈ rInTorus3 at hrin
            rw [h0 s ⟨hs.1, hs1⟩] at hrin
            have hz : ((1 - s) • v0 1 + s • v1 1) 2 = 1 / 2 := by
              simp only [v0, v1, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
              ring
            have habs := hrin.2.2; rw [hz] at habs; norm_num at habs
          · by_cases hs2 : s < 2
            · change plCurve [v0 1, v1 1, v2 1, v3 1] s ∈ rInTorus3 at hrin
              rw [h1 s ⟨not_lt.mp hs1, hs2⟩] at hrin
              have hx0 : ((2 - s) • v1 1 + (s - 1) • v2 1) 0 = 81 / 64 := by
                simp only [v1, v2, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk0]
                ring
              have hbound := hrin.2.1; rw [hx0] at hbound
              nlinarith [sq_nonneg (((2 - s) • v1 1 + (s - 1) • v2 1) 1)]
            · by_cases hs3 : s < 3
              · change plCurve [v0 1, v1 1, v2 1, v3 1] s ∈ rInTorus3 at hrin
                rw [h2 s ⟨not_lt.mp hs2, hs3⟩] at hrin
                have hz : ((3 - s) • v2 1 + (s - 2) • v3 1) 2 = -1 / 4 := by
                  simp only [v2, v3, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2]
                  ring
                have habs := hrin.2.2; rw [hz] at habs; norm_num at habs
              · change plCurve [v0 1, v1 1, v2 1, v3 1] s ∈ rInTorus3 at hrin
                rw [h3 s ⟨not_lt.mp hs3, hs.2⟩] at hrin
                have hx0_lo : 0 ≤ ((4 - s) • v3 1 + (s - 3) • v0 1) 0 := by
                  simp only [v3, v0, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk0]
                  linarith [hs3, hs.2]
                have hx0_hi : ((4 - s) • v3 1 + (s - 3) • v0 1) 0 ≤ 41 / 64 := by
                  simp only [v3, v0, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk0]
                  linarith [hs3, hs.2]
                have hx1_lo : -4 / 64 ≤ ((4 - s) • v3 1 + (s - 3) • v0 1) 1 := by
                  simp only [v3, v0, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk1]
                  linarith [hs3, hs.2]
                have hx1_hi : ((4 - s) • v3 1 + (s - 3) • v0 1) 1 ≤ 0 := by
                  simp only [v3, v0, q64ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk1]
                  linarith [hs3, hs.2]
                nlinarith [hrin.1]
        · rcases Set.mem_iUnion.mp htri with ⟨k, hxk⟩
          have hz := (hV_props 1 ⟨zero_le_one, le_rfl⟩).2.2 k x hxk
          linarith [hrin.2.2]
      refine ⟨meridianSqCWVerts, G_sq, G₆, Γ₂, rfl, ?_, ?_, hG_sq_curve, hG₆_curve, hG₆_rin,
        hFam₂, ?_, ?_, hΓ₂_avoid⟩
      · rw [← hV0]; exact (hV_props 0 ⟨le_rfl, zero_le_one⟩).1
      · rw [← hV0]; exact (hV_props 0 ⟨le_rfl, zero_le_one⟩).2.1
      · rw [hG_sq_eq]
      · rw [hG₆_eq]
  obtain ⟨hAvoidFamIso, ⟨meridianSqCWVerts, G_sq, G₆, Γ₂,
    hCW_eq, hCW_simp, hCW_val, hG_sq_curve, hG₆_curve, hG₆_rin,
    hFam₂, hΓ₂_0, hΓ₂_1, hΓ₂_avoid⟩⟩ := hPart1
  have hPart2 :
      ∃ G_init : Knot, ∃ Γ₁ : ℝ → ℝ → R3,
        IsStdMeridian G_init ∧
        IsSmoothKnotFamily Γ₁ ∧
        Set.range (Γ₁ 0) = Set.range G_init.curve ∧
        Set.range (Γ₁ 1) = Set.range (smoothCornerRound meridianSqCWVerts (1 / 1024 : ℝ)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Disjoint (Set.range (Γ₁ t)) rbgTorus3 ∧
          Set.range (Γ₁ t) ⊆
            {x : R3 | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2} := by
    let e0 : R3 := BraidClosure.mkR3 1 0 0
    let e1 : R3 := BraidClosure.mkR3 0 1 0
    let e2 : R3 := BraidClosure.mkR3 0 0 1
    have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    have hmk_decomp : ∀ x y z : ℝ, BraidClosure.mkR3 x y z = x • e0 + y • e1 + z • e2 := by
      intro x y z
      ext i; fin_cases i <;> simp [BraidClosure.mkR3, e0, e1, e2]
    have hSmoothMkR3 : ∀ (f₀ f₁ f₂ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f₀ → ContDiff ℝ (⊤ : ℕ∞) f₁ → ContDiff ℝ (⊤ : ℕ∞) f₂ →
        ContDiff ℝ (⊤ : ℕ∞) (fun p => BraidClosure.mkR3 (f₀ p) (f₁ p) (f₂ p)) := by
      intro f₀ f₁ f₂ hf₀ hf₁ hf₂
      have heq : (fun p => BraidClosure.mkR3 (f₀ p) (f₁ p) (f₂ p)) =
          fun p => f₀ p • e0 + f₁ p • e1 + f₂ p • e2 := by
        funext p; exact hmk_decomp _ _ _
      rw [heq]
      exact ((hf₀.smul contDiff_const).add (hf₁.smul contDiff_const)).add
        (hf₂.smul contDiff_const)
    have hDerivMkR3 : ∀ (f₀ f₁ f₂ : ℝ → ℝ) (f₀' f₁' f₂' θ : ℝ),
        HasDerivAt f₀ f₀' θ → HasDerivAt f₁ f₁' θ → HasDerivAt f₂ f₂' θ →
        HasDerivAt (fun s => BraidClosure.mkR3 (f₀ s) (f₁ s) (f₂ s))
          (BraidClosure.mkR3 f₀' f₁' f₂') θ := by
      intro f₀ f₁ f₂ f₀' f₁' f₂' θ hd₀ hd₁ hd₂
      have heq : (fun s => BraidClosure.mkR3 (f₀ s) (f₁ s) (f₂ s)) =
          fun s => f₀ s • e0 + f₁ s • e1 + f₂ s • e2 := by
        funext s; exact hmk_decomp _ _ _
      rw [heq, hmk_decomp f₀' f₁' f₂']
      exact ((hd₀.smul_const e0).add (hd₁.smul_const e1)).add (hd₂.smul_const e2)
    let c_merid : ℝ → R3 := fun θ =>
      BraidClosure.mkR3 (1 + (1 / 4) * Real.cos θ) 0 ((1 / 4) * Real.sin θ)
    have hc_merid_smooth : ContDiff ℝ (⊤ : ℕ∞) c_merid :=
      hSmoothMkR3 _ _ _
        (contDiff_const.add (contDiff_const.mul Real.contDiff_cos))
        contDiff_const
        (contDiff_const.mul Real.contDiff_sin)
    have hc_merid_per : ∀ θ : ℝ, c_merid (θ + 2 * Real.pi) = c_merid θ := by
      intro θ
      simp only [c_merid, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hc_merid_inj : Set.InjOn c_merid (Set.Ico 0 (2 * Real.pi)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have h0 : (c_merid θ₁) 0 = (c_merid θ₂) 0 := congr_arg (fun v : R3 => v 0) heq
      have h2 : (c_merid θ₁) 2 = (c_merid θ₂) 2 := congr_arg (fun v : R3 => v 2) heq
      change 1 + (1 / 4) * Real.cos θ₁ = 1 + (1 / 4) * Real.cos θ₂ at h0
      change (1 / 4) * Real.sin θ₁ = (1 / 4) * Real.sin θ₂ at h2
      have hcos : Real.cos θ₁ = Real.cos θ₂ := by linarith
      have hsin : Real.sin θ₁ = Real.sin θ₂ := by linarith
      have hsub : Real.cos (θ₁ - θ₂) = 1 := by
        rw [Real.cos_sub, hcos, hsin]
        linear_combination Real.cos_sq_add_sin_sq θ₂
      have hdiff0 : θ₁ - θ₂ = 0 :=
        (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ₁.1, hθ₂.2])
          (by linarith [hθ₁.2, hθ₂.1])).mp hsub
      linarith
    have hc_merid_imm : ∀ θ : ℝ, deriv c_merid θ ≠ 0 := by
      intro θ hzero
      have hd : HasDerivAt c_merid
          (BraidClosure.mkR3 (-(1 / 4) * Real.sin θ) 0 ((1 / 4) * Real.cos θ)) θ := by
        have hd0 : HasDerivAt (fun s => 1 + (1 / 4) * Real.cos s) (-(1 / 4) * Real.sin θ) θ := by
          simpa [mul_neg] using ((Real.hasDerivAt_cos θ).const_mul (1 / 4 : ℝ)).const_add (1 : ℝ)
        have hd1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 θ := hasDerivAt_const θ 0
        have hd2 : HasDerivAt (fun s => (1 / 4) * Real.sin s) ((1 / 4) * Real.cos θ) θ :=
          (Real.hasDerivAt_sin θ).const_mul (1 / 4 : ℝ)
        exact hDerivMkR3 _ _ _ _ _ _ θ hd0 hd1 hd2
      rw [hd.deriv] at hzero
      have h0 : (BraidClosure.mkR3 (-(1 / 4) * Real.sin θ) 0 ((1 / 4) * Real.cos θ)) 0 = 0 :=
        congr_arg (fun v : R3 => v 0) hzero
      have h2 : (BraidClosure.mkR3 (-(1 / 4) * Real.sin θ) 0 ((1 / 4) * Real.cos θ)) 2 = 0 :=
        congr_arg (fun v : R3 => v 2) hzero
      change -(1 / 4) * Real.sin θ = 0 at h0
      change (1 / 4) * Real.cos θ = 0 at h2
      have hsq := Real.sin_sq_add_cos_sq θ
      nlinarith
    let G_init : Knot := {
      curve := c_merid
      smooth := hc_merid_smooth
      periodic := hc_merid_per
      injOn := hc_merid_inj
      immersion := hc_merid_imm
    }
    let ε₀ : ℝ := 1 / 1024
    let flipZ : R3 →L[ℝ] R3 :=
      (inscribedProjR3 0).smulRight e0 + (inscribedProjR3 1).smulRight e1 +
        (-inscribedProjR3 2).smulRight e2
    have hflipZ_apply : ∀ w : R3, flipZ w = BraidClosure.mkR3 (w 0) (w 1) (-w 2) := by
      intro w
      change (w 0) • e0 + (w 1) • e1 + (-w 2) • e2 = BraidClosure.mkR3 (w 0) (w 1) (-w 2)
      exact (hmk_decomp _ _ _).symm
    have hflipZ_inv : ∀ w : R3, flipZ (flipZ w) = w := by
      intro w
      ext i; fin_cases i <;> simp [hflipZ_apply, BraidClosure.mkR3]
    have hflipZ_inj : Function.Injective flipZ := by
      intro u v huv
      calc u = flipZ (flipZ u) := (hflipZ_inv u).symm
        _ = flipZ (flipZ v) := by rw [huv]
        _ = v := hflipZ_inv v
    have hflipZ_pl : ∀ (L : List R3) (r : ℝ),
        plCurve (L.map flipZ) r = flipZ (plCurve L r) := by
      intro L r
      unfold plCurve
      by_cases h0 : L.length = 0
      · have h0' : (L.map flipZ).length = 0 := by simp [h0]
        rw [dif_pos h0', dif_pos h0, map_zero]
      · have h0' : (L.map flipZ).length ≠ 0 := by simp [h0]
        rw [dif_neg h0', dif_neg h0]
        simp only [List.length_map, List.getElem_map, map_add, map_smul]
    have hRev_map : meridianSqCWVerts.map flipZ = meridianSqCWVerts.reverse := by
      rw [hCW_eq]
      simp only [List.map, List.reverse, List.reverseAux, List.cons.injEq, and_true,
        hflipZ_apply, q64ToR3]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp only [hmk0, hmk1, hmk2] <;> ring)
    have hRev_simp : IsSimplePoly meridianSqCWVerts.reverse := by
      rw [← hRev_map]
      refine ⟨by simp [hCW_simp.1], ?_⟩
      intro s hs t ht heq
      simp only [List.length_map] at hs ht
      rw [hflipZ_pl, hflipZ_pl] at heq
      exact hCW_simp.2 s hs t ht (hflipZ_inj heq)
    have hRev_val : ValidRoundingRadius meridianSqCWVerts.reverse ε₀ := by
      rw [← hRev_map]
      have htri_pre : ∀ k : Fin (meridianSqCWVerts.map flipZ).length,
          cornerTri (meridianSqCWVerts.map flipZ) ε₀ k ⊆
            {y : R3 | flipZ y ∈ cornerTri meridianSqCWVerts ε₀
              ⟨k.val, by simpa using k.isLt⟩} := by
        intro k
        let k' : Fin meridianSqCWVerts.length := ⟨k.val, by simpa using k.isLt⟩
        have hconv : Convex ℝ {y : R3 | flipZ y ∈ cornerTri meridianSqCWVerts ε₀ k'} := by
          intro x hx y hy a b ha hb hab
          simp only [Set.mem_setOf_eq, map_add, map_smul] at hx hy ⊢
          exact convex_convexHull ℝ _ hx hy ha hb hab
        apply convexHull_min _ hconv
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · simp only [Set.mem_setOf_eq, hflipZ_pl, hflipZ_inv]
          exact subset_convexHull ℝ _ (by simp [k'])
        · simp only [Set.mem_setOf_eq, List.getElem_map, hflipZ_inv]
          exact subset_convexHull ℝ _ (by simp [k'])
        · simp only [Set.mem_setOf_eq, hflipZ_pl, hflipZ_inv]
          exact subset_convexHull ℝ _ (by simp [k'])
      have hseg_pre : ∀ k : Fin (meridianSqCWVerts.map flipZ).length,
          truncSeg (meridianSqCWVerts.map flipZ) ε₀ k ⊆
            {y : R3 | flipZ y ∈ truncSeg meridianSqCWVerts ε₀
              ⟨k.val, by simpa using k.isLt⟩} := by
        intro k
        let k' : Fin meridianSqCWVerts.length := ⟨k.val, by simpa using k.isLt⟩
        have hconv : Convex ℝ {y : R3 | flipZ y ∈ truncSeg meridianSqCWVerts ε₀ k'} := by
          intro x hx y hy a b ha hb hab
          simp only [Set.mem_setOf_eq, map_add, map_smul] at hx hy ⊢
          exact (convex_segment _ _) hx hy ha hb hab
        refine (segment_subset_convexHull (𝕜 := ℝ)
          (s := {plCurve (meridianSqCWVerts.map flipZ) ((k.val : ℝ) + ε₀),
                 plCurve (meridianSqCWVerts.map flipZ) ((k.val : ℝ) + 1 - ε₀)})
          (by simp) (by simp)).trans (convexHull_min ?_ hconv)
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · simp only [Set.mem_setOf_eq, hflipZ_pl, hflipZ_inv]
          exact left_mem_segment ℝ _ _
        · simp only [Set.mem_setOf_eq, hflipZ_pl, hflipZ_inv]
          exact right_mem_segment ℝ _ _
      refine ⟨by simp [hCW_val.1], hCW_val.2.1, hCW_val.2.2.1, ?_, ?_⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin meridianSqCWVerts.length) ≠
            ⟨j.val, by simpa using j.isLt⟩ := by
          intro heq; apply hij; ext; exact Fin.mk.inj heq
        exact Set.disjoint_left.mp (hCW_val.2.2.2.1 _ _ hi') (htri_pre i hxi) (htri_pre j hxj)
      · intro k j hjk hj1k
        rw [Set.disjoint_left]
        intro x hxk hxj
        simp only [List.length_map] at hj1k
        exact Set.disjoint_left.mp
          (hCW_val.2.2.2.2 ⟨k.val, by simpa using k.isLt⟩ ⟨j.val, by simpa using j.isLt⟩ hjk hj1k)
          (htri_pre k hxk) (hseg_pre j hxj)
    let meridianSqStarVerts : List R3 :=
      ([(80, 0, -16), (80, 0, 16), (48, 0, 16), (48, 0, -16)] :
        List (ℤ × ℤ × ℤ)).map q64ToR3
    have hRev_cons : meridianSqCWVerts.reverse =
        q64ToR3 (48, 0, -16) ::
          [q64ToR3 (80, 0, -16), q64ToR3 (80, 0, 16), q64ToR3 (48, 0, 16)] := by
      rw [hCW_eq]; rfl
    have hStar_append : meridianSqStarVerts =
        [q64ToR3 (80, 0, -16), q64ToR3 (80, 0, 16), q64ToR3 (48, 0, 16)] ++
          [q64ToR3 (48, 0, -16)] := rfl
    have hStar_simp : IsSimplePoly meridianSqStarVerts := by
      rw [hStar_append]
      exact (reindexing_smooth_corner_round_invariance.1 _ _).1.mp (hRev_cons ▸ hRev_simp)
    have hStar_val : ValidRoundingRadius meridianSqStarVerts ε₀ := by
      rw [hStar_append]
      exact ((reindexing_smooth_corner_round_invariance.1 _ _).2.2.1 ε₀).mp (hRev_cons ▸ hRev_val)
    have hFamToCurve : ∀ (f : ℝ → R3),
        IsSmoothKnotFamily (fun _ θ => f θ) →
        ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := by
      intro f hf
      have h0_pair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
        contDiff_const.prodMk contDiff_id
      exact ⟨hf.1.comp h0_pair, hf.2.1 0 ⟨le_rfl, zero_le_one⟩⟩
    have hMkConstCurve : ∀ (L : List R3) (n : ℕ) (ε_r : ℝ),
        L.length = n → 0 < ε_r → ε_r ≤ 1 / 4 →
        IsSimplePoly L → ValidRoundingRadius L ε_r →
        ∃ f : ℝ → R3,
          f = smoothCornerRound L ε_r ∧
          ContDiff ℝ (⊤ : ℕ∞) f ∧
          (∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ) := by
      intro L n ε_r hL hPos hLe hSimp hVal
      have hLen : ∀ _ : ℝ, L.length = n := fun _ => hL
      have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound L ε_r θ) :=
        parametric_corner_round_knot_family n (fun _ => L) (fun _ => ε_r) hLen
          (fun i => by
            have heq : (fun t : ℝ => ((fun _ : ℝ => L) t)[i.val]'(by
                rw [hLen t]; exact i.isLt)) =
                fun _ : ℝ => L[i.val]'(by rw [hL]; exact i.isLt) := rfl
            rw [heq]; exact contDiff_const)
          contDiff_const
          (fun _ => ⟨hPos, hLe⟩)
          (fun _ _ => hSimp)
          (fun _ _ => hVal)
      obtain ⟨hs, hp⟩ := hFamToCurve (smoothCornerRound L ε_r) hFam
      exact ⟨smoothCornerRound L ε_r, rfl, hs, hp⟩
    obtain ⟨G_sq_star, hG_sq_star_eq, hStar_smooth, hStar_per⟩ :=
      hMkConstCurve meridianSqStarVerts 4 ε₀ rfl (by norm_num [ε₀]) (by norm_num [ε₀])
        hStar_simp hStar_val
    have hStar_range : Set.range G_sq_star =
        Set.range (smoothCornerRound meridianSqCWVerts ε₀) := by
      calc Set.range G_sq_star
          = Set.range (smoothCornerRound meridianSqCWVerts.reverse ε₀) := by
            rw [hG_sq_star_eq, hStar_append, hRev_cons]
            exact ((reindexing_smooth_corner_round_invariance.1 _ _).2.2.2 ε₀).symm
        _ = Set.range (smoothCornerRound meridianSqCWVerts ε₀) :=
            (reindexing_smooth_corner_round_invariance.2 meridianSqCWVerts ε₀ hCW_simp.1
              (by norm_num [ε₀]) (by norm_num [ε₀])).symm
    let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hψ_cont : Continuous ψ := by
      unfold ψ symmStep
      have hc : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
      fun_prop
    have hUnit_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
      intro w
      unfold smoothAbsUnit
      simpa [zero_add] using
        (intervalIntegral.integral_hasDerivAt_right
          (hψ_cont.intervalIntegrable (-1) w)
          (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
          hψ_cont.continuousAt).const_add (1 : ℝ)
    have hψ_odd : ∀ σ : ℝ, ψ (-σ) = -ψ σ := by
      intro σ
      simp only [ψ, symmStep]
      have harg : 1 - (-σ + 1) / 2 = (σ + 1) / 2 := by ring
      have harg2 : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
      rw [harg, harg2]
      ring
    have hψ_bounds : ∀ σ : ℝ, -1 ≤ ψ σ ∧ ψ σ ≤ 1 := by
      intro σ
      simp only [ψ, symmStep]
      have h1 := Real.smoothTransition.nonneg ((σ + 1) / 2)
      have h2 := Real.smoothTransition.le_one ((σ + 1) / 2)
      have h3 := Real.smoothTransition.nonneg (1 - (σ + 1) / 2)
      have h4 := Real.smoothTransition.le_one (1 - (σ + 1) / 2)
      exact ⟨by linarith, by linarith⟩
    have hψ_one : ∀ σ : ℝ, 1 ≤ σ → ψ σ = 1 := by
      intro σ hσ
      simp only [ψ, symmStep]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have hψ_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ ψ σ := by
      intro σ hσ
      simp only [ψ, symmStep]
      have hle : Real.smoothTransition (1 - (σ + 1) / 2) ≤
          Real.smoothTransition ((σ + 1) / 2) :=
        Real.smoothTransition.monotone (by linarith)
      linarith
    have hUnit_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
      let g : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
      have hg_deriv : ∀ w : ℝ, HasDerivAt g 0 w := by
        intro w
        have hd_neg : HasDerivAt (fun x => smoothAbsUnit (-x)) (-ψ (-w)) w :=
          ((hUnit_deriv (-w)).comp w (hasDerivAt_id w).neg).congr_deriv (by ring)
        have hd := hd_neg.sub (hUnit_deriv w)
        rw [hψ_odd, neg_neg, sub_self] at hd
        exact hd
      have hg_diff : Differentiable ℝ g := fun w => (hg_deriv w).differentiableAt
      have hg_const := is_const_of_deriv_eq_zero hg_diff (fun w => (hg_deriv w).deriv)
      intro w
      have hw0 := hg_const w 0
      simp only [g, neg_zero, sub_self] at hw0
      linarith
    have hUnit_at_one : smoothAbsUnit 1 = 1 := by
      rw [← hUnit_even 1]
      simp [smoothAbsUnit, intervalIntegral.integral_same]
    have hUnit_ge_one : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
        (hψ_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 w)
      have heq_on : Set.EqOn ψ (fun _ => (1 : ℝ)) (Set.uIcc 1 w) := by
        rw [Set.uIcc_of_le hw]
        intro σ hσ
        exact hψ_one σ hσ.1
      have hint1 : ∫ σ in (1 : ℝ)..w, ψ σ = w - 1 := by
        rw [intervalIntegral.integral_congr heq_on, intervalIntegral.integral_const, smul_eq_mul,
          mul_one]
      have hdef1 : 1 + ∫ σ in (-1 : ℝ)..1, ψ σ = smoothAbsUnit 1 := rfl
      unfold smoothAbsUnit
      change 1 + ∫ σ in (-1 : ℝ)..w, ψ σ = w
      rw [← hadj, ← add_assoc, hdef1, hUnit_at_one, hint1]
      ring
    have hUnit_abs_le : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
      let f_sub : ℝ → ℝ := fun w => smoothAbsUnit w - w
      have hf_deriv : ∀ w : ℝ, HasDerivAt f_sub (ψ w - 1) w :=
        fun w => (hUnit_deriv w).sub (hasDerivAt_id w)
      have hf_anti : Antitone f_sub :=
        antitone_of_deriv_nonpos (fun w => (hf_deriv w).differentiableAt)
          (fun w => by rw [(hf_deriv w).deriv]; linarith [(hψ_bounds w).2])
      have h_le : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
        intro w
        by_cases hw : w ≤ 1
        · have h1 := hf_anti hw
          simp only [f_sub, hUnit_at_one, sub_self] at h1
          linarith
        · rw [hUnit_ge_one w (by linarith)]
      intro w
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw]; exact h_le w
      · rw [abs_of_nonpos hw, ← hUnit_even w]; exact h_le (-w)
    have hUnit_le_one : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
      have h_mono : MonotoneOn smoothAbsUnit (Set.Ici (0 : ℝ)) := by
        have hdiff : Differentiable ℝ smoothAbsUnit := fun x => (hUnit_deriv x).differentiableAt
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
          hdiff.differentiableOn ?_
        intro x hx
        rw [(hUnit_deriv x).deriv]
        exact hψ_nonneg x (interior_subset hx)
      intro w hw
      rw [abs_le] at hw
      rcases le_total 0 w with hw0 | hw0
      · calc smoothAbsUnit w ≤ smoothAbsUnit 1 :=
            h_mono hw0 (show (0 : ℝ) ≤ 1 by norm_num) hw.2
          _ = 1 := hUnit_at_one
      · rw [← hUnit_even w]
        calc smoothAbsUnit (-w) ≤ smoothAbsUnit 1 :=
            h_mono (show (0 : ℝ) ≤ -w by linarith) (show (0 : ℝ) ≤ 1 by norm_num) (by linarith)
          _ = 1 := hUnit_at_one
    have hσ_abs_le : ∀ u : ℝ, |u| ≤ smoothAbs ε₀ u := by
      intro u
      unfold smoothAbs
      rw [if_neg (by norm_num [ε₀])]
      have h1 := hUnit_abs_le (u / ε₀)
      rw [abs_div, abs_of_pos (by norm_num [ε₀] : (0 : ℝ) < ε₀), div_le_iff₀ (by norm_num [ε₀])] at h1
      linarith
    have hσ_le_eps : ∀ u : ℝ, |u| ≤ ε₀ → smoothAbs ε₀ u ≤ ε₀ := by
      intro u hu
      unfold smoothAbs
      rw [if_neg (by norm_num [ε₀])]
      have hw : |u / ε₀| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num [ε₀] : (0 : ℝ) < ε₀), div_le_one (by norm_num [ε₀])]
        exact hu
      have h1 := hUnit_le_one (u / ε₀) hw
      nlinarith [show (0 : ℝ) < ε₀ by norm_num [ε₀]]
    have hσ_pos_branch : ∀ u : ℝ, ε₀ ≤ u → smoothAbs ε₀ u = u := by
      intro u hu
      unfold smoothAbs
      rw [if_neg (by norm_num [ε₀]), hUnit_ge_one (u / ε₀) (by rw [one_le_div (by norm_num [ε₀])]; exact hu)]
      field_simp [show ε₀ ≠ 0 by norm_num [ε₀]]
    have hσ_neg_branch : ∀ u : ℝ, u ≤ -ε₀ → smoothAbs ε₀ u = -u := by
      intro u hu
      unfold smoothAbs
      rw [if_neg (by norm_num [ε₀]), ← hUnit_even (u / ε₀)]
      have hge : 1 ≤ -(u / ε₀) := by
        rw [← neg_div, one_le_div (by norm_num [ε₀])]; linarith
      rw [hUnit_ge_one _ hge]
      field_simp [show ε₀ ≠ 0 by norm_num [ε₀]]
    let c₀ : R3 := BraidClosure.mkR3 1 0 0
    let J : R3 →L[ℝ] R3 :=
      (-inscribedProjR3 2).smulRight e0 + (inscribedProjR3 1).smulRight e1 +
        (inscribedProjR3 0).smulRight e2
    have hJ_apply : ∀ w : R3, J w = BraidClosure.mkR3 (-w 2) (w 1) (w 0) := by
      intro w
      change (-w 2) • e0 + (w 1) • e1 + (w 0) • e2 = BraidClosure.mkR3 (-w 2) (w 1) (w 0)
      exact (hmk_decomp _ _ _).symm
    have hJ4 : ∀ w : R3, J (J (J (J w))) = w := by
      intro w
      ext i; fin_cases i <;> simp [hJ_apply, BraidClosure.mkR3]
    have hJ_inj : Function.Injective J := by
      intro u v huv
      calc u = J (J (J (J u))) := (hJ4 u).symm
        _ = J (J (J (J v))) := by rw [huv]
        _ = v := hJ4 v
    let starV : ℕ → R3 := fun m =>
      meridianSqStarVerts[m % 4]'(Nat.mod_lt m (by decide))
    have hStarRound : ∀ t : ℝ,
        G_sq_star t =
          let s := (4 : ℝ) * t / (2 * Real.pi)
          let k := Int.floor (s + 1 / 2)
          let u := s - (k : ℝ)
          let idx := (k % (4 : ℤ)).toNat
          starV idx + (u / 2) • (starV idx - starV (idx + 4 - 1) + (starV (idx + 1) - starV idx)) +
            (smoothAbs ε₀ u / 2) •
              (starV (idx + 1) - starV idx - (starV idx - starV (idx + 4 - 1))) := by
      intro t
      rw [hG_sq_star_eq]
      unfold smoothCornerRound
      rw [dif_neg (by decide)]
      rfl
    have hStar_J_verts : ∀ m : ℕ, starV (m + 1) - c₀ = J (starV m - c₀) := by
      intro m
      simp only [starV]
      have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · have h1 : (m + 1) % 4 = 1 := by omega
        simp only [h, h1, meridianSqStarVerts, List.map, q64ToR3, c₀, hJ_apply]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      · have h1 : (m + 1) % 4 = 2 := by omega
        simp only [h, h1, meridianSqStarVerts, List.map, q64ToR3, c₀, hJ_apply]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      · have h1 : (m + 1) % 4 = 3 := by omega
        simp only [h, h1, meridianSqStarVerts, List.map, q64ToR3, c₀, hJ_apply]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      · have h1 : (m + 1) % 4 = 0 := by omega
        simp only [h, h1, meridianSqStarVerts, List.map, q64ToR3, c₀, hJ_apply]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    have hStar_J : ∀ θ : ℝ, G_sq_star (θ + Real.pi / 2) - c₀ = J (G_sq_star θ - c₀) := by
      intro θ
      rw [hStarRound (θ + Real.pi / 2), hStarRound θ]
      dsimp only
      set s := (4 : ℝ) * θ / (2 * Real.pi)
      have hs' : (4 : ℝ) * (θ + Real.pi / 2) / (2 * Real.pi) = s + 1 := by
        simp only [s]; field_simp [Real.pi_ne_zero]; ring
      rw [hs']
      have hk' : Int.floor (s + 1 + 1 / 2) = Int.floor (s + 1 / 2) + 1 := by
        have h_assoc : s + 1 + (1 / 2 : ℝ) = (s + 1 / 2) + 1 := by ring
        rw [h_assoc, Int.floor_add_one]
      set k := Int.floor (s + 1 / 2)
      rw [hk']
      have hu' : s + 1 - ((k + 1 : ℤ) : ℝ) = s - (k : ℝ) := by push_cast; ring
      set u := s - (k : ℝ)
      rw [hu']
      set idx := (k % (4 : ℤ)).toNat
      set idx' := ((k + 1) % (4 : ℤ)).toNat
      have hmod0 : 0 ≤ k % (4 : ℤ) := Int.emod_nonneg k (by decide)
      have hmod1 : k % (4 : ℤ) < 4 := Int.emod_lt_of_pos k (by decide)
      have hmod0' : 0 ≤ (k + 1) % (4 : ℤ) := Int.emod_nonneg (k + 1) (by decide)
      have hmod1' : (k + 1) % (4 : ℤ) < 4 := Int.emod_lt_of_pos (k + 1) (by decide)
      have hprev_rel : (idx' + 4 - 1) % 4 = ((idx + 4 - 1) + 1) % 4 := by omega
      have hcurr_rel : idx' % 4 = (idx + 1) % 4 := by omega
      have hnext_rel : (idx' + 1) % 4 = ((idx + 1) + 1) % 4 := by omega
      have hstarV_mod : ∀ a b : ℕ, a % 4 = b % 4 → starV a = starV b := by
        intro a b hab
        simp only [starV, hab]
      have hvp : starV (idx' + 4 - 1) - c₀ = J (starV (idx + 4 - 1) - c₀) := by
        rw [hstarV_mod _ _ hprev_rel]; exact hStar_J_verts (idx + 4 - 1)
      have hvc : starV idx' - c₀ = J (starV idx - c₀) := by
        rw [hstarV_mod _ _ hcurr_rel]; exact hStar_J_verts idx
      have hvn : starV (idx' + 1) - c₀ = J (starV (idx + 1) - c₀) := by
        rw [hstarV_mod _ _ hnext_rel]; exact hStar_J_verts (idx + 1)
      have h_alg1 : starV idx' + (u / 2) • (starV idx' - starV (idx' + 4 - 1) +
          (starV (idx' + 1) - starV idx')) +
          (smoothAbs ε₀ u / 2) • (starV (idx' + 1) - starV idx' -
            (starV idx' - starV (idx' + 4 - 1))) - c₀ =
        (starV idx' - c₀) + (u / 2) • ((starV idx' - c₀) - (starV (idx' + 4 - 1) - c₀) +
          ((starV (idx' + 1) - c₀) - (starV idx' - c₀))) +
          (smoothAbs ε₀ u / 2) • (((starV (idx' + 1) - c₀) - (starV idx' - c₀)) -
            ((starV idx' - c₀) - (starV (idx' + 4 - 1) - c₀))) := by
        abel
      have h_alg2 : starV idx + (u / 2) • (starV idx - starV (idx + 4 - 1) +
          (starV (idx + 1) - starV idx)) +
          (smoothAbs ε₀ u / 2) • (starV (idx + 1) - starV idx -
            (starV idx - starV (idx + 4 - 1))) - c₀ =
        (starV idx - c₀) + (u / 2) • ((starV idx - c₀) - (starV (idx + 4 - 1) - c₀) +
          ((starV (idx + 1) - c₀) - (starV idx - c₀))) +
          (smoothAbs ε₀ u / 2) • (((starV (idx + 1) - c₀) - (starV idx - c₀)) -
            ((starV idx - c₀) - (starV (idx + 4 - 1) - c₀))) := by
        abel
      rw [h_alg1, h_alg2, hvp, hvc, hvn]
      simp only [map_add, map_sub, map_smul]
    have hMerid_J : ∀ θ : ℝ,
        c_merid (θ + Real.pi / 2 - Real.pi / 4) - c₀ =
          J (c_merid (θ - Real.pi / 4) - c₀) := by
      intro θ
      have h_ang : θ + Real.pi / 2 - Real.pi / 4 = (θ - Real.pi / 4) + Real.pi / 2 := by ring
      rw [h_ang]
      simp only [c_merid, c₀, hJ_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    let Γ₁ : ℝ → ℝ → R3 := fun t θ =>
      (1 - t) • c_merid (θ - Real.pi / 4) + t • G_sq_star θ
    have hΓ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ₁) := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - p.1) := contDiff_const.sub contDiff_fst
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => c_merid (p.2 - Real.pi / 4)) :=
        hc_merid_smooth.comp (contDiff_snd.sub contDiff_const)
      have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => G_sq_star p.2) :=
        hStar_smooth.comp contDiff_snd
      exact (h1.smul h2).add (contDiff_fst.smul h3)
    have hΓ₁_per : ∀ t : ℝ, ∀ θ : ℝ, Γ₁ t (θ + 2 * Real.pi) = Γ₁ t θ := by
      intro t θ
      simp only [Γ₁]
      have hang : θ + 2 * Real.pi - Real.pi / 4 = (θ - Real.pi / 4) + 2 * Real.pi := by ring
      rw [hang, hc_merid_per, hStar_per]
    have hΓ₁_J : ∀ t θ : ℝ, Γ₁ t (θ + Real.pi / 2) - c₀ = J (Γ₁ t θ - c₀) := by
      intro t θ
      have h_lin : ∀ a b : R3, (1 - t) • a + t • b - c₀ =
          (1 - t) • (a - c₀) + t • (b - c₀) := by
        intro a b
        calc (1 - t) • a + t • b - c₀
            = (1 - t) • a + t • b - ((1 - t) + t) • c₀ := by rw [sub_add_cancel, one_smul]
          _ = (1 - t) • (a - c₀) + t • (b - c₀) := by
            rw [add_smul, smul_sub, smul_sub]; abel
      rw [h_lin, h_lin, hMerid_J, hStar_J, map_add, map_smul, map_smul]
    have hStar_I0 : ∀ θ ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4),
        let u := 2 * θ / Real.pi
        G_sq_star θ - c₀ =
          BraidClosure.mkR3 ((1 + u - smoothAbs ε₀ u) / 4) 0 ((-1 + u + smoothAbs ε₀ u) / 4) := by
      intro θ hθ
      dsimp only
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      set u := 2 * θ / Real.pi
      have hu_lo : -1 / 2 ≤ u := by
        simp only [u]; rw [le_div_iff₀ hpi]; linarith [hθ.1]
      have hu_hi : u < 1 / 2 := by
        simp only [u]; rw [div_lt_iff₀ hpi]; linarith [hθ.2]
      have hs_eq : (4 : ℝ) * θ / (2 * Real.pi) = u := by
        simp only [u]; field_simp [Real.pi_ne_zero]; ring
      have hk0 : Int.floor (u + 1 / 2) = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hStarRound θ]
      dsimp only
      rw [hs_eq, hk0]
      simp only [Int.cast_zero, sub_zero]
      have hidx0 : ((0 : ℤ) % 4).toNat = 0 := rfl
      rw [hidx0]
      ext i; fin_cases i <;>
        (dsimp only [starV, meridianSqStarVerts, List.map, q64ToR3, c₀]
         simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
         dsimp [BraidClosure.mkR3]
         ring)
    let SafeFromTorus : R3 → Prop := fun r =>
      r 1 = 0 ∧ |r 0| ≤ 1 / 4 ∧ |r 2| ≤ 1 / 4 ∧ (1 / 8 < |r 0| ∨ 1 / 8 < |r 2|)
    have hSafe_J : ∀ r : R3, SafeFromTorus (J r) ↔ SafeFromTorus r := by
      intro r
      simp only [SafeFromTorus, hJ_apply, hmk0, hmk1, hmk2, abs_neg]
      tauto
    have hI0_props : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ θ ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4),
          let r := Γ₁ t θ - c₀
          0 ≤ r 0 ∧ r 0 ≤ 1 / 4 ∧ -1 / 4 ≤ r 2 ∧ r 2 < 0 ∧
          SafeFromTorus r ∧
          r 0 + r 2 = (1 - t) * ((Real.sqrt 2 / 4) * Real.sin θ) + t * (θ / Real.pi) := by
      intro t ht θ hθ
      dsimp only
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      set u := 2 * θ / Real.pi
      have hu_lo : -1 / 2 ≤ u := by
        simp only [u]; rw [le_div_iff₀ hpi]; linarith [hθ.1]
      have hu_hi : u < 1 / 2 := by
        simp only [u]; rw [div_lt_iff₀ hpi]; linarith [hθ.2]
      have h_lin : Γ₁ t θ - c₀ =
          (1 - t) • (c_merid (θ - Real.pi / 4) - c₀) + t • (G_sq_star θ - c₀) := by
        calc (1 - t) • c_merid (θ - Real.pi / 4) + t • G_sq_star θ - c₀
            = (1 - t) • c_merid (θ - Real.pi / 4) + t • G_sq_star θ - ((1 - t) + t) • c₀ := by
              rw [sub_add_cancel, one_smul]
          _ = (1 - t) • (c_merid (θ - Real.pi / 4) - c₀) + t • (G_sq_star θ - c₀) := by
              rw [add_smul, smul_sub, smul_sub]; abel
      have hStar_eq := hStar_I0 θ hθ
      dsimp only at hStar_eq
      set σ := smoothAbs ε₀ u
      have hσ_ge_abs : |u| ≤ σ := hσ_abs_le u
      have hqx_hi : (1 + u - σ) / 4 ≤ 1 / 4 := by
        have : u ≤ |u| := le_abs_self u
        linarith
      have hqx_lo : 0 ≤ (1 + u - σ) / 4 := by
        by_cases hu_e : u ≤ -ε₀
        · have hσ_eq := hσ_neg_branch u hu_e
          change 0 ≤ (1 + u - smoothAbs ε₀ u) / 4
          rw [hσ_eq]; linarith
        · have hu_gt : -ε₀ < u := not_le.mp hu_e
          by_cases hu_e2 : u ≤ ε₀
          · have hσ_le := hσ_le_eps u (abs_le.mpr ⟨le_of_lt hu_gt, hu_e2⟩)
            change 0 ≤ (1 + u - smoothAbs ε₀ u) / 4
            dsimp only [ε₀] at hu_gt hσ_le; linarith
          · have hσ_eq := hσ_pos_branch u (le_of_lt (not_le.mp hu_e2))
            change 0 ≤ (1 + u - smoothAbs ε₀ u) / 4
            rw [hσ_eq]; linarith
      have hqz_lo : -1 / 4 ≤ (-1 + u + σ) / 4 := by
        have : -u ≤ |u| := neg_le_abs u
        linarith
      have hqz_hi : (-1 + u + σ) / 4 < 0 := by
        by_cases hu_e : u ≤ -ε₀
        · have hσ_eq := hσ_neg_branch u hu_e
          change (-1 + u + smoothAbs ε₀ u) / 4 < 0
          rw [hσ_eq]; linarith
        · have hu_gt : -ε₀ < u := not_le.mp hu_e
          by_cases hu_e2 : u ≤ ε₀
          · have hσ_le := hσ_le_eps u (abs_le.mpr ⟨le_of_lt hu_gt, hu_e2⟩)
            change (-1 + u + smoothAbs ε₀ u) / 4 < 0
            dsimp only [ε₀] at hu_e2 hσ_le; linarith
          · have hσ_eq := hσ_pos_branch u (le_of_lt (not_le.mp hu_e2))
            change (-1 + u + smoothAbs ε₀ u) / 4 < 0
            rw [hσ_eq]; linarith
      set α := θ - Real.pi / 4
      have hcos_lo : 0 ≤ Real.cos α := by
        by_cases hα0 : α = -Real.pi / 2
        · rw [hα0, neg_div, Real.cos_neg, Real.cos_pi_div_two]
        · have hmem : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨lt_of_le_of_ne (by simp only [α]; linarith [hθ.1]) (by intro h; apply hα0; linarith),
             by simp only [α]; linarith [hθ.2]⟩
          exact le_of_lt (Real.cos_pos_of_mem_Ioo hmem)
      have hcos_hi : Real.cos α ≤ 1 := Real.cos_le_one α
      have hsin_hi : Real.sin α < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by simp only [α]; linarith [hθ.2])
          (by simp only [α]; linarith [hθ.1, hpi])
      have hsin_lo : -1 ≤ Real.sin α := Real.neg_one_le_sin α
      have hr0 : (Γ₁ t θ - c₀) 0 =
          (1 - t) * ((1 / 4) * Real.cos α) + t * ((1 + u - σ) / 4) := by
        rw [h_lin, hStar_eq]
        simp only [c_merid, c₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hmk0, α, u, σ]
        ring
      have hr1 : (Γ₁ t θ - c₀) 1 = 0 := by
        rw [h_lin, hStar_eq]
        simp only [c_merid, c₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmk1]
        ring
      have hr2 : (Γ₁ t θ - c₀) 2 =
          (1 - t) * ((1 / 4) * Real.sin α) + t * ((-1 + u + σ) / 4) := by
        rw [h_lin, hStar_eq]
        simp only [c_merid, c₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hmk2, α, u, σ]
        ring
      have hr0_lo : 0 ≤ (Γ₁ t θ - c₀) 0 := by rw [hr0]; nlinarith [ht.1, ht.2]
      have hr0_hi : (Γ₁ t θ - c₀) 0 ≤ 1 / 4 := by rw [hr0]; nlinarith [ht.1, ht.2]
      have hr2_lo : -1 / 4 ≤ (Γ₁ t θ - c₀) 2 := by rw [hr2]; nlinarith [ht.1, ht.2]
      have hr2_hi : (Γ₁ t θ - c₀) 2 < 0 := by
        rw [hr2]
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          nlinarith [ht.2]
      have hsqrt2_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hSafe_or : 1 / 8 < |(Γ₁ t θ - c₀) 0| ∨ 1 / 8 < |(Γ₁ t θ - c₀) 2| := by
        by_cases hθ0 : θ ≤ 0
        · right
          have hu0 : u ≤ 0 := by
            simp only [u]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpi)
          have hqz_strong : (-1 + u + σ) / 4 ≤ -5 / 32 := by
            by_cases hu_e : u ≤ -ε₀
            · have hσ_eq := hσ_neg_branch u hu_e
              change (-1 + u + smoothAbs ε₀ u) / 4 ≤ -5 / 32
              rw [hσ_eq]; linarith
            · have hu_gt : -ε₀ < u := not_le.mp hu_e
              have hσ_le := hσ_le_eps u (abs_le.mpr ⟨le_of_lt hu_gt, by dsimp only [ε₀]; linarith⟩)
              change (-1 + u + smoothAbs ε₀ u) / 4 ≤ -5 / 32
              dsimp only [ε₀] at hσ_le; linarith
          have hsin_le : Real.sin α ≤ -(Real.sqrt 2 / 2) := by
            have hmono := Real.strictMonoOn_sin.monotoneOn
              (by simp only [α]; constructor <;> linarith [hθ.1, hpi] :
                α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
              (by constructor <;> linarith [hpi] :
                -(Real.pi / 4) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
              (by simp only [α]; linarith)
            rw [Real.sin_neg, Real.sin_pi_div_four] at hmono
            exact hmono
          have hr2_strong : (Γ₁ t θ - c₀) 2 ≤ -5 / 32 := by
            rw [hr2]; nlinarith [ht.1, ht.2]
          exact lt_of_lt_of_le (by norm_num : (1 / 8 : ℝ) < 5 / 32)
            (le_trans (by linarith) (neg_le_abs _))
        · left
          have hθ0_pos : 0 < θ := not_le.mp hθ0
          have hu0 : 0 ≤ u := by
            simp only [u]; exact div_nonneg (by linarith) (le_of_lt hpi)
          have hqx_strong : 5 / 32 ≤ (1 + u - σ) / 4 := by
            by_cases hu_e : u ≤ ε₀
            · have hσ_le := hσ_le_eps u (abs_le.mpr ⟨by dsimp only [ε₀]; linarith, hu_e⟩)
              change 5 / 32 ≤ (1 + u - smoothAbs ε₀ u) / 4
              dsimp only [ε₀] at hσ_le; linarith
            · have hσ_eq := hσ_pos_branch u (le_of_lt (not_le.mp hu_e))
              change 5 / 32 ≤ (1 + u - smoothAbs ε₀ u) / 4
              rw [hσ_eq]; linarith
          have hsin_ge : -(Real.sqrt 2 / 2) ≤ Real.sin α := by
            have hmono := Real.strictMonoOn_sin.monotoneOn
              (by constructor <;> linarith [hpi] :
                -(Real.pi / 4) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
              (by simp only [α]; constructor <;> linarith [hθ.2, hpi] :
                α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
              (by simp only [α]; linarith)
            rw [Real.sin_neg, Real.sin_pi_div_four] at hmono
            exact hmono
          have hsin_sq : (Real.sin α) ^ 2 ≤ 1 / 2 := by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have hcos_sq : 1 / 2 ≤ (Real.cos α) ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq α]
          have hcos_ge : 5 / 8 ≤ Real.cos α := by
            nlinarith
          have hr0_strong : 5 / 32 ≤ (Γ₁ t θ - c₀) 0 := by
            rw [hr0]; nlinarith [ht.1, ht.2]
          exact lt_of_lt_of_le (by norm_num : (1 / 8 : ℝ) < 5 / 32)
            (le_trans hr0_strong (le_abs_self _))
      have hSafe : SafeFromTorus (Γ₁ t θ - c₀) :=
        ⟨hr1, abs_le.mpr ⟨by linarith, hr0_hi⟩, abs_le.mpr ⟨by linarith, by linarith⟩, hSafe_or⟩
      have hDiag : (Γ₁ t θ - c₀) 0 + (Γ₁ t θ - c₀) 2 =
          (1 - t) * ((Real.sqrt 2 / 4) * Real.sin θ) + t * (θ / Real.pi) := by
        rw [hr0, hr2]
        have htrig : (1 / 4) * Real.cos α + (1 / 4) * Real.sin α =
            (Real.sqrt 2 / 4) * Real.sin θ := by
          simp only [α, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
          ring
        have hsq_sum : (1 + u - σ) / 4 + (-1 + u + σ) / 4 = θ / Real.pi := by
          simp only [u]; field_simp [Real.pi_ne_zero]; ring
        linear_combination (1 - t) * htrig + t * hsq_sum
      exact ⟨hr0_lo, hr0_hi, hr2_lo, hr2_hi, hSafe, hDiag⟩
    have hSafe_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, SafeFromTorus (Γ₁ t θ - c₀) := by
      intro t ht θ
      have hstep : ∀ (m : ℤ) (φ : ℝ),
          SafeFromTorus (Γ₁ t (φ + (m : ℝ) * (Real.pi / 2)) - c₀) ↔
            SafeFromTorus (Γ₁ t φ - c₀) := by
        intro m
        induction m using Int.induction_on with
        | zero => intro φ; simp
        | succ k ih =>
            intro φ
            have heq : φ + (((k : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) =
                (φ + ((k : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
            rw [heq, hΓ₁_J, hSafe_J, ih]
        | pred k ih =>
            intro φ
            have heq : φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2) + Real.pi / 2 =
                φ + ((-(k : ℤ) : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
            rw [← hSafe_J, ← hΓ₁_J, heq, ih]
      let m : ℤ := Int.floor ((θ + Real.pi / 4) / (Real.pi / 2))
      let θ₀ : ℝ := θ - (m : ℝ) * (Real.pi / 2)
      have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
      have hθ₀_lo : -Real.pi / 4 ≤ θ₀ := by
        have hfl := (le_div_iff₀ hpi2).mp (Int.floor_le ((θ + Real.pi / 4) / (Real.pi / 2)))
        simp only [θ₀, m]; linarith
      have hθ₀_hi : θ₀ < Real.pi / 4 := by
        have hfl := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one ((θ + Real.pi / 4) / (Real.pi / 2)))
        simp only [θ₀, m]; linarith
      have hdecomp : θ = θ₀ + (m : ℝ) * (Real.pi / 2) := by simp only [θ₀]; ring
      rw [hdecomp, hstep m θ₀]
      exact (hI0_props t ht θ₀ ⟨hθ₀_lo, hθ₀_hi⟩).2.2.2.2.1
    have hΓ₁_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (Set.range (Γ₁ t)) rbgTorus3 ∧
        Set.range (Γ₁ t) ⊆
          {x : R3 | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2} := by
      intro t ht
      refine ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        rintro x ⟨θ, rfl⟩ htor
        obtain ⟨hr1, hr0_bd, hr2_bd, hor⟩ := hSafe_all t ht θ
        have hx0 : (Γ₁ t θ - c₀) 0 = Γ₁ t θ 0 - 1 := by simp [c₀, hmk0]
        have hx1 : (Γ₁ t θ - c₀) 1 = Γ₁ t θ 1 := by simp [c₀, hmk1]
        have hx2 : (Γ₁ t θ - c₀) 2 = Γ₁ t θ 2 := by simp [c₀, hmk2]
        rw [hx0] at hr0_bd hor
        rw [hx1] at hr1
        rw [hx2] at hr2_bd hor
        rw [abs_le] at hr0_bd
        rcases hor with hor0 | hor2
        · rcases lt_abs.mp hor0 with hgt | hlt
          · nlinarith [htor.2.1, sq_nonneg (Γ₁ t θ 1)]
          · nlinarith [htor.1, hr1]
        · linarith [htor.2.2]
      · rintro x ⟨θ, rfl⟩
        obtain ⟨hr1, hr0_bd, hr2_bd, _⟩ := hSafe_all t ht θ
        have hx0 : (Γ₁ t θ - c₀) 0 = Γ₁ t θ 0 - 1 := by simp [c₀, hmk0]
        have hx1 : (Γ₁ t θ - c₀) 1 = Γ₁ t θ 1 := by simp [c₀, hmk1]
        have hx2 : (Γ₁ t θ - c₀) 2 = Γ₁ t θ 2 := by simp [c₀, hmk2]
        rw [hx0, abs_le] at hr0_bd
        rw [hx1] at hr1
        rw [hx2, abs_le] at hr2_bd
        show (Γ₁ t θ 0 - 1) ^ 2 + (Γ₁ t θ 1) ^ 2 + (Γ₁ t θ 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2
        nlinarith
    have hI0_inj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Set.InjOn (Γ₁ t) (Set.Ico (-Real.pi / 4) (Real.pi / 4)) := by
      intro t ht
      have hdiag_mono : ∀ θ₁ ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4),
          ∀ θ₂ ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4),
          θ₁ < θ₂ →
          (Γ₁ t θ₁ - c₀) 0 + (Γ₁ t θ₁ - c₀) 2 < (Γ₁ t θ₂ - c₀) 0 + (Γ₁ t θ₂ - c₀) 2 := by
        intro θ₁ hθ₁ θ₂ hθ₂ hlt
        rw [(hI0_props t ht θ₁ hθ₁).2.2.2.2.2, (hI0_props t ht θ₂ hθ₂).2.2.2.2.2]
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
          Real.strictMonoOn_sin
            ⟨by linarith [hθ₁.1, hpi], by linarith [hθ₁.2, hpi]⟩
            ⟨by linarith [hθ₂.1, hpi], by linarith [hθ₂.2, hpi]⟩
            hlt
        have hlin_lt : θ₁ / Real.pi < θ₂ / Real.pi :=
          div_lt_div_of_pos_right hlt hpi
        have hsq_pos : (0 : ℝ) < Real.sqrt 2 / 4 := by positivity
        by_cases ht1 : t = 1
        · subst ht1; linarith
        · have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht.2 ht1]
          have hterm1 : (1 - t) * ((Real.sqrt 2 / 4) * Real.sin θ₁) <
              (1 - t) * ((Real.sqrt 2 / 4) * Real.sin θ₂) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsin_lt hsq_pos) h1t_pos
          have hterm2 : t * (θ₁ / Real.pi) ≤ t * (θ₂ / Real.pi) :=
            mul_le_mul_of_nonneg_left (le_of_lt hlin_lt) ht.1
          linarith
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
      · exfalso; have := hdiag_mono θ₁ hθ₁ θ₂ hθ₂ hlt; rw [heq] at this; exact lt_irrefl _ this
      · rfl
      · exfalso; have := hdiag_mono θ₂ hθ₂ θ₁ hθ₁ hgt; rw [heq] at this; exact lt_irrefl _ this
    have hΓ₁_inj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (Γ₁ t) (Set.Ico 0 (2 * Real.pi)) := by
      intro t ht
      have hShift4_inj : Set.InjOn (Γ₁ t) (Set.Ico (-Real.pi / 4) (7 * Real.pi / 4)) := by
        intro φ₁ hφ₁ φ₂ hφ₂ heq
        have hSector : ∀ φ ∈ Set.Ico (-Real.pi / 4) (7 * Real.pi / 4),
            (φ ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4) ∧
              0 ≤ (Γ₁ t φ - c₀) 0 ∧ (Γ₁ t φ - c₀) 2 < 0) ∨
            (φ - Real.pi / 2 ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4) ∧
              0 < (Γ₁ t φ - c₀) 0 ∧ 0 ≤ (Γ₁ t φ - c₀) 2) ∨
            (φ - Real.pi ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4) ∧
              (Γ₁ t φ - c₀) 0 ≤ 0 ∧ 0 < (Γ₁ t φ - c₀) 2) ∨
            (φ - 3 * Real.pi / 2 ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4) ∧
              (Γ₁ t φ - c₀) 0 < 0 ∧ (Γ₁ t φ - c₀) 2 ≤ 0) := by
          intro φ hφ
          by_cases h1 : φ < Real.pi / 4
          · have hp := hI0_props t ht φ ⟨hφ.1, h1⟩
            exact Or.inl ⟨⟨hφ.1, h1⟩, hp.1, hp.2.2.2.1⟩
          · by_cases h2 : φ < 3 * Real.pi / 4
            · right; left
              have hmem : φ - Real.pi / 2 ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4) :=
                ⟨by linarith, by linarith⟩
              have hp := hI0_props t ht (φ - Real.pi / 2) hmem
              have hJeq : Γ₁ t φ - c₀ = J (Γ₁ t (φ - Real.pi / 2) - c₀) := by
                simpa [sub_add_cancel] using hΓ₁_J t (φ - Real.pi / 2)
              rw [hJeq, hJ_apply]
              simp only [hmk0, hmk2]
              exact ⟨hmem, by linarith [hp.2.2.2.1], hp.1⟩
            · by_cases h3 : φ < 5 * Real.pi / 4
              · right; right; left
                have hmem : φ - Real.pi ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4) :=
                  ⟨by linarith, by linarith⟩
                have hp := hI0_props t ht (φ - Real.pi) hmem
                have hJeq : Γ₁ t φ - c₀ = J (J (Γ₁ t (φ - Real.pi) - c₀)) := by
                  have h_a : φ = (φ - Real.pi + Real.pi / 2) + Real.pi / 2 := by ring
                  conv_lhs => rw [h_a]
                  rw [hΓ₁_J, hΓ₁_J]
                rw [hJeq, hJ_apply, hJ_apply]
                simp only [hmk0, hmk2]
                exact ⟨hmem, by linarith [hp.1], by linarith [hp.2.2.2.1]⟩
              · right; right; right
                have hmem : φ - 3 * Real.pi / 2 ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4) :=
                  ⟨by linarith, by linarith [hφ.2]⟩
                have hp := hI0_props t ht (φ - 3 * Real.pi / 2) hmem
                have hJeq : Γ₁ t φ - c₀ = J (J (J (Γ₁ t (φ - 3 * Real.pi / 2) - c₀))) := by
                  have h_a : φ =
                    ((φ - 3 * Real.pi / 2 + Real.pi / 2) + Real.pi / 2) + Real.pi / 2 := by ring
                  conv_lhs => rw [h_a]
                  rw [hΓ₁_J, hΓ₁_J, hΓ₁_J]
                rw [hJeq, hJ_apply, hJ_apply, hJ_apply]
                simp only [hmk0, hmk2]
                exact ⟨hmem, by linarith [hp.2.2.2.1], by linarith [hp.1]⟩
        have hr_eq : Γ₁ t φ₁ - c₀ = Γ₁ t φ₂ - c₀ := by rw [heq]
        have hr0_eq : (Γ₁ t φ₁ - c₀) 0 = (Γ₁ t φ₂ - c₀) 0 := congr_arg (fun v : R3 => v 0) hr_eq
        have hr2_eq : (Γ₁ t φ₁ - c₀) 2 = (Γ₁ t φ₂ - c₀) 2 := congr_arg (fun v : R3 => v 2) hr_eq
        rcases hSector φ₁ hφ₁ with
          ⟨hm1, h1a, h1b⟩ | ⟨hm1, h1a, h1b⟩ | ⟨hm1, h1a, h1b⟩ | ⟨hm1, h1a, h1b⟩ <;>
          rcases hSector φ₂ hφ₂ with
          ⟨hm2, h2a, h2b⟩ | ⟨hm2, h2a, h2b⟩ | ⟨hm2, h2a, h2b⟩ | ⟨hm2, h2a, h2b⟩
        · exact hI0_inj t ht hm1 hm2 heq
        · linarith
        · linarith
        · linarith
        · linarith
        · have hsub_eq : Γ₁ t (φ₁ - Real.pi / 2) = Γ₁ t (φ₂ - Real.pi / 2) := by
            have hj1 : J (Γ₁ t (φ₁ - Real.pi / 2) - c₀) = J (Γ₁ t (φ₂ - Real.pi / 2) - c₀) := by
              rw [← hΓ₁_J, ← hΓ₁_J, sub_add_cancel, sub_add_cancel, hr_eq]
            exact sub_left_inj.mp (hJ_inj hj1)
          linarith [hI0_inj t ht hm1 hm2 hsub_eq]
        · linarith
        · linarith
        · linarith
        · linarith
        · have hsub_eq : Γ₁ t (φ₁ - Real.pi) = Γ₁ t (φ₂ - Real.pi) := by
            have hj1 : J (J (Γ₁ t (φ₁ - Real.pi) - c₀)) = J (J (Γ₁ t (φ₂ - Real.pi) - c₀)) := by
              have ha1 : φ₁ = (φ₁ - Real.pi + Real.pi / 2) + Real.pi / 2 := by ring
              have ha2 : φ₂ = (φ₂ - Real.pi + Real.pi / 2) + Real.pi / 2 := by ring
              rw [← hΓ₁_J, ← hΓ₁_J, ← hΓ₁_J, ← hΓ₁_J, ← ha1, ← ha2, hr_eq]
            exact sub_left_inj.mp (hJ_inj (hJ_inj hj1))
          linarith [hI0_inj t ht hm1 hm2 hsub_eq]
        · linarith
        · linarith
        · linarith
        · linarith
        · have hsub_eq : Γ₁ t (φ₁ - 3 * Real.pi / 2) = Γ₁ t (φ₂ - 3 * Real.pi / 2) := by
            have hj1 : J (J (J (Γ₁ t (φ₁ - 3 * Real.pi / 2) - c₀))) =
                J (J (J (Γ₁ t (φ₂ - 3 * Real.pi / 2) - c₀))) := by
              have ha1 : φ₁ =
                ((φ₁ - 3 * Real.pi / 2 + Real.pi / 2) + Real.pi / 2) + Real.pi / 2 := by ring
              have ha2 : φ₂ =
                ((φ₂ - 3 * Real.pi / 2 + Real.pi / 2) + Real.pi / 2) + Real.pi / 2 := by ring
              rw [← hΓ₁_J, ← hΓ₁_J, ← hΓ₁_J, ← hΓ₁_J, ← hΓ₁_J, ← hΓ₁_J, ← ha1, ← ha2, hr_eq]
            exact sub_left_inj.mp (hJ_inj (hJ_inj (hJ_inj hj1)))
          linarith [hI0_inj t ht hm1 hm2 hsub_eq]
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      let wrap : ℝ → ℝ := fun θ => if θ < 7 * Real.pi / 4 then θ else θ - 2 * Real.pi
      have hwrap_mem : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
          wrap θ ∈ Set.Ico (-Real.pi / 4) (7 * Real.pi / 4) := by
        intro θ hθ
        simp only [wrap]
        split_ifs with hlt
        · exact ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩
        · exact ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
      have hwrap_val : ∀ θ : ℝ, Γ₁ t (wrap θ) = Γ₁ t θ := by
        intro θ
        simp only [wrap]
        split_ifs with hlt
        · rfl
        · calc Γ₁ t (θ - 2 * Real.pi) = Γ₁ t ((θ - 2 * Real.pi) + 2 * Real.pi) :=
              (hΓ₁_per t _).symm
            _ = Γ₁ t θ := by ring_nf
      have hwrap_eq : wrap θ₁ = wrap θ₂ :=
        hShift4_inj (hwrap_mem θ₁ hθ₁) (hwrap_mem θ₂ hθ₂)
          (by rw [hwrap_val, hwrap_val, heq])
      simp only [wrap] at hwrap_eq
      split_ifs at hwrap_eq with h1 h2 h2
      · exact hwrap_eq
      · linarith [hθ₁.1, hθ₂.2]
      · linarith [hθ₂.1, hθ₁.2]
      · linarith
    have hΓ₁_imm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, deriv (Γ₁ t) θ ≠ 0 := by
      intro t ht
      have h_t_pair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (t, θ)) :=
        contDiff_const.prodMk contDiff_id
      have hDiff : Differentiable ℝ (Γ₁ t) :=
        (hΓ₁_smooth.comp h_t_pair).differentiable (by simp)
      have hDeriv_J : ∀ φ : ℝ, deriv (Γ₁ t) (φ + Real.pi / 2) = J (deriv (Γ₁ t) φ) := by
        intro φ
        have hshift_d : HasDerivAt (fun s => s + Real.pi / 2) 1 φ :=
          (hasDerivAt_id' φ).add_const (Real.pi / 2)
        have hd_lhs : HasDerivAt (fun s => Γ₁ t (s + Real.pi / 2))
            (deriv (Γ₁ t) (φ + Real.pi / 2)) φ := by
          have hg_at := (hDiff (φ + Real.pi / 2)).hasDerivAt
          exact (hg_at.scomp φ hshift_d).congr_deriv (one_smul ℝ _)
        have hd_rhs : HasDerivAt (fun s => c₀ + J (Γ₁ t s - c₀))
            (J (deriv (Γ₁ t) φ)) φ := by
          simpa using (J.hasFDerivAt.comp_hasDerivAt φ
            ((hDiff φ).hasDerivAt.sub_const c₀)).const_add c₀
        have hfun_eq : (fun s => Γ₁ t (s + Real.pi / 2)) = fun s => c₀ + J (Γ₁ t s - c₀) := by
          funext s; exact eq_add_of_sub_eq' (hΓ₁_J t s)
        rw [hfun_eq] at hd_lhs
        exact hd_lhs.unique hd_rhs
      have hDeriv_I0 : ∀ θ₀ ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4), deriv (Γ₁ t) θ₀ ≠ 0 := by
        intro θ₀ hθ₀ hzero
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        by_cases hgt : -Real.pi / 4 < θ₀
        · let L02 : R3 →L[ℝ] ℝ := inscribedProjR3 0 + inscribedProjR3 2
          let g : ℝ → ℝ := fun φ => L02 (Γ₁ t φ - c₀)
          let g_mod : ℝ → ℝ := fun φ =>
            (1 - t) * ((Real.sqrt 2 / 4) * Real.sin φ) + t * (φ / Real.pi)
          have h_ev : g =ᶠ[nhds θ₀] g_mod := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hθ₀.2⟩] with φ hφ
            exact (hI0_props t ht φ ⟨le_of_lt hφ.1, hφ.2⟩).2.2.2.2.2
          have hg_deriv0 : HasDerivAt g (L02 (deriv (Γ₁ t) θ₀)) θ₀ :=
            L02.hasFDerivAt.comp_hasDerivAt θ₀ ((hDiff θ₀).hasDerivAt.sub_const c₀)
          have hmod_deriv : HasDerivAt g_mod
              ((1 - t) * ((Real.sqrt 2 / 4) * Real.cos θ₀) + t * (1 / Real.pi)) θ₀ := by
            have hd1 : HasDerivAt (fun φ => (1 - t) * ((Real.sqrt 2 / 4) * Real.sin φ))
                ((1 - t) * ((Real.sqrt 2 / 4) * Real.cos θ₀)) θ₀ :=
              ((Real.hasDerivAt_sin θ₀).const_mul (Real.sqrt 2 / 4)).const_mul (1 - t)
            have hd2 : HasDerivAt (fun φ => t * (φ / Real.pi)) (t * (1 / Real.pi)) θ₀ := by
              have hlin : HasDerivAt (fun φ => φ / Real.pi) (1 / Real.pi) θ₀ :=
                ((hasDerivAt_id' θ₀).mul_const (Real.pi)⁻¹).congr_of_eventuallyEq
                  (Filter.Eventually.of_forall fun x => div_eq_mul_inv x Real.pi) |>.congr_deriv
                  (by ring)
              exact hlin.const_mul t
            exact hd1.add hd2
          have h_eq_d : deriv g θ₀ = deriv g_mod θ₀ := h_ev.deriv_eq
          rw [hg_deriv0.deriv, hzero, map_zero, hmod_deriv.deriv] at h_eq_d
          have hcos_pos : 0 < Real.cos θ₀ :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hθ₀.2]⟩
          have hpi_inv : 0 < 1 / Real.pi := by positivity
          have hsq_pos : (0 : ℝ) < Real.sqrt 2 / 4 := by positivity
          by_cases ht1 : t = 1
          · subst ht1; linarith
          · have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht.2 ht1]
            have hpos1 : 0 < (1 - t) * ((Real.sqrt 2 / 4) * Real.cos θ₀) := by positivity
            have hnn2 : 0 ≤ t * (1 / Real.pi) := mul_nonneg ht.1 (le_of_lt hpi_inv)
            linarith
        · have hθ₀_eq : θ₀ = -Real.pi / 4 := le_antisymm (not_lt.mp hgt) hθ₀.1
          subst hθ₀_eq
          let g0 : ℝ → ℝ := fun φ => inscribedProjR3 0 (Γ₁ t φ)
          let g0_mod : ℝ → ℝ := fun φ =>
            (1 - t) * (1 + (1 / 4) * Real.cos (φ - Real.pi / 4)) + t * (5 / 4 + φ / Real.pi)
          have hmem_seam : -Real.pi / 4 ∈
              Set.Ioo (-Real.pi / 2 + Real.pi / 1024) (-Real.pi / 1024) :=
            ⟨by linarith, by linarith⟩
          have hStar_seam : ∀ φ ∈ Set.Ioo (-Real.pi / 2 + Real.pi / 1024) (-Real.pi / 1024),
              (G_sq_star φ) 0 = 5 / 4 + φ / Real.pi := by
            intro φ hφ
            set s := 2 * φ / Real.pi
            have hs_eq : (4 : ℝ) * φ / (2 * Real.pi) = s := by
              simp only [s]; field_simp [Real.pi_ne_zero]; ring
            have hs_lo : -1 + 1 / 512 < s := by
              simp only [s]; rw [lt_div_iff₀ hpi]; linarith [hφ.1]
            have hs_hi : s < -1 / 512 := by
              simp only [s]; rw [div_lt_iff₀ hpi]; linarith [hφ.2]
            by_cases hs_half : -1 / 2 ≤ s
            · have hφ_I0 : φ ∈ Set.Ico (-Real.pi / 4) (Real.pi / 4) := by
                have h1 : -Real.pi / 4 ≤ φ := by
                  have := (le_div_iff₀ hpi).mp hs_half; linarith
                have h2 : φ < Real.pi / 4 := by linarith [hφ.2]
                exact ⟨h1, h2⟩
              have hI0 := congr_arg (fun v : R3 => v 0) (hStar_I0 φ hφ_I0)
              dsimp only at hI0
              have hσ_eq : smoothAbs ε₀ s = -s :=
                hσ_neg_branch s (by dsimp only [ε₀]; linarith)
              have hc0_0 : (G_sq_star φ - c₀) 0 = (G_sq_star φ) 0 - 1 := by simp [c₀, hmk0]
              rw [hc0_0, hmk0] at hI0
              change (G_sq_star φ) 0 - 1 = (1 + s - smoothAbs ε₀ s) / 4 at hI0
              rw [hσ_eq] at hI0
              have hs_half_div : s / 2 = φ / Real.pi := by
                simp only [s]; field_simp [Real.pi_ne_zero]
              linarith
            · have hs_lt : s < -1 / 2 := not_le.mp hs_half
              have hk_m1 : Int.floor (s + 1 / 2) = -1 :=
                Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
              rw [hStarRound φ]
              dsimp only
              rw [hs_eq, hk_m1]
              simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add]
              have hidx3 : ((-1 : ℤ) % 4).toNat = 3 := by decide
              rw [hidx3]
              have hσ_eq : smoothAbs ε₀ (s + 1) = s + 1 :=
                hσ_pos_branch (s + 1) (by dsimp only [ε₀]; linarith)
              rw [hσ_eq]
              dsimp only [starV, meridianSqStarVerts, List.map, q64ToR3]
              simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, s]
              dsimp [BraidClosure.mkR3]
              field_simp [Real.pi_ne_zero]
              ring
          have h_ev : g0 =ᶠ[nhds (-Real.pi / 4)] g0_mod := by
            filter_upwards [isOpen_Ioo.mem_nhds hmem_seam] with φ hφ
            simp only [g0, g0_mod, Γ₁, inscribedProjR3]
            change ((1 - t) • c_merid (φ - Real.pi / 4) + t • G_sq_star φ) 0 = _
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c_merid, hmk0]
            rw [hStar_seam φ hφ]
          have hg0_deriv : HasDerivAt g0 (inscribedProjR3 0 (deriv (Γ₁ t) (-Real.pi / 4)))
              (-Real.pi / 4) :=
            (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt (-Real.pi / 4)
              (hDiff (-Real.pi / 4)).hasDerivAt
          have hmod_deriv : HasDerivAt g0_mod
              ((1 - t) * ((1 / 4) * (-Real.sin (-Real.pi / 4 - Real.pi / 4))) +
                t * (1 / Real.pi)) (-Real.pi / 4) := by
            have hd_cos : HasDerivAt (fun φ => Real.cos (φ - Real.pi / 4))
                (-Real.sin (-Real.pi / 4 - Real.pi / 4)) (-Real.pi / 4) := by
              have hcos_at := Real.hasDerivAt_cos (-Real.pi / 4 - Real.pi / 4)
              have hsub_at : HasDerivAt (fun x : ℝ => x - Real.pi / 4) 1 (-Real.pi / 4) :=
                (hasDerivAt_id' (-Real.pi / 4)).sub_const (Real.pi / 4)
              exact (hcos_at.comp (-Real.pi / 4) hsub_at).congr_deriv (mul_one _)
            have hd1 : HasDerivAt (fun φ => (1 - t) * (1 + (1 / 4) * Real.cos (φ - Real.pi / 4)))
                ((1 - t) * ((1 / 4) * (-Real.sin (-Real.pi / 4 - Real.pi / 4)))) (-Real.pi / 4) :=
              (((hd_cos.const_mul (1 / 4 : ℝ)).const_add (1 : ℝ)).const_mul (1 - t)).congr_deriv
                (by ring)
            have hd2 : HasDerivAt (fun φ => t * (5 / 4 + φ / Real.pi))
                (t * (1 / Real.pi)) (-Real.pi / 4) := by
              have hlin : HasDerivAt (fun φ => 5 / 4 + φ / Real.pi) (1 / Real.pi) (-Real.pi / 4) :=
                ((((hasDerivAt_id' (-Real.pi / 4)).mul_const (Real.pi)⁻¹).const_add
                  (5 / 4 : ℝ)).congr_of_eventuallyEq
                  (Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv])).congr_deriv
                  (by ring)
              exact hlin.const_mul t
            exact hd1.add hd2
          have h_eq_d : deriv g0 (-Real.pi / 4) = deriv g0_mod (-Real.pi / 4) := h_ev.deriv_eq
          rw [hg0_deriv.deriv, hzero, map_zero, hmod_deriv.deriv] at h_eq_d
          have hsin_val : -Real.sin (-Real.pi / 4 - Real.pi / 4) = 1 := by
            have hang : -Real.pi / 4 - Real.pi / 4 = -(Real.pi / 2) := by ring
            rw [hang, Real.sin_neg, neg_neg, Real.sin_pi_div_two]
          rw [hsin_val, mul_one] at h_eq_d
          have hpi_inv : 0 < 1 / Real.pi := by positivity
          by_cases ht1 : t = 1
          · subst ht1; linarith
          · have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht.2 ht1]
            have hnn2 : 0 ≤ t * (1 / Real.pi) := mul_nonneg ht.1 (le_of_lt hpi_inv)
            linarith
      have hstep_d : ∀ (m : ℤ) (φ : ℝ),
          deriv (Γ₁ t) (φ + (m : ℝ) * (Real.pi / 2)) = 0 ↔ deriv (Γ₁ t) φ = 0 := by
        intro m
        induction m using Int.induction_on with
        | zero => intro φ; simp
        | succ k ih =>
            intro φ
            have heq : φ + (((k : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) =
                (φ + ((k : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
            rw [heq, hDeriv_J]
            exact ⟨fun h => ih φ |>.mp (hJ_inj (by rw [h, map_zero])),
                   fun h => by rw [ih φ |>.mpr h, map_zero]⟩
        | pred k ih =>
            intro φ
            have heq : φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2) + Real.pi / 2 =
                φ + ((-(k : ℤ) : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
            have hstep1 := hDeriv_J (φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2))
            rw [heq] at hstep1
            exact ⟨fun h => ih φ |>.mp (by rw [hstep1, h, map_zero]),
                   fun h => hJ_inj (by rw [← hstep1, ih φ |>.mpr h, map_zero])⟩
      intro θ hzero
      let m : ℤ := Int.floor ((θ + Real.pi / 4) / (Real.pi / 2))
      let θ₀ : ℝ := θ - (m : ℝ) * (Real.pi / 2)
      have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
      have hθ₀_lo : -Real.pi / 4 ≤ θ₀ := by
        have hfl := (le_div_iff₀ hpi2).mp (Int.floor_le ((θ + Real.pi / 4) / (Real.pi / 2)))
        simp only [θ₀, m]; linarith
      have hθ₀_hi : θ₀ < Real.pi / 4 := by
        have hfl := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one ((θ + Real.pi / 4) / (Real.pi / 2)))
        simp only [θ₀, m]; linarith
      have hdecomp : θ = θ₀ + (m : ℝ) * (Real.pi / 2) := by simp only [θ₀]; ring
      rw [hdecomp, hstep_d m θ₀] at hzero
      exact hDeriv_I0 θ₀ ⟨hθ₀_lo, hθ₀_hi⟩ hzero
    have hFam₁ : IsSmoothKnotFamily Γ₁ :=
      ⟨hΓ₁_smooth, fun t _ θ => hΓ₁_per t θ, hΓ₁_inj, hΓ₁_imm⟩
    have hΓ₁_0 : Set.range (Γ₁ 0) = Set.range G_init.curve := by
      ext x
      simp only [Set.mem_range, Γ₁, sub_zero, one_smul, zero_smul, add_zero]
      constructor
      · rintro ⟨θ, rfl⟩; exact ⟨θ - Real.pi / 4, rfl⟩
      · rintro ⟨θ, rfl⟩; exact ⟨θ + Real.pi / 4, by simp [G_init]⟩
    have hΓ₁_1 : Set.range (Γ₁ 1) = Set.range (smoothCornerRound meridianSqCWVerts ε₀) := by
      rw [← hStar_range]
      ext x
      simp only [Set.mem_range, Γ₁, sub_self, zero_smul, one_smul, zero_add]
    exact ⟨G_init, Γ₁, fun _ => rfl, hFam₁, hΓ₁_0, hΓ₁_1, hΓ₁_avoid⟩
  obtain ⟨G_init, Γ₁, hG_merid, hFam₁, hΓ₁_0, hΓ₁_1, hΓ₁_avoid⟩ := hPart2
  have hChain : RBGAnnulusChain B_init 0 G_init 0 B_init 0 G₆ 0 := by
    let avoid : Set R3 := rbgTorus3 ∪ Set.range B_init.curve
    have hClosedTorus : IsClosed rbgTorus3 := by
      have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
      have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
      have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
      have hxy : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
        (hc0.pow 2).add (hc1.pow 2)
      unfold rbgTorus3
      exact (isClosed_le continuous_const hxy).inter
        ((isClosed_le hxy continuous_const).inter
          (isClosed_le hc2.abs continuous_const))
    have hRangeB : Set.range B_init.curve = B_init.curve '' Set.Icc 0 (2 * Real.pi) := by
      apply Set.Subset.antisymm
      · rintro y ⟨θ, rfl⟩
        have hper_int : ∀ (m : ℤ) (φ : ℝ),
            B_init.curve (φ + (m : ℝ) * (2 * Real.pi)) = B_init.curve φ := by
          intro m
          induction m using Int.induction_on with
          | zero => intro φ; simp
          | succ k ih =>
              intro φ
              have heq : φ + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
                  (φ + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
              rw [heq, B_init.periodic, ih]
          | pred k ih =>
              intro φ
              have heq : φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
                  φ + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
              rw [← B_init.periodic (φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)), heq, ih]
        let m : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hlo : 0 ≤ θ₀ := by
          have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
          simp only [θ₀, m]; linarith
        have hhi : θ₀ ≤ 2 * Real.pi := by
          have hfl := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          simp only [θ₀, m]; linarith
        refine ⟨θ₀, ⟨hlo, hhi⟩, ?_⟩
        have hdecomp : θ = θ₀ + (m : ℝ) * (2 * Real.pi) := by simp only [θ₀]; ring
        conv_rhs => rw [hdecomp]
        exact (hper_int m θ₀).symm
      · exact Set.image_subset_range _ _
    have hClosedB : IsClosed (Set.range B_init.curve) := by
      rw [hRangeB]
      exact (isCompact_Icc.image B_init.smooth.continuous).isClosed
    have hClosed : IsClosed avoid := hClosedTorus.union hClosedB
    have hΓ₁_av : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ₁ t)) avoid := by
      intro t ht
      obtain ⟨hT, hBall⟩ := hΓ₁_avoid t ht
      have hSub : Set.range (Γ₁ t) ⊆ rbgInitAvoid3 :=
        hBall.trans Set.subset_union_right
      exact Set.disjoint_union_right.mpr ⟨hT, hB_avoid.symm.mono_left hSub⟩
    have hΓ₂_av : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ₂ t)) avoid := by
      intro t ht
      obtain ⟨hT, hCorr⟩ := hΓ₂_avoid t ht
      exact Set.disjoint_union_right.mpr ⟨hT, hB_corr.symm.mono_left hCorr⟩
    obtain ⟨Ψ₁, hFix₁, hImg₁⟩ := hAvoidFamIso avoid hClosed Γ₁ hFam₁ hΓ₁_av
    obtain ⟨Ψ₂, hFix₂, hImg₂⟩ := hAvoidFamIso avoid hClosed Γ₂ hFam₂ hΓ₂_av
    have hFixB : ∀ (Ψ : AmbientIsotopy),
        (∀ t : ℝ, ∀ x ∈ avoid, Ψ.H t x = x) →
        Ψ.H 1 '' Set.range B_init.curve = Set.range B_init.curve := by
      intro Ψ hF
      have hcongr : Set.EqOn (Ψ.H 1) id (Set.range B_init.curve) :=
        fun x hx => hF 1 x (Set.subset_union_right hx)
      rw [Set.image_congr hcongr, Set.image_id]
    have hStep₁ : RBGAnnulusStep B_init 0 G_init 0 B_init 0 G_sq 0 :=
      RBGAnnulusStep.isotopy B_init 0 G_init 0 B_init G_sq Ψ₁
        (fun t _ x hx => hFix₁ t x (Set.subset_union_left hx))
        (hFixB Ψ₁ hFix₁)
        (by rw [← hΓ₁_0, hG_sq_curve, ← hΓ₁_1]; exact hImg₁)
    have hStep₂ : RBGAnnulusStep B_init 0 G_sq 0 B_init 0 G₆ 0 :=
      RBGAnnulusStep.isotopy B_init 0 G_sq 0 B_init G₆ Ψ₂
        (fun t _ x hx => hFix₂ t x (Set.subset_union_left hx))
        (hFixB Ψ₂ hFix₂)
        (by rw [← hΓ₂_0, ← hΓ₂_1]; exact hImg₂)
    exact RBGAnnulusChain.step B_init 0 G_init 0 B_init 0 G_sq 0 B_init 0 G₆ 0 hStep₁
      (RBGAnnulusChain.step B_init 0 G_sq 0 B_init 0 G₆ 0 B_init 0 G₆ 0 hStep₂
        (RBGAnnulusChain.refl B_init 0 G₆ 0))
  exact ⟨G_init, G₆, hG_merid, hG₆_curve, hG₆_rin, hChain⟩


theorem f6b_smoothCornerRound_regularity_and_cell_trichotomy : ∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 16 →
      ContDiff ℝ (⊤ : ℕ∞) (smoothCornerRound V ε) ∧
      (∀ θ : ℝ, smoothCornerRound V ε (θ + 2 * Real.pi) = smoothCornerRound V ε θ) ∧
      f6bpgHasCellTrichotomy V ε (smoothCornerRound V ε) :=
by
  intro V ε hLen hε_pos hε_le
  set n : ℕ := V.length
  have hn_pos : 0 < n := by omega
  have hn_ne : V.length ≠ 0 := by omega
  have hn_int_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
  let N : ℝ := (n : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast hn_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hε_ne : ε ≠ 0 := ne_of_gt hε_pos

  
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymmIcc : ∀ x : ℝ, symmStep x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩
  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith : 1 - x ≤ 0)]
    ring
  have hSymmRefl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    rw [sub_sub_cancel]
    ring
  have hSymmHalf : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hmono : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith)
    linarith

  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    dsimp [ψ]
    exact (contDiff_const.mul (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub
      contDiff_const
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    have hint : HasDerivAt (fun x => intervalIntegral ψ (-1) x MeasureTheory.volume) (ψ w) w :=
      intervalIntegral.integral_hasDerivAt_right
        (hψ_cont.intervalIntegrable (-1) w)
        (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
        hψ_cont.continuousAt
    exact hint.const_add (1 : ℝ)
  have hUnitDiff : Differentiable ℝ smoothAbsUnit := fun w => (hUnitDeriv w).differentiableAt
  have hUnitDerivEq : deriv smoothAbsUnit = ψ := funext fun w => (hUnitDeriv w).deriv
  have hUnitSmooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
    rw [contDiff_infty]
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero]
      exact contDiff_zero.mpr hUnitDiff.continuous
    | succ m _ =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨hUnitDiff, ?_, ?_⟩
      · intro hm
        exact absurd hm (WithTop.coe_ne_top)
      · rw [hUnitDerivEq]
        exact hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)

  
  have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let f_even : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hf_deriv : ∀ w : ℝ, HasDerivAt f_even 0 w := by
      intro w
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1 : ℝ) w := (hasDerivAt_id w).neg
      have hcomp : HasDerivAt (fun x : ℝ => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
        (hUnitDeriv (-w)).comp w hneg
      have hsub : HasDerivAt f_even (ψ (-w) * (-1) - ψ w) w := hcomp.sub (hUnitDeriv w)
      have hzero : ψ (-w) * (-1) - ψ w = 0 := by
        dsimp [ψ]
        have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
        rw [harg, hSymmRefl]
        ring
      rwa [hzero] at hsub
    have hf_diff : Differentiable ℝ f_even := fun w => (hf_deriv w).differentiableAt
    have hf_d0 : ∀ w : ℝ, deriv f_even w = 0 := fun w => (hf_deriv w).deriv
    intro w
    have heq : f_even w = f_even 0 := is_const_of_deriv_eq_zero hf_diff hf_d0 w 0
    dsimp [f_even] at heq
    rw [neg_zero, sub_self] at heq
    exact sub_eq_zero.mp heq
  have hUnitNegOne : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]
  have hUnitOne : smoothAbsUnit 1 = 1 := by
    rw [← hUnitEven 1, hUnitNegOne]
  have hUnitOuterAndLower :
      (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧ (∀ w : ℝ, |w| ≤ smoothAbsUnit w) := by
    let g : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hg_deriv : ∀ w : ℝ, HasDerivAt g (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hUnitDeriv w)
    have hg_diff : Differentiable ℝ g := fun w => (hg_deriv w).differentiableAt
    have hg_mono : Monotone g :=
      monotone_of_hasDerivAt_nonneg hg_deriv (fun w => by
        dsimp [ψ]; linarith [(hSymmIcc ((w + 1) / 2)).2])
    have hg_one : g 1 = 0 := by
      dsimp [g]
      rw [hUnitOne, sub_self]
    have hg_anti : AntitoneOn g (Set.Ici (1 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn (fun x hx => ?_)
      rw [interior_Ici] at hx
      have hx1 : (1 : ℝ) < x := hx
      rw [(hg_deriv x).deriv]
      dsimp [ψ]
      rw [hSymmOne ((x + 1) / 2) (by linarith)]
      norm_num
    have hOut : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      have hle1 : g 1 ≤ g w := hg_mono hw
      have hle2 : g w ≤ g 1 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
      have hgw : g w = 0 := le_antisymm (hle2.trans_eq hg_one) (hg_one.symm.trans_le hle1)
      dsimp [g] at hgw
      linarith
    have hLow : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
      have hle_id : ∀ x : ℝ, x ≤ smoothAbsUnit x := by
        intro x
        rcases le_total x 1 with hx | hx
        · have hgx : g x ≤ g 1 := hg_mono hx
          rw [hg_one] at hgx
          dsimp [g] at hgx
          linarith
        · rw [hOut x hx]
      intro w
      refine abs_le.mpr ⟨?_, hle_id w⟩
      have hnw := hle_id (-w)
      rw [hUnitEven w] at hnw
      linarith
    exact ⟨hOut, hLow⟩
  have hUnitOuter := hUnitOuterAndLower.1
  have hUnitLower := hUnitOuterAndLower.2
  have hUnitUpper : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have hUnitMonoPos : MonotoneOn smoothAbsUnit (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hUnitDiff.continuous.continuousOn
        hUnitDiff.differentiableOn (fun x hx => ?_)
      rw [interior_Ici] at hx
      have hx0 : (0 : ℝ) < x := hx
      rw [(hUnitDeriv x).deriv]
      dsimp [ψ]
      have hhalf := hSymmHalf ((x + 1) / 2) (by linarith)
      linarith
    intro w hw
    have habs_eq : smoothAbsUnit |w| = smoothAbsUnit w := by
      rcases abs_choice w with h | h <;> simp [h, hUnitEven]
    rw [← habs_eq, ← hUnitOne]
    exact hUnitMonoPos (abs_nonneg w) (by norm_num : (0 : ℝ) ≤ 1) hw

  have hAbsVal : ∀ u : ℝ, smoothAbs ε u = ε * smoothAbsUnit (u / ε) := by
    intro u
    unfold smoothAbs
    rw [ite_eq_right (not_le.mpr hε_pos)]
  have hAbsSmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε) := by
    have heq : smoothAbs ε = fun u : ℝ => ε * smoothAbsUnit (u / ε) := funext hAbsVal
    rw [heq]
    exact contDiff_const.mul (hUnitSmooth.comp (contDiff_id.div_const ε))
  have hAbsPos : ∀ u : ℝ, ε ≤ u → smoothAbs ε u = u := by
    intro u hu
    have hdiv : 1 ≤ u / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    rw [hAbsVal u, hUnitOuter (u / ε) hdiv, mul_div_cancel₀ u hε_ne]
  have hAbsNeg : ∀ u : ℝ, u ≤ -ε → smoothAbs ε u = -u := by
    intro u hu
    have hdiv : 1 ≤ -(u / ε) := by
      rw [← neg_div, le_div_iff₀ hε_pos]
      linarith
    rw [hAbsVal u, ← hUnitEven (u / ε), hUnitOuter (-(u / ε)) hdiv]
    calc ε * -(u / ε) = -(ε * (u / ε)) := by ring
      _ = -u := by rw [mul_div_cancel₀ u hε_ne]
  have hAbsLower : ∀ u : ℝ, |u| ≤ smoothAbs ε u := by
    intro u
    rw [hAbsVal u]
    have h := hUnitLower (u / ε)
    rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos] at h
    linarith
  have hAbsUpper : ∀ u : ℝ, |u| ≤ ε → smoothAbs ε u ≤ ε := by
    intro u hu
    rw [hAbsVal u]
    have h1 : |u / ε| ≤ 1 := by
      rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
      linarith
    have h2 := hUnitUpper (u / ε) h1
    nlinarith

  
  let sFn : ℝ → ℝ := fun θ => N * θ / (2 * Real.pi)
  let idxFn : ℤ → ℕ := fun m => (m % (n : ℤ)).toNat
  have hIdxNonneg : ∀ m : ℤ, 0 ≤ m % (n : ℤ) := fun m => Int.emod_nonneg m (by omega)
  have hIdxCast : ∀ m : ℤ, (idxFn m : ℤ) = m % (n : ℤ) :=
    fun m => Int.toNat_of_nonneg (hIdxNonneg m)
  have hIdxLt : ∀ m : ℤ, idxFn m < n := by
    intro m
    have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_int_pos
    have hc := hIdxCast m
    omega
  let vFn : Fin n → R3 := fun j => V[j.val]'j.isLt
  let i_prev : ℤ → Fin n := fun m => ⟨(idxFn m + n - 1) % n, Nat.mod_lt _ hn_pos⟩
  let i_curr : ℤ → Fin n := fun m => ⟨idxFn m % n, Nat.mod_lt _ hn_pos⟩
  let i_next : ℤ → Fin n := fun m => ⟨(idxFn m + 1) % n, Nat.mod_lt _ hn_pos⟩
  have hIdxNat : ∀ i : Fin n, idxFn (i.val : ℤ) = i.val := by
    intro i
    dsimp [idxFn]
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt), Int.toNat_natCast]
  have hCurrNat : ∀ i : Fin n, i_curr (i.val : ℤ) = i := by
    intro i
    ext
    dsimp [i_curr]
    rw [hIdxNat i, Nat.mod_eq_of_lt i.isLt]
  have hNextNat : ∀ i : Fin n, i_next (i.val : ℤ) = ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := by
    intro i
    ext
    dsimp [i_next]
    rw [hIdxNat i]
  have hIdxSucc : ∀ m : ℤ, idxFn (m + 1) = (idxFn m + 1) % n := by
    intro m
    have hmod : (m + 1) % (n : ℤ) = (((idxFn m + 1) % n : ℕ) : ℤ) := by
      calc (m + 1) % (n : ℤ)
          = (m % (n : ℤ) + 1) % (n : ℤ) := (Int.emod_add_emod m (n : ℤ) 1).symm
        _ = ((idxFn m : ℤ) + 1) % (n : ℤ) := by rw [← hIdxCast m]
        _ = ((idxFn m + 1 : ℕ) : ℤ) % (n : ℤ) := by push_cast; rfl
        _ = (((idxFn m + 1) % n : ℕ) : ℤ) := (Int.natCast_emod (idxFn m + 1) n).symm
    dsimp [idxFn]
    rw [hmod, Int.toNat_natCast]
  have hCurrSucc : ∀ m : ℤ, i_curr (m + 1) = i_next m := by
    intro m
    ext
    dsimp [i_curr, i_next]
    rw [hIdxSucc m, Nat.mod_mod]
  have hPrevSucc : ∀ m : ℤ, i_prev (m + 1) = i_curr m := by
    intro m
    ext
    dsimp [i_prev, i_curr]
    rw [hIdxSucc m]
    have hsub : (idxFn m + 1) % n + n - 1 = (idxFn m + 1) % n + (n - 1) := by omega
    have hsum : idxFn m + 1 + (n - 1) = idxFn m + n := by omega
    rw [hsub, Nat.mod_add_mod, hsum, Nat.add_mod_right]
  have hIdxAddN : ∀ m : ℤ, idxFn (m + (n : ℤ)) = idxFn m := by
    intro m
    dsimp [idxFn]
    have heq : m + (n : ℤ) = m + 1 * (n : ℤ) := by ring
    rw [heq, Int.add_mul_emod_self_right]

  let d_in : ℤ → R3 := fun k => vFn (i_curr k) - vFn (i_prev k)
  let d_out : ℤ → R3 := fun k => vFn (i_next k) - vFn (i_curr k)
  let F_k : ℤ → ℝ → R3 := fun k θ =>
    vFn (i_curr k) +
      ((sFn θ - (k : ℝ)) / 2) • (d_in k + d_out k) +
      (smoothAbs ε (sFn θ - (k : ℝ)) / 2) • (d_out k - d_in k)
  have hFk_smooth : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (F_k k) := by
    intro k
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => sFn θ - (k : ℝ)) :=
      ((contDiff_const.mul contDiff_id).div_const (2 * Real.pi)).sub contDiff_const
    exact (contDiff_const.add ((hu_sm.div_const 2).smul contDiff_const)).add
      (((hAbsSmooth.comp hu_sm).div_const 2).smul contDiff_const)
  have hSCR_floor : ∀ θ : ℝ, smoothCornerRound V ε θ = F_k (Int.floor (sFn θ + 1 / 2)) θ := by
    intro θ
    unfold smoothCornerRound
    exact dite_eq_right hn_ne

  have hWide_eq : ∀ (k : ℤ) (θ : ℝ),
      (k : ℝ) - 1 + ε ≤ sFn θ → sFn θ ≤ (k : ℝ) + 1 - ε →
      smoothCornerRound V ε θ = F_k k θ := by
    intro k θ hlo hhi
    set s : ℝ := sFn θ
    set m : ℤ := Int.floor (s + 1 / 2)
    have hm_le : (m : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hm_lt : s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hm_lo_r : ((k - 1 : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hm_hi_r : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    have hm_lo : k - 1 < m + 1 := Int.cast_lt.mp hm_lo_r
    have hm_hi : m < k + 2 := Int.cast_lt.mp hm_hi_r
    have hm_cases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
    rw [hSCR_floor θ]
    change F_k m θ = F_k k θ
    rcases hm_cases with hmk | hmk | hmk
    · rw [hmk] at hm_lt ⊢
      have h_sk : s - (k : ℝ) ≤ -ε := by push_cast at hm_lt; linarith
      have h_sm : ε ≤ s - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
      have h1 : smoothAbs ε (sFn θ - ((k - 1 : ℤ) : ℝ)) = sFn θ - ((k - 1 : ℤ) : ℝ) :=
        hAbsPos _ h_sm
      have h2 : smoothAbs ε (sFn θ - (k : ℝ)) = -(sFn θ - (k : ℝ)) :=
        hAbsNeg _ h_sk
      have hk_eq : (k - 1 : ℤ) + 1 = k := by omega
      have hic : i_next (k - 1) = i_curr k := by rw [← hCurrSucc (k - 1), hk_eq]
      have hip : i_curr (k - 1) = i_prev k := by rw [← hPrevSucc (k - 1), hk_eq]
      dsimp only [F_k, d_in, d_out]
      rw [h1, h2, hic, hip]
      ext j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast
      ring
    · rw [hmk]
    · rw [hmk] at hm_le ⊢
      have h_sk : ε ≤ s - (k : ℝ) := by push_cast at hm_le; linarith
      have h_sm : s - ((k + 1 : ℤ) : ℝ) ≤ -ε := by push_cast; linarith
      have h1 : smoothAbs ε (sFn θ - ((k + 1 : ℤ) : ℝ)) = -(sFn θ - ((k + 1 : ℤ) : ℝ)) :=
        hAbsNeg _ h_sm
      have h2 : smoothAbs ε (sFn θ - (k : ℝ)) = sFn θ - (k : ℝ) :=
        hAbsPos _ h_sk
      have hic : i_curr (k + 1) = i_next k := hCurrSucc k
      have hip : i_prev (k + 1) = i_curr k := hPrevSucc k
      dsimp only [F_k, d_in, d_out]
      rw [h1, h2, hic, hip]
      ext j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast
      ring

  
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothCornerRound V ε) := by
    rw [contDiff_iff_contDiffAt]
    intro θ₀
    let k₀ : ℤ := Int.floor (sFn θ₀ + 1 / 2)
    let U : Set ℝ := {θ : ℝ | (k₀ : ℝ) - 1 + ε < sFn θ ∧ sFn θ < (k₀ : ℝ) + 1 - ε}
    have hs_cont : Continuous sFn := (continuous_const.mul continuous_id).div_const (2 * Real.pi)
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hs_cont).inter (isOpen_lt hs_cont continuous_const)
    have hk₀_le : (k₀ : ℝ) ≤ sFn θ₀ + 1 / 2 := Int.floor_le (sFn θ₀ + 1 / 2)
    have hk₀_lt : sFn θ₀ + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (sFn θ₀ + 1 / 2)
    have hθ₀_mem : θ₀ ∈ U := ⟨by linarith, by linarith⟩
    have hev : smoothCornerRound V ε =ᶠ[nhds θ₀] F_k k₀ :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ₀_mem)
        (fun θ hθ => hWide_eq k₀ θ hθ.1.le hθ.2.le)
    exact (hFk_smooth k₀).contDiffAt.congr_of_eventuallyEq hev

  have hPeriodic : ∀ θ : ℝ, smoothCornerRound V ε (θ + 2 * Real.pi) = smoothCornerRound V ε θ := by
    intro θ
    rw [hSCR_floor (θ + 2 * Real.pi), hSCR_floor θ]
    have hs_add : sFn (θ + 2 * Real.pi) = sFn θ + ((n : ℤ) : ℝ) := by
      dsimp [sFn, N]
      push_cast
      field_simp [h2pi_ne]
    let k : ℤ := Int.floor (sFn θ + 1 / 2)
    have hfl_add : Int.floor (sFn (θ + 2 * Real.pi) + 1 / 2) = k + (n : ℤ) := by
      have harg : sFn (θ + 2 * Real.pi) + 1 / 2 = (sFn θ + 1 / 2) + ((n : ℤ) : ℝ) := by
        rw [hs_add]; ring
      rw [harg, Int.floor_add_intCast]
    have hu_add : sFn (θ + 2 * Real.pi) - ((k + (n : ℤ) : ℤ) : ℝ) = sFn θ - (k : ℝ) := by
      rw [hs_add]; push_cast; ring
    have hip_n : i_prev (k + (n : ℤ)) = i_prev k := by ext; dsimp [i_prev]; rw [hIdxAddN k]
    have hic_n : i_curr (k + (n : ℤ)) = i_curr k := by ext; dsimp [i_curr]; rw [hIdxAddN k]
    have hin_n : i_next (k + (n : ℤ)) = i_next k := by ext; dsimp [i_next]; rw [hIdxAddN k]
    rw [hfl_add]
    dsimp only [F_k, d_in, d_out]
    rw [hu_add, hip_n, hic_n, hin_n]

  
  have hidx_eq : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a = b → V[a]'ha = V[b]'hb := by
    rintro a b ha hb rfl
    rfl
  have hpl_per : ∀ x : ℝ, plCurve V (x + N) = plCurve V x := by
    intro x
    unfold plCurve
    rw [dite_eq_right hn_ne, dite_eq_right hn_ne]
    have hdiv : (x + N) / N = x / N + 1 := by field_simp [hN_ne]
    have hs_eq : (x + N) - N * (Int.floor ((x + N) / N) : ℝ) =
        x - N * (Int.floor (x / N) : ℝ) := by
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    dsimp only
    change (let s := (x + N) - N * (Int.floor ((x + N) / N) : ℝ);
      let k := (Int.floor s).toNat;
      let α := s - (k : ℝ);
      (1 - α) • V[k % n]'(Nat.mod_lt _ hn_pos) +
        α • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) =
      (let s := x - N * (Int.floor (x / N) : ℝ);
      let k := (Int.floor s).toNat;
      let α := s - (k : ℝ);
      (1 - α) • V[k % n]'(Nat.mod_lt _ hn_pos) +
        α • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos))
    rw [hs_eq]
  have hpl_seg : ∀ (r : Fin n) (α : ℝ), 0 ≤ α → α < 1 →
      plCurve V ((r.val : ℝ) + α) =
        (1 - α) • V[r.val]'r.isLt + α • V[(r.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro r α hα0 hα1
    unfold plCurve
    rw [dite_eq_right hn_ne]
    have hr_le : (r.val : ℝ) + 1 ≤ N := by
      dsimp [N]
      exact_mod_cast (Nat.succ_le_of_lt r.isLt)
    have ht0 : 0 ≤ (r.val : ℝ) + α := by positivity
    have htN : (r.val : ℝ) + α < N := by linarith
    have hfl_div : Int.floor (((r.val : ℝ) + α) / N) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_zero]
        exact div_nonneg ht0 hN_pos.le
      · rw [Int.cast_zero, zero_add, div_lt_one hN_pos]
        exact htN
    have hs_eq : ((r.val : ℝ) + α) - N * (Int.floor (((r.val : ℝ) + α) / N) : ℝ) =
        (r.val : ℝ) + α := by
      rw [hfl_div, Int.cast_zero, mul_zero, sub_zero]
    have hfl_s : Int.floor ((r.val : ℝ) + α) = (r.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    change (let s := ((r.val : ℝ) + α) - N * (Int.floor (((r.val : ℝ) + α) / N) : ℝ);
      let k := (Int.floor s).toNat;
      let α' := s - (k : ℝ);
      (1 - α') • V[k % n]'(Nat.mod_lt _ hn_pos) +
        α' • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) = _
    rw [hs_eq]
    dsimp only
    rw [hfl_s, Int.toNat_natCast, add_sub_cancel_left]
    rw [hidx_eq _ _ (Nat.mod_eq_of_lt r.isLt)]
  have hpl_plus : ∀ r : Fin n,
      plCurve V ((r.val : ℝ) + ε) =
        (1 - ε) • V[r.val]'r.isLt + ε • V[(r.val + 1) % n]'(Nat.mod_lt _ hn_pos) :=
    fun r => hpl_seg r ε hε_pos.le (by linarith)
  have hpl_minus : ∀ r : Fin n,
      plCurve V ((r.val : ℝ) - ε) =
        ε • V[(r.val + n - 1) % n]'(Nat.mod_lt _ hn_pos) + (1 - ε) • V[r.val]'r.isLt := by
    intro r
    let prev : Fin n := ⟨(r.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
    have hprev_succ : (prev.val + 1) % n = r.val := by
      dsimp [prev]
      rw [Nat.mod_add_mod]
      have hsum : r.val + n - 1 + 1 = r.val + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hshift : plCurve V ((r.val : ℝ) - ε) = plCurve V ((prev.val : ℝ) + (1 - ε)) := by
      by_cases hr0 : r.val = 0
      · have hprev_val : prev.val = n - 1 := by
          dsimp [prev]
          rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have harg : (r.val : ℝ) - ε + N = (prev.val : ℝ) + (1 - ε) := by
          rw [hr0, hprev_val]
          dsimp [N]
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          push_cast
          ring
        rw [← hpl_per ((r.val : ℝ) - ε), harg]
      · have hprev_val : prev.val = r.val - 1 := by
          dsimp [prev]
          have hsum : r.val + n - 1 = (r.val - 1) + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val - 1 < n)]
        have harg : (r.val : ℝ) - ε = (prev.val : ℝ) + (1 - ε) := by
          rw [hprev_val, Nat.cast_sub (by omega : 1 ≤ r.val)]
          push_cast
          ring
        rw [harg]
    rw [hshift, hpl_seg prev (1 - ε) (by linarith) (by linarith)]
    have hsub1 : (1 : ℝ) - (1 - ε) = ε := by ring
    rw [hsub1, hidx_eq _ _ hprev_succ]

  
  have hFk_corner : ∀ (k : ℤ) (θ : ℝ),
      |sFn θ - (k : ℝ)| ≤ ε → F_k k θ ∈ cornerTri V ε (i_curr k) := by
    intro k θ hu_abs
    let r : Fin n := i_curr k
    let u : ℝ := sFn θ - (k : ℝ)
    let σ : ℝ := smoothAbs ε u
    have hr_val : r.val = idxFn k := by
      dsimp [r, i_curr]
      exact Nat.mod_eq_of_lt (hIdxLt k)
    have h_abs_le : |u| ≤ σ := hAbsLower u
    have hσ_le : σ ≤ ε := hAbsUpper u hu_abs
    have hu_bounds : -σ ≤ u ∧ u ≤ σ := abs_le.mp h_abs_le
    let w : Fin 3 → ℝ := ![(σ - u) / (2 * ε), 1 - σ / ε, (σ + u) / (2 * ε)]
    let z : Fin 3 → R3 := ![plCurve V ((r.val : ℝ) - ε), V[r.val]'r.isLt, plCurve V ((r.val : ℝ) + ε)]
    unfold cornerTri
    refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
    · intro j
      fin_cases j
      · exact div_nonneg (by linarith [hu_bounds.2]) (by positivity)
      · have hdiv_le : σ / ε ≤ 1 := (div_le_one hε_pos).mpr hσ_le
        dsimp [w]
        linarith
      · exact div_nonneg (by linarith [hu_bounds.1]) (by positivity)
    · rw [Fin.sum_univ_three]
      dsimp [w]
      field_simp [hε_ne]
      ring
    · intro j
      fin_cases j <;> simp [z, r]
    · rw [Fin.sum_univ_three]
      dsimp only [w, z]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      rw [hpl_minus r, hpl_plus r]
      have hprev_v : V[(r.val + n - 1) % n]'(Nat.mod_lt _ hn_pos) = vFn (i_prev k) := by
        dsimp [vFn, i_prev]
        exact hidx_eq _ _ (by rw [hr_val])
      have hcurr_v : V[r.val]'r.isLt = vFn (i_curr k) := rfl
      have hnext_v : V[(r.val + 1) % n]'(Nat.mod_lt _ hn_pos) = vFn (i_next k) := by
        dsimp [vFn, i_next]
        exact hidx_eq _ _ (by rw [hr_val])
      rw [hprev_v, hcurr_v, hnext_v]
      dsimp only [F_k, d_in, d_out]
      change ((σ - u) / (2 * ε)) • (ε • vFn (i_prev k) + (1 - ε) • vFn (i_curr k)) +
        (1 - σ / ε) • vFn (i_curr k) +
        ((σ + u) / (2 * ε)) • ((1 - ε) • vFn (i_curr k) + ε • vFn (i_next k)) =
        vFn (i_curr k) + (u / 2) • (vFn (i_curr k) - vFn (i_prev k) + (vFn (i_next k) - vFn (i_curr k))) +
        (σ / 2) • (vFn (i_next k) - vFn (i_curr k) - (vFn (i_curr k) - vFn (i_prev k)))
      ext j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hε_ne]
      ring

  
  have hCellTri : f6bpgHasCellTrichotomy V ε (smoothCornerRound V ε) := by
    intro i
    dsimp only
    set p₁ : R3 := V[i.val]'i.isLt
    set p₂ : R3 := V[(i.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    set d : R3 := p₂ - p₁
    refine ⟨?_, ?_, ?_⟩
    · 
      let L_i : ℝ → R3 := fun θ' => p₁ + (N * θ' / (2 * Real.pi) - (i.val : ℝ)) • d
      let J_i : Set ℝ :=
        {θ' : ℝ | ((i.val : ℝ) + ε) * (2 * Real.pi) / N < θ' ∧
                  θ' < ((i.val : ℝ) + 1 - ε) * (2 * Real.pi) / N}
      have hJi_open : IsOpen J_i :=
        (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)
      have hJi_aff : ∀ θ' ∈ J_i, smoothCornerRound V ε θ' = L_i θ' := by
        intro θ' hθ'
        have hs1 : (i.val : ℝ) + ε < sFn θ' := by
          have h1 : ((i.val : ℝ) + ε) * (2 * Real.pi) < θ' * N := (div_lt_iff₀ hN_pos).mp hθ'.1
          dsimp [sFn]
          rw [lt_div_iff₀ h2pi_pos]
          linarith
        have hs2 : sFn θ' < (i.val : ℝ) + 1 - ε := by
          have h2 : θ' * N < ((i.val : ℝ) + 1 - ε) * (2 * Real.pi) := (lt_div_iff₀ hN_pos).mp hθ'.2
          dsimp [sFn]
          rw [div_lt_iff₀ h2pi_pos]
          linarith
        have hw1 : ((i.val : ℤ) : ℝ) - 1 + ε ≤ sFn θ' := by push_cast; linarith
        have hw2 : sFn θ' ≤ ((i.val : ℤ) : ℝ) + 1 - ε := by push_cast; linarith
        rw [hWide_eq (i.val : ℤ) θ' hw1 hw2]
        have hu_pos : ε ≤ sFn θ' - ((i.val : ℤ) : ℝ) := by push_cast; linarith
        have habs_eq : smoothAbs ε (sFn θ' - ((i.val : ℤ) : ℝ)) = sFn θ' - ((i.val : ℤ) : ℝ) :=
          hAbsPos _ hu_pos
        have hp1_eq : vFn (i_curr (i.val : ℤ)) = p₁ := by
          rw [hCurrNat i]
        have hp2_eq : vFn (i_next (i.val : ℤ)) = p₂ := by
          rw [hNextNat i]
        dsimp only [F_k, d_in, d_out, L_i, d]
        rw [habs_eq, hp1_eq, hp2_eq]
        push_cast
        ext j
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      intro θ hθ1 hθ2
      have hθ_mem : θ ∈ J_i := ⟨hθ1, hθ2⟩
      have hval : smoothCornerRound V ε θ = L_i θ := hJi_aff θ hθ_mem
      have hderiv : deriv (smoothCornerRound V ε) θ = (N / (2 * Real.pi)) • d := by
        have hsc_d : HasDerivAt (fun θ' : ℝ => N * θ' / (2 * Real.pi) - (i.val : ℝ))
            (N / (2 * Real.pi)) θ := by
          have hd0 := (((hasDerivAt_id θ).const_mul N).div_const (2 * Real.pi)).sub_const (i.val : ℝ)
          rwa [mul_one] at hd0
        have hLi_d : HasDerivAt L_i ((N / (2 * Real.pi)) • d) θ :=
          (hsc_d.smul_const d).const_add p₁
        have hev : smoothCornerRound V ε =ᶠ[nhds θ] L_i :=
          Filter.eventuallyEq_of_mem (hJi_open.mem_nhds hθ_mem) hJi_aff
        exact (hLi_d.congr_of_eventuallyEq hev).deriv
      have hseg : smoothCornerRound V ε θ ∈ truncSeg V ε i := by
        rw [hval]
        have hs1 : (i.val : ℝ) + ε < sFn θ := by
          have h1 : ((i.val : ℝ) + ε) * (2 * Real.pi) < θ * N := (div_lt_iff₀ hN_pos).mp hθ1
          dsimp [sFn]; rw [lt_div_iff₀ h2pi_pos]; linarith
        have hs2 : sFn θ < (i.val : ℝ) + 1 - ε := by
          have h2 : θ * N < ((i.val : ℝ) + 1 - ε) * (2 * Real.pi) := (lt_div_iff₀ hN_pos).mp hθ2
          dsimp [sFn]; rw [div_lt_iff₀ h2pi_pos]; linarith
        let α : ℝ := sFn θ - (i.val : ℝ)
        have h1m2e_pos : 0 < 1 - 2 * ε := by linarith
        have h1m2e_ne : 1 - 2 * ε ≠ 0 := ne_of_gt h1m2e_pos
        let τ : ℝ := (α - ε) / (1 - 2 * ε)
        have hτ0 : 0 ≤ τ := div_nonneg (by dsimp [α]; linarith) h1m2e_pos.le
        have hτ1 : τ ≤ 1 := (div_le_one h1m2e_pos).mpr (by dsimp [α]; linarith)
        unfold truncSeg
        rw [segment_eq_image ℝ]
        refine ⟨τ, ⟨hτ0, hτ1⟩, ?_⟩
        have hq1 : plCurve V ((i.val : ℝ) + ε) = (1 - ε) • p₁ + ε • p₂ := hpl_plus i
        have hq2 : plCurve V ((i.val : ℝ) + 1 - ε) = ε • p₁ + (1 - ε) • p₂ := by
          have harg : (i.val : ℝ) + 1 - ε = (i.val : ℝ) + (1 - ε) := by ring
          rw [harg, hpl_seg i (1 - ε) (by linarith) (by linarith)]
          have hsub : (1 : ℝ) - (1 - ε) = ε := by ring
          rw [hsub]
        dsimp only [L_i, d]
        rw [hq1, hq2]
        ext j
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [τ, α, sFn]
        field_simp [h1m2e_ne]
        ring
      exact ⟨hval, hderiv, hseg⟩
    · 
      intro θ hθ1 hθ2
      have hs1 : (i.val : ℝ) ≤ sFn θ := by
        have h1 : 2 * Real.pi * (i.val : ℝ) ≤ θ * N := (div_le_iff₀ hN_pos).mp hθ1
        dsimp [sFn]; rw [le_div_iff₀ h2pi_pos]; linarith
      have hs2 : sFn θ ≤ (i.val : ℝ) + ε := by
        have h2 : θ * N ≤ ((i.val : ℝ) + ε) * (2 * Real.pi) := (le_div_iff₀ hN_pos).mp hθ2
        dsimp [sFn]; rw [div_le_iff₀ h2pi_pos]; linarith
      have hw1 : ((i.val : ℤ) : ℝ) - 1 + ε ≤ sFn θ := by push_cast; linarith
      have hw2 : sFn θ ≤ ((i.val : ℤ) : ℝ) + 1 - ε := by push_cast; linarith
      have habs : |sFn θ - ((i.val : ℤ) : ℝ)| ≤ ε := by
        rw [abs_le]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hmem : F_k (i.val : ℤ) θ ∈ cornerTri V ε (i_curr (i.val : ℤ)) :=
        hFk_corner (i.val : ℤ) θ habs
      rw [hCurrNat i] at hmem
      rw [hWide_eq (i.val : ℤ) θ hw1 hw2]
      exact hmem
    · 
      intro θ hθ1 hθ2
      have hs1 : (i.val : ℝ) + 1 - ε ≤ sFn θ := by
        have h1 : ((i.val : ℝ) + 1 - ε) * (2 * Real.pi) ≤ θ * N := (div_le_iff₀ hN_pos).mp hθ1
        dsimp [sFn]; rw [le_div_iff₀ h2pi_pos]; linarith
      have hs2 : sFn θ ≤ (i.val : ℝ) + 1 := by
        have h2 : θ * N ≤ 2 * Real.pi * ((i.val : ℝ) + 1) := (le_div_iff₀ hN_pos).mp hθ2
        dsimp [sFn]; rw [div_le_iff₀ h2pi_pos]; linarith
      let k : ℤ := (i.val : ℤ) + 1
      have hw1 : (k : ℝ) - 1 + ε ≤ sFn θ := by dsimp [k]; push_cast; linarith
      have hw2 : sFn θ ≤ (k : ℝ) + 1 - ε := by dsimp [k]; push_cast; linarith
      have habs : |sFn θ - (k : ℝ)| ≤ ε := by
        rw [abs_le]
        exact ⟨by dsimp [k]; push_cast; linarith, by dsimp [k]; push_cast; linarith⟩
      have hic_eq : i_curr k = ⟨(i.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
        dsimp [k]
        rw [hCurrSucc (i.val : ℤ), hNextNat i]
      rw [hWide_eq k θ hw1 hw2, ← hic_eq]
      exact hFk_corner k θ habs

  exact ⟨hSmooth, hPeriodic, hCellTri⟩


theorem f6b_vertical_compression_and_far_rect_vanishing : (RBGGaussHomotopyInv →
      ∀ (γ₁ γ₂ : ℝ → R3) (N₁ N₂ : ℕ),
        ContDiff ℝ (⊤ : ℕ∞) γ₁ →
        (∀ s : ℝ, γ₁ (s + 2 * Real.pi) = γ₁ s) →
        ContDiff ℝ (⊤ : ℕ∞) γ₂ →
        (∀ t : ℝ, γ₂ (t + 2 * Real.pi) = γ₂ t) →
        (∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), γ₁ s ≠ γ₂ t) →
        1 ≤ N₁ → 1 ≤ N₂ →
        ∀ η ∈ Set.Ioo (0 : ℝ) 1,
          gaussLinking γ₁ γ₂ =
            ∑ i : Fin N₁, ∑ j : Fin N₂,
              (1 / (4 * Real.pi)) *
                intervalIntegral
                  (fun s =>
                    intervalIntegral
                      (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                      (2 * Real.pi * (j.val : ℝ) / (N₂ : ℝ))
                      (2 * Real.pi * ((j.val : ℝ) + 1) / (N₂ : ℝ))
                      MeasureTheory.volume)
                  (2 * Real.pi * (i.val : ℝ) / (N₁ : ℝ))
                  (2 * Real.pi * ((i.val : ℝ) + 1) / (N₁ : ℝ))
                  MeasureTheory.volume) ∧
    (∀ (γ₁ γ₂ : ℝ → R3) (a₁ b₁ a₂ b₂ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      a₁ ≤ b₁ → a₂ ≤ b₂ →
      (∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, projXY (γ₁ s) ≠ projXY (γ₂ t)) →
      Filter.Tendsto
        (fun η : ℝ =>
          (1 / (4 * Real.pi)) *
            intervalIntegral
              (fun s =>
                intervalIntegral
                  (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                  a₂ b₂ MeasureTheory.volume)
              a₁ b₁ MeasureTheory.volume)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0)) :=
by
  constructor
  · intro hGauss γ₁ γ₂ N₁ N₂ hSm₁ hPer₁ hSm₂ hPer₂ hDisj hN₁ hN₂ η hη
    rcases hη with ⟨hη_pos, hη_lt⟩
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hPer₁' : Function.Periodic γ₁ (2 * Real.pi) := hPer₁
    have hPer₂' : Function.Periodic γ₂ (2 * Real.pi) := hPer₂
    have hDisjAll : ∀ s t : ℝ, γ₁ s ≠ γ₂ t := by
      intro s t heq
      let ms : ℤ := Int.floor (s / (2 * Real.pi))
      let s₀ : ℝ := s - (ms : ℝ) * (2 * Real.pi)
      let mt : ℤ := Int.floor (t / (2 * Real.pi))
      let t₀ : ℝ := t - (mt : ℝ) * (2 * Real.pi)
      have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 : (ms : ℝ) ≤ s / (2 * Real.pi) := Int.floor_le _
        have h2 : s / (2 * Real.pi) < (ms : ℝ) + 1 := Int.lt_floor_add_one _
        have h3 := (le_div_iff₀ h2pi_pos).mp h1
        have h4 := (div_lt_iff₀ h2pi_pos).mp h2
        exact ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
      have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 : (mt : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
        have h2 : t / (2 * Real.pi) < (mt : ℝ) + 1 := Int.lt_floor_add_one _
        have h3 := (le_div_iff₀ h2pi_pos).mp h1
        have h4 := (div_lt_iff₀ h2pi_pos).mp h2
        exact ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
      have hs_eq : γ₁ s = γ₁ s₀ := by
        have hs_dec : s = s₀ + (ms : ℝ) * (2 * Real.pi) := by dsimp [s₀]; ring
        conv_lhs => rw [hs_dec]
        exact hPer₁'.int_mul ms s₀
      have ht_eq : γ₂ t = γ₂ t₀ := by
        have ht_dec : t = t₀ + (mt : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
        conv_lhs => rw [ht_dec]
        exact hPer₂'.int_mul mt t₀
      apply hDisj s₀ hs₀ t₀ ht₀
      rw [← hs_eq, ← ht_eq, heq]
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have he₂_0 : e₂ 0 = 0 := by simp [e₂, BraidClosure.mkR3]
    have he₂_1 : e₂ 1 = 0 := by simp [e₂, BraidClosure.mkR3]
    have he₂_2 : e₂ 2 = 1 := by simp [e₂, BraidClosure.mkR3]
    let L_z : ℝ → (R3 →L[ℝ] R3) := fun c =>
      ContinuousLinearMap.id ℝ R3 + ((c - 1) • inscribedProjR3 2).smulRight e₂
    have hLz_0 : ∀ (c : ℝ) (p : R3), (L_z c p) 0 = p 0 := by
      intro c p
      change p 0 + ((c - 1) * p 2) * (e₂ 0) = p 0
      rw [he₂_0]; ring
    have hLz_1 : ∀ (c : ℝ) (p : R3), (L_z c p) 1 = p 1 := by
      intro c p
      change p 1 + ((c - 1) * p 2) * (e₂ 1) = p 1
      rw [he₂_1]; ring
    have hLz_2 : ∀ (c : ℝ) (p : R3), (L_z c p) 2 = c * p 2 := by
      intro c p
      change p 2 + ((c - 1) * p 2) * (e₂ 2) = c * p 2
      rw [he₂_2]; ring
    have hLz_inj : ∀ (c : ℝ), c ≠ 0 → Function.Injective (L_z c) := by
      intro c hc p q hpq
      have h0 : p 0 = q 0 := by
        have := congr_arg (fun v : R3 => v 0) hpq
        rwa [hLz_0, hLz_0] at this
      have h1 : p 1 = q 1 := by
        have := congr_arg (fun v : R3 => v 1) hpq
        rwa [hLz_1, hLz_1] at this
      have h2 : p 2 = q 2 := by
        have := congr_arg (fun v : R3 => v 2) hpq
        rw [hLz_2, hLz_2] at this
        exact mul_left_cancel₀ hc this
      ext k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    let Γ₁ : ℝ × ℝ → R3 := fun q =>
      γ₁ q.2 + (q.1 * (η - 1) * inscribedProjR3 2 (γ₁ q.2)) • e₂
    let Γ₂ : ℝ × ℝ → R3 := fun q =>
      γ₂ q.2 + (q.1 * (η - 1) * inscribedProjR3 2 (γ₂ q.2)) • e₂
    have hΓ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁ := by
      have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => γ₁ q.2) := hSm₁.comp contDiff_snd
      have hsc : ContDiff ℝ (⊤ : ℕ∞)
          (fun q : ℝ × ℝ => q.1 * (η - 1) * inscribedProjR3 2 (γ₁ q.2)) :=
        (contDiff_fst.mul contDiff_const).mul ((inscribedProjR3 2).contDiff.comp hγ)
      exact hγ.add (hsc.smul contDiff_const)
    have hΓ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂ := by
      have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => γ₂ q.2) := hSm₂.comp contDiff_snd
      have hsc : ContDiff ℝ (⊤ : ℕ∞)
          (fun q : ℝ × ℝ => q.1 * (η - 1) * inscribedProjR3 2 (γ₂ q.2)) :=
        (contDiff_fst.mul contDiff_const).mul ((inscribedProjR3 2).contDiff.comp hγ)
      exact hγ.add (hsc.smul contDiff_const)
    have hΓ₁_per : ∀ u s : ℝ, Γ₁ (u, s + 2 * Real.pi) = Γ₁ (u, s) := by
      intro u s
      dsimp only [Γ₁]
      rw [hPer₁ s]
    have hΓ₂_per : ∀ u t : ℝ, Γ₂ (u, t + 2 * Real.pi) = Γ₂ (u, t) := by
      intro u t
      dsimp only [Γ₂]
      rw [hPer₂ t]
    have hΓ₁_eq_Lz : ∀ u s : ℝ, Γ₁ (u, s) = L_z ((1 - u) + u * η) (γ₁ s) := by
      intro u s
      ext k
      fin_cases k
      · change γ₁ s 0 + (u * (η - 1) * γ₁ s 2) * (e₂ 0) = (L_z ((1 - u) + u * η) (γ₁ s)) 0
        rw [hLz_0, he₂_0]; ring
      · change γ₁ s 1 + (u * (η - 1) * γ₁ s 2) * (e₂ 1) = (L_z ((1 - u) + u * η) (γ₁ s)) 1
        rw [hLz_1, he₂_1]; ring
      · change γ₁ s 2 + (u * (η - 1) * γ₁ s 2) * (e₂ 2) = (L_z ((1 - u) + u * η) (γ₁ s)) 2
        rw [hLz_2, he₂_2]; ring
    have hΓ₂_eq_Lz : ∀ u t : ℝ, Γ₂ (u, t) = L_z ((1 - u) + u * η) (γ₂ t) := by
      intro u t
      ext k
      fin_cases k
      · change γ₂ t 0 + (u * (η - 1) * γ₂ t 2) * (e₂ 0) = (L_z ((1 - u) + u * η) (γ₂ t)) 0
        rw [hLz_0, he₂_0]; ring
      · change γ₂ t 1 + (u * (η - 1) * γ₂ t 2) * (e₂ 1) = (L_z ((1 - u) + u * η) (γ₂ t)) 1
        rw [hLz_1, he₂_1]; ring
      · change γ₂ t 2 + (u * (η - 1) * γ₂ t 2) * (e₂ 2) = (L_z ((1 - u) + u * η) (γ₂ t)) 2
        rw [hLz_2, he₂_2]; ring
    have hΓ_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁ (u, s) ≠ Γ₂ (u, t) := by
      intro u hu s t heq
      rw [hΓ₁_eq_Lz, hΓ₂_eq_Lz] at heq
      have hc_pos : 0 < (1 - u) + u * η := by nlinarith [hu.1, hu.2, hη_pos, hη_lt]
      exact hDisjAll s t (hLz_inj ((1 - u) + u * η) (ne_of_gt hc_pos) heq)
    have hLk_raw := hGauss Γ₁ Γ₂ hΓ₁_sm hΓ₁_per hΓ₂_sm hΓ₂_per hΓ_disj
    have hΓ₁_0 : (fun s => Γ₁ (0, s)) = γ₁ := by
      funext s
      dsimp only [Γ₁]
      simp only [zero_mul, zero_smul, add_zero]
    have hΓ₂_0 : (fun t => Γ₂ (0, t)) = γ₂ := by
      funext t
      dsimp only [Γ₂]
      simp only [zero_mul, zero_smul, add_zero]
    have hΓ₁_1 : (fun s => Γ₁ (1, s)) = L_z η ∘ γ₁ := by
      funext s
      rw [Function.comp_apply, hΓ₁_eq_Lz 1 s, show (1 : ℝ) - 1 + 1 * η = η by ring]
    have hΓ₂_1 : (fun t => Γ₂ (1, t)) = L_z η ∘ γ₂ := by
      funext t
      rw [Function.comp_apply, hΓ₂_eq_Lz 1 t, show (1 : ℝ) - 1 + 1 * η = η by ring]
    have hLk_eq : gaussLinking γ₁ γ₂ = gaussLinking (L_z η ∘ γ₁) (L_z η ∘ γ₂) := by
      have h := hLk_raw.symm
      rwa [hΓ₁_0, hΓ₂_0, hΓ₁_1, hΓ₂_1] at h
    have hDeriv₁ : ∀ s : ℝ, deriv (L_z η ∘ γ₁) s = L_z η (deriv γ₁ s) := by
      intro s
      have hd : DifferentiableAt ℝ γ₁ s := hSm₁.differentiable (by simp) s
      exact ((L_z η).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv
    have hDeriv₂ : ∀ t : ℝ, deriv (L_z η ∘ γ₂) t = L_z η (deriv γ₂ t) := by
      intro t
      have hd : DifferentiableAt ℝ γ₂ t := hSm₂.differentiable (by simp) t
      exact ((L_z η).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    have hNormR3 : ∀ w : R3, ‖w‖ = Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) := by
      intro w
      have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
    have hDetLz : ∀ u v w : R3,
        det3Vec (L_z η u) (L_z η v) (L_z η w) = η * det3Vec u v w := by
      intro u v w
      unfold det3Vec
      simp only [hLz_0, hLz_1, hLz_2]
      ring
    have hKernelEq : ∀ s t : ℝ,
        det3Vec (deriv (L_z η ∘ γ₁) s) (deriv (L_z η ∘ γ₂) t)
            ((L_z η ∘ γ₁) s - (L_z η ∘ γ₂) t) /
          ‖(L_z η ∘ γ₁) s - (L_z η ∘ γ₂) t‖ ^ 3 =
        f6bpgCompressedKernel γ₁ γ₂ η s t := by
      intro s t
      have hsub : (L_z η ∘ γ₁) s - (L_z η ∘ γ₂) t = L_z η (γ₁ s - γ₂ t) :=
        ((L_z η).map_sub (γ₁ s) (γ₂ t)).symm
      rw [hDeriv₁ s, hDeriv₂ t, hsub, hDetLz, hNormR3]
      simp only [hLz_0, hLz_1, hLz_2]
      unfold f6bpgCompressedKernel
      dsimp only
      rw [show (η * (γ₁ s - γ₂ t) 2) ^ 2 = η ^ 2 * ((γ₁ s - γ₂ t) 2) ^ 2 by ring]
    have hGaussComp : gaussLinking γ₁ γ₂ =
        (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun s =>
              intervalIntegral
                (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := by
      have hfun :
          (fun s =>
            intervalIntegral
              (fun t =>
                det3Vec (deriv (L_z η ∘ γ₁) s) (deriv (L_z η ∘ γ₂) t)
                  ((L_z η ∘ γ₁) s - (L_z η ∘ γ₂) t) /
                  ‖(L_z η ∘ γ₁) s - (L_z η ∘ γ₂) t‖ ^ 3)
              0 (2 * Real.pi) MeasureTheory.volume) =
          (fun s =>
            intervalIntegral
              (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              0 (2 * Real.pi) MeasureTheory.volume) := by
        funext s
        congr 1
        funext t
        exact hKernelEq s t
      rw [hLk_eq]
      unfold gaussLinking
      rw [hfun]
    have hContK : Continuous (fun p : ℝ × ℝ => f6bpgCompressedKernel γ₁ γ₂ η p.1 p.2) := by
      have hcoord : ∀ (g : ℝ × ℝ → R3) (k : Fin 3), Continuous g → Continuous (fun p => g p k) :=
        fun g k hg => (inscribedProjR3 k).continuous.comp hg
      have hc_γ₁ : Continuous (fun p : ℝ × ℝ => γ₁ p.1) := hSm₁.continuous.comp continuous_fst
      have hc_γ₂ : Continuous (fun p : ℝ × ℝ => γ₂ p.2) := hSm₂.continuous.comp continuous_snd
      have hc_dγ₁ : Continuous (fun p : ℝ × ℝ => deriv γ₁ p.1) :=
        (hSm₁.continuous_deriv (by simp)).comp continuous_fst
      have hc_dγ₂ : Continuous (fun p : ℝ × ℝ => deriv γ₂ p.2) :=
        (hSm₂.continuous_deriv (by simp)).comp continuous_snd
      have hc_diff : Continuous (fun p : ℝ × ℝ => γ₁ p.1 - γ₂ p.2) := hc_γ₁.sub hc_γ₂
      have hc_det : Continuous (fun p : ℝ × ℝ =>
          det3Vec (deriv γ₁ p.1) (deriv γ₂ p.2) (γ₁ p.1 - γ₂ p.2)) := by
        unfold det3Vec
        exact
          (((hcoord _ 0 hc_dγ₁).mul
              (((hcoord _ 1 hc_dγ₂).mul (hcoord _ 2 hc_diff)).sub
                ((hcoord _ 2 hc_dγ₂).mul (hcoord _ 1 hc_diff)))).sub
            ((hcoord _ 1 hc_dγ₁).mul
              (((hcoord _ 0 hc_dγ₂).mul (hcoord _ 2 hc_diff)).sub
                ((hcoord _ 2 hc_dγ₂).mul (hcoord _ 0 hc_diff))))).add
            ((hcoord _ 2 hc_dγ₁).mul
              (((hcoord _ 0 hc_dγ₂).mul (hcoord _ 1 hc_diff)).sub
                ((hcoord _ 1 hc_dγ₂).mul (hcoord _ 0 hc_diff))))
      have hc_num : Continuous (fun p : ℝ × ℝ =>
          η * det3Vec (deriv γ₁ p.1) (deriv γ₂ p.2) (γ₁ p.1 - γ₂ p.2)) :=
        continuous_const.mul hc_det
      have hc_Q : Continuous (fun p : ℝ × ℝ =>
          ((γ₁ p.1 - γ₂ p.2) 0) ^ 2 + ((γ₁ p.1 - γ₂ p.2) 1) ^ 2 +
            η ^ 2 * ((γ₁ p.1 - γ₂ p.2) 2) ^ 2) :=
        (((hcoord _ 0 hc_diff).pow 2).add ((hcoord _ 1 hc_diff).pow 2)).add
          (continuous_const.mul ((hcoord _ 2 hc_diff).pow 2))
      have hc_den : Continuous (fun p : ℝ × ℝ =>
          (Real.sqrt (((γ₁ p.1 - γ₂ p.2) 0) ^ 2 + ((γ₁ p.1 - γ₂ p.2) 1) ^ 2 +
            η ^ 2 * ((γ₁ p.1 - γ₂ p.2) 2) ^ 2)) ^ 3) :=
        (Real.continuous_sqrt.comp hc_Q).pow 3
      have hden_ne : ∀ p : ℝ × ℝ,
          (Real.sqrt (((γ₁ p.1 - γ₂ p.2) 0) ^ 2 + ((γ₁ p.1 - γ₂ p.2) 1) ^ 2 +
            η ^ 2 * ((γ₁ p.1 - γ₂ p.2) 2) ^ 2)) ^ 3 ≠ 0 := by
        intro p
        let d : R3 := γ₁ p.1 - γ₂ p.2
        have hQ_pos : 0 < (d 0) ^ 2 + (d 1) ^ 2 + η ^ 2 * (d 2) ^ 2 := by
          by_contra hnot
          have hle := not_lt.mp hnot
          have hη2 : 0 < η ^ 2 := pow_pos hη_pos 2
          have hsq0 : 0 ≤ (d 0) ^ 2 := sq_nonneg _
          have hsq1 : 0 ≤ (d 1) ^ 2 := sq_nonneg _
          have hsq2 : 0 ≤ (d 2) ^ 2 := sq_nonneg _
          have hd0_sq : (d 0) ^ 2 = 0 := by nlinarith
          have hd1_sq : (d 1) ^ 2 = 0 := by nlinarith
          have hd2_sq : (d 2) ^ 2 = 0 := by nlinarith
          have hd0 : d 0 = 0 := sq_eq_zero_iff.mp hd0_sq
          have hd1 : d 1 = 0 := sq_eq_zero_iff.mp hd1_sq
          have hd2 : d 2 = 0 := sq_eq_zero_iff.mp hd2_sq
          have hd_zero : d = 0 := by
            ext k
            fin_cases k
            · exact hd0
            · exact hd1
            · exact hd2
          exact hDisjAll p.1 p.2 (sub_eq_zero.mp hd_zero)
        exact ne_of_gt (pow_pos (Real.sqrt_pos.mpr hQ_pos) 3)
      exact hc_num.div hc_den hden_ne
    have hIntInner : ∀ (s y₁ y₂ : ℝ),
        IntervalIntegrable (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
          MeasureTheory.volume y₁ y₂ := by
      intro s y₁ y₂
      exact (hContK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₁ y₂
    have hContOuter : ∀ (y₁ y₂ : ℝ),
        Continuous (fun s =>
          intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
            y₁ y₂ MeasureTheory.volume) := by
      intro y₁ y₂
      have hCu : Continuous (Function.uncurry (f6bpgCompressedKernel γ₁ γ₂ η)) := by
        have heq : Function.uncurry (f6bpgCompressedKernel γ₁ γ₂ η) =
            fun p : ℝ × ℝ => f6bpgCompressedKernel γ₁ γ₂ η p.1 p.2 := by
          funext ⟨_, _⟩; rfl
        rw [heq]
        exact hContK
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := f6bpgCompressedKernel γ₁ γ₂ η) hCu y₁ y₂
    have hIntOuter : ∀ (x₁ x₂ y₁ y₂ : ℝ),
        IntervalIntegrable
          (fun s =>
            intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              y₁ y₂ MeasureTheory.volume)
          MeasureTheory.volume x₁ x₂ :=
      fun x₁ x₂ y₁ y₂ => (hContOuter y₁ y₂).intervalIntegrable x₁ x₂
    let a₁_grid : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (N₁ : ℝ)
    let a₂_grid : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (N₂ : ℝ)
    have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN₂_ne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha₁_0 : a₁_grid 0 = 0 := by dsimp [a₁_grid]; simp
    have ha₁_N : a₁_grid N₁ = 2 * Real.pi := by
      dsimp [a₁_grid]
      exact mul_div_cancel_right₀ (2 * Real.pi) hN₁_ne
    have ha₂_0 : a₂_grid 0 = 0 := by dsimp [a₂_grid]; simp
    have ha₂_N : a₂_grid N₂ = 2 * Real.pi := by
      dsimp [a₂_grid]
      exact mul_div_cancel_right₀ (2 * Real.pi) hN₂_ne
    have ha₁_succ : ∀ k : ℕ, a₁_grid (k + 1) = 2 * Real.pi * ((k : ℝ) + 1) / (N₁ : ℝ) := by
      intro k; dsimp [a₁_grid]; push_cast; rfl
    have ha₂_succ : ∀ k : ℕ, a₂_grid (k + 1) = 2 * Real.pi * ((k : ℝ) + 1) / (N₂ : ℝ) := by
      intro k; dsimp [a₂_grid]; push_cast; rfl
    let innerJ : Fin N₂ → ℝ → ℝ := fun j s =>
      intervalIntegral
        (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
        (2 * Real.pi * (j.val : ℝ) / (N₂ : ℝ))
        (2 * Real.pi * ((j.val : ℝ) + 1) / (N₂ : ℝ))
        MeasureTheory.volume
    have hInnerSplit : ∀ s : ℝ,
        intervalIntegral
          (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
          0 (2 * Real.pi) MeasureTheory.volume =
        ∑ j : Fin N₂, innerJ j s := by
      intro s
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
        (μ := MeasureTheory.volume)
        (a := a₂_grid) (n := N₂)
        (fun k _ => hIntInner s (a₂_grid k) (a₂_grid (k + 1)))
      rw [ha₂_0, ha₂_N] at hadj
      rw [← hadj, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [innerJ]
      rw [ha₂_succ j.val]
    have hOuterSplit : ∀ j : Fin N₂,
        intervalIntegral (innerJ j) 0 (2 * Real.pi) MeasureTheory.volume =
        ∑ i : Fin N₁,
          intervalIntegral (innerJ j)
            (2 * Real.pi * (i.val : ℝ) / (N₁ : ℝ))
            (2 * Real.pi * ((i.val : ℝ) + 1) / (N₁ : ℝ))
            MeasureTheory.volume := by
      intro j
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (f := innerJ j)
        (μ := MeasureTheory.volume)
        (a := a₁_grid) (n := N₁)
        (fun k _ => hIntOuter (a₁_grid k) (a₁_grid (k + 1))
          (2 * Real.pi * (j.val : ℝ) / (N₂ : ℝ))
          (2 * Real.pi * ((j.val : ℝ) + 1) / (N₂ : ℝ)))
      rw [ha₁_0, ha₁_N] at hadj
      rw [← hadj, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ha₁_succ i.val]
    rw [hGaussComp]
    rw [funext hInnerSplit]
    have hExch :
        intervalIntegral (fun s => ∑ j : Fin N₂, innerJ j s)
          0 (2 * Real.pi) MeasureTheory.volume =
        ∑ j : Fin N₂, intervalIntegral (innerJ j) 0 (2 * Real.pi) MeasureTheory.volume :=
      intervalIntegral.integral_finsetSum (fun j _ =>
        hIntOuter 0 (2 * Real.pi)
          (2 * Real.pi * (j.val : ℝ) / (N₂ : ℝ))
          (2 * Real.pi * ((j.val : ℝ) + 1) / (N₂ : ℝ)))
    rw [hExch]
    simp_rw [hOuterSplit]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  · intro γ₁ γ₂ a₁ b₁ a₂ b₂ hSm₁ hSm₂ ha₁ ha₂ hProjDisj
    let R : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hR_ne : R.Nonempty := ⟨(a₁, a₂), ⟨⟨le_rfl, ha₁⟩, ⟨le_rfl, ha₂⟩⟩⟩
    have hcoord : ∀ (g : ℝ × ℝ → R3) (k : Fin 3), Continuous g → Continuous (fun p => g p k) :=
      fun g k hg => (inscribedProjR3 k).continuous.comp hg
    have hc_γ₁ : Continuous (fun p : ℝ × ℝ => γ₁ p.1) := hSm₁.continuous.comp continuous_fst
    have hc_γ₂ : Continuous (fun p : ℝ × ℝ => γ₂ p.2) := hSm₂.continuous.comp continuous_snd
    have hc_dγ₁ : Continuous (fun p : ℝ × ℝ => deriv γ₁ p.1) :=
      (hSm₁.continuous_deriv (by simp)).comp continuous_fst
    have hc_dγ₂ : Continuous (fun p : ℝ × ℝ => deriv γ₂ p.2) :=
      (hSm₂.continuous_deriv (by simp)).comp continuous_snd
    have hc_diff : Continuous (fun p : ℝ × ℝ => γ₁ p.1 - γ₂ p.2) := hc_γ₁.sub hc_γ₂
    let f_xy : ℝ × ℝ → ℝ := fun p =>
      ((γ₁ p.1 - γ₂ p.2) 0) ^ 2 + ((γ₁ p.1 - γ₂ p.2) 1) ^ 2
    have hc_fxy : Continuous f_xy :=
      ((hcoord _ 0 hc_diff).pow 2).add ((hcoord _ 1 hc_diff).pow 2)
    let g_num : ℝ × ℝ → ℝ := fun p =>
      |det3Vec (deriv γ₁ p.1) (deriv γ₂ p.2) (γ₁ p.1 - γ₂ p.2)|
    have hc_det : Continuous (fun p : ℝ × ℝ =>
        det3Vec (deriv γ₁ p.1) (deriv γ₂ p.2) (γ₁ p.1 - γ₂ p.2)) := by
      unfold det3Vec
      exact
        (((hcoord _ 0 hc_dγ₁).mul
            (((hcoord _ 1 hc_dγ₂).mul (hcoord _ 2 hc_diff)).sub
              ((hcoord _ 2 hc_dγ₂).mul (hcoord _ 1 hc_diff)))).sub
          ((hcoord _ 1 hc_dγ₁).mul
            (((hcoord _ 0 hc_dγ₂).mul (hcoord _ 2 hc_diff)).sub
              ((hcoord _ 2 hc_dγ₂).mul (hcoord _ 0 hc_diff))))).add
          ((hcoord _ 2 hc_dγ₁).mul
            (((hcoord _ 0 hc_dγ₂).mul (hcoord _ 1 hc_diff)).sub
              ((hcoord _ 1 hc_dγ₂).mul (hcoord _ 0 hc_diff))))
    have hc_gnum : Continuous g_num := hc_det.abs
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hR_comp.exists_isMinOn hR_ne hc_fxy.continuousOn
    obtain ⟨p₁, _, hp₁_max⟩ := hR_comp.exists_isMaxOn hR_ne hc_gnum.continuousOn
    have hfxy_pos : 0 < f_xy p₀ := by
      by_contra hnot
      have hle := not_lt.mp hnot
      have hsq0 : 0 ≤ ((γ₁ p₀.1 - γ₂ p₀.2) 0) ^ 2 := sq_nonneg _
      have hsq1 : 0 ≤ ((γ₁ p₀.1 - γ₂ p₀.2) 1) ^ 2 := sq_nonneg _
      have hd0_sq : ((γ₁ p₀.1 - γ₂ p₀.2) 0) ^ 2 = 0 := by dsimp [f_xy] at hle; nlinarith
      have hd1_sq : ((γ₁ p₀.1 - γ₂ p₀.2) 1) ^ 2 = 0 := by dsimp [f_xy] at hle; nlinarith
      have hd0 : γ₁ p₀.1 0 - γ₂ p₀.2 0 = 0 := sq_eq_zero_iff.mp hd0_sq
      have hd1 : γ₁ p₀.1 1 - γ₂ p₀.2 1 = 0 := sq_eq_zero_iff.mp hd1_sq
      have heq0 : γ₁ p₀.1 0 = γ₂ p₀.2 0 := sub_eq_zero.mp hd0
      have heq1 : γ₁ p₀.1 1 = γ₂ p₀.2 1 := sub_eq_zero.mp hd1
      exact hProjDisj p₀.1 hp₀_mem.1 p₀.2 hp₀_mem.2 (Prod.ext heq0 heq1)
    let c_xy : ℝ := Real.sqrt (f_xy p₀)
    have hc_xy_pos : 0 < c_xy := Real.sqrt_pos.mpr hfxy_pos
    have hc_xy3_pos : 0 < c_xy ^ 3 := pow_pos hc_xy_pos 3
    let M_num : ℝ := g_num p₁
    have hM_nonneg : 0 ≤ M_num :=
      le_trans (abs_nonneg _) ((isMaxOn_iff.mp hp₁_max) (a₁, a₂) ⟨⟨le_rfl, ha₁⟩, ⟨le_rfl, ha₂⟩⟩)
    have hK_bound : ∀ (η : ℝ), 0 < η → ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂,
        ‖f6bpgCompressedKernel γ₁ γ₂ η s t‖ ≤ η * M_num / c_xy ^ 3 := by
      intro η hη s hs t ht
      have hmem : (s, t) ∈ R := ⟨hs, ht⟩
      have hf_le : f_xy p₀ ≤ f_xy (s, t) := (isMinOn_iff.mp hp₀_min) (s, t) hmem
      have hg_le : g_num (s, t) ≤ M_num := (isMaxOn_iff.mp hp₁_max) (s, t) hmem
      let d : R3 := γ₁ s - γ₂ t
      let Q : ℝ := (d 0) ^ 2 + (d 1) ^ 2 + η ^ 2 * (d 2) ^ 2
      have hf_le_Q : f_xy (s, t) ≤ Q :=
        le_add_of_nonneg_right (mul_nonneg (sq_nonneg η) (sq_nonneg (d 2)))
      have hQ_ge : f_xy p₀ ≤ Q := le_trans hf_le hf_le_Q
      have hQ_pos : 0 < Q := lt_of_lt_of_le hfxy_pos hQ_ge
      have hsqrt_le : c_xy ≤ Real.sqrt Q := Real.sqrt_le_sqrt hQ_ge
      have hpow_le : c_xy ^ 3 ≤ (Real.sqrt Q) ^ 3 :=
        pow_le_pow_left₀ hc_xy_pos.le hsqrt_le 3
      have hden_pos : 0 < (Real.sqrt Q) ^ 3 := pow_pos (Real.sqrt_pos.mpr hQ_pos) 3
      rw [Real.norm_eq_abs]
      unfold f6bpgCompressedKernel
      dsimp only
      change |(η * det3Vec (deriv γ₁ s) (deriv γ₂ t) d) / (Real.sqrt Q) ^ 3| ≤
        η * M_num / c_xy ^ 3
      rw [abs_div, abs_mul, abs_of_pos hη, abs_of_pos hden_pos]
      exact div_le_div₀ (mul_nonneg hη.le hM_nonneg)
        (mul_le_mul_of_nonneg_left hg_le hη.le)
        hc_xy3_pos hpow_le
    have huIoc₁ : Set.uIoc a₁ b₁ ⊆ Set.Icc a₁ b₁ := by
      rw [Set.uIoc_of_le ha₁]
      exact Set.Ioc_subset_Icc_self
    have huIoc₂ : Set.uIoc a₂ b₂ ⊆ Set.Icc a₂ b₂ := by
      rw [Set.uIoc_of_le ha₂]
      exact Set.Ioc_subset_Icc_self
    have hab₁ : 0 ≤ b₁ - a₁ := sub_nonneg.mpr ha₁
    have hab₂ : 0 ≤ b₂ - a₂ := sub_nonneg.mpr ha₂
    let C_rect : ℝ := (1 / (4 * Real.pi)) * ((M_num / c_xy ^ 3) * (b₂ - a₂) * (b₁ - a₁))
    have hC_nonneg : 0 ≤ C_rect :=
      mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (div_nonneg hM_nonneg hc_xy3_pos.le) hab₂) hab₁)
    let F : ℝ → ℝ := fun η =>
      (1 / (4 * Real.pi)) *
        intervalIntegral
          (fun s =>
            intervalIntegral
              (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              a₂ b₂ MeasureTheory.volume)
          a₁ b₁ MeasureTheory.volume
    have hF_bound : ∀ η : ℝ, 0 < η → ‖F η‖ ≤ η * C_rect := by
      intro η hη
      have hInner : ∀ s ∈ Set.uIoc a₁ b₁,
          ‖intervalIntegral
              (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              a₂ b₂ MeasureTheory.volume‖ ≤
            (η * M_num / c_xy ^ 3) * (b₂ - a₂) := by
        intro s hs
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := a₂) (b := b₂) (C := η * M_num / c_xy ^ 3)
          (f := fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
          (fun t ht => hK_bound η hη s (huIoc₁ hs) t (huIoc₂ ht))
        rwa [abs_of_nonneg hab₂] at hb
      have hOuter :
          ‖intervalIntegral
              (fun s =>
                intervalIntegral
                  (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                  a₂ b₂ MeasureTheory.volume)
              a₁ b₁ MeasureTheory.volume‖ ≤
            ((η * M_num / c_xy ^ 3) * (b₂ - a₂)) * (b₁ - a₁) := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := a₁) (b := b₁) (C := (η * M_num / c_xy ^ 3) * (b₂ - a₂))
          (f := fun s =>
            intervalIntegral
              (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              a₂ b₂ MeasureTheory.volume)
          hInner
        rwa [abs_of_nonneg hab₁] at hb
      have h4pi_pos : (0 : ℝ) ≤ 1 / (4 * Real.pi) := by positivity
      have h4pi_norm : ‖(1 / (4 * Real.pi) : ℝ)‖ = 1 / (4 * Real.pi) := by
        rw [Real.norm_eq_abs, abs_of_nonneg h4pi_pos]
      dsimp only [F]
      rw [norm_mul, h4pi_norm]
      have hmul := mul_le_mul_of_nonneg_left hOuter h4pi_pos
      have heq : (1 / (4 * Real.pi)) * (((η * M_num / c_xy ^ 3) * (b₂ - a₂)) * (b₁ - a₁)) =
          η * C_rect := by
        dsimp [C_rect]; ring
      rwa [heq] at hmul
    change Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε_lim hε_lim
    have hC1_pos : 0 < C_rect + 1 := by linarith
    refine ⟨ε_lim / (C_rect + 1), div_pos hε_lim hC1_pos, ?_⟩
    intro η hη_mem hdist
    have hη_pos : 0 < η := hη_mem
    have hη_lt : η < ε_lim / (C_rect + 1) := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hdist
    have hdist_F : dist (F η) 0 = ‖F η‖ := by
      rw [Real.dist_eq, sub_zero, Real.norm_eq_abs]
    rw [hdist_F]
    have h1 : ‖F η‖ ≤ η * C_rect := hF_bound η hη_pos
    have h2 : η * C_rect < η * (C_rect + 1) := by nlinarith
    have h3 : η * (C_rect + 1) < (ε_lim / (C_rect + 1)) * (C_rect + 1) :=
      mul_lt_mul_of_pos_right hη_lt hC1_pos
    have h4 : (ε_lim / (C_rect + 1)) * (C_rect + 1) = ε_lim :=
      div_mul_cancel₀ ε_lim (ne_of_gt hC1_pos)
    linarith


theorem f6b_affine_crossing_box_arctan_limit : ∀ (w₁x w₁y w₁z w₂x w₂y w₂z H₀ δ_u δ_v : ℝ) (σ : ℤ),
      (σ = 1 ∨ σ = -1) →
      0 < δ_u → 0 < δ_v →
      0 < (σ : ℝ) * (w₁x * w₂y - w₁y * w₂x) * H₀ →
      Filter.Tendsto
        (fun η : ℝ =>
          (1 / (4 * Real.pi)) *
            intervalIntegral
              (fun u =>
                intervalIntegral
                  (fun v => f6bpgAffineBoxKernel w₁x w₁y w₁z w₂x w₂y w₂z H₀ η u v)
                  (-δ_v) δ_v MeasureTheory.volume)
              (-δ_u) δ_u MeasureTheory.volume)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((σ : ℝ) / 2)) :=
by
  intro w₁x w₁y w₁z w₂x w₂y w₂z H₀ δ_u δ_v σ hσ hδu hδv hsign
  let F : ℝ → ℝ := fun η =>
    (1 / (4 * Real.pi)) *
      intervalIntegral
        (fun u =>
          intervalIntegral
            (fun v => f6bpgAffineBoxKernel w₁x w₁y w₁z w₂x w₂y w₂z H₀ η u v)
            (-δ_v) δ_v MeasureTheory.volume)
        (-δ_u) δ_u MeasureTheory.volume
  have hσ_sq : (σ : ℝ) * (σ : ℝ) = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  let Δ : ℝ := w₁x * w₂y - w₁y * w₂x
  have hsign_abs : (σ : ℝ) * Δ * H₀ = |Δ| * |H₀| := by
    rcases hσ with rfl | rfl
    · push_cast at hsign ⊢
      have hpos : 0 < Δ * H₀ := by linarith
      calc (1 : ℝ) * Δ * H₀ = Δ * H₀ := by ring
        _ = |Δ * H₀| := (abs_of_pos hpos).symm
        _ = |Δ| * |H₀| := abs_mul Δ H₀
    · push_cast at hsign ⊢
      have hneg : Δ * H₀ < 0 := by linarith
      calc (-1 : ℝ) * Δ * H₀ = -(Δ * H₀) := by ring
        _ = |Δ * H₀| := (abs_of_neg hneg).symm
        _ = |Δ| * |H₀| := abs_mul Δ H₀
  have hprod_pos : 0 < |Δ| * |H₀| := by
    change 0 < (σ : ℝ) * Δ * H₀ at hsign
    linarith
  have hΔ_abs_pos : 0 < |Δ| := by
    by_contra h
    have h0 : |Δ| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg Δ)
    rw [h0, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hH_abs_pos : 0 < |H₀| := by
    by_contra h
    have h0 : |H₀| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg H₀)
    rw [h0, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hΔ_ne : Δ ≠ 0 := abs_pos.mp hΔ_abs_pos
  have hH_ne : H₀ ≠ 0 := abs_pos.mp hH_abs_pos
  have hS2_pos : 0 < w₂x ^ 2 + w₂y ^ 2 := by
    by_contra h
    have hle := not_lt.mp h
    have hx0 : w₂x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w₂x, sq_nonneg w₂y])
    have hy0 : w₂y = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w₂x, sq_nonneg w₂y])
    apply hΔ_ne
    dsimp [Δ]
    rw [hx0, hy0]
    ring
  let W : ℝ := Real.sqrt (w₂x ^ 2 + w₂y ^ 2)
  have hW_pos : 0 < W := Real.sqrt_pos.mpr hS2_pos
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  have hW_sq : W ^ 2 = w₂x ^ 2 + w₂y ^ 2 := Real.sq_sqrt hS2_pos.le
  let c_par : ℝ := (w₁x * w₂x + w₁y * w₂y) / W
  let c_perp : ℝ := |Δ| / W
  have hc_perp_pos : 0 < c_perp := div_pos hΔ_abs_pos hW_pos
  have hWc_perp : W * c_perp = |Δ| := mul_div_cancel₀ |Δ| hW_ne
  have hWc_par : W * c_par = w₁x * w₂x + w₁y * w₂y := mul_div_cancel₀ _ hW_ne
  have hQ0_eq : ∀ u v : ℝ,
      (u * w₁x - v * w₂x) ^ 2 + (u * w₁y - v * w₂y) ^ 2 =
      (W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2 := by
    intro u v
    have h1 : W ^ 2 * ((W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2) =
        W ^ 2 * ((u * w₁x - v * w₂x) ^ 2 + (u * w₁y - v * w₂y) ^ 2) := by
      have hpar : W * (W * v - c_par * u) =
          (w₂x ^ 2 + w₂y ^ 2) * v - (w₁x * w₂x + w₁y * w₂y) * u := by
        calc W * (W * v - c_par * u) = W ^ 2 * v - (W * c_par) * u := by ring
          _ = (w₂x ^ 2 + w₂y ^ 2) * v - (w₁x * w₂x + w₁y * w₂y) * u := by rw [hW_sq, hWc_par]
      have hperp : (W * c_perp) ^ 2 = (w₁x * w₂y - w₁y * w₂x) ^ 2 := by
        rw [hWc_perp, sq_abs]
      calc W ^ 2 * ((W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2)
          = (W * (W * v - c_par * u)) ^ 2 + (W * c_perp) ^ 2 * u ^ 2 := by ring
        _ = ((w₂x ^ 2 + w₂y ^ 2) * v - (w₁x * w₂x + w₁y * w₂y) * u) ^ 2 +
              (w₁x * w₂y - w₁y * w₂x) ^ 2 * u ^ 2 := by rw [hpar, hperp]
        _ = (w₂x ^ 2 + w₂y ^ 2) * ((u * w₁x - v * w₂x) ^ 2 + (u * w₁y - v * w₂y) ^ 2) := by ring
        _ = W ^ 2 * ((u * w₁x - v * w₂x) ^ 2 + (u * w₁y - v * w₂y) ^ 2) := by rw [hW_sq]
    exact (mul_right_inj' (pow_ne_zero 2 hW_ne)).mp h1.symm
  let K_plus : ℝ → ℝ → ℝ → ℝ := fun η u v =>
    (η * |H₀| * W * c_perp) /
      (Real.sqrt ((W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2 +
        η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2)) ^ 3
  have hK_eq : ∀ η u v : ℝ,
      (σ : ℝ) * f6bpgAffineBoxKernel w₁x w₁y w₁z w₂x w₂y w₂z H₀ η u v = K_plus η u v := by
    intro η u v
    unfold f6bpgAffineBoxKernel
    dsimp only [K_plus]
    rw [hQ0_eq u v, mul_div_assoc']
    refine congr_arg (· / _) ?_
    calc (σ : ℝ) * (η * H₀ * (w₁x * w₂y - w₁y * w₂x))
        = η * ((σ : ℝ) * Δ * H₀) := by dsimp [Δ]; ring
      _ = η * (|Δ| * |H₀|) := by rw [hsign_abs]
      _ = η * (W * c_perp * |H₀|) := by rw [hWc_perp]
      _ = η * |H₀| * W * c_perp := by ring
  let rectPlus : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ y₁ y₂ η =>
    (1 / (4 * Real.pi)) *
      intervalIntegral
        (fun u => intervalIntegral (fun v => K_plus η u v) y₁ y₂ MeasureTheory.volume)
        x₁ x₂ MeasureTheory.volume
  have hF_plus_eq : ∀ η : ℝ, (σ : ℝ) * F η = rectPlus (-δ_u) δ_u (-δ_v) δ_v η := by
    intro η
    dsimp only [F, rectPlus]
    have h1 : (σ : ℝ) * ((1 / (4 * Real.pi)) *
        intervalIntegral
          (fun u =>
            intervalIntegral
              (fun v => f6bpgAffineBoxKernel w₁x w₁y w₁z w₂x w₂y w₂z H₀ η u v)
              (-δ_v) δ_v MeasureTheory.volume)
          (-δ_u) δ_u MeasureTheory.volume) =
        (1 / (4 * Real.pi)) * ((σ : ℝ) *
        intervalIntegral
          (fun u =>
            intervalIntegral
              (fun v => f6bpgAffineBoxKernel w₁x w₁y w₁z w₂x w₂y w₂z H₀ η u v)
              (-δ_v) δ_v MeasureTheory.volume)
          (-δ_u) δ_u MeasureTheory.volume) := by ring
    rw [h1, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v _
    exact hK_eq η u v
  have hCont_Kplus : ∀ η : ℝ, 0 < η → Continuous (Function.uncurry (K_plus η)) := by
    intro η hη
    have hQ_cont : Continuous (fun p : ℝ × ℝ =>
        (W * p.2 - c_par * p.1) ^ 2 + c_perp ^ 2 * p.1 ^ 2 +
          η ^ 2 * (H₀ + p.1 * w₁z - p.2 * w₂z) ^ 2) := by
      have h1 : Continuous (fun p : ℝ × ℝ => (W * p.2 - c_par * p.1) ^ 2) :=
        ((continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)).pow 2
      have h2 : Continuous (fun p : ℝ × ℝ => c_perp ^ 2 * p.1 ^ 2) :=
        continuous_const.mul (continuous_fst.pow 2)
      have h3 : Continuous (fun p : ℝ × ℝ => η ^ 2 * (H₀ + p.1 * w₁z - p.2 * w₂z) ^ 2) :=
        continuous_const.mul
          (((continuous_const.add (continuous_fst.mul continuous_const)).sub
            (continuous_snd.mul continuous_const)).pow 2)
      exact (h1.add h2).add h3
    have hQ_pos : ∀ p : ℝ × ℝ,
        0 < (W * p.2 - c_par * p.1) ^ 2 + c_perp ^ 2 * p.1 ^ 2 +
          η ^ 2 * (H₀ + p.1 * w₁z - p.2 * w₂z) ^ 2 := by
      intro p
      by_contra hnot
      have hle := not_lt.mp hnot
      have hs1 : 0 ≤ (W * p.2 - c_par * p.1) ^ 2 := sq_nonneg _
      have hs2 : 0 ≤ c_perp ^ 2 * p.1 ^ 2 := by positivity
      have hs3 : 0 ≤ η ^ 2 * (H₀ + p.1 * w₁z - p.2 * w₂z) ^ 2 := by positivity
      have h_u_sq : c_perp ^ 2 * p.1 ^ 2 = 0 := by linarith
      have hp1 : p.1 = 0 := by
        rcases mul_eq_zero.mp h_u_sq with hc0 | hu0
        · exfalso; exact ne_of_gt (pow_pos hc_perp_pos 2) hc0
        · exact sq_eq_zero_iff.mp hu0
      have h_v_sq : (W * p.2 - c_par * p.1) ^ 2 = 0 := by linarith
      rw [hp1, mul_zero, sub_zero] at h_v_sq
      have hp2 : p.2 = 0 := by
        rcases mul_eq_zero.mp (sq_eq_zero_iff.mp h_v_sq) with hW0 | hv0
        · exfalso; exact hW_ne hW0
        · exact hv0
      have h_z_sq : η ^ 2 * (H₀ + p.1 * w₁z - p.2 * w₂z) ^ 2 = 0 := by linarith
      rw [hp1, hp2, zero_mul, zero_mul, add_zero, sub_zero] at h_z_sq
      have hηH : η ^ 2 * H₀ ^ 2 > 0 := mul_pos (pow_pos hη 2) (sq_pos_of_ne_zero hH_ne)
      linarith
    have heq : Function.uncurry (K_plus η) = fun p : ℝ × ℝ =>
        (η * |H₀| * W * c_perp) /
          (Real.sqrt ((W * p.2 - c_par * p.1) ^ 2 + c_perp ^ 2 * p.1 ^ 2 +
            η ^ 2 * (H₀ + p.1 * w₁z - p.2 * w₂z) ^ 2)) ^ 3 := by
      funext ⟨_, _⟩; rfl
    rw [heq]
    exact continuous_const.div ((Real.continuous_sqrt.comp hQ_cont).pow 3)
      (fun p => ne_of_gt (pow_pos (Real.sqrt_pos.mpr (hQ_pos p)) 3))
  have hIntInner_plus : ∀ η : ℝ, 0 < η → ∀ u y₁ y₂ : ℝ,
      IntervalIntegrable (fun v => K_plus η u v) MeasureTheory.volume y₁ y₂ := by
    intro η hη u y₁ y₂
    exact ((hCont_Kplus η hη).comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₁ y₂
  have hIntOuter_plus : ∀ η : ℝ, 0 < η → ∀ x₁ x₂ y₁ y₂ : ℝ,
      IntervalIntegrable
        (fun u => intervalIntegral (fun v => K_plus η u v) y₁ y₂ MeasureTheory.volume)
        MeasureTheory.volume x₁ x₂ := by
    intro η hη x₁ x₂ y₁ y₂
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := K_plus η) (hCont_Kplus η hη) y₁ y₂).intervalIntegrable x₁ x₂
  let K_const : ℝ → ℝ → ℝ → ℝ := fun h u v =>
    (h * W * c_perp) /
      (Real.sqrt ((W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2 + h ^ 2)) ^ 3
  have hCont_Kconst : ∀ h : ℝ, 0 < h → Continuous (Function.uncurry (K_const h)) := by
    intro h hh
    have hQ_cont : Continuous (fun p : ℝ × ℝ =>
        (W * p.2 - c_par * p.1) ^ 2 + c_perp ^ 2 * p.1 ^ 2 + h ^ 2) :=
      ((((continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)).pow 2).add
        (continuous_const.mul (continuous_fst.pow 2))).add continuous_const
    have heq : Function.uncurry (K_const h) = fun p : ℝ × ℝ =>
        (h * W * c_perp) /
          (Real.sqrt ((W * p.2 - c_par * p.1) ^ 2 + c_perp ^ 2 * p.1 ^ 2 + h ^ 2)) ^ 3 := by
      funext ⟨_, _⟩; rfl
    rw [heq]
    refine continuous_const.div ((Real.continuous_sqrt.comp hQ_cont).pow 3) (fun p => ne_of_gt ?_)
    exact pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
  have hIntInner_const : ∀ h : ℝ, 0 < h → ∀ u y₁ y₂ : ℝ,
      IntervalIntegrable (fun v => K_const h u v) MeasureTheory.volume y₁ y₂ := by
    intro h hh u y₁ y₂
    exact ((hCont_Kconst h hh).comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₁ y₂
  have hIntOuter_const : ∀ h : ℝ, 0 < h → ∀ x₁ x₂ y₁ y₂ : ℝ,
      IntervalIntegrable
        (fun u => intervalIntegral (fun v => K_const h u v) y₁ y₂ MeasureTheory.volume)
        MeasureTheory.volume x₁ x₂ := by
    intro h hh x₁ x₂ y₁ y₂
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := K_const h) (hCont_Kconst h hh) y₁ y₂).intervalIntegrable x₁ x₂
  
  have hInnerSandwich : ∀ (b R δ : ℝ), 0 < R → 0 < δ → |b| ≤ (1 / 2) * W * δ →
      (W * δ) / (R ^ 2 * Real.sqrt (((1 / 2) * W * δ) ^ 2 + R ^ 2)) ≤
        intervalIntegral (fun v => W / (Real.sqrt ((W * v - b) ^ 2 + R ^ 2)) ^ 3)
          (-δ) δ MeasureTheory.volume ∧
      intervalIntegral (fun v => W / (Real.sqrt ((W * v - b) ^ 2 + R ^ 2)) ^ 3)
          (-δ) δ MeasureTheory.volume ≤ 2 / R ^ 2 := by
    intro b R δ hR hδ hb
    let S : ℝ → ℝ := fun α => Real.sqrt (α ^ 2 + R ^ 2)
    let ϕ : ℝ → ℝ := fun α => α / S α
    have hD_pos : ∀ α : ℝ, 0 < α ^ 2 + R ^ 2 := fun α => by positivity
    have hS_pos : ∀ α : ℝ, 0 < S α := fun α => Real.sqrt_pos.mpr (hD_pos α)
    have hS_ne : ∀ α : ℝ, S α ≠ 0 := fun α => ne_of_gt (hS_pos α)
    have hS_sq : ∀ α : ℝ, (S α) ^ 2 = α ^ 2 + R ^ 2 :=
      fun α => Real.sq_sqrt (hD_pos α).le
    have hderiv_ϕ : ∀ α : ℝ, HasDerivAt ϕ (R ^ 2 / (S α) ^ 3) α := by
      intro α
      have hdD : HasDerivAt (fun x : ℝ => x ^ 2 + R ^ 2) (2 * α) α := by
        simpa using (hasDerivAt_pow 2 α).add_const (R ^ 2)
      have hdS : HasDerivAt S (α / S α) α :=
        (hdD.sqrt (ne_of_gt (hD_pos α))).congr_deriv (by dsimp [S]; field_simp [hS_ne α])
      have hdϕ := (hasDerivAt_id' α).div hdS (hS_ne α)
      refine hdϕ.congr_deriv ?_
      have hsq := hS_sq α
      have hne := hS_ne α
      field_simp [hne]
      rw [hsq]
      ring
    have hderiv_comp : ∀ v : ℝ,
        HasDerivAt (fun v => ϕ (W * v - b) / R ^ 2)
          (W / (Real.sqrt ((W * v - b) ^ 2 + R ^ 2)) ^ 3) v := by
      intro v
      have hlin : HasDerivAt (fun v : ℝ => W * v - b) W v := by
        simpa using ((hasDerivAt_id v).const_mul W).sub_const b
      have hcomp := ((hderiv_ϕ (W * v - b)).div_const (R ^ 2)).comp v hlin
      refine hcomp.congr_deriv ?_
      have hRne : R ^ 2 ≠ 0 := ne_of_gt (pow_pos hR 2)
      have hSne : (S (W * v - b)) ^ 3 ≠ 0 := ne_of_gt (pow_pos (hS_pos (W * v - b)) 3)
      change (R ^ 2 / (S (W * v - b)) ^ 3 / R ^ 2) * W = W / (S (W * v - b)) ^ 3
      field_simp [hRne, hSne]
    have hcont : Continuous (fun v : ℝ => W / (Real.sqrt ((W * v - b) ^ 2 + R ^ 2)) ^ 3) := by
      refine continuous_const.div ?_ (fun v => ne_of_gt (pow_pos (hS_pos (W * v - b)) 3))
      exact (Real.continuous_sqrt.comp
        (((continuous_const.mul continuous_id).sub continuous_const).pow 2 |>.add continuous_const)).pow 3
    have hint_eq :
        intervalIntegral (fun v => W / (Real.sqrt ((W * v - b) ^ 2 + R ^ 2)) ^ 3)
          (-δ) δ MeasureTheory.volume =
        ϕ (W * δ - b) / R ^ 2 - ϕ (W * (-δ) - b) / R ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => hderiv_comp v) (hcont.intervalIntegrable (-δ) δ)
    have hϕ_odd : ∀ α : ℝ, ϕ (-α) = -ϕ α := by
      intro α
      dsimp [ϕ, S]
      rw [neg_sq]
      ring
    have hϕ_le_one : ∀ α : ℝ, ϕ α ≤ 1 := by
      intro α
      dsimp [ϕ]
      rw [div_le_one (hS_pos α)]
      calc α ≤ |α| := le_abs_self α
        _ = Real.sqrt (α ^ 2) := (Real.sqrt_sq_eq_abs α).symm
        _ ≤ S α := Real.sqrt_le_sqrt (by linarith [sq_nonneg R])
    have hmono : Monotone ϕ := by
      apply monotone_of_deriv_nonneg (fun α => (hderiv_ϕ α).differentiableAt)
      intro α
      rw [(hderiv_ϕ α).deriv]
      exact div_nonneg (sq_nonneg R) (pow_nonneg (hS_pos α).le 3)
    rw [hint_eq]
    have hb_bounds := abs_le.mp hb
    constructor
    · have h1 : (1 / 2) * W * δ ≤ W * δ - b := by linarith [hb_bounds.2]
      have h2 : W * (-δ) - b ≤ -((1 / 2) * W * δ) := by linarith [hb_bounds.1]
      have hm1 : ϕ ((1 / 2) * W * δ) ≤ ϕ (W * δ - b) := hmono h1
      have hm2 : ϕ (W * (-δ) - b) ≤ -ϕ ((1 / 2) * W * δ) := by
        calc ϕ (W * (-δ) - b) ≤ ϕ (-((1 / 2) * W * δ)) := hmono h2
          _ = -ϕ ((1 / 2) * W * δ) := hϕ_odd _
      have hnum : 2 * ϕ ((1 / 2) * W * δ) ≤ ϕ (W * δ - b) - ϕ (W * (-δ) - b) := by linarith
      calc (W * δ) / (R ^ 2 * Real.sqrt (((1 / 2) * W * δ) ^ 2 + R ^ 2))
          = (2 * ϕ ((1 / 2) * W * δ)) / R ^ 2 := by dsimp [ϕ, S]; ring
        _ ≤ (ϕ (W * δ - b) - ϕ (W * (-δ) - b)) / R ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg R)
        _ = ϕ (W * δ - b) / R ^ 2 - ϕ (W * (-δ) - b) / R ^ 2 := sub_div _ _ _
    · have hu1 : ϕ (W * δ - b) ≤ 1 := hϕ_le_one _
      have hu2 : -ϕ (W * (-δ) - b) ≤ 1 := by
        have heq : -(W * (-δ) - b) = W * δ + b := by ring
        calc -ϕ (W * (-δ) - b) = ϕ (-(W * (-δ) - b)) := (hϕ_odd _).symm
          _ = ϕ (W * δ + b) := by rw [heq]
          _ ≤ 1 := hϕ_le_one _
      calc ϕ (W * δ - b) / R ^ 2 - ϕ (W * (-δ) - b) / R ^ 2
          = (ϕ (W * δ - b) - ϕ (W * (-δ) - b)) / R ^ 2 := (sub_div _ _ _).symm
        _ ≤ 2 / R ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
  
  have hOuterArctan : ∀ (a δ h : ℝ), 0 < a → 0 < δ → 0 < h →
      ((1 / (4 * Real.pi)) *
        intervalIntegral (fun u => (2 * h * c_perp) / (c_perp ^ 2 * u ^ 2 + h ^ 2))
          (-δ) δ MeasureTheory.volume ≤ 1 / 2) ∧
      ((1 / (4 * Real.pi)) *
        intervalIntegral
          (fun u => (2 * h * c_perp * a) /
            ((c_perp ^ 2 * u ^ 2 + h ^ 2) * Real.sqrt (a ^ 2 + c_perp ^ 2 * u ^ 2 + h ^ 2)))
          (-δ) δ MeasureTheory.volume =
        (1 / Real.pi) *
          (Real.pi / 2 -
            Real.arctan (h * Real.sqrt (a ^ 2 + c_perp ^ 2 * δ ^ 2 + h ^ 2) /
              (a * c_perp * δ)))) := by
    intro a δ h ha hδ hh
    constructor
    · let Ψ₁ : ℝ → ℝ := fun u => 2 * Real.arctan (c_perp * u / h)
      have hdΨ₁ : ∀ u : ℝ,
          HasDerivAt Ψ₁ ((2 * h * c_perp) / (c_perp ^ 2 * u ^ 2 + h ^ 2)) u := by
        intro u
        have hlin : HasDerivAt (fun u : ℝ => c_perp * u / h) (c_perp / h) u := by
          simpa using ((hasDerivAt_id u).const_mul c_perp).div_const h
        have harc := ((Real.hasDerivAt_arctan (c_perp * u / h)).comp u hlin).const_mul 2
        refine harc.congr_deriv ?_
        have hh_ne : h ≠ 0 := ne_of_gt hh
        have hden_ne : c_perp ^ 2 * u ^ 2 + h ^ 2 ≠ 0 := ne_of_gt (by positivity)
        have h1_ne : 1 + (c_perp * u / h) ^ 2 ≠ 0 := ne_of_gt (by positivity)
        field_simp [hh_ne, hden_ne, h1_ne]
        ring
      have hcont₁ : Continuous (fun u : ℝ => (2 * h * c_perp) / (c_perp ^ 2 * u ^ 2 + h ^ 2)) := by
        refine continuous_const.div ?_ (fun u => ne_of_gt (by positivity))
        exact ((continuous_const.mul (continuous_id.pow 2)).add continuous_const)
      have hint₁ :
          intervalIntegral (fun u => (2 * h * c_perp) / (c_perp ^ 2 * u ^ 2 + h ^ 2))
            (-δ) δ MeasureTheory.volume = 4 * Real.arctan (c_perp * δ / h) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun u _ => hdΨ₁ u) (hcont₁.intervalIntegrable (-δ) δ)]
        dsimp [Ψ₁]
        have hneg : c_perp * (-δ) / h = -(c_perp * δ / h) := by ring
        rw [hneg, Real.arctan_neg]
        ring
      rw [hint₁]
      have harc_lt : Real.arctan (c_perp * δ / h) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      calc (1 / (4 * Real.pi)) * (4 * Real.arctan (c_perp * δ / h))
          ≤ (1 / (4 * Real.pi)) * (4 * (Real.pi / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hpi_pos]
    · let S : ℝ → ℝ := fun u => Real.sqrt (a ^ 2 + c_perp ^ 2 * u ^ 2 + h ^ 2)
      let q : ℝ → ℝ := fun u => a * c_perp * u / (h * S u)
      let Ψ₂ : ℝ → ℝ := fun u => 2 * Real.arctan (q u)
      have hM_pos : ∀ u : ℝ, 0 < a ^ 2 + c_perp ^ 2 * u ^ 2 + h ^ 2 := fun u => by positivity
      have hS_pos : ∀ u : ℝ, 0 < S u := fun u => Real.sqrt_pos.mpr (hM_pos u)
      have hS_ne : ∀ u : ℝ, S u ≠ 0 := fun u => ne_of_gt (hS_pos u)
      have hS_sq : ∀ u : ℝ, (S u) ^ 2 = a ^ 2 + c_perp ^ 2 * u ^ 2 + h ^ 2 :=
        fun u => Real.sq_sqrt (hM_pos u).le
      have hdΨ₂ : ∀ u : ℝ,
          HasDerivAt Ψ₂ ((2 * h * c_perp * a) / ((c_perp ^ 2 * u ^ 2 + h ^ 2) * S u)) u := by
        intro u
        have hh_ne : h ≠ 0 := ne_of_gt hh
        have hSne : S u ≠ 0 := hS_ne u
        have hdM : HasDerivAt (fun x : ℝ => a ^ 2 + c_perp ^ 2 * x ^ 2 + h ^ 2)
            (c_perp ^ 2 * (2 * u)) u := by
          have h1 : HasDerivAt (fun x : ℝ => c_perp ^ 2 * x ^ 2) (c_perp ^ 2 * (2 * u)) u := by
            simpa using (hasDerivAt_pow 2 u).const_mul (c_perp ^ 2)
          simpa using (h1.const_add (a ^ 2)).add_const (h ^ 2)
        have hdS : HasDerivAt S (c_perp ^ 2 * u / S u) u :=
          (hdM.sqrt (ne_of_gt (hM_pos u))).congr_deriv (by dsimp [S]; field_simp [hSne])
        have hdhS : HasDerivAt (fun x : ℝ => h * S x) (h * (c_perp ^ 2 * u / S u)) u :=
          hdS.const_mul h
        have hdnum : HasDerivAt (fun x : ℝ => a * c_perp * x) (a * c_perp) u := by
          simpa using (hasDerivAt_id u).const_mul (a * c_perp)
        have hdq_raw := hdnum.div hdhS (ne_of_gt (mul_pos hh (hS_pos u)))
        have hdq : HasDerivAt q (a * c_perp * (a ^ 2 + h ^ 2) / (h * (S u) ^ 3)) u := by
          refine hdq_raw.congr_deriv ?_
          have hsq := hS_sq u
          field_simp [hh_ne, hSne]
          nlinarith [hsq]
        have h1q_eq : 1 + (q u) ^ 2 =
            (a ^ 2 + h ^ 2) * (c_perp ^ 2 * u ^ 2 + h ^ 2) / (h ^ 2 * (S u) ^ 2) := by
          dsimp [q]
          have hsq := hS_sq u
          field_simp [hh_ne, hSne]
          nlinarith [hsq]
        have harc := ((Real.hasDerivAt_arctan (q u)).comp u hdq).const_mul 2
        refine harc.congr_deriv ?_
        rw [h1q_eq]
        have ha_ne : a ^ 2 + h ^ 2 ≠ 0 := ne_of_gt (by positivity)
        have hc_ne : c_perp ^ 2 * u ^ 2 + h ^ 2 ≠ 0 := ne_of_gt (by positivity)
        field_simp [hh_ne, hSne, ha_ne, hc_ne]
      have hcont₂ : Continuous (fun u : ℝ =>
          (2 * h * c_perp * a) / ((c_perp ^ 2 * u ^ 2 + h ^ 2) * S u)) := by
        refine continuous_const.div ?_ (fun u => ne_of_gt (mul_pos (by positivity) (hS_pos u)))
        refine (((continuous_const.mul (continuous_id.pow 2)).add continuous_const)).mul ?_
        exact Real.continuous_sqrt.comp
          (((continuous_const.add (continuous_const.mul (continuous_id.pow 2)))).add continuous_const)
      have hint₂ :
          intervalIntegral
            (fun u => (2 * h * c_perp * a) / ((c_perp ^ 2 * u ^ 2 + h ^ 2) * S u))
            (-δ) δ MeasureTheory.volume = 4 * Real.arctan (q δ) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun u _ => hdΨ₂ u) (hcont₂.intervalIntegrable (-δ) δ)]
        dsimp [Ψ₂, q, S]
        have hneg_sq : (-δ) ^ 2 = δ ^ 2 := neg_sq δ
        rw [hneg_sq]
        have hneg_q : a * c_perp * (-δ) /
            (h * Real.sqrt (a ^ 2 + c_perp ^ 2 * δ ^ 2 + h ^ 2)) =
            -(a * c_perp * δ / (h * Real.sqrt (a ^ 2 + c_perp ^ 2 * δ ^ 2 + h ^ 2))) := by ring
        rw [hneg_q, Real.arctan_neg]
        ring
      change (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun u => (2 * h * c_perp * a) / ((c_perp ^ 2 * u ^ 2 + h ^ 2) * S u))
            (-δ) δ MeasureTheory.volume = _
      rw [hint₂]
      have hq_pos : 0 < q δ := by
        dsimp [q]
        exact div_pos (by positivity) (mul_pos hh (hS_pos δ))
      have hinv : Real.arctan ((q δ)⁻¹) = Real.pi / 2 - Real.arctan (q δ) :=
        Real.arctan_inv_of_pos hq_pos
      have hq_inv : (q δ)⁻¹ = h * S δ / (a * c_perp * δ) := by
        dsimp [q]
        rw [inv_div]
      have harc_eq : Real.arctan (q δ) =
          Real.pi / 2 - Real.arctan (h * S δ / (a * c_perp * δ)) := by
        rw [← hq_inv]
        linarith
      rw [harc_eq]
      dsimp [S]
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi_ne]
  
  have hRectBound : ∀ (x₁ x₂ y₁ y₂ c_min : ℝ),
      x₁ ≤ x₂ → y₁ ≤ y₂ → 0 < c_min →
      (∀ u ∈ Set.Icc x₁ x₂, ∀ v ∈ Set.Icc y₁ y₂,
        c_min ^ 2 ≤ (W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2) →
      ∀ η : ℝ, 0 < η →
        |rectPlus x₁ x₂ y₁ y₂ η| ≤
          η * ((|H₀| * W * c_perp * (x₂ - x₁) * (y₂ - y₁)) / (4 * Real.pi * c_min ^ 3)) := by
    intro x₁ x₂ y₁ y₂ c_min hx hy hc_min hQ0_ge η hη
    let M : ℝ := (η * |H₀| * W * c_perp) / c_min ^ 3
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    have hpt : ∀ u ∈ Set.Icc x₁ x₂, ∀ v ∈ Set.Icc y₁ y₂, |K_plus η u v| ≤ M := by
      intro u hu v hv
      have hQ_ge : c_min ^ 2 ≤ (W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2 +
          η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2 :=
        le_add_of_le_of_nonneg (hQ0_ge u hu v hv) (by positivity)
      have hsqrt_ge : c_min ≤ Real.sqrt ((W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2 +
          η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2) := by
        calc c_min = Real.sqrt (c_min ^ 2) := (Real.sqrt_sq hc_min.le).symm
          _ ≤ _ := Real.sqrt_le_sqrt hQ_ge
      have hpow_ge : c_min ^ 3 ≤ (Real.sqrt ((W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2 +
          η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2)) ^ 3 :=
        pow_le_pow_left₀ hc_min.le hsqrt_ge 3
      have hK_nn : 0 ≤ K_plus η u v := by
        dsimp [K_plus]
        exact div_nonneg (by positivity) (le_trans (by positivity) hpow_ge)
      rw [abs_of_nonneg hK_nn]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hc_min 3) hpow_ge
    have hin_bd : ∀ u ∈ Set.Icc x₁ x₂,
        |intervalIntegral (fun v => K_plus η u v) y₁ y₂ MeasureTheory.volume| ≤
          M * (y₂ - y₁) := by
      intro u hu
      have h1 : ∀ v ∈ Set.uIoc y₁ y₂, ‖K_plus η u v‖ ≤ M := by
        intro v hv
        rw [Set.uIoc_of_le hy] at hv
        rw [Real.norm_eq_abs]
        exact hpt u hu v ⟨hv.1.le, hv.2⟩
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy)] at h2
    have hout_bd :
        |intervalIntegral
          (fun u => intervalIntegral (fun v => K_plus η u v) y₁ y₂ MeasureTheory.volume)
          x₁ x₂ MeasureTheory.volume| ≤ (M * (y₂ - y₁)) * (x₂ - x₁) := by
      have h1 : ∀ u ∈ Set.uIoc x₁ x₂,
          ‖intervalIntegral (fun v => K_plus η u v) y₁ y₂ MeasureTheory.volume‖ ≤
            M * (y₂ - y₁) := by
        intro u hu
        rw [Set.uIoc_of_le hx] at hu
        rw [Real.norm_eq_abs]
        exact hin_bd u ⟨hu.1.le, hu.2⟩
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx)] at h2
    dsimp only [rectPlus]
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (4 * Real.pi) by positivity)]
    calc (1 / (4 * Real.pi)) *
          |intervalIntegral
            (fun u => intervalIntegral (fun v => K_plus η u v) y₁ y₂ MeasureTheory.volume)
            x₁ x₂ MeasureTheory.volume|
        ≤ (1 / (4 * Real.pi)) * ((M * (y₂ - y₁)) * (x₂ - x₁)) :=
          mul_le_mul_of_nonneg_left hout_bd (by positivity)
      _ = η * ((|H₀| * W * c_perp * (x₂ - x₁) * (y₂ - y₁)) / (4 * Real.pi * c_min ^ 3)) := by
          dsimp [M]; ring
  
  have hLimPlus : Filter.Tendsto (fun η => (σ : ℝ) * F η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε_lim hε_lim
    let ε_h : ℝ := min (1 / 4) (ε_lim / 4)
    have hε_h_pos : 0 < ε_h := lt_min (by norm_num) (by linarith)
    have hε_h_le_q : ε_h ≤ 1 / 4 := min_le_left _ _
    have hε_h_le_lim : ε_h ≤ ε_lim / 4 := min_le_right _ _
    let δ'_v : ℝ := min δ_v ((ε_h * |H₀|) / (2 * (|w₂z| + 1)))
    have hδ'_v_pos : 0 < δ'_v :=
      lt_min hδv (div_pos (mul_pos hε_h_pos hH_abs_pos) (by positivity))
    have hδ'_v_le : δ'_v ≤ δ_v := min_le_left _ _
    let δ'_u : ℝ := min δ_u (min ((ε_h * |H₀|) / (2 * (|w₁z| + 1)))
      ((W * δ'_v) / (2 * (|c_par| + 1))))
    have hδ'_u_pos : 0 < δ'_u :=
      lt_min hδu (lt_min (div_pos (mul_pos hε_h_pos hH_abs_pos) (by positivity))
        (div_pos (mul_pos hW_pos hδ'_v_pos) (by positivity)))
    have hδ'_u_le : δ'_u ≤ δ_u := min_le_left _ _
    let a₁ : ℝ := (1 / 2) * W * δ'_v
    have ha₁_pos : 0 < a₁ := by dsimp [a₁]; positivity
    have hslope_bd : δ'_u * |w₁z| + δ'_v * |w₂z| ≤ ε_h * |H₀| := by
      have hv1 : δ'_v ≤ (ε_h * |H₀|) / (2 * (|w₂z| + 1)) := min_le_right _ _
      have hu1 : δ'_u ≤ (ε_h * |H₀|) / (2 * (|w₁z| + 1)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hw₂_pos : 0 < 2 * (|w₂z| + 1) := by positivity
      have hw₁_pos : 0 < 2 * (|w₁z| + 1) := by positivity
      have hv_mul : δ'_v * |w₂z| ≤ (1 / 2) * (ε_h * |H₀|) := by
        calc δ'_v * |w₂z| ≤ δ'_v * (|w₂z| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hδ'_v_pos.le
          _ ≤ ((ε_h * |H₀|) / (2 * (|w₂z| + 1))) * (|w₂z| + 1) :=
              mul_le_mul_of_nonneg_right hv1 (by positivity)
          _ = (1 / 2) * (ε_h * |H₀|) := by field_simp [ne_of_gt (show 0 < |w₂z| + 1 by positivity)]
      have hu_mul : δ'_u * |w₁z| ≤ (1 / 2) * (ε_h * |H₀|) := by
        calc δ'_u * |w₁z| ≤ δ'_u * (|w₁z| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hδ'_u_pos.le
          _ ≤ ((ε_h * |H₀|) / (2 * (|w₁z| + 1))) * (|w₁z| + 1) :=
              mul_le_mul_of_nonneg_right hu1 (by positivity)
          _ = (1 / 2) * (ε_h * |H₀|) := by field_simp [ne_of_gt (show 0 < |w₁z| + 1 by positivity)]
      linarith
    have hpar_bd : |c_par| * δ'_u ≤ a₁ := by
      have hu2 : δ'_u ≤ (W * δ'_v) / (2 * (|c_par| + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      calc |c_par| * δ'_u ≤ (|c_par| + 1) * δ'_u :=
            mul_le_mul_of_nonneg_right (by linarith) hδ'_u_pos.le
        _ ≤ (|c_par| + 1) * ((W * δ'_v) / (2 * (|c_par| + 1))) :=
            mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ = a₁ := by
            dsimp [a₁]
            field_simp [ne_of_gt (show 0 < |c_par| + 1 by positivity)]
    
    let J : ℝ → ℝ := fun h =>
      (1 / (4 * Real.pi)) *
        intervalIntegral
          (fun u => intervalIntegral (fun v => K_const h u v) (-δ'_v) δ'_v MeasureTheory.volume)
          (-δ'_u) δ'_u MeasureTheory.volume
    have hJ_sandwich : ∀ h : ℝ, 0 < h →
        (1 / Real.pi) *
          (Real.pi / 2 -
            Real.arctan (h * Real.sqrt (a₁ ^ 2 + c_perp ^ 2 * δ'_u ^ 2 + h ^ 2) /
              (a₁ * c_perp * δ'_u))) ≤ J h ∧
        J h ≤ 1 / 2 := by
      intro h hh
      let low_u : ℝ → ℝ := fun u =>
        (2 * h * c_perp * a₁) /
          ((c_perp ^ 2 * u ^ 2 + h ^ 2) * Real.sqrt (a₁ ^ 2 + c_perp ^ 2 * u ^ 2 + h ^ 2))
      let up_u : ℝ → ℝ := fun u => (2 * h * c_perp) / (c_perp ^ 2 * u ^ 2 + h ^ 2)
      have hlow_cont : Continuous low_u := by
        refine continuous_const.div ?_ (fun u => ne_of_gt (mul_pos (by positivity)
          (Real.sqrt_pos.mpr (by positivity))))
        exact (((continuous_const.mul (continuous_id.pow 2)).add continuous_const)).mul
          (Real.continuous_sqrt.comp
            (((continuous_const.add (continuous_const.mul (continuous_id.pow 2)))).add continuous_const))
      have hup_cont : Continuous up_u :=
        continuous_const.div (((continuous_const.mul (continuous_id.pow 2)).add continuous_const))
          (fun u => ne_of_gt (by positivity))
      have hin_pt : ∀ u ∈ Set.Icc (-δ'_u) δ'_u,
          low_u u ≤ intervalIntegral (fun v => K_const h u v) (-δ'_v) δ'_v MeasureTheory.volume ∧
          intervalIntegral (fun v => K_const h u v) (-δ'_v) δ'_v MeasureTheory.volume ≤ up_u u := by
        intro u hu
        let R_u : ℝ := Real.sqrt (c_perp ^ 2 * u ^ 2 + h ^ 2)
        have hRu_pos : 0 < R_u := Real.sqrt_pos.mpr (by positivity)
        have hRu_sq : R_u ^ 2 = c_perp ^ 2 * u ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
        have hbu : |c_par * u| ≤ (1 / 2) * W * δ'_v := by
          rw [abs_mul]
          have hu_abs : |u| ≤ δ'_u := abs_le.mpr hu
          calc |c_par| * |u| ≤ |c_par| * δ'_u :=
                mul_le_mul_of_nonneg_left hu_abs (abs_nonneg c_par)
            _ ≤ a₁ := hpar_bd
        have hK_factor : ∀ v : ℝ,
            K_const h u v =
              (h * c_perp) * (W / (Real.sqrt ((W * v - c_par * u) ^ 2 + R_u ^ 2)) ^ 3) := by
          intro v
          dsimp [K_const]
          rw [hRu_sq]
          ring
        simp_rw [hK_factor]
        rw [intervalIntegral.integral_const_mul]
        obtain ⟨hlo_v, hhi_v⟩ := hInnerSandwich (c_par * u) R_u δ'_v hRu_pos hδ'_v_pos hbu
        constructor
        · calc low_u u
              = (h * c_perp) *
                  ((W * δ'_v) / (R_u ^ 2 * Real.sqrt (((1 / 2) * W * δ'_v) ^ 2 + R_u ^ 2))) := by
                  dsimp [low_u, a₁]
                  rw [hRu_sq]
                  ring
            _ ≤ (h * c_perp) *
                  intervalIntegral
                    (fun v => W / (Real.sqrt ((W * v - c_par * u) ^ 2 + R_u ^ 2)) ^ 3)
                    (-δ'_v) δ'_v MeasureTheory.volume :=
                mul_le_mul_of_nonneg_left hlo_v (by positivity)
        · calc (h * c_perp) *
                intervalIntegral
                  (fun v => W / (Real.sqrt ((W * v - c_par * u) ^ 2 + R_u ^ 2)) ^ 3)
                  (-δ'_v) δ'_v MeasureTheory.volume
              ≤ (h * c_perp) * (2 / R_u ^ 2) :=
                mul_le_mul_of_nonneg_left hhi_v (by positivity)
            _ = up_u u := by dsimp [up_u]; rw [hRu_sq]; ring
      obtain ⟨hOutUp, hOutLowEq⟩ := hOuterArctan a₁ δ'_u h ha₁_pos hδ'_u_pos hh
      have hle_u : -δ'_u ≤ δ'_u := by linarith
      constructor
      · rw [← hOutLowEq]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hle_u
            (hlow_cont.intervalIntegrable (-δ'_u) δ'_u)
            (hIntOuter_const h hh (-δ'_u) δ'_u (-δ'_v) δ'_v)
            (fun u hu => (hin_pt u hu).1))
          (by positivity)
      · refine le_trans ?_ hOutUp
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hle_u
            (hIntOuter_const h hh (-δ'_u) δ'_u (-δ'_v) δ'_v)
            (hup_cont.intervalIntegrable (-δ'_u) δ'_u)
            (fun u hu => (hin_pt u hu).2))
          (by positivity)
    
    have hSubHeight : ∀ η : ℝ, 0 < η →
        (1 / (1 + ε_h)) * J (η * (1 + ε_h) * |H₀|) ≤ rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η ∧
        rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η ≤ (1 / (1 - ε_h)) * J (η * (1 - ε_h) * |H₀|) := by
      intro η hη
      let h_lo : ℝ := η * (1 - ε_h) * |H₀|
      let h_hi : ℝ := η * (1 + ε_h) * |H₀|
      have hh_lo_pos : 0 < h_lo := by
        dsimp [h_lo]
        exact mul_pos (mul_pos hη (by linarith)) hH_abs_pos
      have hh_hi_pos : 0 < h_hi := by
        dsimp [h_hi]
        exact mul_pos (mul_pos hη (by linarith)) hH_abs_pos
      have hpt_sub : ∀ u ∈ Set.Icc (-δ'_u) δ'_u, ∀ v ∈ Set.Icc (-δ'_v) δ'_v,
          (1 / (1 + ε_h)) * K_const h_hi u v ≤ K_plus η u v ∧
          K_plus η u v ≤ (1 / (1 - ε_h)) * K_const h_lo u v := by
        intro u hu v hv
        have hu_abs : |u| ≤ δ'_u := abs_le.mpr hu
        have hv_abs : |v| ≤ δ'_v := abs_le.mpr hv
        have hdiff_bd : |u * w₁z - v * w₂z| ≤ ε_h * |H₀| := by
          calc |u * w₁z - v * w₂z| = |u * w₁z + -(v * w₂z)| := by rw [sub_eq_add_neg]
            _ ≤ |u * w₁z| + |-(v * w₂z)| := abs_add_le _ _
            _ = |u| * |w₁z| + |v| * |w₂z| := by rw [abs_neg, abs_mul, abs_mul]
            _ ≤ δ'_u * |w₁z| + δ'_v * |w₂z| :=
                add_le_add (mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hv_abs (abs_nonneg _))
            _ ≤ ε_h * |H₀| := hslope_bd
        have hz_hi : |H₀ + u * w₁z - v * w₂z| ≤ (1 + ε_h) * |H₀| := by
          calc |H₀ + u * w₁z - v * w₂z| = |H₀ + (u * w₁z - v * w₂z)| := by rw [add_sub_assoc]
            _ ≤ |H₀| + |u * w₁z - v * w₂z| := abs_add_le _ _
            _ ≤ |H₀| + ε_h * |H₀| := by linarith
            _ = (1 + ε_h) * |H₀| := by ring
        have hz_lo : (1 - ε_h) * |H₀| ≤ |H₀ + u * w₁z - v * w₂z| := by
          have htri : |H₀| ≤ |H₀ + (u * w₁z - v * w₂z)| + |-(u * w₁z - v * w₂z)| := by
            have heq : H₀ = (H₀ + (u * w₁z - v * w₂z)) + -(u * w₁z - v * w₂z) := by ring
            conv_lhs => rw [heq]
            exact abs_add_le _ _
          rw [abs_neg, show H₀ + (u * w₁z - v * w₂z) = H₀ + u * w₁z - v * w₂z by ring] at htri
          linarith
        have hsq_hi : η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2 ≤ h_hi ^ 2 := by
          have hm : η * |H₀ + u * w₁z - v * w₂z| ≤ h_hi := by
            dsimp [h_hi]
            calc η * |H₀ + u * w₁z - v * w₂z| ≤ η * ((1 + ε_h) * |H₀|) :=
                  mul_le_mul_of_nonneg_left hz_hi hη.le
              _ = η * (1 + ε_h) * |H₀| := by ring
          calc η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2
              = (η * |H₀ + u * w₁z - v * w₂z|) ^ 2 := by rw [mul_pow, sq_abs]
            _ ≤ h_hi ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
        have hsq_lo : h_lo ^ 2 ≤ η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2 := by
          have hm : h_lo ≤ η * |H₀ + u * w₁z - v * w₂z| := by
            dsimp [h_lo]
            calc η * (1 - ε_h) * |H₀| = η * ((1 - ε_h) * |H₀|) := by ring
              _ ≤ η * |H₀ + u * w₁z - v * w₂z| := mul_le_mul_of_nonneg_left hz_lo hη.le
          calc h_lo ^ 2 ≤ (η * |H₀ + u * w₁z - v * w₂z|) ^ 2 :=
                pow_le_pow_left₀ hh_lo_pos.le hm 2
            _ = η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2 := by rw [mul_pow, sq_abs]
        let A : ℝ := (W * v - c_par * u) ^ 2 + c_perp ^ 2 * u ^ 2
        have hA_nn : 0 ≤ A := by dsimp [A]; positivity
        have hden_le_hi :
            (Real.sqrt (A + η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2)) ^ 3 ≤
              (Real.sqrt (A + h_hi ^ 2)) ^ 3 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) 3
        have hden_ge_lo :
            (Real.sqrt (A + h_lo ^ 2)) ^ 3 ≤
              (Real.sqrt (A + η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2)) ^ 3 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) 3
        have hden_eta_pos :
            0 < (Real.sqrt (A + η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2)) ^ 3 :=
          lt_of_lt_of_le (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3) hden_ge_lo
        have hden_lo_pos : 0 < (Real.sqrt (A + h_lo ^ 2)) ^ 3 :=
          pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
        constructor
        · have hnum_hi : (1 / (1 + ε_h)) * (h_hi * W * c_perp) = η * |H₀| * W * c_perp := by
            dsimp [h_hi]
            field_simp [ne_of_gt (show 0 < 1 + ε_h by linarith)]
          calc (1 / (1 + ε_h)) * K_const h_hi u v
              = ((1 / (1 + ε_h)) * (h_hi * W * c_perp)) / (Real.sqrt (A + h_hi ^ 2)) ^ 3 := by
                  change (1 / (1 + ε_h)) * ((h_hi * W * c_perp) / (Real.sqrt (A + h_hi ^ 2)) ^ 3) = _
                  ring
            _ = (η * |H₀| * W * c_perp) / (Real.sqrt (A + h_hi ^ 2)) ^ 3 := by rw [hnum_hi]
            _ ≤ K_plus η u v := by
                  change _ ≤ (η * |H₀| * W * c_perp) /
                    (Real.sqrt (A + η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2)) ^ 3
                  exact div_le_div_of_nonneg_left (by positivity) hden_eta_pos hden_le_hi
        · have hnum_lo : (1 / (1 - ε_h)) * (h_lo * W * c_perp) = η * |H₀| * W * c_perp := by
            dsimp [h_lo]
            field_simp [ne_of_gt (show 0 < 1 - ε_h by linarith)]
          calc K_plus η u v
              ≤ (η * |H₀| * W * c_perp) / (Real.sqrt (A + h_lo ^ 2)) ^ 3 := by
                  change (η * |H₀| * W * c_perp) /
                      (Real.sqrt (A + η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2)) ^ 3 ≤ _
                  exact div_le_div_of_nonneg_left (by positivity) hden_lo_pos hden_ge_lo
            _ = ((1 / (1 - ε_h)) * (h_lo * W * c_perp)) / (Real.sqrt (A + h_lo ^ 2)) ^ 3 := by
                  rw [hnum_lo]
            _ = (1 / (1 - ε_h)) * K_const h_lo u v := by
                  change _ = (1 / (1 - ε_h)) * ((h_lo * W * c_perp) / (Real.sqrt (A + h_lo ^ 2)) ^ 3)
                  ring
      have hle_u : -δ'_u ≤ δ'_u := by linarith
      have hle_v : -δ'_v ≤ δ'_v := by linarith
      constructor
      · dsimp only [J, rectPlus]
        rw [show (1 / (1 + ε_h)) *
              ((1 / (4 * Real.pi)) *
                intervalIntegral
                  (fun u => intervalIntegral (fun v => K_const h_hi u v)
                    (-δ'_v) δ'_v MeasureTheory.volume)
                  (-δ'_u) δ'_u MeasureTheory.volume) =
            (1 / (4 * Real.pi)) *
              ((1 / (1 + ε_h)) *
                intervalIntegral
                  (fun u => intervalIntegral (fun v => K_const h_hi u v)
                    (-δ'_v) δ'_v MeasureTheory.volume)
                  (-δ'_u) δ'_u MeasureTheory.volume) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hle_u
          ((hIntOuter_const h_hi hh_hi_pos (-δ'_u) δ'_u (-δ'_v) δ'_v).const_mul _)
          (hIntOuter_plus η hη (-δ'_u) δ'_u (-δ'_v) δ'_v) ?_
        intro u hu
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hle_v
          ((hIntInner_const h_hi hh_hi_pos u (-δ'_v) δ'_v).const_mul _)
          (hIntInner_plus η hη u (-δ'_v) δ'_v)
          (fun v hv => (hpt_sub u hu v hv).1)
      · dsimp only [J, rectPlus]
        rw [show (1 / (1 - ε_h)) *
              ((1 / (4 * Real.pi)) *
                intervalIntegral
                  (fun u => intervalIntegral (fun v => K_const h_lo u v)
                    (-δ'_v) δ'_v MeasureTheory.volume)
                  (-δ'_u) δ'_u MeasureTheory.volume) =
            (1 / (4 * Real.pi)) *
              ((1 / (1 - ε_h)) *
                intervalIntegral
                  (fun u => intervalIntegral (fun v => K_const h_lo u v)
                    (-δ'_v) δ'_v MeasureTheory.volume)
                  (-δ'_u) δ'_u MeasureTheory.volume) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hle_u
          (hIntOuter_plus η hη (-δ'_u) δ'_u (-δ'_v) δ'_v)
          ((hIntOuter_const h_lo hh_lo_pos (-δ'_u) δ'_u (-δ'_v) δ'_v).const_mul _) ?_
        intro u hu
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hle_v
          (hIntInner_plus η hη u (-δ'_v) δ'_v)
          ((hIntInner_const h_lo hh_lo_pos u (-δ'_v) δ'_v).const_mul _)
          (fun v hv => (hpt_sub u hu v hv).2)
    
    let c_min : ℝ := min (c_perp * δ'_u) a₁
    have hc_min_pos : 0 < c_min := lt_min (mul_pos hc_perp_pos hδ'_u_pos) ha₁_pos
    have hc_min_le_u : c_min ≤ c_perp * δ'_u := min_le_left _ _
    have hc_min_le_v : c_min ≤ a₁ := min_le_right _ _
    let C₁ : ℝ := (|H₀| * W * c_perp * ((-δ'_u) - (-δ_u)) * (δ_v - (-δ_v))) /
      (4 * Real.pi * c_min ^ 3)
    let C₂ : ℝ := (|H₀| * W * c_perp * (δ_u - δ'_u) * (δ_v - (-δ_v))) /
      (4 * Real.pi * c_min ^ 3)
    let C₃ : ℝ := (|H₀| * W * c_perp * (δ'_u - (-δ'_u)) * ((-δ'_v) - (-δ_v))) /
      (4 * Real.pi * c_min ^ 3)
    let C₄ : ℝ := (|H₀| * W * c_perp * (δ'_u - (-δ'_u)) * (δ_v - δ'_v)) /
      (4 * Real.pi * c_min ^ 3)
    let C_strips : ℝ := C₁ + C₂ + C₃ + C₄
    have hC_strips_nn : 0 ≤ C_strips := by
      have h1 : 0 ≤ C₁ := div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by positivity)
      have h2 : 0 ≤ C₂ := div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by positivity)
      have h3 : 0 ≤ C₃ := div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by positivity)
      have h4 : 0 ≤ C₄ := div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by positivity)
      dsimp [C_strips]; linarith
    have hStrips_bd : ∀ η : ℝ, 0 < η →
        |rectPlus (-δ_u) δ_u (-δ_v) δ_v η - rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η| ≤
          η * C_strips := by
      intro η hη
      have hout1 := intervalIntegral.integral_add_adjacent_intervals
        (hIntOuter_plus η hη (-δ_u) (-δ'_u) (-δ_v) δ_v)
        (hIntOuter_plus η hη (-δ'_u) δ'_u (-δ_v) δ_v)
      have hout2 := intervalIntegral.integral_add_adjacent_intervals
        (hIntOuter_plus η hη (-δ_u) δ'_u (-δ_v) δ_v)
        (hIntOuter_plus η hη δ'_u δ_u (-δ_v) δ_v)
      have hin_split : ∀ u : ℝ,
          intervalIntegral (fun v => K_plus η u v) (-δ_v) δ_v MeasureTheory.volume =
          (intervalIntegral (fun v => K_plus η u v) (-δ_v) (-δ'_v) MeasureTheory.volume +
           intervalIntegral (fun v => K_plus η u v) (-δ'_v) δ'_v MeasureTheory.volume) +
          intervalIntegral (fun v => K_plus η u v) δ'_v δ_v MeasureTheory.volume := by
        intro u
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hIntInner_plus η hη u (-δ_v) (-δ'_v))
          (hIntInner_plus η hη u (-δ'_v) δ'_v)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hIntInner_plus η hη u (-δ_v) δ'_v)
          (hIntInner_plus η hη u δ'_v δ_v)
        linarith
      have hmid :
          intervalIntegral
            (fun u => intervalIntegral (fun v => K_plus η u v) (-δ_v) δ_v MeasureTheory.volume)
            (-δ'_u) δ'_u MeasureTheory.volume =
          (intervalIntegral
            (fun u => intervalIntegral (fun v => K_plus η u v) (-δ_v) (-δ'_v) MeasureTheory.volume)
            (-δ'_u) δ'_u MeasureTheory.volume +
           intervalIntegral
            (fun u => intervalIntegral (fun v => K_plus η u v) (-δ'_v) δ'_v MeasureTheory.volume)
            (-δ'_u) δ'_u MeasureTheory.volume) +
          intervalIntegral
            (fun u => intervalIntegral (fun v => K_plus η u v) δ'_v δ_v MeasureTheory.volume)
            (-δ'_u) δ'_u MeasureTheory.volume := by
        simp_rw [hin_split]
        rw [intervalIntegral.integral_add
              ((hIntOuter_plus η hη (-δ'_u) δ'_u (-δ_v) (-δ'_v)).add
                (hIntOuter_plus η hη (-δ'_u) δ'_u (-δ'_v) δ'_v))
              (hIntOuter_plus η hη (-δ'_u) δ'_u δ'_v δ_v),
            intervalIntegral.integral_add
              (hIntOuter_plus η hη (-δ'_u) δ'_u (-δ_v) (-δ'_v))
              (hIntOuter_plus η hη (-δ'_u) δ'_u (-δ'_v) δ'_v)]
      have hsplit_eq :
          rectPlus (-δ_u) δ_u (-δ_v) δ_v η - rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η =
          (rectPlus (-δ_u) (-δ'_u) (-δ_v) δ_v η + rectPlus δ'_u δ_u (-δ_v) δ_v η) +
          (rectPlus (-δ'_u) δ'_u (-δ_v) (-δ'_v) η + rectPlus (-δ'_u) δ'_u δ'_v δ_v η) := by
        dsimp only [rectPlus]
        rw [← hout2, ← hout1, hmid]
        ring
      have hb1 : |rectPlus (-δ_u) (-δ'_u) (-δ_v) δ_v η| ≤ η * C₁ := by
        refine hRectBound (-δ_u) (-δ'_u) (-δ_v) δ_v c_min (by linarith) (by linarith) hc_min_pos ?_ η hη
        intro u hu v _
        have h1 : c_min ≤ c_perp * (-u) := by
          calc c_min ≤ c_perp * δ'_u := hc_min_le_u
            _ ≤ c_perp * (-u) := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hc_perp_pos.le
        have h2 : c_min ^ 2 ≤ c_perp ^ 2 * u ^ 2 := by
          calc c_min ^ 2 ≤ (c_perp * (-u)) ^ 2 := pow_le_pow_left₀ hc_min_pos.le h1 2
            _ = c_perp ^ 2 * u ^ 2 := by ring
        linarith [sq_nonneg (W * v - c_par * u)]
      have hb2 : |rectPlus δ'_u δ_u (-δ_v) δ_v η| ≤ η * C₂ := by
        refine hRectBound δ'_u δ_u (-δ_v) δ_v c_min (by linarith) (by linarith) hc_min_pos ?_ η hη
        intro u hu v _
        have h1 : c_min ≤ c_perp * u := by
          calc c_min ≤ c_perp * δ'_u := hc_min_le_u
            _ ≤ c_perp * u := mul_le_mul_of_nonneg_left hu.1 hc_perp_pos.le
        have h2 : c_min ^ 2 ≤ c_perp ^ 2 * u ^ 2 := by
          calc c_min ^ 2 ≤ (c_perp * u) ^ 2 := pow_le_pow_left₀ hc_min_pos.le h1 2
            _ = c_perp ^ 2 * u ^ 2 := by ring
        linarith [sq_nonneg (W * v - c_par * u)]
      have hb3 : |rectPlus (-δ'_u) δ'_u (-δ_v) (-δ'_v) η| ≤ η * C₃ := by
        refine hRectBound (-δ'_u) δ'_u (-δ_v) (-δ'_v) c_min (by linarith) (by linarith) hc_min_pos ?_ η hη
        intro u hu v hv
        have hpar_u : |c_par * u| ≤ a₁ := by
          rw [abs_mul]
          exact le_trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg _)) hpar_bd
        have hpar_ge : -a₁ ≤ c_par * u := (abs_le.mp hpar_u).1
        have hWv : W * v ≤ -2 * a₁ := by
          dsimp [a₁]
          have hm : W * v ≤ W * (-δ'_v) := mul_le_mul_of_nonneg_left hv.2 hW_pos.le
          linarith
        have hdiff : c_min ≤ -(W * v - c_par * u) := by linarith [hc_min_le_v]
        have hsq : c_min ^ 2 ≤ (W * v - c_par * u) ^ 2 := by
          calc c_min ^ 2 ≤ (-(W * v - c_par * u)) ^ 2 := pow_le_pow_left₀ hc_min_pos.le hdiff 2
            _ = (W * v - c_par * u) ^ 2 := neg_sq _
        linarith [sq_nonneg (c_perp * u), show (c_perp * u) ^ 2 = c_perp ^ 2 * u ^ 2 by ring]
      have hb4 : |rectPlus (-δ'_u) δ'_u δ'_v δ_v η| ≤ η * C₄ := by
        refine hRectBound (-δ'_u) δ'_u δ'_v δ_v c_min (by linarith) (by linarith) hc_min_pos ?_ η hη
        intro u hu v hv
        have hpar_u : |c_par * u| ≤ a₁ := by
          rw [abs_mul]
          exact le_trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg _)) hpar_bd
        have hpar_le : c_par * u ≤ a₁ := (abs_le.mp hpar_u).2
        have hWv : 2 * a₁ ≤ W * v := by
          dsimp [a₁]
          have hm : W * δ'_v ≤ W * v := mul_le_mul_of_nonneg_left hv.1 hW_pos.le
          linarith
        have hdiff : c_min ≤ W * v - c_par * u := by linarith [hc_min_le_v]
        have hsq : c_min ^ 2 ≤ (W * v - c_par * u) ^ 2 :=
          pow_le_pow_left₀ hc_min_pos.le hdiff 2
        linarith [sq_nonneg (c_perp * u), show (c_perp * u) ^ 2 = c_perp ^ 2 * u ^ 2 by ring]
      rw [hsplit_eq]
      calc |(rectPlus (-δ_u) (-δ'_u) (-δ_v) δ_v η + rectPlus δ'_u δ_u (-δ_v) δ_v η) +
              (rectPlus (-δ'_u) δ'_u (-δ_v) (-δ'_v) η + rectPlus (-δ'_u) δ'_u δ'_v δ_v η)|
          ≤ |rectPlus (-δ_u) (-δ'_u) (-δ_v) δ_v η + rectPlus δ'_u δ_u (-δ_v) δ_v η| +
              |rectPlus (-δ'_u) δ'_u (-δ_v) (-δ'_v) η + rectPlus (-δ'_u) δ'_u δ'_v δ_v η| :=
            abs_add_le _ _
        _ ≤ (|rectPlus (-δ_u) (-δ'_u) (-δ_v) δ_v η| + |rectPlus δ'_u δ_u (-δ_v) δ_v η|) +
              (|rectPlus (-δ'_u) δ'_u (-δ_v) (-δ'_v) η| + |rectPlus (-δ'_u) δ'_u δ'_v δ_v η|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ ≤ (η * C₁ + η * C₂) + (η * C₃ + η * C₄) :=
            add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4)
        _ = η * C_strips := by dsimp [C_strips]; ring
    
    let g_comp : ℝ → ℝ := fun η =>
      (1 / Real.pi) *
        (Real.pi / 2 -
          Real.arctan
            ((η * (1 + ε_h) * |H₀|) *
              Real.sqrt (a₁ ^ 2 + c_perp ^ 2 * δ'_u ^ 2 + (η * (1 + ε_h) * |H₀|) ^ 2) /
              (a₁ * c_perp * δ'_u)))
    have hg_cont : Continuous g_comp := by
      have hh_cont : Continuous (fun η : ℝ => η * (1 + ε_h) * |H₀|) :=
        (continuous_id.mul continuous_const).mul continuous_const
      refine continuous_const.mul (continuous_const.sub (Real.continuous_arctan.comp ?_))
      exact (hh_cont.mul (Real.continuous_sqrt.comp
        (continuous_const.add (hh_cont.pow 2)))).div_const _
    have hg0 : g_comp 0 = 1 / 2 := by
      dsimp [g_comp]
      simp only [zero_mul, zero_div, Real.arctan_zero, sub_zero]
      field_simp [ne_of_gt Real.pi_pos]
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.continuous_iff.mp hg_cont 0 (ε_lim / 4) (by linarith)
    let δ₁ : ℝ := ε_lim / (4 * (C_strips + 1))
    have hδ₁_pos : 0 < δ₁ := div_pos hε_lim (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
    intro η hη_mem hdist
    have hη_pos : 0 < η := hη_mem
    have hdist₁ : dist η 0 < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist₂ : dist η 0 < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hη_lt₁ : η < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hdist₁
      exact hdist₁
    have hstrip_lt :
        |rectPlus (-δ_u) δ_u (-δ_v) δ_v η - rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η| <
          ε_lim / 4 := by
      calc |rectPlus (-δ_u) δ_u (-δ_v) δ_v η - rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η|
          ≤ η * C_strips := hStrips_bd η hη_pos
        _ ≤ η * (C_strips + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
        _ < δ₁ * (C_strips + 1) := mul_lt_mul_of_pos_right hη_lt₁ (by positivity)
        _ = ε_lim / 4 := by
            dsimp [δ₁]
            field_simp [ne_of_gt (show 0 < C_strips + 1 by positivity)]
    have hg_close : |g_comp η - 1 / 2| < ε_lim / 4 := by
      have hd := hδ₂ η hdist₂
      rwa [hg0, Real.dist_eq] at hd
    have hg_gt : 1 / 2 - ε_lim / 4 < g_comp η := by linarith [(abs_lt.mp hg_close).1]
    obtain ⟨hSub_lo, hSub_hi⟩ := hSubHeight η hη_pos
    have hh_lo_pos : 0 < η * (1 - ε_h) * |H₀| :=
      mul_pos (mul_pos hη_pos (by linarith)) hH_abs_pos
    have hh_hi_pos : 0 < η * (1 + ε_h) * |H₀| :=
      mul_pos (mul_pos hη_pos (by linarith)) hH_abs_pos
    have hJ_lo_up : J (η * (1 - ε_h) * |H₀|) ≤ 1 / 2 := (hJ_sandwich _ hh_lo_pos).2
    have hJ_hi_lo : g_comp η ≤ J (η * (1 + ε_h) * |H₀|) := (hJ_sandwich _ hh_hi_pos).1
    have hSub_upper : rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η ≤ 1 / 2 + ε_lim / 4 := by
      have h1m_pos : 0 < 1 - ε_h := by linarith
      have h1 : rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η ≤ (1 / (1 - ε_h)) * (1 / 2) :=
        le_trans hSub_hi (mul_le_mul_of_nonneg_left hJ_lo_up (div_nonneg zero_le_one h1m_pos.le))
      have h2 : (1 / (1 - ε_h)) * (1 / 2) ≤ 1 / 2 + ε_h := by
        have hm : (1 - ε_h) * ((1 / (1 - ε_h)) * (1 / 2)) ≤ (1 - ε_h) * (1 / 2 + ε_h) := by
          rw [← mul_assoc, mul_one_div_cancel (ne_of_gt h1m_pos), one_mul]
          nlinarith [hε_h_pos, hε_h_le_q]
        exact le_of_mul_le_mul_left hm h1m_pos
      linarith [hε_h_le_lim]
    have hSub_lower : 1 / 2 - (3 / 8) * ε_lim < rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η := by
      have h1 : g_comp η ≤ (1 + ε_h) * rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η := by
        have hm := mul_le_mul_of_nonneg_left hSub_lo (show 0 ≤ 1 + ε_h by linarith)
        rw [← mul_assoc, mul_one_div_cancel (ne_of_gt (show 0 < 1 + ε_h by linarith)), one_mul] at hm
        exact le_trans hJ_hi_lo hm
      have h2 : (1 + ε_h) * (1 / 2 - ε_h / 2 - ε_lim / 4) ≤ 1 / 2 - ε_lim / 4 := by
        nlinarith [hε_h_pos, hε_lim]
      have h3 : (1 + ε_h) * (1 / 2 - ε_h / 2 - ε_lim / 4) <
          (1 + ε_h) * rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η :=
        lt_of_le_of_lt h2 (lt_of_lt_of_le hg_gt h1)
      have h4 : 1 / 2 - ε_h / 2 - ε_lim / 4 < rectPlus (-δ'_u) δ'_u (-δ'_v) δ'_v η :=
        lt_of_mul_lt_mul_left h3 (by linarith)
      linarith [hε_h_le_lim]
    have hstrip_bounds := abs_lt.mp hstrip_lt
    rw [Real.dist_eq, hF_plus_eq η]
    exact abs_lt.mpr ⟨by linarith [hstrip_bounds.1], by linarith [hstrip_bounds.2]⟩
  have hMul := hLimPlus.const_mul (σ : ℝ)
  have hfn : (fun η => (σ : ℝ) * ((σ : ℝ) * F η)) = F := by
    funext η
    calc (σ : ℝ) * ((σ : ℝ) * F η) = ((σ : ℝ) * (σ : ℝ)) * F η := by ring
      _ = 1 * F η := by rw [hσ_sq]
      _ = F η := one_mul _
  rw [hfn, show (σ : ℝ) * (1 / 2 : ℝ) = (σ : ℝ) / 2 by ring] at hMul
  exact hMul


theorem f6b_polygonal_cell_crossing_classification_and_sum : ∀ (V₁ V₂ : List R3) (ε : ℝ) (crs : List (ℕ × ℕ × ℤ)) (γ₁ γ₂ : ℝ → R3),
      f6bPolygonalCrossSpec V₁ V₂ ε crs →
      f6bpgHasCellTrichotomy V₁ ε γ₁ →
      f6bpgHasCellTrichotomy V₂ ε γ₂ →
      (∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), γ₁ s ≠ γ₂ t) ∧
      (∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
        (i.val, j.val) ∉ crs.map (fun c => (c.1, c.2.1)) →
        ∀ s ∈ Set.Icc (2 * Real.pi * (i.val : ℝ) / (V₁.length : ℝ))
                      (2 * Real.pi * ((i.val : ℝ) + 1) / (V₁.length : ℝ)),
        ∀ t ∈ Set.Icc (2 * Real.pi * (j.val : ℝ) / (V₂.length : ℝ))
                      (2 * Real.pi * ((j.val : ℝ) + 1) / (V₂.length : ℝ)),
          projXY (γ₁ s) ≠ projXY (γ₂ t)) ∧
      (∀ c ∈ crs, ∀ hi : c.1 < V₁.length, ∀ hj : c.2.1 < V₂.length,
        let N₁ : ℝ := (V₁.length : ℝ)
        let N₂ : ℝ := (V₂.length : ℝ)
        let p₁ : R3 := V₁[c.1]'hi
        let p₂ : R3 := V₁[(c.1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
        let q₁ : R3 := V₂[c.2.1]'hj
        let q₂ : R3 := V₂[(c.2.1 + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
        let w₁ : R3 := (N₁ / (2 * Real.pi)) • (p₂ - p₁)
        let w₂ : R3 := (N₂ / (2 * Real.pi)) • (q₂ - q₁)
        ∃ s_c t_c : ℝ,
          ((c.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₁ < s_c ∧
          s_c < ((c.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₁ ∧
          ((c.2.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₂ < t_c ∧
          t_c < ((c.2.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₂ ∧
          projXY (γ₁ s_c) = projXY (γ₂ t_c) ∧
          0 < (c.2.2 : ℝ) * (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * (γ₁ s_c 2 - γ₂ t_c 2) ∧
          ∀ s ∈ Set.Icc (2 * Real.pi * (c.1 : ℝ) / N₁) (2 * Real.pi * ((c.1 : ℝ) + 1) / N₁),
          ∀ t ∈ Set.Icc (2 * Real.pi * (c.2.1 : ℝ) / N₂) (2 * Real.pi * ((c.2.1 : ℝ) + 1) / N₂),
            (s, t) ≠ (s_c, t_c) → projXY (γ₁ s) ≠ projXY (γ₂ t)) ∧
      (∀ f : Fin V₁.length → Fin V₂.length → ℝ,
        (∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
          (i.val, j.val) ∉ crs.map (fun c => (c.1, c.2.1)) → f i j = 0) →
        (∀ c ∈ crs, ∀ hi : c.1 < V₁.length, ∀ hj : c.2.1 < V₂.length,
          f ⟨c.1, hi⟩ ⟨c.2.1, hj⟩ = (c.2.2 : ℝ) / 2) →
        ∑ i : Fin V₁.length, ∑ j : Fin V₂.length, f i j =
          (((crs.map (fun c => c.2.2)).sum : ℤ) : ℝ) / 2) :=
by
  intro V₁ V₂ ε crs γ₁ γ₂ hSpec hTri₁ hTri₂
  rcases hSpec with ⟨hLen₁, hLen₂, hε_pos, hε_le, hNodup, hCrsMem,
    hDisjCC, hDisjCT, hDisjTC, hDisjTT, hCrossSpec⟩
  have hN₁_ge1 : 1 ≤ V₁.length := by omega
  have hN₂_ge1 : 1 ≤ V₂.length := by omega
  have hN₁_pos : (0 : ℝ) < (V₁.length : ℝ) := by exact_mod_cast (show 0 < V₁.length by omega)
  have hN₂_pos : (0 : ℝ) < (V₂.length : ℝ) := by exact_mod_cast (show 0 < V₂.length by omega)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hDisjElim : ∀ {A B : Set R3} {x y : R3},
      Disjoint (projXY '' A) (projXY '' B) → x ∈ A → y ∈ B → projXY x = projXY y → False := by
    intro A B x y hD hx hy hxy
    exact Set.disjoint_left.mp hD (Set.mem_image_of_mem projXY hx)
      (hxy ▸ Set.mem_image_of_mem projXY hy)
  have hCellCover : ∀ (n : ℕ), 1 ≤ n → ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ k : Fin n, θ ∈ Set.Icc (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
                               (2 * Real.pi * ((k.val : ℝ) + 1) / (n : ℝ)) := by
    intro n hn θ hθ
    have hN_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
    · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
      · have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        calc 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ)
            ≤ 2 * Real.pi * (n : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hle h2pi_pos.le) hN_pos.le
          _ = 2 * Real.pi := mul_div_cancel_right₀ (2 * Real.pi) (ne_of_gt hN_pos)
      · have hsucc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast (show (n - 1) + 1 = n by omega)
        rw [hsucc, mul_div_cancel_right₀ (2 * Real.pi) (ne_of_gt hN_pos)]
    · let a : ℝ := (n : ℝ) * θ / (2 * Real.pi)
      have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg hN_pos.le hθ.1) h2pi_pos.le
      have ha_lt : a < (n : ℝ) := by
        dsimp [a]
        rw [div_lt_iff₀ h2pi_pos]
        exact mul_lt_mul_of_pos_left hθ_lt hN_pos
      have hm_lt : ⌊a⌋₊ < n := (Nat.floor_lt ha_nn).mpr ha_lt
      refine ⟨⟨⌊a⌋₊, hm_lt⟩, ?_, ?_⟩
      · have hfl : (⌊a⌋₊ : ℝ) ≤ (n : ℝ) * θ / (2 * Real.pi) := Nat.floor_le ha_nn
        have h1 : (⌊a⌋₊ : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * θ := (le_div_iff₀ h2pi_pos).mp hfl
        rw [div_le_iff₀ hN_pos]
        linarith [show 2 * Real.pi * (⌊a⌋₊ : ℝ) = (⌊a⌋₊ : ℝ) * (2 * Real.pi) by ring,
          show θ * (n : ℝ) = (n : ℝ) * θ by ring]
      · have hfu : (n : ℝ) * θ / (2 * Real.pi) < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
        have h2 : (n : ℝ) * θ < ((⌊a⌋₊ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hfu
        apply le_of_lt
        rw [lt_div_iff₀ hN_pos]
        linarith [show 2 * Real.pi * ((⌊a⌋₊ : ℝ) + 1) = ((⌊a⌋₊ : ℝ) + 1) * (2 * Real.pi) by ring,
          show θ * (n : ℝ) = (n : ℝ) * θ by ring]
  have hCellDichot : ∀ {V : List R3} {γ : ℝ → R3},
      f6bpgHasCellTrichotomy V ε γ →
      ∀ (i : Fin V.length) (θ : ℝ),
        θ ∈ Set.Icc (2 * Real.pi * (i.val : ℝ) / (V.length : ℝ))
                    (2 * Real.pi * ((i.val : ℝ) + 1) / (V.length : ℝ)) →
        (∃ r : Fin V.length, γ θ ∈ cornerTri V ε r) ∨
        (((i.val : ℝ) + ε) * (2 * Real.pi) / (V.length : ℝ) < θ ∧
         θ < ((i.val : ℝ) + 1 - ε) * (2 * Real.pi) / (V.length : ℝ) ∧
         γ θ ∈ truncSeg V ε i) := by
    intro V γ hTri i θ hθ
    rcases le_or_gt θ (((i.val : ℝ) + ε) * (2 * Real.pi) / (V.length : ℝ)) with hle | hgt
    · exact Or.inl ⟨i, (hTri i).2.1 θ hθ.1 hle⟩
    · rcases lt_or_ge θ (((i.val : ℝ) + 1 - ε) * (2 * Real.pi) / (V.length : ℝ)) with hlt | hge
      · exact Or.inr ⟨hgt, hlt, ((hTri i).1 θ hgt hlt).2.2⟩
      · exact Or.inl ⟨⟨(i.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩,
          (hTri i).2.2 θ hge hθ.2⟩
  have hForceTrunc : ∀ (i : Fin V₁.length) (j : Fin V₂.length) (s t : ℝ),
      s ∈ Set.Icc (2 * Real.pi * (i.val : ℝ) / (V₁.length : ℝ))
                  (2 * Real.pi * ((i.val : ℝ) + 1) / (V₁.length : ℝ)) →
      t ∈ Set.Icc (2 * Real.pi * (j.val : ℝ) / (V₂.length : ℝ))
                  (2 * Real.pi * ((j.val : ℝ) + 1) / (V₂.length : ℝ)) →
      projXY (γ₁ s) = projXY (γ₂ t) →
      (((i.val : ℝ) + ε) * (2 * Real.pi) / (V₁.length : ℝ) < s ∧
       s < ((i.val : ℝ) + 1 - ε) * (2 * Real.pi) / (V₁.length : ℝ) ∧
       γ₁ s ∈ truncSeg V₁ ε i) ∧
      (((j.val : ℝ) + ε) * (2 * Real.pi) / (V₂.length : ℝ) < t ∧
       t < ((j.val : ℝ) + 1 - ε) * (2 * Real.pi) / (V₂.length : ℝ) ∧
       γ₂ t ∈ truncSeg V₂ ε j) := by
    intro i j s t hs ht hxy
    rcases hCellDichot hTri₁ i s hs with ⟨r₁, hr₁⟩ | hs_tr
    · rcases hCellDichot hTri₂ j t ht with ⟨r₂, hr₂⟩ | ⟨_, _, ht_seg⟩
      · exact False.elim (hDisjElim (hDisjCC r₁ r₂) hr₁ hr₂ hxy)
      · exact False.elim (hDisjElim (hDisjCT r₁ j) hr₁ ht_seg hxy)
    · rcases hCellDichot hTri₂ j t ht with ⟨r₂, hr₂⟩ | ht_tr
      · exact False.elim (hDisjElim (hDisjTC i r₂) hs_tr.2.2 hr₂ hxy)
      · exact ⟨hs_tr, ht_tr⟩
  have hConj2 : ∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
      (i.val, j.val) ∉ crs.map (fun c => (c.1, c.2.1)) →
      ∀ s ∈ Set.Icc (2 * Real.pi * (i.val : ℝ) / (V₁.length : ℝ))
                    (2 * Real.pi * ((i.val : ℝ) + 1) / (V₁.length : ℝ)),
      ∀ t ∈ Set.Icc (2 * Real.pi * (j.val : ℝ) / (V₂.length : ℝ))
                    (2 * Real.pi * ((j.val : ℝ) + 1) / (V₂.length : ℝ)),
        projXY (γ₁ s) ≠ projXY (γ₂ t) := by
    intro i j hnot s hs t ht hxy
    obtain ⟨⟨_, _, hs_seg⟩, ⟨_, _, ht_seg⟩⟩ := hForceTrunc i j s t hs ht hxy
    exact hDisjElim (hDisjTT i j hnot) hs_seg ht_seg hxy
  have hConj3 : ∀ c ∈ crs, ∀ hi : c.1 < V₁.length, ∀ hj : c.2.1 < V₂.length,
      let N₁ : ℝ := (V₁.length : ℝ)
      let N₂ : ℝ := (V₂.length : ℝ)
      let p₁ : R3 := V₁[c.1]'hi
      let p₂ : R3 := V₁[(c.1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
      let q₁ : R3 := V₂[c.2.1]'hj
      let q₂ : R3 := V₂[(c.2.1 + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
      let w₁ : R3 := (N₁ / (2 * Real.pi)) • (p₂ - p₁)
      let w₂ : R3 := (N₂ / (2 * Real.pi)) • (q₂ - q₁)
      ∃ s_c t_c : ℝ,
        ((c.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₁ < s_c ∧
        s_c < ((c.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₁ ∧
        ((c.2.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₂ < t_c ∧
        t_c < ((c.2.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₂ ∧
        projXY (γ₁ s_c) = projXY (γ₂ t_c) ∧
        0 < (c.2.2 : ℝ) * (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * (γ₁ s_c 2 - γ₂ t_c 2) ∧
        ∀ s ∈ Set.Icc (2 * Real.pi * (c.1 : ℝ) / N₁) (2 * Real.pi * ((c.1 : ℝ) + 1) / N₁),
        ∀ t ∈ Set.Icc (2 * Real.pi * (c.2.1 : ℝ) / N₂) (2 * Real.pi * ((c.2.1 : ℝ) + 1) / N₂),
          (s, t) ≠ (s_c, t_c) → projXY (γ₁ s) ≠ projXY (γ₂ t) := by
    intro c hc hi hj N₁ N₂ p₁ p₂ q₁ q₂ w₁ w₂
    let d₁ : R3 := p₂ - p₁
    let d₂ : R3 := q₂ - q₁
    let det : ℝ := d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0
    obtain ⟨α₀, β₀, hα_lo, hα_hi, hβ_lo, hβ_hi, hxy_aff, hdet_ne, hsign_raw⟩ :=
      hCrossSpec c hc hi hj
    let s_c : ℝ := ((c.1 : ℝ) + α₀) * (2 * Real.pi) / N₁
    let t_c : ℝ := ((c.2.1 : ℝ) + β₀) * (2 * Real.pi) / N₂
    have hs_lo2 : ((c.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₁ < s_c :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2pi_pos) hN₁_pos
    have hs_hi2 : s_c < ((c.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₁ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2pi_pos) hN₁_pos
    have ht_lo2 : ((c.2.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₂ < t_c :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2pi_pos) hN₂_pos
    have ht_hi2 : t_c < ((c.2.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₂ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2pi_pos) hN₂_pos
    let i_c : Fin V₁.length := ⟨c.1, hi⟩
    let j_c : Fin V₂.length := ⟨c.2.1, hj⟩
    have hs_lo1 : ((i_c.val : ℝ) + ε) * (2 * Real.pi) / N₁ < s_c := by
      have hlt : ((c.1 : ℝ) + ε) * (2 * Real.pi) / N₁ <
          ((c.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₁ :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2pi_pos) hN₁_pos
      exact lt_trans hlt hs_lo2
    have hs_hi1 : s_c < ((i_c.val : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ := by
      have hlt : ((c.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₁ <
          ((c.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2pi_pos) hN₁_pos
      exact lt_trans hs_hi2 hlt
    have ht_lo1 : ((j_c.val : ℝ) + ε) * (2 * Real.pi) / N₂ < t_c := by
      have hlt : ((c.2.1 : ℝ) + ε) * (2 * Real.pi) / N₂ <
          ((c.2.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₂ :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2pi_pos) hN₂_pos
      exact lt_trans hlt ht_lo2
    have ht_hi1 : t_c < ((j_c.val : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ := by
      have hlt : ((c.2.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₂ <
          ((c.2.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2pi_pos) hN₂_pos
      exact lt_trans ht_hi2 hlt
    have hα_sc : N₁ * s_c / (2 * Real.pi) - (c.1 : ℝ) = α₀ := by
      dsimp [s_c]
      have hN₁_ne : N₁ ≠ 0 := ne_of_gt hN₁_pos
      have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
      field_simp
      ring
    have hβ_tc : N₂ * t_c / (2 * Real.pi) - (c.2.1 : ℝ) = β₀ := by
      dsimp [t_c]
      have hN₂_ne : N₂ ≠ 0 := ne_of_gt hN₂_pos
      have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
      field_simp
      ring
    have hγ₁_sc : γ₁ s_c = p₁ + α₀ • d₁ := by
      have h := ((hTri₁ i_c).1 s_c hs_lo1 hs_hi1).1
      change γ₁ s_c = p₁ + (N₁ * s_c / (2 * Real.pi) - (c.1 : ℝ)) • d₁ at h
      rwa [hα_sc] at h
    have hγ₂_tc : γ₂ t_c = q₁ + β₀ • d₂ := by
      have h := ((hTri₂ j_c).1 t_c ht_lo1 ht_hi1).1
      change γ₂ t_c = q₁ + (N₂ * t_c / (2 * Real.pi) - (c.2.1 : ℝ)) • d₂ at h
      rwa [hβ_tc] at h
    refine ⟨s_c, t_c, hs_lo2, hs_hi2, ht_lo2, ht_hi2, ?_, ?_, ?_⟩
    · rw [hγ₁_sc, hγ₂_tc]
      exact hxy_aff
    · have hw_det : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 =
          (N₁ / (2 * Real.pi)) * (N₂ / (2 * Real.pi)) * det := by
        have hw10 : w₁ 0 = (N₁ / (2 * Real.pi)) * d₁ 0 := rfl
        have hw11 : w₁ 1 = (N₁ / (2 * Real.pi)) * d₁ 1 := rfl
        have hw20 : w₂ 0 = (N₂ / (2 * Real.pi)) * d₂ 0 := rfl
        have hw21 : w₂ 1 = (N₂ / (2 * Real.pi)) * d₂ 1 := rfl
        rw [hw10, hw11, hw20, hw21]
        dsimp [det]
        ring
      have hz_diff : γ₁ s_c 2 - γ₂ t_c 2 = (p₁ 2 + α₀ * d₁ 2) - (q₁ 2 + β₀ * d₂ 2) := by
        rw [hγ₁_sc, hγ₂_tc]
        rfl
      have hprod_eq :
          (c.2.2 : ℝ) * (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * (γ₁ s_c 2 - γ₂ t_c 2) =
          ((N₁ / (2 * Real.pi)) * (N₂ / (2 * Real.pi))) *
            ((c.2.2 : ℝ) * det * ((p₁ 2 + α₀ * d₁ 2) - (q₁ 2 + β₀ * d₂ 2))) := by
        rw [hw_det, hz_diff]
        ring
      rw [hprod_eq]
      exact mul_pos (mul_pos (div_pos hN₁_pos h2pi_pos) (div_pos hN₂_pos h2pi_pos)) hsign_raw
    · intro s hs t ht hne hxy
      obtain ⟨⟨hs_gt, hs_lt, _⟩, ⟨ht_gt, ht_lt, _⟩⟩ := hForceTrunc i_c j_c s t hs ht hxy
      let α : ℝ := N₁ * s / (2 * Real.pi) - (c.1 : ℝ)
      let β : ℝ := N₂ * t / (2 * Real.pi) - (c.2.1 : ℝ)
      have hγ₁_s : γ₁ s = p₁ + α • d₁ := ((hTri₁ i_c).1 s hs_gt hs_lt).1
      have hγ₂_t : γ₂ t = q₁ + β • d₂ := ((hTri₂ j_c).1 t ht_gt ht_lt).1
      have hxy' : projXY (p₁ + α • d₁) = projXY (q₁ + β • d₂) := by
        rwa [← hγ₁_s, ← hγ₂_t]
      have hx_s : p₁ 0 + α * d₁ 0 = q₁ 0 + β * d₂ 0 := congr_arg Prod.fst hxy'
      have hy_s : p₁ 1 + α * d₁ 1 = q₁ 1 + β * d₂ 1 := congr_arg Prod.snd hxy'
      have hx_0 : p₁ 0 + α₀ * d₁ 0 = q₁ 0 + β₀ * d₂ 0 := congr_arg Prod.fst hxy_aff
      have hy_0 : p₁ 1 + α₀ * d₁ 1 = q₁ 1 + β₀ * d₂ 1 := congr_arg Prod.snd hxy_aff
      have he0 : (α - α₀) * d₁ 0 - (β - β₀) * d₂ 0 = 0 := by linarith
      have he1 : (α - α₀) * d₁ 1 - (β - β₀) * d₂ 1 = 0 := by linarith
      have hα_det : (α - α₀) * det = 0 := by
        calc (α - α₀) * det
            = ((α - α₀) * d₁ 0 - (β - β₀) * d₂ 0) * d₂ 1 -
              ((α - α₀) * d₁ 1 - (β - β₀) * d₂ 1) * d₂ 0 := by dsimp [det]; ring
          _ = 0 * d₂ 1 - 0 * d₂ 0 := by rw [he0, he1]
          _ = 0 := by ring
      have hβ_det : (β - β₀) * det = 0 := by
        calc (β - β₀) * det
            = ((α - α₀) * d₁ 0 - (β - β₀) * d₂ 0) * d₁ 1 -
              ((α - α₀) * d₁ 1 - (β - β₀) * d₂ 1) * d₁ 0 := by dsimp [det]; ring
          _ = 0 * d₁ 1 - 0 * d₁ 0 := by rw [he0, he1]
          _ = 0 := by ring
      have hα_eq : α = α₀ := by
        rcases mul_eq_zero.mp hα_det with h0 | h0
        · linarith
        · exact False.elim (hdet_ne h0)
      have hβ_eq : β = β₀ := by
        rcases mul_eq_zero.mp hβ_det with h0 | h0
        · linarith
        · exact False.elim (hdet_ne h0)
      have hs_eq : s = s_c := by
        have hN₁_ne : N₁ ≠ 0 := ne_of_gt hN₁_pos
        have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
        have hsub : N₁ * s / (2 * Real.pi) - (c.1 : ℝ) =
            N₁ * s_c / (2 * Real.pi) - (c.1 : ℝ) := by
          change α = N₁ * s_c / (2 * Real.pi) - (c.1 : ℝ)
          rw [hα_eq, hα_sc]
        have hdiv : N₁ * s / (2 * Real.pi) = N₁ * s_c / (2 * Real.pi) := by linarith
        have hmul : N₁ * s = N₁ * s_c := by
          calc N₁ * s = (N₁ * s / (2 * Real.pi)) * (2 * Real.pi) := by field_simp
            _ = (N₁ * s_c / (2 * Real.pi)) * (2 * Real.pi) := by rw [hdiv]
            _ = N₁ * s_c := by field_simp
        exact mul_left_cancel₀ hN₁_ne hmul
      have ht_eq : t = t_c := by
        have hN₂_ne : N₂ ≠ 0 := ne_of_gt hN₂_pos
        have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
        have hsub : N₂ * t / (2 * Real.pi) - (c.2.1 : ℝ) =
            N₂ * t_c / (2 * Real.pi) - (c.2.1 : ℝ) := by
          change β = N₂ * t_c / (2 * Real.pi) - (c.2.1 : ℝ)
          rw [hβ_eq, hβ_tc]
        have hdiv : N₂ * t / (2 * Real.pi) = N₂ * t_c / (2 * Real.pi) := by linarith
        have hmul : N₂ * t = N₂ * t_c := by
          calc N₂ * t = (N₂ * t / (2 * Real.pi)) * (2 * Real.pi) := by field_simp
            _ = (N₂ * t_c / (2 * Real.pi)) * (2 * Real.pi) := by rw [hdiv]
            _ = N₂ * t_c := by field_simp
        exact mul_left_cancel₀ hN₂_ne hmul
      exact hne (Prod.ext hs_eq ht_eq)
  have hConj1 : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), γ₁ s ≠ γ₂ t := by
    intro s hs t ht heq
    have hxy : projXY (γ₁ s) = projXY (γ₂ t) := congr_arg projXY heq
    have hz : γ₁ s 2 = γ₂ t 2 := congr_arg (fun v : R3 => v 2) heq
    obtain ⟨i, hs_cell⟩ := hCellCover V₁.length hN₁_ge1 s hs
    obtain ⟨j, ht_cell⟩ := hCellCover V₂.length hN₂_ge1 t ht
    by_cases hmem : (i.val, j.val) ∈ crs.map (fun c => (c.1, c.2.1))
    · rcases List.mem_map.mp hmem with ⟨c, hc, hpair⟩
      have hc1 : c.1 = i.val := congr_arg Prod.fst hpair
      have hc2 : c.2.1 = j.val := congr_arg Prod.snd hpair
      have hi : c.1 < V₁.length := hc1 ▸ i.isLt
      have hj : c.2.1 < V₂.length := hc2 ▸ j.isLt
      obtain ⟨s_c, t_c, _, _, _, _, _, hsign, hiso⟩ := hConj3 c hc hi hj
      have hs_c_cell : s ∈ Set.Icc (2 * Real.pi * (c.1 : ℝ) / (V₁.length : ℝ))
          (2 * Real.pi * ((c.1 : ℝ) + 1) / (V₁.length : ℝ)) := by
        rwa [hc1]
      have ht_c_cell : t ∈ Set.Icc (2 * Real.pi * (c.2.1 : ℝ) / (V₂.length : ℝ))
          (2 * Real.pi * ((c.2.1 : ℝ) + 1) / (V₂.length : ℝ)) := by
        rwa [hc2]
      by_cases hst : (s, t) = (s_c, t_c)
      · have hs_eq : s = s_c := congr_arg Prod.fst hst
        have ht_eq : t = t_c := congr_arg Prod.snd hst
        rw [hs_eq, ht_eq] at hz
        have hsub0 : γ₁ s_c 2 - γ₂ t_c 2 = 0 := sub_eq_zero.mpr hz
        rw [hsub0, mul_zero] at hsign
        exact lt_irrefl 0 hsign
      · exact hiso s hs_c_cell t ht_c_cell hst hxy
    · exact hConj2 i j hmem s hs_cell t ht_cell hxy
  have hSumInd : ∀ (L : List (ℕ × ℕ × ℤ)),
      (L.map (fun c => (c.1, c.2.1))).Nodup →
      (∀ c ∈ L, c.1 < V₁.length ∧ c.2.1 < V₂.length) →
      ∀ f : Fin V₁.length → Fin V₂.length → ℝ,
        (∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
          (i.val, j.val) ∉ L.map (fun c => (c.1, c.2.1)) → f i j = 0) →
        (∀ c ∈ L, ∀ hi : c.1 < V₁.length, ∀ hj : c.2.1 < V₂.length,
          f ⟨c.1, hi⟩ ⟨c.2.1, hj⟩ = (c.2.2 : ℝ) / 2) →
        ∑ i : Fin V₁.length, ∑ j : Fin V₂.length, f i j =
          (((L.map (fun c => c.2.2)).sum : ℤ) : ℝ) / 2 := by
    intro L
    induction L with
    | nil =>
      intro _ _ f hZero _
      have hf0 : ∀ i : Fin V₁.length, ∀ j : Fin V₂.length, f i j = 0 := by
        intro i j
        apply hZero i j
        simp
      simp [hf0]
    | cons c₀ L' ih =>
      intro hNodupL hBoundsL f hZero hVal
      rw [List.map_cons, List.nodup_cons] at hNodupL
      rcases hNodupL with ⟨hNotMem, hNodup'⟩
      obtain ⟨hi₀, hj₀⟩ := hBoundsL c₀ List.mem_cons_self
      have hBounds' : ∀ c ∈ L', c.1 < V₁.length ∧ c.2.1 < V₂.length :=
        fun c hc => hBoundsL c (List.mem_cons_of_mem c₀ hc)
      let i₀ : Fin V₁.length := ⟨c₀.1, hi₀⟩
      let j₀ : Fin V₂.length := ⟨c₀.2.1, hj₀⟩
      let f' : Fin V₁.length → Fin V₂.length → ℝ := fun i j =>
        if i = i₀ ∧ j = j₀ then 0 else f i j
      have hZero' : ∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
          (i.val, j.val) ∉ L'.map (fun c => (c.1, c.2.1)) → f' i j = 0 := by
        intro i j hnot'
        by_cases hij : i = i₀ ∧ j = j₀
        · simp [f', hij]
        · have hf'_eq : f' i j = f i j := by simp [f', hij]
          rw [hf'_eq]
          apply hZero i j
          intro hmem_cons
          rw [List.map_cons, List.mem_cons] at hmem_cons
          rcases hmem_cons with heq0 | hmem'
          · apply hij
            exact ⟨Fin.ext (congr_arg Prod.fst heq0), Fin.ext (congr_arg Prod.snd heq0)⟩
          · exact hnot' hmem'
      have hVal' : ∀ c ∈ L', ∀ hi : c.1 < V₁.length, ∀ hj : c.2.1 < V₂.length,
          f' ⟨c.1, hi⟩ ⟨c.2.1, hj⟩ = (c.2.2 : ℝ) / 2 := by
        intro c hc hi hj
        have hne : ¬ ((⟨c.1, hi⟩ : Fin V₁.length) = i₀ ∧ (⟨c.2.1, hj⟩ : Fin V₂.length) = j₀) := by
          rintro ⟨heq1, heq2⟩
          have hc1 : c.1 = c₀.1 := congr_arg Fin.val heq1
          have hc2 : c.2.1 = c₀.2.1 := congr_arg Fin.val heq2
          have hmem' : (c.1, c.2.1) ∈ L'.map (fun x => (x.1, x.2.1)) :=
            List.mem_map_of_mem hc
          rw [hc1, hc2] at hmem'
          exact hNotMem hmem'
        have hf'_eq : f' ⟨c.1, hi⟩ ⟨c.2.1, hj⟩ = f ⟨c.1, hi⟩ ⟨c.2.1, hj⟩ := by
          simp [f', hne]
        rw [hf'_eq]
        exact hVal c (List.mem_cons_of_mem c₀ hc) hi hj
      have hSplit : ∀ (i : Fin V₁.length) (j : Fin V₂.length),
          f i j = f' i j + (if i = i₀ then (if j = j₀ then f i₀ j₀ else 0) else 0) := by
        intro i j
        by_cases hi_eq : i = i₀ <;> by_cases hj_eq : j = j₀ <;> simp [f', hi_eq, hj_eq]
      have hInnerIte : ∀ i : Fin V₁.length,
          (∑ j : Fin V₂.length, (if i = i₀ then (if j = j₀ then f i₀ j₀ else 0) else 0)) =
            if i = i₀ then f i₀ j₀ else 0 := by
        intro i
        by_cases hi_eq : i = i₀
        · subst hi_eq
          simp only [↓reduceIte]
          exact Fintype.sum_ite_eq' j₀ (fun _ => f i₀ j₀)
        · simp [hi_eq]
      have hOuterIte :
          (∑ i : Fin V₁.length, ∑ j : Fin V₂.length,
            (if i = i₀ then (if j = j₀ then f i₀ j₀ else 0) else 0)) = f i₀ j₀ := by
        rw [Finset.sum_congr rfl (fun i _ => hInnerIte i)]
        exact Fintype.sum_ite_eq' i₀ (fun _ => f i₀ j₀)
      calc ∑ i : Fin V₁.length, ∑ j : Fin V₂.length, f i j
          = ∑ i : Fin V₁.length, ∑ j : Fin V₂.length,
              (f' i j + (if i = i₀ then (if j = j₀ then f i₀ j₀ else 0) else 0)) :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hSplit i j))
        _ = (∑ i : Fin V₁.length, ∑ j : Fin V₂.length, f' i j) +
            (∑ i : Fin V₁.length, ∑ j : Fin V₂.length,
              (if i = i₀ then (if j = j₀ then f i₀ j₀ else 0) else 0)) := by
              simp only [Finset.sum_add_distrib]
        _ = (∑ i : Fin V₁.length, ∑ j : Fin V₂.length, f' i j) + f i₀ j₀ := by
              rw [hOuterIte]
        _ = (((L'.map (fun c => c.2.2)).sum : ℤ) : ℝ) / 2 + (c₀.2.2 : ℝ) / 2 := by
              rw [ih hNodup' hBounds' f' hZero' hVal', hVal c₀ List.mem_cons_self hi₀ hj₀]
        _ = ((((c₀ :: L').map (fun c => c.2.2)).sum : ℤ) : ℝ) / 2 := by
              simp only [List.map_cons, List.sum_cons, Int.cast_add]
              ring
  have hConj4 : ∀ f : Fin V₁.length → Fin V₂.length → ℝ,
      (∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
        (i.val, j.val) ∉ crs.map (fun c => (c.1, c.2.1)) → f i j = 0) →
      (∀ c ∈ crs, ∀ hi : c.1 < V₁.length, ∀ hj : c.2.1 < V₂.length,
        f ⟨c.1, hi⟩ ⟨c.2.1, hj⟩ = (c.2.2 : ℝ) / 2) →
      ∑ i : Fin V₁.length, ∑ j : Fin V₂.length, f i j =
        (((crs.map (fun c => c.2.2)).sum : ℤ) : ℝ) / 2 :=
    hSumInd crs hNodup (fun c hc => ⟨(hCrsMem c hc).1, (hCrsMem c hc).2.1⟩)
  exact ⟨hConj1, hConj2, hConj3, hConj4⟩


theorem f6b_polygonal_gauss_linking_via_arctan : RBGGaussHomotopyInv →
    ∀ (V₁ V₂ : List R3) (ε : ℝ) (crs : List (ℕ × ℕ × ℤ)),
      f6bPolygonalCrossSpec V₁ V₂ ε crs →
      gaussLinking (smoothCornerRound V₁ ε) (smoothCornerRound V₂ ε) =
        (((crs.map (fun c => c.2.2)).sum : ℤ) : ℝ) / 2 :=
by
  intro hGauss V₁ V₂ ε crs hSpec
  have hLen₁ : 3 ≤ V₁.length := hSpec.1
  have hLen₂ : 3 ≤ V₂.length := hSpec.2.1
  have hε_pos : 0 < ε := hSpec.2.2.1
  have hε_le : ε ≤ 1 / 16 := hSpec.2.2.2.1
  have hNodup : (crs.map (fun c => (c.1, c.2.1))).Nodup := hSpec.2.2.2.2.1
  have hCrsMem : ∀ c ∈ crs, c.1 < V₁.length ∧ c.2.1 < V₂.length ∧ (c.2.2 = 1 ∨ c.2.2 = -1) :=
    hSpec.2.2.2.2.2.1
  set γ₁ : ℝ → R3 := smoothCornerRound V₁ ε
  set γ₂ : ℝ → R3 := smoothCornerRound V₂ ε
  obtain ⟨hSm₁, hPer₁, hTri₁⟩ :=
    f6b_smoothCornerRound_regularity_and_cell_trichotomy V₁ ε hLen₁ hε_pos hε_le
  obtain ⟨hSm₂, hPer₂, hTri₂⟩ :=
    f6b_smoothCornerRound_regularity_and_cell_trichotomy V₂ ε hLen₂ hε_pos hε_le
  obtain ⟨hDisj3D, hNonCross, hCrossIso, hSumId⟩ :=
    f6b_polygonal_cell_crossing_classification_and_sum V₁ V₂ ε crs γ₁ γ₂ hSpec hTri₁ hTri₂
  have hVertComp := f6b_vertical_compression_and_far_rect_vanishing.1
  have hFarVanish := f6b_vertical_compression_and_far_rect_vanishing.2
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hPer₁' : Function.Periodic γ₁ (2 * Real.pi) := hPer₁
  have hPer₂' : Function.Periodic γ₂ (2 * Real.pi) := hPer₂
  have hDisjAll : ∀ s t : ℝ, γ₁ s ≠ γ₂ t := by
    intro s t heq
    let ms : ℤ := Int.floor (s / (2 * Real.pi))
    let s₀ : ℝ := s - (ms : ℝ) * (2 * Real.pi)
    let mt : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (mt : ℝ) * (2 * Real.pi)
    have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (ms : ℝ) ≤ s / (2 * Real.pi) := Int.floor_le _
      have h2 : s / (2 * Real.pi) < (ms : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 := (le_div_iff₀ h2pi_pos).mp h1
      have h4 := (div_lt_iff₀ h2pi_pos).mp h2
      exact ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (mt : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
      have h2 : t / (2 * Real.pi) < (mt : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 := (le_div_iff₀ h2pi_pos).mp h1
      have h4 := (div_lt_iff₀ h2pi_pos).mp h2
      exact ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hs_eq : γ₁ s = γ₁ s₀ := by
      have hs_dec : s = s₀ + (ms : ℝ) * (2 * Real.pi) := by dsimp [s₀]; ring
      conv_lhs => rw [hs_dec]
      exact hPer₁'.int_mul ms s₀
    have ht_eq : γ₂ t = γ₂ t₀ := by
      have ht_dec : t = t₀ + (mt : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
      conv_lhs => rw [ht_dec]
      exact hPer₂'.int_mul mt t₀
    apply hDisj3D s₀ hs₀ t₀ ht₀
    rw [← hs_eq, ← ht_eq, heq]
  have hContK : ∀ η : ℝ, 0 < η →
      Continuous (fun p : ℝ × ℝ => f6bpgCompressedKernel γ₁ γ₂ η p.1 p.2) := by
    intro η hη
    have hcoord : ∀ (g : ℝ × ℝ → R3) (k : Fin 3), Continuous g → Continuous (fun p => g p k) :=
      fun g k hg => (inscribedProjR3 k).continuous.comp hg
    have hc_γ₁ : Continuous (fun p : ℝ × ℝ => γ₁ p.1) := hSm₁.continuous.comp continuous_fst
    have hc_γ₂ : Continuous (fun p : ℝ × ℝ => γ₂ p.2) := hSm₂.continuous.comp continuous_snd
    have hc_dγ₁ : Continuous (fun p : ℝ × ℝ => deriv γ₁ p.1) :=
      (hSm₁.continuous_deriv (by simp)).comp continuous_fst
    have hc_dγ₂ : Continuous (fun p : ℝ × ℝ => deriv γ₂ p.2) :=
      (hSm₂.continuous_deriv (by simp)).comp continuous_snd
    have hc_diff : Continuous (fun p : ℝ × ℝ => γ₁ p.1 - γ₂ p.2) := hc_γ₁.sub hc_γ₂
    have hc_det : Continuous (fun p : ℝ × ℝ =>
        det3Vec (deriv γ₁ p.1) (deriv γ₂ p.2) (γ₁ p.1 - γ₂ p.2)) := by
      unfold det3Vec
      exact
        (((hcoord _ 0 hc_dγ₁).mul
            (((hcoord _ 1 hc_dγ₂).mul (hcoord _ 2 hc_diff)).sub
              ((hcoord _ 2 hc_dγ₂).mul (hcoord _ 1 hc_diff)))).sub
          ((hcoord _ 1 hc_dγ₁).mul
            (((hcoord _ 0 hc_dγ₂).mul (hcoord _ 2 hc_diff)).sub
              ((hcoord _ 2 hc_dγ₂).mul (hcoord _ 0 hc_diff))))).add
          ((hcoord _ 2 hc_dγ₁).mul
            (((hcoord _ 0 hc_dγ₂).mul (hcoord _ 1 hc_diff)).sub
              ((hcoord _ 1 hc_dγ₂).mul (hcoord _ 0 hc_diff))))
    have hc_num : Continuous (fun p : ℝ × ℝ =>
        η * det3Vec (deriv γ₁ p.1) (deriv γ₂ p.2) (γ₁ p.1 - γ₂ p.2)) :=
      continuous_const.mul hc_det
    have hc_Q : Continuous (fun p : ℝ × ℝ =>
        ((γ₁ p.1 - γ₂ p.2) 0) ^ 2 + ((γ₁ p.1 - γ₂ p.2) 1) ^ 2 +
          η ^ 2 * ((γ₁ p.1 - γ₂ p.2) 2) ^ 2) :=
      (((hcoord _ 0 hc_diff).pow 2).add ((hcoord _ 1 hc_diff).pow 2)).add
        (continuous_const.mul ((hcoord _ 2 hc_diff).pow 2))
    have hc_den : Continuous (fun p : ℝ × ℝ =>
        (Real.sqrt (((γ₁ p.1 - γ₂ p.2) 0) ^ 2 + ((γ₁ p.1 - γ₂ p.2) 1) ^ 2 +
          η ^ 2 * ((γ₁ p.1 - γ₂ p.2) 2) ^ 2)) ^ 3) :=
      (Real.continuous_sqrt.comp hc_Q).pow 3
    have hden_ne : ∀ p : ℝ × ℝ,
        (Real.sqrt (((γ₁ p.1 - γ₂ p.2) 0) ^ 2 + ((γ₁ p.1 - γ₂ p.2) 1) ^ 2 +
          η ^ 2 * ((γ₁ p.1 - γ₂ p.2) 2) ^ 2)) ^ 3 ≠ 0 := by
      intro p
      let d : R3 := γ₁ p.1 - γ₂ p.2
      have hQ_pos : 0 < (d 0) ^ 2 + (d 1) ^ 2 + η ^ 2 * (d 2) ^ 2 := by
        by_contra hnot
        have hle := not_lt.mp hnot
        have hη2 : 0 < η ^ 2 := pow_pos hη 2
        have hsq0 : 0 ≤ (d 0) ^ 2 := sq_nonneg _
        have hsq1 : 0 ≤ (d 1) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (d 2) ^ 2 := sq_nonneg _
        have hd0_sq : (d 0) ^ 2 = 0 := by nlinarith
        have hd1_sq : (d 1) ^ 2 = 0 := by nlinarith
        have hd2_sq : (d 2) ^ 2 = 0 := by nlinarith
        have hd0 : d 0 = 0 := sq_eq_zero_iff.mp hd0_sq
        have hd1 : d 1 = 0 := sq_eq_zero_iff.mp hd1_sq
        have hd2 : d 2 = 0 := sq_eq_zero_iff.mp hd2_sq
        have hd_zero : d = 0 := by
          ext k
          fin_cases k
          · exact hd0
          · exact hd1
          · exact hd2
        exact hDisjAll p.1 p.2 (sub_eq_zero.mp hd_zero)
      exact ne_of_gt (pow_pos (Real.sqrt_pos.mpr hQ_pos) 3)
    exact hc_num.div hc_den hden_ne
  have hIntInner : ∀ (η : ℝ), 0 < η → ∀ (s y₁ y₂ : ℝ),
      IntervalIntegrable (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
        MeasureTheory.volume y₁ y₂ := by
    intro η hη s y₁ y₂
    exact ((hContK η hη).comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₁ y₂
  have hContOuter : ∀ (η : ℝ), 0 < η → ∀ (y₁ y₂ : ℝ),
      Continuous (fun s =>
        intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
          y₁ y₂ MeasureTheory.volume) := by
    intro η hη y₁ y₂
    have hCu : Continuous (Function.uncurry (f6bpgCompressedKernel γ₁ γ₂ η)) := by
      have heq : Function.uncurry (f6bpgCompressedKernel γ₁ γ₂ η) =
          fun p : ℝ × ℝ => f6bpgCompressedKernel γ₁ γ₂ η p.1 p.2 := by
        funext ⟨_, _⟩; rfl
      rw [heq]
      exact hContK η hη
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := f6bpgCompressedKernel γ₁ γ₂ η) hCu y₁ y₂
  have hIntOuter : ∀ (η : ℝ), 0 < η → ∀ (x₁ x₂ y₁ y₂ : ℝ),
      IntervalIntegrable
        (fun s =>
          intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
            y₁ y₂ MeasureTheory.volume)
        MeasureTheory.volume x₁ x₂ :=
    fun η hη x₁ x₂ y₁ y₂ => (hContOuter η hη y₁ y₂).intervalIntegrable x₁ x₂
  let N₁ : ℝ := (V₁.length : ℝ)
  let N₂ : ℝ := (V₂.length : ℝ)
  have hN₁_ge1 : 1 ≤ V₁.length := by omega
  have hN₂_ge1 : 1 ≤ V₂.length := by omega
  have hN₁_pos : 0 < N₁ := by dsimp [N₁]; exact_mod_cast (show 0 < V₁.length by omega)
  have hN₂_pos : 0 < N₂ := by dsimp [N₂]; exact_mod_cast (show 0 < V₂.length by omega)
  let cellInt : Fin V₁.length → Fin V₂.length → ℝ → ℝ := fun i j η =>
    (1 / (4 * Real.pi)) *
      intervalIntegral
        (fun s =>
          intervalIntegral
            (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
            (2 * Real.pi * (j.val : ℝ) / N₂)
            (2 * Real.pi * ((j.val : ℝ) + 1) / N₂)
            MeasureTheory.volume)
        (2 * Real.pi * (i.val : ℝ) / N₁)
        (2 * Real.pi * ((i.val : ℝ) + 1) / N₁)
        MeasureTheory.volume
  classical
  let L_cell : Fin V₁.length → Fin V₂.length → ℝ := fun i j =>
    if h : ∃ c ∈ crs, c.1 = i.val ∧ c.2.1 = j.val then
      ((Classical.choose h).2.2 : ℝ) / 2
    else 0
  have hSumEq : ∑ i : Fin V₁.length, ∑ j : Fin V₂.length, L_cell i j =
      (((crs.map (fun c => c.2.2)).sum : ℤ) : ℝ) / 2 := by
    apply hSumId L_cell
    · intro i j hnot
      have hne : ¬ ∃ c ∈ crs, c.1 = i.val ∧ c.2.1 = j.val := by
        rintro ⟨c, hc, hc1, hc2⟩
        exact hnot (List.mem_map.mpr ⟨c, hc, Prod.ext hc1 hc2⟩)
      simp only [L_cell, hne, ↓reduceDIte]
    · intro c hc hi hj
      have hex : ∃ c' ∈ crs, c'.1 = c.1 ∧ c'.2.1 = c.2.1 := ⟨c, hc, rfl, rfl⟩
      simp only [L_cell, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have hN0 : crs.Nodup := List.Nodup.of_map _ hNodup
      have hchoose_eq : Classical.choose hex = c :=
        (List.nodup_map_iff_inj_on hN0).mp hNodup
          (Classical.choose hex) hspec.1 c hc (Prod.ext hspec.2.1 hspec.2.2)
      rw [hchoose_eq]
  have hCellLim : ∀ (i : Fin V₁.length) (j : Fin V₂.length),
      Filter.Tendsto (cellInt i j) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L_cell i j)) := by
    intro i j
    by_cases hex : ∃ c ∈ crs, c.1 = i.val ∧ c.2.1 = j.val
    · have hL_eq : L_cell i j = ((Classical.choose hex).2.2 : ℝ) / 2 := by
        simp only [L_cell, hex, ↓reduceDIte]
      rw [hL_eq]
      set c := Classical.choose hex
      obtain ⟨hc_mem, hc1, hc2⟩ := Classical.choose_spec hex
      obtain ⟨hi_c, hj_c, hσ⟩ := hCrsMem c hc_mem
      obtain ⟨s_c, t_c, hs_lo, hs_hi, ht_lo, ht_hi, hxy_eq, hsign, hiso⟩ :=
        hCrossIso c hc_mem hi_c hj_c
      let p₁ : R3 := V₁[c.1]'hi_c
      let p₂ : R3 := V₁[(c.1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_c))
      let q₁ : R3 := V₂[c.2.1]'hj_c
      let q₂ : R3 := V₂[(c.2.1 + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj_c))
      let w₁ : R3 := (N₁ / (2 * Real.pi)) • (p₂ - p₁)
      let w₂ : R3 := (N₂ / (2 * Real.pi)) • (q₂ - q₁)
      let H₀ : ℝ := γ₁ s_c 2 - γ₂ t_c 2
      let a₁ : ℝ := 2 * Real.pi * (c.1 : ℝ) / N₁
      let b₁ : ℝ := 2 * Real.pi * ((c.1 : ℝ) + 1) / N₁
      let a₂ : ℝ := 2 * Real.pi * (c.2.1 : ℝ) / N₂
      let b₂ : ℝ := 2 * Real.pi * ((c.2.1 : ℝ) + 1) / N₂
      let δ_u : ℝ := ε * Real.pi / N₁
      let δ_v : ℝ := ε * Real.pi / N₂
      have hδu_pos : 0 < δ_u := by dsimp [δ_u]; positivity
      have hδv_pos : 0 < δ_v := by dsimp [δ_v]; positivity
      have h2piN₁ : 0 < 2 * Real.pi / N₁ := div_pos h2pi_pos hN₁_pos
      have h2piN₂ : 0 < 2 * Real.pi / N₂ := div_pos h2pi_pos hN₂_pos
      have hs_sub_gt : ((c.1 : ℝ) + ε) * (2 * Real.pi) / N₁ < s_c - δ_u := by
        have hstep : ((c.1 : ℝ) + ε) * (2 * Real.pi) / N₁ + δ_u <
            ((c.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₁ := by
          dsimp [δ_u]
          have hmul : 0 < ε * (Real.pi / N₁) := mul_pos hε_pos (div_pos Real.pi_pos hN₁_pos)
          linarith [show ((c.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₁ -
              (((c.1 : ℝ) + ε) * (2 * Real.pi) / N₁ + ε * Real.pi / N₁) =
              ε * (Real.pi / N₁) by ring]
        linarith
      have hs_add_lt : s_c + δ_u < ((c.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ := by
        have hstep : ((c.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₁ + δ_u <
            ((c.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ := by
          dsimp [δ_u]
          have hmul : 0 < ε * (Real.pi / N₁) := mul_pos hε_pos (div_pos Real.pi_pos hN₁_pos)
          linarith [show ((c.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ -
              (((c.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₁ + ε * Real.pi / N₁) =
              ε * (Real.pi / N₁) by ring]
        linarith
      have ht_sub_gt : ((c.2.1 : ℝ) + ε) * (2 * Real.pi) / N₂ < t_c - δ_v := by
        have hstep : ((c.2.1 : ℝ) + ε) * (2 * Real.pi) / N₂ + δ_v <
            ((c.2.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₂ := by
          dsimp [δ_v]
          have hmul : 0 < ε * (Real.pi / N₂) := mul_pos hε_pos (div_pos Real.pi_pos hN₂_pos)
          linarith [show ((c.2.1 : ℝ) + 2 * ε) * (2 * Real.pi) / N₂ -
              (((c.2.1 : ℝ) + ε) * (2 * Real.pi) / N₂ + ε * Real.pi / N₂) =
              ε * (Real.pi / N₂) by ring]
        linarith
      have ht_add_lt : t_c + δ_v < ((c.2.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ := by
        have hstep : ((c.2.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₂ + δ_v <
            ((c.2.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ := by
          dsimp [δ_v]
          have hmul : 0 < ε * (Real.pi / N₂) := mul_pos hε_pos (div_pos Real.pi_pos hN₂_pos)
          linarith [show ((c.2.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ -
              (((c.2.1 : ℝ) + 1 - 2 * ε) * (2 * Real.pi) / N₂ + ε * Real.pi / N₂) =
              ε * (Real.pi / N₂) by ring]
        linarith
      have ha₁_lt : a₁ < ((c.1 : ℝ) + ε) * (2 * Real.pi) / N₁ := by
        dsimp [a₁]
        have hmul : 0 < ε * (2 * Real.pi / N₁) := mul_pos hε_pos h2piN₁
        linarith [show ((c.1 : ℝ) + ε) * (2 * Real.pi) / N₁ -
            2 * Real.pi * (c.1 : ℝ) / N₁ = ε * (2 * Real.pi / N₁) by ring]
      have hb₁_gt : ((c.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ < b₁ := by
        dsimp [b₁]
        have hmul : 0 < ε * (2 * Real.pi / N₁) := mul_pos hε_pos h2piN₁
        linarith [show 2 * Real.pi * ((c.1 : ℝ) + 1) / N₁ -
            ((c.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ = ε * (2 * Real.pi / N₁) by ring]
      have ha₂_lt : a₂ < ((c.2.1 : ℝ) + ε) * (2 * Real.pi) / N₂ := by
        dsimp [a₂]
        have hmul : 0 < ε * (2 * Real.pi / N₂) := mul_pos hε_pos h2piN₂
        linarith [show ((c.2.1 : ℝ) + ε) * (2 * Real.pi) / N₂ -
            2 * Real.pi * (c.2.1 : ℝ) / N₂ = ε * (2 * Real.pi / N₂) by ring]
      have hb₂_gt : ((c.2.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ < b₂ := by
        dsimp [b₂]
        have hmul : 0 < ε * (2 * Real.pi / N₂) := mul_pos hε_pos h2piN₂
        linarith [show 2 * Real.pi * ((c.2.1 : ℝ) + 1) / N₂ -
            ((c.2.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ = ε * (2 * Real.pi / N₂) by ring]
      let rectInt : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ y₁ y₂ η =>
        (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun s =>
              intervalIntegral
                (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                y₁ y₂ MeasureTheory.volume)
            x₁ x₂ MeasureTheory.volume
      have hLim_left : Filter.Tendsto (rectInt a₁ (s_c - δ_u) a₂ b₂)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hFarVanish γ₁ γ₂ a₁ (s_c - δ_u) a₂ b₂ hSm₁ hSm₂
          (by linarith) (by linarith) ?_
        intro s hs t ht
        exact hiso s ⟨hs.1, by linarith [hs.2]⟩ t ht
          (fun heq => by have := congr_arg Prod.fst heq; linarith [hs.2])
      have hLim_right : Filter.Tendsto (rectInt (s_c + δ_u) b₁ a₂ b₂)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hFarVanish γ₁ γ₂ (s_c + δ_u) b₁ a₂ b₂ hSm₁ hSm₂
          (by linarith) (by linarith) ?_
        intro s hs t ht
        exact hiso s ⟨by linarith [hs.1], hs.2⟩ t ht
          (fun heq => by have := congr_arg Prod.fst heq; linarith [hs.1])
      have hLim_bot : Filter.Tendsto (rectInt (s_c - δ_u) (s_c + δ_u) a₂ (t_c - δ_v))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hFarVanish γ₁ γ₂ (s_c - δ_u) (s_c + δ_u) a₂ (t_c - δ_v) hSm₁ hSm₂
          (by linarith) (by linarith) ?_
        intro s hs t ht
        exact hiso s ⟨by linarith [hs.1], by linarith [hs.2]⟩
          t ⟨ht.1, by linarith [ht.2]⟩
          (fun heq => by have := congr_arg Prod.snd heq; linarith [ht.2])
      have hLim_top : Filter.Tendsto (rectInt (s_c - δ_u) (s_c + δ_u) (t_c + δ_v) b₂)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hFarVanish γ₁ γ₂ (s_c - δ_u) (s_c + δ_u) (t_c + δ_v) b₂ hSm₁ hSm₂
          (by linarith) (by linarith) ?_
        intro s hs t ht
        exact hiso s ⟨by linarith [hs.1], by linarith [hs.2]⟩
          t ⟨by linarith [ht.1], ht.2⟩
          (fun heq => by have := congr_arg Prod.snd heq; linarith [ht.1])
      have hBoxEq : ∀ η : ℝ,
          rectInt (s_c - δ_u) (s_c + δ_u) (t_c - δ_v) (t_c + δ_v) η =
            (1 / (4 * Real.pi)) *
              intervalIntegral
                (fun u =>
                  intervalIntegral
                    (fun v =>
                      f6bpgAffineBoxKernel
                        (w₁ 0) (w₁ 1) (w₁ 2) (w₂ 0) (w₂ 1) (w₂ 2) H₀ η u v)
                    (-δ_v) δ_v MeasureTheory.volume)
                (-δ_u) δ_u MeasureTheory.volume := by
        intro η
        dsimp only [rectInt]
        congr 1
        have hshift_u :
            intervalIntegral
              (fun s =>
                intervalIntegral
                  (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                  (t_c - δ_v) (t_c + δ_v) MeasureTheory.volume)
              (s_c - δ_u) (s_c + δ_u) MeasureTheory.volume =
            intervalIntegral
              (fun u =>
                intervalIntegral
                  (fun t => f6bpgCompressedKernel γ₁ γ₂ η (u + s_c) t)
                  (t_c - δ_v) (t_c + δ_v) MeasureTheory.volume)
              (-δ_u) δ_u MeasureTheory.volume := by
          have hcomp := intervalIntegral.integral_comp_add_right
            (a := -δ_u) (b := δ_u)
            (fun s =>
              intervalIntegral
                (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                (t_c - δ_v) (t_c + δ_v) MeasureTheory.volume) s_c
          rw [show -δ_u + s_c = s_c - δ_u by ring,
              show δ_u + s_c = s_c + δ_u by ring] at hcomp
          exact hcomp.symm
        rw [hshift_u]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by linarith)] at hu
        have hshift_v :
            intervalIntegral
              (fun t => f6bpgCompressedKernel γ₁ γ₂ η (u + s_c) t)
              (t_c - δ_v) (t_c + δ_v) MeasureTheory.volume =
            intervalIntegral
              (fun v => f6bpgCompressedKernel γ₁ γ₂ η (u + s_c) (v + t_c))
              (-δ_v) δ_v MeasureTheory.volume := by
          have hcomp := intervalIntegral.integral_comp_add_right
            (a := -δ_v) (b := δ_v)
            (fun t => f6bpgCompressedKernel γ₁ γ₂ η (u + s_c) t) t_c
          rw [show -δ_v + t_c = t_c - δ_v by ring,
              show δ_v + t_c = t_c + δ_v by ring] at hcomp
          exact hcomp.symm
        dsimp only
        rw [hshift_v]
        apply intervalIntegral.integral_congr
        intro v hv
        dsimp only
        rw [Set.uIcc_of_le (by linarith)] at hv
        let i_c : Fin V₁.length := ⟨c.1, hi_c⟩
        let j_c : Fin V₂.length := ⟨c.2.1, hj_c⟩
        have hsc_1 : ((i_c.val : ℝ) + ε) * (2 * Real.pi) / N₁ < s_c := by
          change ((c.1 : ℝ) + ε) * (2 * Real.pi) / N₁ < s_c; linarith
        have hsc_2 : s_c < ((i_c.val : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ := by
          change s_c < ((c.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₁; linarith
        have hus_1 : ((i_c.val : ℝ) + ε) * (2 * Real.pi) / N₁ < u + s_c := by
          change ((c.1 : ℝ) + ε) * (2 * Real.pi) / N₁ < u + s_c; linarith [hu.1]
        have hus_2 : u + s_c < ((i_c.val : ℝ) + 1 - ε) * (2 * Real.pi) / N₁ := by
          change u + s_c < ((c.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₁; linarith [hu.2]
        have htc_1 : ((j_c.val : ℝ) + ε) * (2 * Real.pi) / N₂ < t_c := by
          change ((c.2.1 : ℝ) + ε) * (2 * Real.pi) / N₂ < t_c; linarith
        have htc_2 : t_c < ((j_c.val : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ := by
          change t_c < ((c.2.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₂; linarith
        have hvt_1 : ((j_c.val : ℝ) + ε) * (2 * Real.pi) / N₂ < v + t_c := by
          change ((c.2.1 : ℝ) + ε) * (2 * Real.pi) / N₂ < v + t_c; linarith [hv.1]
        have hvt_2 : v + t_c < ((j_c.val : ℝ) + 1 - ε) * (2 * Real.pi) / N₂ := by
          change v + t_c < ((c.2.1 : ℝ) + 1 - ε) * (2 * Real.pi) / N₂; linarith [hv.2]
        obtain ⟨hγ₁_sc, _, _⟩ := (hTri₁ i_c).1 s_c hsc_1 hsc_2
        obtain ⟨hγ₁_u, hdγ₁_u, _⟩ := (hTri₁ i_c).1 (u + s_c) hus_1 hus_2
        obtain ⟨hγ₂_tc, _, _⟩ := (hTri₂ j_c).1 t_c htc_1 htc_2
        obtain ⟨hγ₂_v, hdγ₂_v, _⟩ := (hTri₂ j_c).1 (v + t_c) hvt_1 hvt_2
        have hcoord₁ : ∀ k : Fin 3, γ₁ (u + s_c) k = γ₁ s_c k + u * w₁ k := by
          intro k
          dsimp only [γ₁]
          rw [hγ₁_u, hγ₁_sc]
          change p₁ k + (N₁ * (u + s_c) / (2 * Real.pi) - (c.1 : ℝ)) * (p₂ k - p₁ k) =
            (p₁ k + (N₁ * s_c / (2 * Real.pi) - (c.1 : ℝ)) * (p₂ k - p₁ k)) +
              u * ((N₁ / (2 * Real.pi)) * (p₂ k - p₁ k))
          ring
        have hcoord₂ : ∀ k : Fin 3, γ₂ (v + t_c) k = γ₂ t_c k + v * w₂ k := by
          intro k
          dsimp only [γ₂]
          rw [hγ₂_v, hγ₂_tc]
          change q₁ k + (N₂ * (v + t_c) / (2 * Real.pi) - (c.2.1 : ℝ)) * (q₂ k - q₁ k) =
            (q₁ k + (N₂ * t_c / (2 * Real.pi) - (c.2.1 : ℝ)) * (q₂ k - q₁ k)) +
              v * ((N₂ / (2 * Real.pi)) * (q₂ k - q₁ k))
          ring
        have hxy0 : γ₁ s_c 0 = γ₂ t_c 0 := congr_arg Prod.fst hxy_eq
        have hxy1 : γ₁ s_c 1 = γ₂ t_c 1 := congr_arg Prod.snd hxy_eq
        have hd0 : (γ₁ (u + s_c) - γ₂ (v + t_c)) 0 = u * w₁ 0 - v * w₂ 0 := by
          change γ₁ (u + s_c) 0 - γ₂ (v + t_c) 0 = u * w₁ 0 - v * w₂ 0
          rw [hcoord₁ 0, hcoord₂ 0, hxy0]; ring
        have hd1 : (γ₁ (u + s_c) - γ₂ (v + t_c)) 1 = u * w₁ 1 - v * w₂ 1 := by
          change γ₁ (u + s_c) 1 - γ₂ (v + t_c) 1 = u * w₁ 1 - v * w₂ 1
          rw [hcoord₁ 1, hcoord₂ 1, hxy1]; ring
        have hd2 : (γ₁ (u + s_c) - γ₂ (v + t_c)) 2 = H₀ + u * w₁ 2 - v * w₂ 2 := by
          change γ₁ (u + s_c) 2 - γ₂ (v + t_c) 2 = H₀ + u * w₁ 2 - v * w₂ 2
          rw [hcoord₁ 2, hcoord₂ 2]; dsimp [H₀]; ring
        unfold f6bpgCompressedKernel f6bpgAffineBoxKernel
        dsimp only
        have hdγ₁_eq : deriv γ₁ (u + s_c) = w₁ := hdγ₁_u
        have hdγ₂_eq : deriv γ₂ (v + t_c) = w₂ := hdγ₂_v
        rw [hdγ₁_eq, hdγ₂_eq]
        unfold det3Vec
        rw [hd0, hd1, hd2]
        refine congr_arg (· / _) ?_
        ring
      have hLim_box : Filter.Tendsto (rectInt (s_c - δ_u) (s_c + δ_u) (t_c - δ_v) (t_c + δ_v))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((c.2.2 : ℝ) / 2)) := by
        have hAff := f6b_affine_crossing_box_arctan_limit
          (w₁ 0) (w₁ 1) (w₁ 2) (w₂ 0) (w₂ 1) (w₂ 2) H₀ δ_u δ_v c.2.2
          hσ hδu_pos hδv_pos hsign
        rwa [← funext hBoxEq] at hAff
      have hSplit : ∀ η : ℝ, 0 < η →
          rectInt a₁ (s_c - δ_u) a₂ b₂ η +
            rectInt (s_c + δ_u) b₁ a₂ b₂ η +
            rectInt (s_c - δ_u) (s_c + δ_u) a₂ (t_c - δ_v) η +
            rectInt (s_c - δ_u) (s_c + δ_u) (t_c + δ_v) b₂ η +
            rectInt (s_c - δ_u) (s_c + δ_u) (t_c - δ_v) (t_c + δ_v) η =
          cellInt i j η := by
        intro η hη
        have hcell_eq : cellInt i j η = rectInt a₁ b₁ a₂ b₂ η := by
          dsimp only [cellInt, rectInt, a₁, b₁, a₂, b₂]
          rw [hc1, hc2]
        rw [hcell_eq]
        have hout1 := intervalIntegral.integral_add_adjacent_intervals
          (hIntOuter η hη a₁ (s_c - δ_u) a₂ b₂)
          (hIntOuter η hη (s_c - δ_u) (s_c + δ_u) a₂ b₂)
        have hout2 := intervalIntegral.integral_add_adjacent_intervals
          (hIntOuter η hη a₁ (s_c + δ_u) a₂ b₂)
          (hIntOuter η hη (s_c + δ_u) b₁ a₂ b₂)
        have hin_split : ∀ s : ℝ,
            intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              a₂ b₂ MeasureTheory.volume =
            (intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              a₂ (t_c - δ_v) MeasureTheory.volume +
             intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              (t_c - δ_v) (t_c + δ_v) MeasureTheory.volume) +
            intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
              (t_c + δ_v) b₂ MeasureTheory.volume := by
          intro s
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hIntInner η hη s a₂ (t_c - δ_v))
            (hIntInner η hη s (t_c - δ_v) (t_c + δ_v))
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            (hIntInner η hη s a₂ (t_c + δ_v))
            (hIntInner η hη s (t_c + δ_v) b₂)
          linarith
        have hmid :
            intervalIntegral
              (fun s =>
                intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                  a₂ b₂ MeasureTheory.volume)
              (s_c - δ_u) (s_c + δ_u) MeasureTheory.volume =
            (intervalIntegral
              (fun s =>
                intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                  a₂ (t_c - δ_v) MeasureTheory.volume)
              (s_c - δ_u) (s_c + δ_u) MeasureTheory.volume +
             intervalIntegral
              (fun s =>
                intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                  (t_c - δ_v) (t_c + δ_v) MeasureTheory.volume)
              (s_c - δ_u) (s_c + δ_u) MeasureTheory.volume) +
            intervalIntegral
              (fun s =>
                intervalIntegral (fun t => f6bpgCompressedKernel γ₁ γ₂ η s t)
                  (t_c + δ_v) b₂ MeasureTheory.volume)
              (s_c - δ_u) (s_c + δ_u) MeasureTheory.volume := by
          simp_rw [hin_split]
          rw [intervalIntegral.integral_add
                ((hIntOuter η hη (s_c - δ_u) (s_c + δ_u) a₂ (t_c - δ_v)).add
                  (hIntOuter η hη (s_c - δ_u) (s_c + δ_u) (t_c - δ_v) (t_c + δ_v)))
                (hIntOuter η hη (s_c - δ_u) (s_c + δ_u) (t_c + δ_v) b₂),
              intervalIntegral.integral_add
                (hIntOuter η hη (s_c - δ_u) (s_c + δ_u) a₂ (t_c - δ_v))
                (hIntOuter η hη (s_c - δ_u) (s_c + δ_u) (t_c - δ_v) (t_c + δ_v))]
        dsimp only [rectInt]
        rw [← hout2, ← hout1, hmid]
        ring
      have hSum5 := (((hLim_left.add hLim_right).add hLim_bot).add hLim_top).add hLim_box
      rw [show (0 : ℝ) + 0 + 0 + 0 + (c.2.2 : ℝ) / 2 = (c.2.2 : ℝ) / 2 by ring] at hSum5
      exact hSum5.congr' (eventually_nhdsWithin_of_forall hSplit)
    · have hL_eq : L_cell i j = 0 := by simp only [L_cell, hex, ↓reduceDIte]
      rw [hL_eq]
      have hnot_mem : (i.val, j.val) ∉ crs.map (fun c => (c.1, c.2.1)) := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨c, hc, heq⟩
        exact hex ⟨c, hc, congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩
      have ha₁_le : 2 * Real.pi * (i.val : ℝ) / N₁ ≤ 2 * Real.pi * ((i.val : ℝ) + 1) / N₁ :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hN₁_pos.le
      have ha₂_le : 2 * Real.pi * (j.val : ℝ) / N₂ ≤ 2 * Real.pi * ((j.val : ℝ) + 1) / N₂ :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hN₂_pos.le
      exact hFarVanish γ₁ γ₂
        (2 * Real.pi * (i.val : ℝ) / N₁) (2 * Real.pi * ((i.val : ℝ) + 1) / N₁)
        (2 * Real.pi * (j.val : ℝ) / N₂) (2 * Real.pi * ((j.val : ℝ) + 1) / N₂)
        hSm₁ hSm₂ ha₁_le ha₂_le (hNonCross i j hnot_mem)
  have hGridLim :
      Filter.Tendsto
        (fun η : ℝ => ∑ i : Fin V₁.length, ∑ j : Fin V₂.length, cellInt i j η)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i : Fin V₁.length, ∑ j : Fin V₂.length, L_cell i j)) :=
    tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => hCellLim i j))
  have hEvConst :
      (fun η : ℝ => ∑ i : Fin V₁.length, ∑ j : Fin V₂.length, cellInt i j η) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      (fun _ : ℝ => gaussLinking γ₁ γ₂) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    exact (hVertComp hGauss γ₁ γ₂ V₁.length V₂.length
      hSm₁ hPer₁ hSm₂ hPer₂ hDisj3D hN₁_ge1 hN₂_ge1 η hη).symm
  have hConstLim :
      Filter.Tendsto (fun _ : ℝ => gaussLinking γ₁ γ₂)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i : Fin V₁.length, ∑ j : Fin V₂.length, L_cell i j)) :=
    hGridLim.congr' hEvConst
  have hEq : gaussLinking γ₁ γ₂ = ∑ i : Fin V₁.length, ∑ j : Fin V₂.length, L_cell i j :=
    tendsto_nhds_unique tendsto_const_nhds hConstLim
  rw [hEq, hSumEq]

