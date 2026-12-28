import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part61
import Submission.ConwayDiagram.SharedPL.Part62
import Submission.ConwayDiagram.SharedPL.Part63

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem normalized_extruded_bicone_to_square_drum (hPL_comp : ∀ (Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3),
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv →
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv →
      IsGlobalPLHomeoR3 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv))
    (hBoxExt : BoxTetExtensionSpec)
    (hWind : WindingEngineSpec)
    (hPoly2D : RelPolyHomeo2DSpec)
    (R₀ bx by_ tx ty : ℝ) (Q₀ : List (ℝ × ℝ))
    (hR₀ : 2 < R₀)
    (hbx : |bx| < R₀ / 2) (hby : |by_| < R₀ / 2)
    (htx : |tx| < R₀ / 2) (hty : |ty| < R₀ / 2)
    (hSimp : IsSimplePoly2D Q₀)
    (hBound : ∀ p ∈ Q₀, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) :
    ∃ Ψ_box Ψ_box_inv : R3 → R3,
      IsGlobalPLHomeoR3 Ψ_box Ψ_box_inv ∧
      Ψ_box '' extrudedBiconeSurf Q₀ (-1 / 2) (1 / 2)
          (BraidClosure.mkR3 bx by_ (-1)) (BraidClosure.mkR3 tx ty 1) =
        extrudedBiconeSurf (squareLoop2D 1) (-1 / 2) (1 / 2)
          (BraidClosure.mkR3 0 0 (-1)) (BraidClosure.mkR3 0 0 1) :=
by
  classical
  have _ : |bx| < R₀ / 2 ∧ |by_| < R₀ / 2 ∧ |tx| < R₀ / 2 ∧ |ty| < R₀ / 2 := ⟨hbx, hby, htx, hty⟩
  have hR₀_pos : 0 < R₀ := by linarith
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (r : ℝ) (a : R3) (i : Fin 3), (r • a) i = r * a i := fun _ _ _ => rfl
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2; ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_vec, _⟩ := global_pa_lattice_and_mcshane_approx
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c
  have hGPA_coord0 : IsGlobalPA (fun x : R3 => x 0) := by
    have h := hGPA_aff (BraidClosure.mkR3 1 0 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) = (fun x : R3 => x 0) := by
      funext x; rw [hInnerEq, hMk0, hMk1, hMk2]; ring
    rwa [hEq] at h
  have hGPA_coord1 : IsGlobalPA (fun x : R3 => x 1) := by
    have h := hGPA_aff (BraidClosure.mkR3 0 1 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) = (fun x : R3 => x 1) := by
      funext x; rw [hInnerEq, hMk0, hMk1, hMk2]; ring
    rwa [hEq] at h
  have hGPA_coord2 : IsGlobalPA (fun x : R3 => x 2) := by
    have h := hGPA_aff (BraidClosure.mkR3 0 0 1) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) = (fun x : R3 => x 2) := by
      funext x; rw [hInnerEq, hMk0, hMk1, hMk2]; ring
    rwa [hEq] at h
  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).1
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.2

  have hStrictOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
    intro H
    induction H with
    | nil =>
      have heq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
        ext x; simp
      rw [heq]; exact isOpen_univ
    | cons p rest ih =>
      have heq : {x : R3 | ∀ q ∈ (p :: rest : PolyCell3), inner ℝ q.1 x < q.2} =
          {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ rest, inner ℝ q.1 x < q.2} := by
        ext x; simp
      change IsOpen {x : R3 | ∀ q ∈ (p :: rest : PolyCell3), inner ℝ q.1 x < q.2}
      rw [heq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  let cubeCell : ℝ → PolyCell3 := fun R =>
    [(BraidClosure.mkR3 (-1) 0 0, R), (BraidClosure.mkR3 1 0 0, R),
     (BraidClosure.mkR3 0 (-1) 0, R), (BraidClosure.mkR3 0 1 0, R),
     (BraidClosure.mkR3 0 0 (-1), R), (BraidClosure.mkR3 0 0 1, R)]
  have hCubePart : ∀ R : ℝ, 0 < R → IsPolyCellPartition (closedCube3 R) [cubeCell R] := by
    intro R hR
    have hSet : polyCellSet (cubeCell R) = closedCube3 R := by
      ext x
      constructor
      · intro hx i
        have h0a := hx (BraidClosure.mkR3 (-1) 0 0, R) (by simp [cubeCell])
        have h0b := hx (BraidClosure.mkR3 1 0 0, R) (by simp [cubeCell])
        have h1a := hx (BraidClosure.mkR3 0 (-1) 0, R) (by simp [cubeCell])
        have h1b := hx (BraidClosure.mkR3 0 1 0, R) (by simp [cubeCell])
        have h2a := hx (BraidClosure.mkR3 0 0 (-1), R) (by simp [cubeCell])
        have h2b := hx (BraidClosure.mkR3 0 0 1, R) (by simp [cubeCell])
        rw [hInnerEq, hMk0, hMk1, hMk2] at h0a h0b h1a h1b h2a h2b
        dsimp only at h0a h0b h1a h1b h2a h2b
        fin_cases i
        · change |x 0| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 1| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 2| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro hx p hp
        have h0 := abs_le.mp (hx 0)
        have h1 := abs_le.mp (hx 1)
        have h2 := abs_le.mp (hx 2)
        simp only [cubeCell, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          { dsimp only; rw [hInnerEq, hMk0, hMk1, hMk2]; linarith }
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      subst hH
      have hSub : {x : R3 | ∀ p ∈ cubeCell R, inner ℝ p.1 x < p.2} ⊆ polyCellSet (cubeCell R) :=
        fun _ hx p hp => le_of_lt (hx p hp)
      refine ⟨0, interior_maximal hSub (hStrictOpen (cubeCell R)) ?_⟩
      intro p hp
      simp only [cubeCell, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        { simp only [inner_zero_right]; exact hR }
    · intro i j hij
      exfalso
      have hi1 : i.val < 1 := i.isLt
      have hj1 : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp [hSet]

  have hContMkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc0
    · exact hc1
    · exact hc2

  let η_bot : ℝ → ℝ := fun z => max 0 (min (z + 2) (-1 - 2 * z))
  let η_top : ℝ → ℝ := fun z => max 0 (min (2 - z) (2 * z - 1))
  let φ_sh0 : R3 → ℝ := fun x => x 0 - bx * η_bot (x 2) - tx * η_top (x 2)
  let φ_sh1 : R3 → ℝ := fun x => x 1 - by_ * η_bot (x 2) - ty * η_top (x 2)
  let ψ_sh0 : R3 → ℝ := fun y => y 0 + bx * η_bot (y 2) + tx * η_top (y 2)
  let ψ_sh1 : R3 → ℝ := fun y => y 1 + by_ * η_bot (y 2) + ty * η_top (y 2)
  let Φ_shear : R3 → R3 := fun x => BraidClosure.mkR3 (φ_sh0 x) (φ_sh1 x) (x 2)
  let Φ_shear_inv : R3 → R3 := fun y => BraidClosure.mkR3 (ψ_sh0 y) (ψ_sh1 y) (y 2)

  have hGPA_η_bot : IsGlobalPA (fun x : R3 => η_bot (x 2)) :=
    hGPA_max (hGPA_const 0)
      (hGPA_min (hGPA_add hGPA_coord2 (hGPA_const 2))
        (hGPA_sub (hGPA_const (-1)) (hGPA_smul 2 _ hGPA_coord2)))
  have hGPA_η_top : IsGlobalPA (fun x : R3 => η_top (x 2)) :=
    hGPA_max (hGPA_const 0)
      (hGPA_min (hGPA_sub (hGPA_const 2) hGPA_coord2)
        (hGPA_sub (hGPA_smul 2 _ hGPA_coord2) (hGPA_const 1)))
  have hGPA_φ0 : IsGlobalPA φ_sh0 :=
    hGPA_sub (hGPA_sub hGPA_coord0 (hGPA_smul bx _ hGPA_η_bot)) (hGPA_smul tx _ hGPA_η_top)
  have hGPA_φ1 : IsGlobalPA φ_sh1 :=
    hGPA_sub (hGPA_sub hGPA_coord1 (hGPA_smul by_ _ hGPA_η_bot)) (hGPA_smul ty _ hGPA_η_top)
  have hGPA_ψ0 : IsGlobalPA ψ_sh0 :=
    hGPA_add (hGPA_add hGPA_coord0 (hGPA_smul bx _ hGPA_η_bot)) (hGPA_smul tx _ hGPA_η_top)
  have hGPA_ψ1 : IsGlobalPA ψ_sh1 :=
    hGPA_add (hGPA_add hGPA_coord1 (hGPA_smul by_ _ hGPA_η_bot)) (hGPA_smul ty _ hGPA_η_top)

  have hPL_shear : IsGlobalPLHomeoR3 Φ_shear Φ_shear_inv := by
    refine ⟨hContMkR3 hGPA_φ0.1 hGPA_φ1.1 hGPA_coord2.1,
      hContMkR3 hGPA_ψ0.1 hGPA_ψ1.1 hGPA_coord2.1, ?_, ?_, ?_⟩
    · intro x
      refine hExtR3 ?_ ?_ ?_
      · dsimp only [Φ_shear_inv, Φ_shear, ψ_sh0, φ_sh0]; rw [hMk0, hMk0, hMk2]; ring
      · dsimp only [Φ_shear_inv, Φ_shear, ψ_sh1, φ_sh1]; rw [hMk1, hMk1, hMk2]; ring
      · dsimp only [Φ_shear_inv, Φ_shear]; rw [hMk2, hMk2]
    · intro y
      refine hExtR3 ?_ ?_ ?_
      · dsimp only [Φ_shear, Φ_shear_inv, φ_sh0, ψ_sh0]; rw [hMk0, hMk0, hMk2]; ring
      · dsimp only [Φ_shear, Φ_shear_inv, φ_sh1, ψ_sh1]; rw [hMk1, hMk1, hMk2]; ring
      · dsimp only [Φ_shear, Φ_shear_inv]; rw [hMk2, hMk2]
    · intro R hR
      have hPart := hCubePart R hR
      exact ⟨hGPA_vec (closedCube3 R) _ φ_sh0 φ_sh1 (fun x => x 2) hPart hGPA_φ0 hGPA_φ1 hGPA_coord2,
             hGPA_vec (closedCube3 R) _ ψ_sh0 ψ_sh1 (fun y => y 2) hPart hGPA_ψ0 hGPA_ψ1 hGPA_coord2⟩

  have hEta_bot_seg : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let z := (1 - α) * (-1) + α * (-1 / 2)
      η_bot z = 1 - α ∧ η_top z = 0 := by
    intro α ⟨hα0, hα1⟩
    dsimp only [η_bot, η_top]
    refine ⟨?_, ?_⟩
    · rw [min_eq_right (by linarith), show -1 - 2 * ((1 - α) * (-1) + α * (-1 / 2)) = 1 - α by ring]
      exact max_eq_right (by linarith)
    · exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

  have hEta_mid : ∀ z : ℝ, -1 / 2 ≤ z → z ≤ 1 / 2 → η_bot z = 0 ∧ η_top z = 0 := by
    intro z hlo hhi
    exact ⟨max_eq_left (le_trans (min_le_right _ _) (by linarith)),
           max_eq_left (le_trans (min_le_right _ _) (by linarith))⟩

  have hEta_top_seg : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let z := (1 - α) * 1 + α * (1 / 2)
      η_bot z = 0 ∧ η_top z = 1 - α := by
    intro α ⟨hα0, hα1⟩
    dsimp only [η_bot, η_top]
    refine ⟨?_, ?_⟩
    · exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
    · rw [min_eq_right (by linarith), show 2 * ((1 - α) * 1 + α * (1 / 2)) - 1 = 1 - α by ring]
      exact max_eq_right (by linarith)

  let v_bot : R3 := BraidClosure.mkR3 bx by_ (-1)
  let v_top : R3 := BraidClosure.mkR3 tx ty 1
  let c_bot : R3 := BraidClosure.mkR3 0 0 (-1)
  let c_top : R3 := BraidClosure.mkR3 0 0 1

  have hImg_shear : Φ_shear '' extrudedBiconeSurf Q₀ (-1 / 2) (1 / 2) v_bot v_top =
      extrudedBiconeSurf Q₀ (-1 / 2) (1 / 2) c_bot c_top := by
    have hShearBotPt : ∀ (p : ℝ × ℝ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        Φ_shear ((1 - α) • v_bot + α • liftPt2D (-1 / 2) p) =
          (1 - α) • c_bot + α • liftPt2D (-1 / 2) p := by
      intro p α hα
      obtain ⟨hb_eq, ht_eq⟩ := hEta_bot_seg α hα
      have hz : ((1 - α) • v_bot + α • liftPt2D (-1 / 2) p) 2 =
          (1 - α) * (-1) + α * (-1 / 2) := by
        simp [v_bot, liftPt2D, hAddApp, hSmulApp, hMk2]
      refine hExtR3 ?_ ?_ ?_
      · dsimp only [Φ_shear, φ_sh0]
        rw [hMk0, hz, hb_eq, ht_eq]
        simp only [v_bot, c_bot, liftPt2D, hAddApp, hSmulApp, hMk0]; ring
      · dsimp only [Φ_shear, φ_sh1]
        rw [hMk1, hz, hb_eq, ht_eq]
        simp only [v_bot, c_bot, liftPt2D, hAddApp, hSmulApp, hMk1]; ring
      · dsimp only [Φ_shear, v_bot, c_bot, liftPt2D]
        rw [hMk2]
        simp only [hAddApp, hSmulApp, hMk2]
    have hShearTopPt : ∀ (p : ℝ × ℝ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        Φ_shear ((1 - α) • v_top + α • liftPt2D (1 / 2) p) =
          (1 - α) • c_top + α • liftPt2D (1 / 2) p := by
      intro p α hα
      obtain ⟨hb_eq, ht_eq⟩ := hEta_top_seg α hα
      have hz : ((1 - α) • v_top + α • liftPt2D (1 / 2) p) 2 =
          (1 - α) * 1 + α * (1 / 2) := by
        simp [v_top, liftPt2D, hAddApp, hSmulApp, hMk2]
      refine hExtR3 ?_ ?_ ?_
      · dsimp only [Φ_shear, φ_sh0]
        rw [hMk0, hz, hb_eq, ht_eq]
        simp only [v_top, c_top, liftPt2D, hAddApp, hSmulApp, hMk0]; ring
      · dsimp only [Φ_shear, φ_sh1]
        rw [hMk1, hz, hb_eq, ht_eq]
        simp only [v_top, c_top, liftPt2D, hAddApp, hSmulApp, hMk1]; ring
      · dsimp only [Φ_shear, v_top, c_top, liftPt2D]
        rw [hMk2]
        simp only [hAddApp, hSmulApp, hMk2]
    have hConeBot : Φ_shear '' coneSet3D v_bot (liftPt2D (-1 / 2) '' polyEdgeSet2D Q₀) =
        coneSet3D c_bot (liftPt2D (-1 / 2) '' polyEdgeSet2D Q₀) := by
      ext y
      simp only [coneSet3D, Set.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨x, ⟨_, ⟨p, hp, rfl⟩, hx_seg⟩, rfl⟩
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨α, hα, rfl⟩
        refine ⟨liftPt2D (-1 / 2) p, ⟨p, hp, rfl⟩, ?_⟩
        rw [segment_eq_image]
        exact ⟨α, hα, (hShearBotPt p α hα).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, hy_seg⟩
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨α, hα, rfl⟩
        refine ⟨(1 - α) • v_bot + α • liftPt2D (-1 / 2) p,
          ⟨liftPt2D (-1 / 2) p, ⟨p, hp, rfl⟩, ?_⟩, hShearBotPt p α hα⟩
        rw [segment_eq_image]
        exact ⟨α, hα, rfl⟩
    have hConeTop : Φ_shear '' coneSet3D v_top (liftPt2D (1 / 2) '' polyEdgeSet2D Q₀) =
        coneSet3D c_top (liftPt2D (1 / 2) '' polyEdgeSet2D Q₀) := by
      ext y
      simp only [coneSet3D, Set.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨x, ⟨_, ⟨p, hp, rfl⟩, hx_seg⟩, rfl⟩
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨α, hα, rfl⟩
        refine ⟨liftPt2D (1 / 2) p, ⟨p, hp, rfl⟩, ?_⟩
        rw [segment_eq_image]
        exact ⟨α, hα, (hShearTopPt p α hα).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, hy_seg⟩
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨α, hα, rfl⟩
        refine ⟨(1 - α) • v_top + α • liftPt2D (1 / 2) p,
          ⟨liftPt2D (1 / 2) p, ⟨p, hp, rfl⟩, ?_⟩, hShearTopPt p α hα⟩
        rw [segment_eq_image]
        exact ⟨α, hα, rfl⟩
    have hCylMid : Φ_shear '' {x : R3 | -1 / 2 ≤ x 2 ∧ x 2 ≤ 1 / 2 ∧ (x 0, x 1) ∈ polyEdgeSet2D Q₀} =
        {y : R3 | -1 / 2 ≤ y 2 ∧ y 2 ≤ 1 / 2 ∧ (y 0, y 1) ∈ polyEdgeSet2D Q₀} := by
      have hMidId : ∀ x : R3, -1 / 2 ≤ x 2 → x 2 ≤ 1 / 2 → Φ_shear x = x := by
        intro x hlo hhi
        obtain ⟨hb0, ht0⟩ := hEta_mid (x 2) hlo hhi
        refine hExtR3 ?_ ?_ ?_
        · dsimp only [Φ_shear, φ_sh0]; rw [hMk0, hb0, ht0]; ring
        · dsimp only [Φ_shear, φ_sh1]; rw [hMk1, hb0, ht0]; ring
        · dsimp only [Φ_shear]; rw [hMk2]
      ext y
      constructor
      · rintro ⟨x, ⟨hxlo, hxhi, hx_ed⟩, rfl⟩
        rw [hMidId x hxlo hxhi]
        exact ⟨hxlo, hxhi, hx_ed⟩
      · intro ⟨hylo, hyhi, hy_ed⟩
        exact ⟨y, ⟨hylo, hyhi, hy_ed⟩, hMidId y hylo hyhi⟩
    unfold extrudedBiconeSurf
    rw [Set.image_union, Set.image_union, hConeBot, hCylMid, hConeTop]

  
  obtain ⟨d, Q₁, Q_sq, hLenQ, hExt₁, hExt_sq, hEdgeQ₁, hEdgeQsq⟩ :=
    subdivided_extremal_poly_and_model_square hWind hPoly2D R₀ Q₀ hR₀ hSimp hBound
  obtain ⟨tris_in₁, tris_bot₁, tris_top₁, hPart₁⟩ :=
    zero_y_bridge_three_region_partition_2d hWind hPoly2D R₀ d Q₁ hR₀ hExt₁
  obtain ⟨tris_in₂, tris_bot₂, tris_top₂, hPart₂⟩ :=
    zero_y_bridge_three_region_partition_2d hWind hPoly2D R₀ d Q_sq hR₀ hExt_sq
  obtain ⟨dom2D, tgt2D, φ_ext, φ_ext_inv, hDomNe, hLenDT, hDetDom, hDetTgt,
      hDisjDom, hDisjTgt, hCovDom, hCovTgt, hBaryφ, _hLeftφ, _hRightφ, hOutφ, hImgPoly⟩ :=
    paired_three_region_square_homeo_2d hPoly2D R₀ d Q₁ Q_sq
      tris_in₁ tris_bot₁ tris_top₁ tris_in₂ tris_bot₂ tris_top₂
      hR₀ hExt₁.2.2.1 hExt₁.2.2.2.1 hLenQ hPart₁ hPart₂
  have hTgtNe : tgt2D ≠ [] := by
    intro hNil
    apply hDomNe
    cases dom2D with
    | nil => rfl
    | cons _ _ => simp [hNil] at hLenDT

  have hTetBary := centered_three_slab_tet_partition.1
  obtain ⟨hDet3D_dom, hPart3D_dom⟩ :=
    centered_three_slab_tet_partition.2 R₀ dom2D hR₀_pos hDomNe hDetDom hDisjDom hCovDom
  obtain ⟨hDet3D_tgt, hPart3D_tgt⟩ :=
    centered_three_slab_tet_partition.2 R₀ tgt2D hR₀_pos hTgtNe hDetTgt hDisjTgt hCovTgt

  
  have hMidLen : ∀ M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (M.flatMap nebMidPrismTets).length = 3 * M.length := by
    intro M
    induction M with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      dsimp only [nebMidPrismTets]
      simp only [List.length_cons, List.length_nil]
      omega

  have hMidGetKM : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (k : ℕ) (hk : k < M.length)
      (m : ℕ) (hm : m < 3),
      (M.flatMap nebMidPrismTets)[3 * k + m]'(by rw [hMidLen]; omega) =
        (nebMidPrismTets (M[k]'hk))[m]'(by dsimp [nebMidPrismTets]; omega) := by
    intro M
    induction M with
    | nil =>
      intro k hk
      simp at hk
    | cons t ts ih =>
      intro k hk m hm
      cases k with
      | zero =>
        simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by dsimp [nebMidPrismTets]; omega)]
      | succ k' =>
        have hk' : k' < ts.length := by simp only [List.length_cons] at hk; omega
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hge : (nebMidPrismTets t).length ≤ 3 * (k' + 1) + m := by
          dsimp only [nebMidPrismTets]; simp only [List.length_cons, List.length_nil]; omega
        rw [List.getElem_append_right hge]
        have hIdx : 3 * (k' + 1) + m - (nebMidPrismTets t).length = 3 * k' + m := by
          dsimp only [nebMidPrismTets]; simp only [List.length_cons, List.length_nil]; omega
        have hCongr : (ts.flatMap nebMidPrismTets)[3 * (k' + 1) + m - (nebMidPrismTets t).length]'(by
            rw [hMidLen]; dsimp [nebMidPrismTets]; omega) =
          (ts.flatMap nebMidPrismTets)[3 * k' + m]'(by rw [hMidLen]; omega) := by
          congr 1
        rw [hCongr, ih k' hk' m hm]

  have hOuterLen : (nebTopOuter10Tets R₀).length = 10 := rfl
  have hTopSlabLen : ∀ M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (nebTopSlabTets R₀ M).length = M.length + 10 := by
    intro M
    simp only [nebTopSlabTets, List.length_append, List.length_map, hOuterLen]
  have hBuildLen : ∀ M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (nebBuildBox3DTets R₀ M).length = 5 * M.length + 20 := by
    intro M
    simp only [nebBuildBox3DTets, List.length_append, List.length_map, hMidLen, hTopSlabLen]
    omega

  have hTopSlabGetBase : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (j : ℕ)
      (hj : j < (nebTopSlabTets R₀ M).length) (hjb : j < M.length),
      (nebTopSlabTets R₀ M)[j]'hj =
        (c_top, liftPt2D (1 / 2) (M[j]'hjb).1, liftPt2D (1 / 2) (M[j]'hjb).2.2,
          liftPt2D (1 / 2) (M[j]'hjb).2.1) := by
    intro M j hj hjb
    unfold nebTopSlabTets at hj ⊢
    rw [List.getElem_append_left (by simp [hjb]), List.getElem_map]

  have hTopSlabGetOuter : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (j : ℕ)
      (hj : j < (nebTopSlabTets R₀ M).length) (hge : M.length ≤ j)
      (hk : j - M.length < (nebTopOuter10Tets R₀).length),
      (nebTopSlabTets R₀ M)[j]'hj = (nebTopOuter10Tets R₀)[j - M.length]'hk := by
    intro M j hj hge hk
    unfold nebTopSlabTets at hj ⊢
    rw [List.getElem_append_right (by simp [hge])]
    congr 1; simp

  have hBuildGetMid : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (r : ℕ)
      (hr : r < (nebBuildBox3DTets R₀ M).length) (hrm : r < 3 * M.length)
      (k : ℕ) (hk : k < M.length) (m : ℕ) (hm : m < 3),
      3 * k + m = r →
      (nebBuildBox3DTets R₀ M)[r]'hr =
        (nebMidPrismTets (M[k]'hk))[m]'(by dsimp [nebMidPrismTets]; omega) := by
    intro M r hr hrm k hk m hm hr_km
    unfold nebBuildBox3DTets at hr ⊢
    rw [List.getElem_append_left (by rw [List.length_append, hMidLen]; omega),
      List.getElem_append_left (by rw [hMidLen]; omega)]
    have hCongr : (M.flatMap nebMidPrismTets)[r]'(by rw [hMidLen]; omega) =
        (M.flatMap nebMidPrismTets)[3 * k + m]'(by rw [hMidLen]; omega) := by
      congr 1; exact hr_km.symm
    rw [hCongr, hMidGetKM M k hk m hm]

  have hBuildGetTop : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (r : ℕ)
      (hr : r < (nebBuildBox3DTets R₀ M).length)
      (hge : 3 * M.length ≤ r) (hlt : r < 4 * M.length + 10)
      (hj : r - 3 * M.length < (nebTopSlabTets R₀ M).length),
      (nebBuildBox3DTets R₀ M)[r]'hr = (nebTopSlabTets R₀ M)[r - 3 * M.length]'hj := by
    intro M r hr hge hlt hj
    unfold nebBuildBox3DTets at hr ⊢
    rw [List.getElem_append_left (by rw [List.length_append, hMidLen, hTopSlabLen]; omega),
      List.getElem_append_right (by rw [hMidLen]; omega)]
    congr 1; rw [hMidLen]

  have hBuildGetBot : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (r : ℕ)
      (hr : r < (nebBuildBox3DTets R₀ M).length)
      (hge : 4 * M.length + 10 ≤ r)
      (hj : r - (4 * M.length + 10) < (nebTopSlabTets R₀ M).length),
      (nebBuildBox3DTets R₀ M)[r]'hr =
        nebReflTet3 ((nebTopSlabTets R₀ M)[r - (4 * M.length + 10)]'hj) := by
    intro M r hr hge hj
    unfold nebBuildBox3DTets at hr ⊢
    rw [List.getElem_append_right (by rw [List.length_append, hMidLen, hTopSlabLen]; omega),
      List.getElem_map]
    congr 2; rw [List.length_append, hMidLen, hTopSlabLen]; omega

  let coneRef3D : (ℝ × ℝ → ℝ × ℝ) → R3 → R3 := fun ψ x =>
    if |x 2| ≤ 1 / 2 then
      liftPt2D (x 2) (ψ (x 0, x 1))
    else if |x 2| < 1 then
      let s := 2 - 2 * |x 2|
      liftPt2D (x 2) (s • ψ (x 0 / s, x 1 / s))
    else
      x

  have hCone_mid : ∀ ψ (x : R3), |x 2| ≤ 1 / 2 →
      coneRef3D ψ x = liftPt2D (x 2) (ψ (x 0, x 1)) := by
    intro ψ x h
    dsimp only [coneRef3D]
    simp only [h, ↓reduceIte]
  have hCone_cone : ∀ ψ (x : R3), 1 / 2 < |x 2| → |x 2| < 1 →
      coneRef3D ψ x =
        liftPt2D (x 2) ((2 - 2 * |x 2|) • ψ (x 0 / (2 - 2 * |x 2|), x 1 / (2 - 2 * |x 2|))) := by
    intro ψ x h1 h2
    have hn1 : ¬ (|x 2| ≤ 1 / 2) := not_le.mpr h1
    dsimp only [coneRef3D]
    simp only [hn1, h2, ↓reduceIte]
  have hCone_hi : ∀ ψ (x : R3), 1 ≤ |x 2| → coneRef3D ψ x = x := by
    intro ψ x h
    have hn1 : ¬ (|x 2| ≤ 1 / 2) := by linarith
    have hn2 : ¬ (|x 2| < 1) := not_lt.mpr h
    dsimp only [coneRef3D]
    simp only [hn1, hn2, ↓reduceIte]

  let rz : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) (u 1) (-u 2)
  have hrz_inv : ∀ u : R3, rz (rz u) = u := by
    intro u
    exact hExtR3 rfl rfl (by dsimp [rz]; rw [hMk2, hMk2, neg_neg])
  have hrz_add : ∀ u v : R3, rz (u + v) = rz u + rz v := by
    intro u v
    refine hExtR3 ?_ ?_ ?_ <;> { simp only [rz, hAddApp, hMk0, hMk1, hMk2]; try ring }
  have hrz_smul : ∀ (r : ℝ) (u : R3), rz (r • u) = r • rz u := by
    intro r u
    refine hExtR3 ?_ ?_ ?_ <;> { simp only [rz, hSmulApp, hMk0, hMk1, hMk2]; try ring }
  have hrz_abs2 : ∀ u : R3, |(rz u) 2| = |u 2| := by
    intro u
    change |-u 2| = |u 2|
    exact abs_neg (u 2)
  have hRefl1 : ∀ U : Tet3, (nebReflTet3 U).1 = rz U.1 := fun _ => rfl
  have hRefl2 : ∀ U : Tet3, (nebReflTet3 U).2.1 = rz U.2.1 := fun _ => rfl
  have hRefl3 : ∀ U : Tet3, (nebReflTet3 U).2.2.1 = rz U.2.2.2 := fun _ => rfl
  have hRefl4 : ∀ U : Tet3, (nebReflTet3 U).2.2.2 = rz U.2.2.1 := fun _ => rfl

  have hCone_rz : ∀ ψ (x : R3), coneRef3D ψ (rz x) = rz (coneRef3D ψ x) := by
    intro ψ x
    by_cases h1 : |x 2| ≤ 1 / 2
    · have h1' : |(rz x) 2| ≤ 1 / 2 := by rwa [hrz_abs2]
      rw [hCone_mid ψ (rz x) h1', hCone_mid ψ x h1]
      exact hExtR3 rfl rfl rfl
    · by_cases h2 : |x 2| < 1
      · have hgt : 1 / 2 < |x 2| := not_le.mp h1
        have hgt' : 1 / 2 < |(rz x) 2| := by rwa [hrz_abs2]
        have h2' : |(rz x) 2| < 1 := by rwa [hrz_abs2]
        rw [hCone_cone ψ (rz x) hgt' h2', hCone_cone ψ x hgt h2, hrz_abs2]
        exact hExtR3 rfl rfl rfl
      · have hge : 1 ≤ |x 2| := not_lt.mp h2
        have hge' : 1 ≤ |(rz x) 2| := by rwa [hrz_abs2]
        rw [hCone_hi ψ (rz x) hge', hCone_hi ψ x hge]

  have hConeOut : ∀ (ψ : ℝ × ℝ → ℝ × ℝ),
      (∀ p : ℝ × ℝ, R₀ ≤ |p.1| ∨ R₀ ≤ |p.2| → ψ p = p) →
      ∀ x : R3, (1 ≤ |x 2| ∨ R₀ ≤ |x 0| ∨ R₀ ≤ |x 1|) → coneRef3D ψ x = x := by
    intro ψ hOut x hCond
    by_cases hz1 : 1 ≤ |x 2|
    · exact hCone_hi ψ x hz1
    · have hx01 : R₀ ≤ |x 0| ∨ R₀ ≤ |x 1| := by
        rcases hCond with h | h
        · exact absurd h hz1
        · exact h
      by_cases hz12 : |x 2| ≤ 1 / 2
      · rw [hCone_mid ψ x hz12, hOut (x 0, x 1) hx01]
        exact hExtR3 rfl rfl rfl
      · have hgt : 1 / 2 < |x 2| := not_le.mp hz12
        have hlt : |x 2| < 1 := not_le.mp hz1
        let s : ℝ := 2 - 2 * |x 2|
        have hs_pos : 0 < s := by dsimp only [s]; linarith
        have hs_le1 : s ≤ 1 := by dsimp only [s]; linarith [abs_nonneg (x 2)]
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        have hScaleBound : ∀ v : ℝ, R₀ ≤ |v| → R₀ ≤ |v / s| := by
          intro v hv
          rw [abs_div, abs_of_pos hs_pos, le_div_iff₀ hs_pos]
          nlinarith
        have hx01_div : R₀ ≤ |(x 0 / s, x 1 / s).1| ∨ R₀ ≤ |(x 0 / s, x 1 / s).2| := by
          rcases hx01 with h0 | h1
          · exact Or.inl (hScaleBound (x 0) h0)
          · exact Or.inr (hScaleBound (x 1) h1)
        rw [hCone_cone ψ x hgt hlt]
        change liftPt2D (x 2) (s • ψ (x 0 / s, x 1 / s)) = x
        rw [hOut (x 0 / s, x 1 / s) hx01_div]
        refine hExtR3 ?_ ?_ ?_
        · dsimp only [liftPt2D]; rw [hMk0]; exact mul_div_cancel₀ (x 0) hs_ne
        · dsimp only [liftPt2D]; rw [hMk1]; exact mul_div_cancel₀ (x 1) hs_ne
        · dsimp only [liftPt2D]; rw [hMk2]

  have hOuterProp : ∀ (j : ℕ) (hj : j < (nebTopOuter10Tets R₀).length),
      let T := (nebTopOuter10Tets R₀)[j]'hj
      T.1 = c_top ∧
      ((T.2.1 2 = 2 ∧ T.2.2.1 2 = 2 ∧ T.2.2.2 2 = 2) ∨
       (∃ i : Fin 3, (i = 0 ∨ i = 1) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          T.2.1 i = σ * R₀ ∧ T.2.2.1 i = σ * R₀ ∧ T.2.2.2 i = σ * R₀ ∧
          1 / 2 ≤ T.2.1 2 ∧ 1 / 2 ≤ T.2.2.1 2 ∧ 1 / 2 ≤ T.2.2.2 2)) := by
    intro j hj
    have hj10 : j < 10 := by rwa [hOuterLen] at hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · refine ⟨rfl, Or.inl ⟨?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_zero, hMk2] }
    · refine ⟨rfl, Or.inl ⟨?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk2] }
    · refine ⟨rfl, Or.inr ⟨1, Or.inr rfl, -1, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk1, hMk2]
          linarith }
    · refine ⟨rfl, Or.inr ⟨1, Or.inr rfl, -1, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk1, hMk2]
          linarith }
    · refine ⟨rfl, Or.inr ⟨1, Or.inr rfl, 1, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk1, hMk2]
          linarith }
    · refine ⟨rfl, Or.inr ⟨1, Or.inr rfl, 1, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk1, hMk2]
          linarith }
    · refine ⟨rfl, Or.inr ⟨0, Or.inl rfl, -1, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk0, hMk2]
          linarith }
    · refine ⟨rfl, Or.inr ⟨0, Or.inl rfl, -1, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk0, hMk2]
          linarith }
    · refine ⟨rfl, Or.inr ⟨0, Or.inl rfl, 1, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk0, hMk2]
          linarith }
    · refine ⟨rfl, Or.inr ⟨0, Or.inl rfl, 1, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        { unfold nebTopOuter10Tets at hj ⊢
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMk0, hMk2]
          linarith }
    · omega

  have hTopSlabAgree : ∀ (A B : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (ψ : ℝ × ℝ → ℝ × ℝ),
      A.length = B.length →
      (∀ k : Fin A.length, ∀ hk : k.val < B.length,
        let d_t := A[k.val]'k.isLt
        let u_t := B[k.val]'hk
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          ψ (α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2) =
            α • u_t.1 + β • u_t.2.1 + γ • u_t.2.2) →
      (∀ p : ℝ × ℝ, R₀ ≤ |p.1| ∨ R₀ ≤ |p.2| → ψ p = p) →
      (∀ T ∈ nebTopSlabTets R₀ A, 0 < tetDet T) →
      ∀ (j : ℕ) (hjA : j < (nebTopSlabTets R₀ A).length)
        (hjB : j < (nebTopSlabTets R₀ B).length) (x : R3),
        x ∈ polyCellSet (tetCell ((nebTopSlabTets R₀ A)[j]'hjA)) →
        tetAffineMap ((nebTopSlabTets R₀ A)[j]'hjA) ((nebTopSlabTets R₀ B)[j]'hjB) x =
          coneRef3D ψ x := by
    intro A B ψ hLenAB hBary hOut hDetTop j hjA hjB x hx
    let T₁ := (nebTopSlabTets R₀ A)[j]'hjA
    let T₂ := (nebTopSlabTets R₀ B)[j]'hjB
    have hDT₁ : 0 < tetDet T₁ := hDetTop T₁ (List.getElem_mem _)
    obtain ⟨hMemB, hAffB⟩ := hTetBary T₁ T₂ hDT₁
    obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hwsum, hx_eq⟩ := (hMemB x).mp hx
    change tetAffineMap T₁ T₂ x = coneRef3D ψ x
    rw [hx_eq, hAffB w₀ w₁ w₂ w₃ hwsum, ← hx_eq]
    by_cases hj_base : j < A.length
    · have hj_baseB : j < B.length := hLenAB ▸ hj_base
      let d_t := A[j]'hj_base
      let u_t := B[j]'hj_baseB
      have hT₁_eq : T₁ = (c_top, liftPt2D (1 / 2) d_t.1, liftPt2D (1 / 2) d_t.2.2,
          liftPt2D (1 / 2) d_t.2.1) := hTopSlabGetBase A j hjA hj_base
      have hT₂_eq : T₂ = (c_top, liftPt2D (1 / 2) u_t.1, liftPt2D (1 / 2) u_t.2.2,
          liftPt2D (1 / 2) u_t.2.1) := hTopSlabGetBase B j hjB hj_baseB
      rw [hT₁_eq] at hx_eq
      rw [hT₂_eq]
      let s : ℝ := w₁ + w₂ + w₃
      have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
      have hs_le1 : s ≤ 1 := by dsimp only [s]; linarith
      have hx0 : x 0 = w₁ * d_t.1.1 + w₃ * d_t.2.1.1 + w₂ * d_t.2.2.1 := by
        have := congrArg (fun v : R3 => v 0) hx_eq
        simp only [c_top, liftPt2D, hAddApp, hSmulApp, hMk0] at this
        linarith
      have hx1 : x 1 = w₁ * d_t.1.2 + w₃ * d_t.2.1.2 + w₂ * d_t.2.2.2 := by
        have := congrArg (fun v : R3 => v 1) hx_eq
        simp only [c_top, liftPt2D, hAddApp, hSmulApp, hMk1] at this
        linarith
      have hx2 : x 2 = 1 - (1 / 2) * s := by
        have := congrArg (fun v : R3 => v 2) hx_eq
        simp only [c_top, liftPt2D, hAddApp, hSmulApp, hMk2] at this
        dsimp only [s]; linarith
      have hx2_abs : |x 2| = 1 - (1 / 2) * s := by
        rw [hx2, abs_of_nonneg (by linarith)]
      rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
      · have hw1_0 : w₁ = 0 := by dsimp only [s] at hs0; linarith
        have hw2_0 : w₂ = 0 := by dsimp only [s] at hs0; linarith
        have hw3_0 : w₃ = 0 := by dsimp only [s] at hs0; linarith
        have hw0_1 : w₀ = 1 := by linarith
        have hx_ctop : x = c_top := by
          rw [hx_eq, hw0_1, hw1_0, hw2_0, hw3_0]; simp
        rw [hw0_1, hw1_0, hw2_0, hw3_0, hx_ctop]
        simp only [one_smul, zero_smul, add_zero]
        exact (hCone_hi ψ c_top (by dsimp [c_top]; rw [hMk2]; norm_num)).symm
      · rcases eq_or_lt_of_le hs_le1 with hs1 | hs_lt1
        · have hw0_0 : w₀ = 0 := by dsimp only [s] at hs1; linarith
          have hz_mid : |x 2| ≤ 1 / 2 := by rw [hx2_abs, hs1]; norm_num
          have hxy_eq : (x 0, x 1) = w₁ • d_t.1 + w₃ • d_t.2.1 + w₂ • d_t.2.2 := by
            ext <;> simp [hx0, hx1]
          have hψ_val : ψ (x 0, x 1) = w₁ • u_t.1 + w₃ • u_t.2.1 + w₂ • u_t.2.2 := by
            rw [hxy_eq]
            exact hBary ⟨j, hj_base⟩ hj_baseB w₁ w₃ w₂ hw₁ hw₃ hw₂ (by dsimp [s] at hs1; linarith)
          rw [hCone_mid ψ x hz_mid, hψ_val, hw0_0, hx2, hs1]
          refine hExtR3 ?_ ?_ ?_
          · simp only [u_t, liftPt2D, hAddApp, hSmulApp, hMk0,
              Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
          · simp only [u_t, liftPt2D, hAddApp, hSmulApp, hMk1,
              Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
          · simp only [liftPt2D, hAddApp, hSmulApp, hMk2]
            dsimp only [s] at hs1; linarith
        · have hz_gt : 1 / 2 < |x 2| := by rw [hx2_abs]; linarith
          have hz_lt : |x 2| < 1 := by rw [hx2_abs]; linarith
          have hs_form : 2 - 2 * |x 2| = s := by rw [hx2_abs]; ring
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hdiv_eq : (x 0 / s, x 1 / s) =
              (w₁ / s) • d_t.1 + (w₃ / s) • d_t.2.1 + (w₂ / s) • d_t.2.2 := by
            ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul, hx0, hx1]; field_simp [hs_ne] }
          have hsum_div : w₁ / s + w₃ / s + w₂ / s = 1 := by
            have hnum : w₁ + w₃ + w₂ = s := by dsimp only [s]; ring
            calc w₁ / s + w₃ / s + w₂ / s = (w₁ + w₃ + w₂) / s := by ring
              _ = s / s := by rw [hnum]
              _ = 1 := div_self hs_ne
          have hψ_div : ψ (x 0 / s, x 1 / s) =
              (w₁ / s) • u_t.1 + (w₃ / s) • u_t.2.1 + (w₂ / s) • u_t.2.2 := by
            rw [hdiv_eq]
            exact hBary ⟨j, hj_base⟩ hj_baseB (w₁ / s) (w₃ / s) (w₂ / s)
              (div_nonneg hw₁ (le_of_lt hs_pos))
              (div_nonneg hw₃ (le_of_lt hs_pos))
              (div_nonneg hw₂ (le_of_lt hs_pos)) hsum_div
          rw [hCone_cone ψ x hz_gt hz_lt, hs_form, hψ_div, hx2]
          have hw0_eq : w₀ = 1 - s := by dsimp only [s]; linarith
          rw [hw0_eq]
          refine hExtR3 ?_ ?_ ?_
          · simp only [c_top, liftPt2D, hAddApp, hSmulApp, hMk0,
              Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            field_simp [hs_ne]
            ring
          · simp only [c_top, liftPt2D, hAddApp, hSmulApp, hMk1,
              Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            field_simp [hs_ne]
            ring
          · simp only [c_top, liftPt2D, hAddApp, hSmulApp, hMk2]
            dsimp only [s]; ring
    · have hj_geA : A.length ≤ j := Nat.le_of_not_lt hj_base
      have hj_geB : B.length ≤ j := hLenAB ▸ hj_geA
      let k_out : ℕ := j - A.length
      have hk_out : k_out < (nebTopOuter10Tets R₀).length := by
        rw [hTopSlabLen] at hjA; dsimp only [k_out]; omega
      have hk_outB : j - B.length < (nebTopOuter10Tets R₀).length := by
        simpa only [← hLenAB] using hk_out
      have hT₁_out : T₁ = (nebTopOuter10Tets R₀)[k_out]'hk_out :=
        hTopSlabGetOuter A j hjA hj_geA hk_out
      have hT₂_out : T₂ = (nebTopOuter10Tets R₀)[k_out]'hk_out := by
        rw [show T₂ = (nebTopOuter10Tets R₀)[j - B.length]'hk_outB from
          hTopSlabGetOuter B j hjB hj_geB hk_outB]
        congr 1; simp [k_out, hLenAB]
      rw [hT₂_out, ← hT₁_out, ← hx_eq]
      symm
      obtain ⟨hT1_c, hLidOrWall⟩ := hOuterProp k_out hk_out
      rw [← hT₁_out] at hT1_c hLidOrWall
      rcases hLidOrWall with ⟨hz1, hz2, hz3⟩ | ⟨i_w, hi01, σ_w, hσ, hi1, hi2, hi3, hz1, hz2, hz3⟩
      · have hx2_ge1 : 1 ≤ |x 2| := by
          have hx2_val : x 2 = w₀ * 1 + w₁ * 2 + w₂ * 2 + w₃ * 2 := by
            have := congrArg (fun v : R3 => v 2) hx_eq
            simp only [hAddApp, hSmulApp, hT1_c, c_top, hMk2, hz1, hz2, hz3] at this
            exact this
          have hge1 : 1 ≤ x 2 := by linarith
          exact le_trans hge1 (le_abs_self _)
        exact hCone_hi ψ x hx2_ge1
      · let S_w : ℝ := w₁ + w₂ + w₃
        have hSw_nn : 0 ≤ S_w := by dsimp only [S_w]; linarith
        have hSw_le1 : S_w ≤ 1 := by dsimp only [S_w]; linarith
        have hctop_i : c_top i_w = 0 := by
          rcases hi01 with rfl | rfl <;> rfl
        have hxi_abs : |x i_w| = S_w * R₀ := by
          have hxi_val : x i_w = S_w * σ_w * R₀ := by
            have := congrArg (fun v : R3 => v i_w) hx_eq
            simp only [hAddApp, hSmulApp, hT1_c, hctop_i, hi1, hi2, hi3] at this
            dsimp only [S_w]; linarith
          have hσ_abs : |σ_w| = 1 := by rcases hσ with rfl | rfl <;> norm_num
          rw [hxi_val, abs_mul, abs_mul, abs_of_nonneg hSw_nn, hσ_abs, mul_one,
            abs_of_pos hR₀_pos]
        have hx2_ge : 1 - (1 / 2) * S_w ≤ x 2 := by
          have := congrArg (fun v : R3 => v 2) hx_eq
          simp only [hAddApp, hSmulApp, hT1_c, c_top, hMk2] at this
          have hw0_eq : w₀ = 1 - S_w := by dsimp only [S_w]; linarith
          nlinarith
        have hx2_abs_eq : |x 2| = x 2 := abs_of_nonneg (by linarith)
        by_cases hz_hi : 1 ≤ |x 2|
        · exact hCone_hi ψ x hz_hi
        · by_cases hz_mid : |x 2| ≤ 1 / 2
          · have hSw_eq1 : S_w = 1 := by linarith
            have hxi_R0 : R₀ ≤ |x i_w| := by rw [hxi_abs, hSw_eq1, one_mul]
            have h01 : R₀ ≤ |x 0| ∨ R₀ ≤ |x 1| := by
              rcases hi01 with rfl | rfl
              · exact Or.inl hxi_R0
              · exact Or.inr hxi_R0
            exact hConeOut ψ hOut x (Or.inr h01)
          · have hgt : 1 / 2 < |x 2| := not_le.mp hz_mid
            have hlt : |x 2| < 1 := not_le.mp hz_hi
            let s : ℝ := 2 - 2 * |x 2|
            have hs_pos : 0 < s := by dsimp only [s]; linarith
            have hs_ne : s ≠ 0 := ne_of_gt hs_pos
            have hs_le_Sw : s ≤ S_w := by dsimp only [s]; linarith
            have hdiv_ge : R₀ ≤ |x i_w / s| := by
              rw [abs_div, abs_of_pos hs_pos, hxi_abs, le_div_iff₀ hs_pos]
              nlinarith
            have h01_div : R₀ ≤ |(x 0 / s, x 1 / s).1| ∨ R₀ ≤ |(x 0 / s, x 1 / s).2| := by
              rcases hi01 with rfl | rfl
              · exact Or.inl hdiv_ge
              · exact Or.inr hdiv_ge
            rw [hCone_cone ψ x hgt hlt]
            change liftPt2D (x 2) (s • ψ (x 0 / s, x 1 / s)) = x
            rw [hOut (x 0 / s, x 1 / s) h01_div]
            refine hExtR3 ?_ ?_ ?_
            · dsimp only [liftPt2D]; rw [hMk0]; exact mul_div_cancel₀ (x 0) hs_ne
            · dsimp only [liftPt2D]; rw [hMk1]; exact mul_div_cancel₀ (x 1) hs_ne
            · dsimp only [liftPt2D]; rw [hMk2]

  have hRefAgree : ∀ (A B : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (ψ : ℝ × ℝ → ℝ × ℝ),
      A.length = B.length →
      (∀ k : Fin A.length, ∀ hk : k.val < B.length,
        let d_t := A[k.val]'k.isLt
        let u_t := B[k.val]'hk
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          ψ (α • d_t.1 + β • d_t.2.1 + γ • d_t.2.2) =
            α • u_t.1 + β • u_t.2.1 + γ • u_t.2.2) →
      (∀ p : ℝ × ℝ, R₀ ≤ |p.1| ∨ R₀ ≤ |p.2| → ψ p = p) →
      (∀ T ∈ nebBuildBox3DTets R₀ A, 0 < tetDet T) →
      ∀ (r : ℕ) (hrA : r < (nebBuildBox3DTets R₀ A).length)
        (hrB : r < (nebBuildBox3DTets R₀ B).length) (x : R3),
        x ∈ polyCellSet (tetCell ((nebBuildBox3DTets R₀ A)[r]'hrA)) →
        tetAffineMap ((nebBuildBox3DTets R₀ A)[r]'hrA) ((nebBuildBox3DTets R₀ B)[r]'hrB) x =
          coneRef3D ψ x := by
    intro A B ψ hLenAB hBary hOut hDetAll r hrA hrB x hx
    have hDetTopA : ∀ T ∈ nebTopSlabTets R₀ A, 0 < tetDet T := by
      intro T hT
      apply hDetAll T
      dsimp only [nebBuildBox3DTets]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hT)))
    by_cases hr_mid : r < 3 * A.length
    · 
      let k : ℕ := r / 3
      let m : ℕ := r % 3
      have hkA : k < A.length := by dsimp only [k]; omega
      have hkB : k < B.length := hLenAB ▸ hkA
      have hm3 : m < 3 := Nat.mod_lt r (by decide)
      have hr_km : 3 * k + m = r := by dsimp only [k, m]; omega
      have hGetA : (nebBuildBox3DTets R₀ A)[r]'hrA =
          (nebMidPrismTets (A[k]'hkA))[m]'(by dsimp [nebMidPrismTets]; omega) :=
        hBuildGetMid A r hrA hr_mid k hkA m hm3 hr_km
      have hGetB : (nebBuildBox3DTets R₀ B)[r]'hrB =
          (nebMidPrismTets (B[k]'hkB))[m]'(by dsimp [nebMidPrismTets]; omega) :=
        hBuildGetMid B r hrB (by rwa [← hLenAB]) k hkB m hm3 hr_km
      let T₁ := (nebBuildBox3DTets R₀ A)[r]'hrA
      let T₂ := (nebBuildBox3DTets R₀ B)[r]'hrB
      have hDT₁ : 0 < tetDet T₁ := hDetAll T₁ (List.getElem_mem _)
      obtain ⟨hMemB, hAffB⟩ := hTetBary T₁ T₂ hDT₁
      obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hwsum, hx_eq⟩ := (hMemB x).mp hx
      change tetAffineMap T₁ T₂ x = coneRef3D ψ x
      rw [hx_eq, hAffB w₀ w₁ w₂ w₃ hwsum, ← hx_eq]
      dsimp only [T₁, T₂] at hx_eq ⊢
      rw [hGetA] at hx_eq
      rw [hGetB]
      let d_t := A[k]'hkA
      let u_t := B[k]'hkB
      rcases m with _ | _ | _ | m_bad
      · 
        dsimp only [nebMidPrismTets, List.getElem_cons_zero] at hx_eq ⊢
        have hz_val : x 2 = (w₀ + w₁ + w₂) * (-1 / 2) + w₃ * (1 / 2) := by
          have := congrArg (fun v : R3 => v 2) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk2] at this
          linarith
        have hz_abs : |x 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hxy_eq : (x 0, x 1) = w₀ • d_t.1 + w₁ • d_t.2.1 + (w₂ + w₃) • d_t.2.2 := by
          have h0 := congrArg (fun v : R3 => v 0) hx_eq
          have h1 := congrArg (fun v : R3 => v 1) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk0, hMk1] at h0 h1
          ext <;> simp [h0, h1] <;> ring
        have hψ_val : ψ (x 0, x 1) = w₀ • u_t.1 + w₁ • u_t.2.1 + (w₂ + w₃) • u_t.2.2 := by
          rw [hxy_eq]
          exact hBary ⟨k, hkA⟩ hkB w₀ w₁ (w₂ + w₃) hw₀ hw₁ (by linarith) (by linarith)
        rw [hCone_mid ψ x hz_abs, hψ_val, hz_val]
        refine hExtR3 ?_ ?_ ?_ <;>
          { simp only [u_t, liftPt2D, hAddApp, hSmulApp, hMk0, hMk1, hMk2,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring }
      · 
        dsimp only [nebMidPrismTets, List.getElem_cons_succ, List.getElem_cons_zero] at hx_eq ⊢
        have hz_val : x 2 = (w₀ + w₁) * (-1 / 2) + (w₂ + w₃) * (1 / 2) := by
          have := congrArg (fun v : R3 => v 2) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk2] at this
          linarith
        have hz_abs : |x 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hxy_eq : (x 0, x 1) = w₀ • d_t.1 + (w₁ + w₃) • d_t.2.1 + w₂ • d_t.2.2 := by
          have h0 := congrArg (fun v : R3 => v 0) hx_eq
          have h1 := congrArg (fun v : R3 => v 1) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk0, hMk1] at h0 h1
          ext <;> simp [h0, h1] <;> ring
        have hψ_val : ψ (x 0, x 1) = w₀ • u_t.1 + (w₁ + w₃) • u_t.2.1 + w₂ • u_t.2.2 := by
          rw [hxy_eq]
          exact hBary ⟨k, hkA⟩ hkB w₀ (w₁ + w₃) w₂ hw₀ (by linarith) hw₂ (by linarith)
        rw [hCone_mid ψ x hz_abs, hψ_val, hz_val]
        refine hExtR3 ?_ ?_ ?_ <;>
          { simp only [u_t, liftPt2D, hAddApp, hSmulApp, hMk0, hMk1, hMk2,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring }
      · 
        dsimp only [nebMidPrismTets, List.getElem_cons_succ, List.getElem_cons_zero] at hx_eq ⊢
        have hz_val : x 2 = w₀ * (-1 / 2) + (w₁ + w₂ + w₃) * (1 / 2) := by
          have := congrArg (fun v : R3 => v 2) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk2] at this
          linarith
        have hz_abs : |x 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hxy_eq : (x 0, x 1) = (w₀ + w₁) • d_t.1 + w₂ • d_t.2.1 + w₃ • d_t.2.2 := by
          have h0 := congrArg (fun v : R3 => v 0) hx_eq
          have h1 := congrArg (fun v : R3 => v 1) hx_eq
          simp only [liftPt2D, hAddApp, hSmulApp, hMk0, hMk1] at h0 h1
          ext <;> simp [h0, h1] <;> ring
        have hψ_val : ψ (x 0, x 1) = (w₀ + w₁) • u_t.1 + w₂ • u_t.2.1 + w₃ • u_t.2.2 := by
          rw [hxy_eq]
          exact hBary ⟨k, hkA⟩ hkB (w₀ + w₁) w₂ w₃ (by linarith) hw₂ hw₃ (by linarith)
        rw [hCone_mid ψ x hz_abs, hψ_val, hz_val]
        refine hExtR3 ?_ ?_ ?_ <;>
          { simp only [u_t, liftPt2D, hAddApp, hSmulApp, hMk0, hMk1, hMk2,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring }
      · omega
    · by_cases hr_top : r < 4 * A.length + 10
      · 
        let j : ℕ := r - 3 * A.length
        have hjA : j < (nebTopSlabTets R₀ A).length := by
          rw [hTopSlabLen]; dsimp only [j]; omega
        have hjB : j < (nebTopSlabTets R₀ B).length := by
          rw [hTopSlabLen, ← hLenAB]; dsimp only [j]; omega
        have hjB_raw : r - 3 * B.length < (nebTopSlabTets R₀ B).length := by
          simpa only [← hLenAB] using hjB
        have hGetTopA : (nebBuildBox3DTets R₀ A)[r]'hrA = (nebTopSlabTets R₀ A)[j]'hjA :=
          hBuildGetTop A r hrA (Nat.le_of_not_lt hr_mid) hr_top hjA
        have hGetTopB : (nebBuildBox3DTets R₀ B)[r]'hrB = (nebTopSlabTets R₀ B)[j]'hjB := by
          rw [hBuildGetTop B r hrB (by rw [← hLenAB]; omega) (by rw [← hLenAB]; omega) hjB_raw]
          congr 1; simp [j, hLenAB]
        rw [hGetTopA] at hx
        rw [hGetTopA, hGetTopB]
        exact hTopSlabAgree A B ψ hLenAB hBary hOut hDetTopA j hjA hjB x hx
      · 
        let j : ℕ := r - (4 * A.length + 10)
        have hjA : j < (nebTopSlabTets R₀ A).length := by
          rw [hBuildLen] at hrA; rw [hTopSlabLen]; dsimp only [j]; omega
        have hjB : j < (nebTopSlabTets R₀ B).length := by
          rw [hBuildLen] at hrA; rw [hTopSlabLen, ← hLenAB]; dsimp only [j]; omega
        have hjB_raw : r - (4 * B.length + 10) < (nebTopSlabTets R₀ B).length := by
          simpa only [← hLenAB] using hjB
        let U₁ := (nebTopSlabTets R₀ A)[j]'hjA
        let U₂ := (nebTopSlabTets R₀ B)[j]'hjB
        have hGetBotA : (nebBuildBox3DTets R₀ A)[r]'hrA = nebReflTet3 U₁ :=
          hBuildGetBot A r hrA (Nat.le_of_not_lt hr_top) hjA
        have hGetBotB : (nebBuildBox3DTets R₀ B)[r]'hrB = nebReflTet3 U₂ := by
          rw [hBuildGetBot B r hrB (by rw [← hLenAB]; omega) hjB_raw]
          congr 2; simp [j, hLenAB]
        have hDetRefl : 0 < tetDet (nebReflTet3 U₁) := by
          rw [← hGetBotA]
          exact hDetAll _ (List.getElem_mem _)
        have hDetU₁ : 0 < tetDet U₁ := hDetTopA U₁ (List.getElem_mem _)
        rw [hGetBotA] at hx
        rw [hGetBotA, hGetBotB]
        obtain ⟨hMemRefl, hAffRefl⟩ := hTetBary (nebReflTet3 U₁) (nebReflTet3 U₂) hDetRefl
        obtain ⟨hMemU, hAffU⟩ := hTetBary U₁ U₂ hDetU₁
        obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hwsum, hx_eq⟩ := (hMemRefl x).mp hx
        have hAff1 : tetAffineMap (nebReflTet3 U₁) (nebReflTet3 U₂) x =
            rz (w₀ • U₂.1 + w₁ • U₂.2.1 + w₃ • U₂.2.2.1 + w₂ • U₂.2.2.2) := by
          rw [hx_eq, hAffRefl w₀ w₁ w₂ w₃ hwsum, hRefl1, hRefl2, hRefl3, hRefl4]
          simp only [hrz_add, hrz_smul]
          abel
        have hrz_x : rz x = w₀ • U₁.1 + w₁ • U₁.2.1 + w₃ • U₁.2.2.1 + w₂ • U₁.2.2.2 := by
          rw [hx_eq, hRefl1, hRefl2, hRefl3, hRefl4]
          simp only [hrz_add, hrz_smul, hrz_inv]
          abel
        have hrz_mem : rz x ∈ polyCellSet (tetCell U₁) :=
          (hMemU (rz x)).mpr ⟨w₀, w₁, w₃, w₂, hw₀, hw₁, hw₃, hw₂, by linarith, hrz_x⟩
        have hAff2 : tetAffineMap U₁ U₂ (rz x) =
            w₀ • U₂.1 + w₁ • U₂.2.1 + w₃ • U₂.2.2.1 + w₂ • U₂.2.2.2 := by
          rw [hrz_x]
          exact hAffU w₀ w₁ w₃ w₂ (by linarith)
        have hTopEq : tetAffineMap U₁ U₂ (rz x) = coneRef3D ψ (rz x) :=
          hTopSlabAgree A B ψ hLenAB hBary hOut hDetTopA j hjA hjB (rz x) hrz_mem
        rw [hAff1, ← hAff2, hTopEq, hCone_rz ψ x, hrz_inv]

  
  let L₁ := nebBuildBox3DTets R₀ dom2D
  let L₂ := nebBuildBox3DTets R₀ tgt2D
  let L := L₁.zip L₂
  have hLenL₁₂ : L₁.length = L₂.length := by
    dsimp only [L₁, L₂]
    rw [hBuildLen, hBuildLen, hLenDT]
  have hLenL : L.length = L₁.length := by
    dsimp only [L]
    rw [List.length_zip, hLenL₁₂, min_self]
  have hL_ne : L ≠ [] := by
    intro hNil
    have h0 : L.length = 0 := by rw [hNil]; rfl
    rw [hLenL] at h0
    dsimp only [L₁] at h0
    rw [hBuildLen] at h0
    omega
  have hMapDom : L.map (fun p => tetCell p.1) = L₁.map tetCell := by
    have hComp : L.map (fun p => tetCell p.1) = (L.map Prod.fst).map tetCell := by
      rw [List.map_map]; rfl
    rw [hComp, List.map_fst_zip (le_of_eq hLenL₁₂)]
  have hMapTgt : L.map (fun p => tetCell p.2) = L₂.map tetCell := by
    have hComp : L.map (fun p => tetCell p.2) = (L.map Prod.snd).map tetCell := by
      rw [List.map_map]; rfl
    rw [hComp, List.map_snd_zip (le_of_eq hLenL₁₂.symm)]

  have hDetL : ∀ p ∈ L, 0 < tetDet p.1 ∧ 0 < tetDet p.2 := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
    have hr₁ : r < L₁.length := hLenL ▸ hr
    have hr₂ : r < L₂.length := hLenL₁₂ ▸ hr₁
    have hZip : L[r]'hr = (L₁[r]'hr₁, L₂[r]'hr₂) := List.getElem_zip
    rw [hZip]
    exact ⟨hDet3D_dom _ (List.getElem_mem _), hDet3D_tgt _ (List.getElem_mem _)⟩

  have hAgreeDomL : ∀ p ∈ L, ∀ x ∈ polyCellSet (tetCell p.1),
      tetAffineMap p.1 p.2 x = coneRef3D φ_ext x := by
    intro p hp x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
    have hr₁ : r < L₁.length := hLenL ▸ hr
    have hr₂ : r < L₂.length := hLenL₁₂ ▸ hr₁
    have hZip : L[r]'hr = (L₁[r]'hr₁, L₂[r]'hr₂) := List.getElem_zip
    rw [hZip] at hx ⊢
    exact hRefAgree dom2D tgt2D φ_ext hLenDT
      (fun k hk α β γ hα hβ hγ hsum => (hBaryφ k hk α β γ hα hβ hγ hsum).1)
      (fun q hq => (hOutφ q hq).1)
      hDet3D_dom r hr₁ hr₂ x hx

  have hAgreeTgtL : ∀ p ∈ L, ∀ y ∈ polyCellSet (tetCell p.2),
      tetAffineMap p.2 p.1 y = coneRef3D φ_ext_inv y := by
    intro p hp y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
    have hr₁ : r < L₁.length := hLenL ▸ hr
    have hr₂ : r < L₂.length := hLenL₁₂ ▸ hr₁
    have hZip : L[r]'hr = (L₁[r]'hr₁, L₂[r]'hr₂) := List.getElem_zip
    rw [hZip] at hy ⊢
    exact hRefAgree tgt2D dom2D φ_ext_inv hLenDT.symm
      (fun k hk α β γ hα hβ hγ hsum => (hBaryφ ⟨k.val, hk⟩ k.isLt α β γ hα hβ hγ hsum).2)
      (fun q hq => (hOutφ q hq).2)
      hDet3D_tgt r hr₂ hr₁ y hy

  have hPartL_dom : IsPolyCellPartition (box3D R₀ (-2) 2) (L.map (fun p => tetCell p.1)) := by
    rwa [hMapDom]
  have hPartL_tgt : IsPolyCellPartition (box3D R₀ (-2) 2) (L.map (fun p => tetCell p.2)) := by
    rwa [hMapTgt]

  obtain ⟨Ψ_core, Ψ_core_inv, hPL_core, hEqCore, _hEqCoreInv, hFixExtCore⟩ :=
    hBoxExt R₀ (-2) 2 L hR₀_pos (by norm_num) hL_ne hDetL hPartL_dom hPartL_tgt
      (fun p hp q hq x hxp hxq => by rw [hAgreeDomL p hp x hxp, hAgreeDomL q hq x hxq])
      (fun p hp q hq y hyp hyq => by rw [hAgreeTgtL p hp y hyp, hAgreeTgtL q hq y hyq])
      (fun p hp x ⟨hxp, hxB, hxNotO⟩ => by
        rw [hAgreeDomL p hp x hxp]
        apply hConeOut φ_ext (fun q hq => (hOutφ q hq).1) x
        by_contra hNeg
        push Not at hNeg
        apply hxNotO
        refine ⟨hNeg.2.1, hNeg.2.2, ?_, ?_⟩ <;>
          linarith [hxB.2.2.1, hxB.2.2.2, (abs_lt.mp hNeg.1).1, (abs_lt.mp hNeg.1).2])

  have hΨ_core_all : ∀ x : R3, Ψ_core x = coneRef3D φ_ext x := by
    intro x
    by_cases hxB : x ∈ box3D R₀ (-2) 2
    · have hxB' := hxB
      rw [hPartL_dom.2.2] at hxB'
      rcases hxB' with ⟨_, hp_map, hxp⟩
      rcases List.mem_map.mp hp_map with ⟨p, hp, rfl⟩
      rw [hEqCore p hp hxp, hAgreeDomL p hp x hxp]
    · have hxNotO : x ∉ openBox3D R₀ (-2) 2 := fun hxO =>
        hxB ⟨le_of_lt hxO.1, le_of_lt hxO.2.1, le_of_lt hxO.2.2.1, le_of_lt hxO.2.2.2⟩
      rw [(hFixExtCore x hxNotO).1]
      symm
      apply hConeOut φ_ext (fun q hq => (hOutφ q hq).1) x
      by_contra hNeg
      push Not at hNeg
      obtain ⟨hz2_lo, hz2_hi⟩ := abs_lt.mp hNeg.1
      exact hxB ⟨le_of_lt hNeg.2.1, le_of_lt hNeg.2.2, by linarith, by linarith⟩

  have hConeRefTopPt : ∀ (p : ℝ × ℝ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      coneRef3D φ_ext ((1 - α) • c_top + α • liftPt2D (1 / 2) p) =
        (1 - α) • c_top + α • liftPt2D (1 / 2) (φ_ext p) := by
    intro p α ⟨hα0, hα1⟩
    let x : R3 := (1 - α) • c_top + α • liftPt2D (1 / 2) p
    have hx0 : x 0 = α * p.1 := by simp [x, c_top, liftPt2D, hAddApp, hSmulApp, hMk0]
    have hx1 : x 1 = α * p.2 := by simp [x, c_top, liftPt2D, hAddApp, hSmulApp, hMk1]
    have hx2 : x 2 = 1 - (1 / 2) * α := by
      simp only [x, c_top, liftPt2D, hAddApp, hSmulApp, hMk2]; ring
    have hx2_abs : |x 2| = 1 - (1 / 2) * α := by
      rw [hx2, abs_of_nonneg (by linarith)]
    change coneRef3D φ_ext x = (1 - α) • c_top + α • liftPt2D (1 / 2) (φ_ext p)
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · have hx_eq : x = c_top := by simp [x]
      rw [hx_eq, hCone_hi φ_ext c_top (by dsimp [c_top]; rw [hMk2]; norm_num)]
      simp
    · rcases eq_or_lt_of_le hα1 with rfl | hα_lt1
      · rw [hCone_mid φ_ext x (by rw [hx2_abs]; norm_num)]
        have hp_eq : (x 0, x 1) = p := by ext <;> simp [hx0, hx1]
        rw [hp_eq, hx2]
        refine hExtR3 ?_ ?_ ?_ <;>
          { simp only [c_top, liftPt2D, hAddApp, hSmulApp, hMk0, hMk1, hMk2]; ring }
      · have hgt : 1 / 2 < |x 2| := by rw [hx2_abs]; linarith
        have hlt : |x 2| < 1 := by rw [hx2_abs]; linarith
        have hs_eq : 2 - 2 * |x 2| = α := by rw [hx2_abs]; ring
        have hα_ne : α ≠ 0 := ne_of_gt hα_pos
        rw [hCone_cone φ_ext x hgt hlt, hs_eq]
        have hp_div : (x 0 / α, x 1 / α) = p := by
          ext <;> simp [hx0, hx1, mul_div_cancel_left₀ _ hα_ne]
        rw [hp_div, hx2]
        refine hExtR3 ?_ ?_ ?_ <;>
          { simp only [c_top, liftPt2D, hAddApp, hSmulApp, hMk0, hMk1, hMk2,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }

  have hConeRefBotPt : ∀ (p : ℝ × ℝ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      coneRef3D φ_ext ((1 - α) • c_bot + α • liftPt2D (-1 / 2) p) =
        (1 - α) • c_bot + α • liftPt2D (-1 / 2) (φ_ext p) := by
    intro p α hα
    have hrz_in : (1 - α) • c_bot + α • liftPt2D (-1 / 2) p =
        rz ((1 - α) • c_top + α • liftPt2D (1 / 2) p) := by
      refine hExtR3 ?_ ?_ ?_ <;>
        { simp only [rz, c_bot, c_top, liftPt2D, hAddApp, hSmulApp, hMk0, hMk1, hMk2]; try ring }
    have hrz_out : rz ((1 - α) • c_top + α • liftPt2D (1 / 2) (φ_ext p)) =
        (1 - α) • c_bot + α • liftPt2D (-1 / 2) (φ_ext p) := by
      refine hExtR3 ?_ ?_ ?_ <;>
        { simp only [rz, c_bot, c_top, liftPt2D, hAddApp, hSmulApp, hMk0, hMk1, hMk2]; try ring }
    rw [hrz_in, hCone_rz, hConeRefTopPt p α hα, hrz_out]

  have hImgEdge0 : φ_ext '' polyEdgeSet2D Q₀ = polyEdgeSet2D (squareLoop2D 1) := by
    rw [← hEdgeQ₁, hImgPoly, hEdgeQsq]

  have hImg_core : Ψ_core '' extrudedBiconeSurf Q₀ (-1 / 2) (1 / 2) c_bot c_top =
      extrudedBiconeSurf (squareLoop2D 1) (-1 / 2) (1 / 2) c_bot c_top := by
    have hCoreBot : Ψ_core '' coneSet3D c_bot (liftPt2D (-1 / 2) '' polyEdgeSet2D Q₀) =
        coneSet3D c_bot (liftPt2D (-1 / 2) '' polyEdgeSet2D (squareLoop2D 1)) := by
      ext y
      simp only [coneSet3D, Set.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨x, ⟨_, ⟨p, hp, rfl⟩, hx_seg⟩, rfl⟩
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨α, hα, rfl⟩
        refine ⟨liftPt2D (-1 / 2) (φ_ext p), ⟨φ_ext p, ?_, rfl⟩, ?_⟩
        · rw [← hImgEdge0]; exact Set.mem_image_of_mem _ hp
        · rw [hΨ_core_all, hConeRefBotPt p α hα, segment_eq_image]
          exact ⟨α, hα, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, hy_seg⟩
        rw [← hImgEdge0] at hq
        rcases hq with ⟨p, hp, rfl⟩
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨α, hα, rfl⟩
        refine ⟨(1 - α) • c_bot + α • liftPt2D (-1 / 2) p,
          ⟨liftPt2D (-1 / 2) p, ⟨p, hp, rfl⟩, ?_⟩, ?_⟩
        · rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
        · rw [hΨ_core_all, hConeRefBotPt p α hα]
    have hCoreTop : Ψ_core '' coneSet3D c_top (liftPt2D (1 / 2) '' polyEdgeSet2D Q₀) =
        coneSet3D c_top (liftPt2D (1 / 2) '' polyEdgeSet2D (squareLoop2D 1)) := by
      ext y
      simp only [coneSet3D, Set.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨x, ⟨_, ⟨p, hp, rfl⟩, hx_seg⟩, rfl⟩
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨α, hα, rfl⟩
        refine ⟨liftPt2D (1 / 2) (φ_ext p), ⟨φ_ext p, ?_, rfl⟩, ?_⟩
        · rw [← hImgEdge0]; exact Set.mem_image_of_mem _ hp
        · rw [hΨ_core_all, hConeRefTopPt p α hα, segment_eq_image]
          exact ⟨α, hα, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, hy_seg⟩
        rw [← hImgEdge0] at hq
        rcases hq with ⟨p, hp, rfl⟩
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨α, hα, rfl⟩
        refine ⟨(1 - α) • c_top + α • liftPt2D (1 / 2) p,
          ⟨liftPt2D (1 / 2) p, ⟨p, hp, rfl⟩, ?_⟩, ?_⟩
        · rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
        · rw [hΨ_core_all, hConeRefTopPt p α hα]
    have hCoreMid : Ψ_core '' {x : R3 | -1 / 2 ≤ x 2 ∧ x 2 ≤ 1 / 2 ∧ (x 0, x 1) ∈ polyEdgeSet2D Q₀} =
        {y : R3 | -1 / 2 ≤ y 2 ∧ y 2 ≤ 1 / 2 ∧ (y 0, y 1) ∈ polyEdgeSet2D (squareLoop2D 1)} := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxlo, hxhi, hx_ed⟩, rfl⟩
        have hz_abs : |x 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hxhi⟩
        rw [hΨ_core_all x, hCone_mid φ_ext x hz_abs]
        refine ⟨by dsimp [liftPt2D]; rw [hMk2]; exact hxlo,
                by dsimp [liftPt2D]; rw [hMk2]; exact hxhi, ?_⟩
        dsimp only [liftPt2D]
        rw [hMk0, hMk1, Prod.mk.eta, ← hImgEdge0]
        exact Set.mem_image_of_mem _ hx_ed
      · rintro ⟨hylo, hyhi, hy_ed⟩
        rw [← hImgEdge0] at hy_ed
        rcases hy_ed with ⟨p, hp, hp_eq⟩
        let x : R3 := liftPt2D (y 2) p
        have hx2 : x 2 = y 2 := rfl
        have hz_abs : |x 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hyhi⟩
        refine ⟨x, ⟨hylo, hyhi, ?_⟩, ?_⟩
        · dsimp only [x, liftPt2D]
          rw [hMk0, hMk1, Prod.mk.eta]
          exact hp
        · rw [hΨ_core_all x, hCone_mid φ_ext x hz_abs]
          dsimp only [x, liftPt2D]
          rw [hMk0, hMk1, hMk2, Prod.mk.eta, hp_eq]
          exact hExtR3 rfl rfl rfl
    unfold extrudedBiconeSurf
    rw [Set.image_union, Set.image_union, hCoreBot, hCoreMid, hCoreTop]

  refine ⟨Ψ_core ∘ Φ_shear, Φ_shear_inv ∘ Ψ_core_inv,
    hPL_comp Φ_shear Φ_shear_inv Ψ_core Ψ_core_inv hPL_shear hPL_core, ?_⟩
  rw [Set.image_comp, hImg_shear, hImg_core]


theorem planar_polygon_schoenflies_and_extruded_bicone : (∀ (Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3),
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv →
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv →
      IsGlobalPLHomeoR3 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv)) ∧
    BoxTetExtensionSpec ∧
    RelPolyHomeo2DSpec ∧
    (∀ (K : List (R3 × R3 × R3)) (e_dir : R3),
      IsPoly2Sphere K → IsGenericHeightDir K e_dir → sphereSaddleMult K e_dir = 0 →
      ∃ (O O_inv : R3 → R3) (K' : List (R3 × R3 × R3)),
        IsGlobalPLHomeoR3 O O_inv ∧
        surfCarrier K' = O '' surfCarrier K ∧
        IsPoly2Sphere K' ∧
        IsGenericHeightDir K' (BraidClosure.mkR3 0 0 1) ∧
        sphereSaddleMult K' (BraidClosure.mkR3 0 0 1) = 0) ∧
    (∀ (R₀ z_lo z_hi : ℝ) (Q₀ : List (ℝ × ℝ)) (v_bot v_top : R3),
      2 < R₀ → z_lo < z_hi → v_bot 2 < z_lo → z_hi < v_top 2 →
      |v_bot 0| < R₀ / 2 → |v_bot 1| < R₀ / 2 →
      |v_top 0| < R₀ / 2 → |v_top 1| < R₀ / 2 →
      IsSimplePoly2D Q₀ →
      (∀ p ∈ Q₀, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      ∃ Ψ Ψ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Ψ Ψ_inv ∧
        Ψ '' extrudedBiconeSurf Q₀ z_lo z_hi v_bot v_top = plCubeBdry 1) :=
by
  classical
  
  
  
  obtain ⟨hPA_comp, hPL_comp⟩ := piecewise_affine_and_global_pl_homeo_comp
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_vec, _⟩ := global_pa_lattice_and_mcshane_approx
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters := meisters_polygon_triangulation_and_parabola_homeo hWind
  have hPoly2D : RelPolyHomeo2DSpec := parabola_common_refinement_rel_poly_homeo hWind hMeisters

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (r : ℝ) (a : R3) (i : Fin 3), (r • a) i = r * a i := fun _ _ _ => rfl
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2; ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  have hNormSqEq : ∀ u : R3, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    rw [← real_inner_self_eq_norm_sq, hInnerEq]
    ring

  have hStrictOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
    intro H
    induction H with
    | nil =>
      have heq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
        ext x; simp
      rw [heq]; exact isOpen_univ
    | cons p rest ih =>
      have heq : {x : R3 | ∀ q ∈ (p :: rest : PolyCell3), inner ℝ q.1 x < q.2} =
          {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ rest, inner ℝ q.1 x < q.2} := by
        ext x; simp
      change IsOpen {x : R3 | ∀ q ∈ (p :: rest : PolyCell3), inner ℝ q.1 x < q.2}
      rw [heq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  obtain ⟨mkBoxCell, hBoxCellSet, hBoxCellPart1⟩ :
      ∃ mkBoxCell : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PolyCell3,
        (∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
          polyCellSet (mkBoxCell a₀ b₀ a₁ b₁ a₂ b₂) =
            {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}) ∧
        (∀ {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ},
          a₀ < b₀ → a₁ < b₁ → a₂ < b₂ →
          IsPolyCellPartition
            {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}
            [mkBoxCell a₀ b₀ a₁ b₁ a₂ b₂]) := by
    let cellFn : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PolyCell3 :=
      fun a₀ b₀ a₁ b₁ a₂ b₂ =>
        [(BraidClosure.mkR3 (-1) 0 0, -a₀), (BraidClosure.mkR3 1 0 0, b₀),
         (BraidClosure.mkR3 0 (-1) 0, -a₁), (BraidClosure.mkR3 0 1 0, b₁),
         (BraidClosure.mkR3 0 0 (-1), -a₂), (BraidClosure.mkR3 0 0 1, b₂)]
    have hSet : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
        polyCellSet (cellFn a₀ b₀ a₁ b₁ a₂ b₂) =
          {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
      intro a₀ b₀ a₁ b₁ a₂ b₂
      ext x
      constructor
      · intro hx
        have h0a := hx (BraidClosure.mkR3 (-1) 0 0, -a₀) (by simp [cellFn])
        have h0b := hx (BraidClosure.mkR3 1 0 0, b₀) (by simp [cellFn])
        have h1a := hx (BraidClosure.mkR3 0 (-1) 0, -a₁) (by simp [cellFn])
        have h1b := hx (BraidClosure.mkR3 0 1 0, b₁) (by simp [cellFn])
        have h2a := hx (BraidClosure.mkR3 0 0 (-1), -a₂) (by simp [cellFn])
        have h2b := hx (BraidClosure.mkR3 0 0 1, b₂) (by simp [cellFn])
        rw [hInnerEq, hMk0, hMk1, hMk2] at h0a h0b h1a h1b h2a h2b
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ p hp
        simp only [cellFn, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          { dsimp only; rw [hInnerEq, hMk0, hMk1, hMk2]; linarith }
    refine ⟨cellFn, hSet, ?_⟩
    intro a₀ b₀ a₁ b₁ a₂ b₂ h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      subst hH
      let m : R3 := BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)
      have hSub : {x : R3 | ∀ p ∈ cellFn a₀ b₀ a₁ b₁ a₂ b₂, inner ℝ p.1 x < p.2} ⊆
          polyCellSet (cellFn a₀ b₀ a₁ b₁ a₂ b₂) :=
        fun _ hx p hp => le_of_lt (hx p hp)
      refine ⟨m, interior_maximal hSub (hStrictOpen (cellFn a₀ b₀ a₁ b₁ a₂ b₂)) ?_⟩
      intro p hp
      simp only [cellFn, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        { dsimp only [m]; rw [hInnerEq, hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; linarith }
    · intro i j hij
      exfalso
      have hi1 : i.val < 1 := i.isLt
      have hj1 : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp [hSet]

  have hCubePart : ∀ R : ℝ, 0 < R →
      IsPolyCellPartition (closedCube3 R) [mkBoxCell (-R) R (-R) R (-R) R] := by
    intro R hR
    have hEq : closedCube3 R =
        {x : R3 | -R ≤ x 0 ∧ x 0 ≤ R ∧ -R ≤ x 1 ∧ x 1 ≤ R ∧ -R ≤ x 2 ∧ x 2 ≤ R} := by
      ext x
      constructor
      · intro hx
        have h0 := abs_le.mp (hx 0)
        have h1 := abs_le.mp (hx 1)
        have h2 := abs_le.mp (hx 2)
        exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i
        fin_cases i
        · exact abs_le.mpr ⟨h0a, h0b⟩
        · exact abs_le.mpr ⟨h1a, h1b⟩
        · exact abs_le.mpr ⟨h2a, h2b⟩
    rw [hEq]
    exact hBoxCellPart1 (by linarith) (by linarith) (by linarith)

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c
  have hGPA_coord0 : IsGlobalPA (fun x : R3 => x 0) := by
    have h := hGPA_aff (BraidClosure.mkR3 1 0 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) = (fun x : R3 => x 0) := by
      funext x; rw [hInnerEq, hMk0, hMk1, hMk2]; ring
    rwa [hEq] at h
  have hGPA_coord1 : IsGlobalPA (fun x : R3 => x 1) := by
    have h := hGPA_aff (BraidClosure.mkR3 0 1 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) = (fun x : R3 => x 1) := by
      funext x; rw [hInnerEq, hMk0, hMk1, hMk2]; ring
    rwa [hEq] at h
  have hGPA_coord2 : IsGlobalPA (fun x : R3 => x 2) := by
    have h := hGPA_aff (BraidClosure.mkR3 0 0 1) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) = (fun x : R3 => x 2) := by
      funext x; rw [hInnerEq, hMk0, hMk1, hMk2]; ring
    rwa [hEq] at h
  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).1
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.2
  have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    simpa only [neg_one_mul] using hGPA_smul (-1) f hf
  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) (-f x)) := by
      funext x; exact abs_eq_max_neg
    rw [hEq]
    exact hGPA_max hf (hGPA_neg hf)

  have hContMkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc0
    · exact hc1
    · exact hc2

  have hGlobalPL_of_GPA : ∀ {φ₀ φ₁ φ₂ ψ₀ ψ₁ ψ₂ : R3 → ℝ},
      IsGlobalPA φ₀ → IsGlobalPA φ₁ → IsGlobalPA φ₂ →
      IsGlobalPA ψ₀ → IsGlobalPA ψ₁ → IsGlobalPA ψ₂ →
      (∀ x : R3, (BraidClosure.mkR3 (ψ₀ (BraidClosure.mkR3 (φ₀ x) (φ₁ x) (φ₂ x)))
        (ψ₁ (BraidClosure.mkR3 (φ₀ x) (φ₁ x) (φ₂ x)))
        (ψ₂ (BraidClosure.mkR3 (φ₀ x) (φ₁ x) (φ₂ x)))) = x) →
      (∀ y : R3, (BraidClosure.mkR3 (φ₀ (BraidClosure.mkR3 (ψ₀ y) (ψ₁ y) (ψ₂ y)))
        (φ₁ (BraidClosure.mkR3 (ψ₀ y) (ψ₁ y) (ψ₂ y)))
        (φ₂ (BraidClosure.mkR3 (ψ₀ y) (ψ₁ y) (ψ₂ y)))) = y) →
      IsGlobalPLHomeoR3
        (fun x : R3 => BraidClosure.mkR3 (φ₀ x) (φ₁ x) (φ₂ x))
        (fun y : R3 => BraidClosure.mkR3 (ψ₀ y) (ψ₁ y) (ψ₂ y)) := by
    intro φ₀ φ₁ φ₂ ψ₀ ψ₁ ψ₂ hφ₀ hφ₁ hφ₂ hψ₀ hψ₁ hψ₂ hLeft hRight
    refine ⟨hContMkR3 hφ₀.1 hφ₁.1 hφ₂.1, hContMkR3 hψ₀.1 hψ₁.1 hψ₂.1, hLeft, hRight, ?_⟩
    intro R hR
    have hPart := hCubePart R hR
    exact ⟨hGPA_vec (closedCube3 R) _ φ₀ φ₁ φ₂ hPart hφ₀ hφ₁ hφ₂,
      hGPA_vec (closedCube3 R) _ ψ₀ ψ₁ ψ₂ hPart hψ₀ hψ₁ hψ₂⟩

  
  
  
  have hBoxExt : BoxTetExtensionSpec := by
    intro R₀ z_a z_b L hR₀ hza_zb _ hDet hPartDom hPartTgt hDomOverlap hTgtOverlap hBdryFix
    have hCramer : ∀ T : Tet3,
        let e₁ := T.2.1 - T.1
        let e₂ := T.2.2.1 - T.1
        let e₃ := T.2.2.2 - T.1
        inner ℝ (tetNormal1 T) e₁ = tetDet T ∧
        inner ℝ (tetNormal2 T) e₁ = 0 ∧
        inner ℝ (tetNormal3 T) e₁ = 0 ∧
        inner ℝ (tetNormal1 T) e₂ = 0 ∧
        inner ℝ (tetNormal2 T) e₂ = tetDet T ∧
        inner ℝ (tetNormal3 T) e₂ = 0 ∧
        inner ℝ (tetNormal1 T) e₃ = 0 ∧
        inner ℝ (tetNormal2 T) e₃ = 0 ∧
        inner ℝ (tetNormal3 T) e₃ = tetDet T := by
      intro T
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
        simp only [hInnerEq, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
          hMk0, hMk1, hMk2, hSubApp]
        ring
      }
    have hCramerVec : ∀ (T : Tet3) (u : R3),
        inner ℝ (tetNormal1 T) u • (T.2.1 - T.1) +
        inner ℝ (tetNormal2 T) u • (T.2.2.1 - T.1) +
        inner ℝ (tetNormal3 T) u • (T.2.2.2 - T.1) =
        tetDet T • u := by
      intro T u
      ext i
      fin_cases i
      · change (inner ℝ (tetNormal1 T) u • (T.2.1 - T.1) +
          inner ℝ (tetNormal2 T) u • (T.2.2.1 - T.1) +
          inner ℝ (tetNormal3 T) u • (T.2.2.2 - T.1)) 0 = (tetDet T • u) 0
        simp only [hAddApp, hSubApp, hSmulApp, hInnerEq, tetNormal1, tetNormal2, tetNormal3,
          crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2]
        ring
      · change (inner ℝ (tetNormal1 T) u • (T.2.1 - T.1) +
          inner ℝ (tetNormal2 T) u • (T.2.2.1 - T.1) +
          inner ℝ (tetNormal3 T) u • (T.2.2.2 - T.1)) 1 = (tetDet T • u) 1
        simp only [hAddApp, hSubApp, hSmulApp, hInnerEq, tetNormal1, tetNormal2, tetNormal3,
          crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2]
        ring
      · change (inner ℝ (tetNormal1 T) u • (T.2.1 - T.1) +
          inner ℝ (tetNormal2 T) u • (T.2.2.1 - T.1) +
          inner ℝ (tetNormal3 T) u • (T.2.2.2 - T.1)) 2 = (tetDet T • u) 2
        simp only [hAddApp, hSubApp, hSmulApp, hInnerEq, tetNormal1, tetNormal2, tetNormal3,
          crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2]
        ring
    have hAffEval : ∀ (T S : Tet3) (x : R3),
        tetAffineMap T S x =
          S.1 +
          tetBary1 T x • (S.2.1 - S.1) +
          tetBary2 T x • (S.2.2.1 - S.1) +
          tetBary3 T x • (S.2.2.2 - S.1) := by
      intro T S x
      have hLinDiff : tetLinearPart T S x - tetLinearPart T S T.1 =
          tetLinearPart T S (x - T.1) := (LinearMap.map_sub (tetLinearPart T S) x T.1).symm
      calc tetAffineMap T S x
          = tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) := rfl
        _ = S.1 + (tetLinearPart T S x - tetLinearPart T S T.1) := by abel
        _ = S.1 + tetLinearPart T S (x - T.1) := by rw [hLinDiff]
        _ = S.1 + (tetBary1 T x • (S.2.1 - S.1) +
                   tetBary2 T x • (S.2.2.1 - S.1) +
                   tetBary3 T x • (S.2.2.2 - S.1)) := rfl
        _ = S.1 + tetBary1 T x • (S.2.1 - S.1) +
            tetBary2 T x • (S.2.2.1 - S.1) +
            tetBary3 T x • (S.2.2.2 - S.1) := by abel
    have hBaryPres : ∀ (T S : Tet3), 0 < tetDet S → ∀ x : R3,
        tetBary1 S (tetAffineMap T S x) = tetBary1 T x ∧
        tetBary2 S (tetAffineMap T S x) = tetBary2 T x ∧
        tetBary3 S (tetAffineMap T S x) = tetBary3 T x := by
      intro T S hDS x
      have hDS_ne : tetDet S ≠ 0 := ne_of_gt hDS
      obtain ⟨h11, h21, h31, h12, h22, h32, h13, h23, h33⟩ := hCramer S
      have hDiff : tetAffineMap T S x - S.1 =
          tetBary1 T x • (S.2.1 - S.1) +
          tetBary2 T x • (S.2.2.1 - S.1) +
          tetBary3 T x • (S.2.2.2 - S.1) := by
        rw [hAffEval T S x]; abel
      refine ⟨?_, ?_, ?_⟩
      · change inner ℝ (tetNormal1 S) (tetAffineMap T S x - S.1) / tetDet S = tetBary1 T x
        rw [hDiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, h11, h12, h13]
        have hNum : tetBary1 T x * tetDet S + tetBary2 T x * 0 + tetBary3 T x * 0 =
            tetBary1 T x * tetDet S := by ring
        rw [hNum, mul_div_cancel_right₀ _ hDS_ne]
      · change inner ℝ (tetNormal2 S) (tetAffineMap T S x - S.1) / tetDet S = tetBary2 T x
        rw [hDiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, h21, h22, h23]
        have hNum : tetBary1 T x * 0 + tetBary2 T x * tetDet S + tetBary3 T x * 0 =
            tetBary2 T x * tetDet S := by ring
        rw [hNum, mul_div_cancel_right₀ _ hDS_ne]
      · change inner ℝ (tetNormal3 S) (tetAffineMap T S x - S.1) / tetDet S = tetBary3 T x
        rw [hDiff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, h31, h32, h33]
        have hNum : tetBary1 T x * 0 + tetBary2 T x * 0 + tetBary3 T x * tetDet S =
            tetBary3 T x * tetDet S := by ring
        rw [hNum, mul_div_cancel_right₀ _ hDS_ne]
    have hAffLeftInv : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S → ∀ x : R3,
        tetAffineMap S T (tetAffineMap T S x) = x := by
      intro T S hDT hDS x
      have hDT_ne : tetDet T ≠ 0 := ne_of_gt hDT
      obtain ⟨hb1, hb2, hb3⟩ := hBaryPres T S hDS x
      have hSum : tetBary1 T x • (T.2.1 - T.1) +
          tetBary2 T x • (T.2.2.1 - T.1) +
          tetBary3 T x • (T.2.2.2 - T.1) = x - T.1 := by
        dsimp only [tetBary1, tetBary2, tetBary3]
        simp only [div_eq_inv_mul, mul_smul]
        rw [← smul_add, ← smul_add, hCramerVec T (x - T.1), smul_smul,
          inv_mul_cancel₀ hDT_ne, one_smul]
      calc tetAffineMap S T (tetAffineMap T S x)
          = T.1 + tetBary1 S (tetAffineMap T S x) • (T.2.1 - T.1) +
              tetBary2 S (tetAffineMap T S x) • (T.2.2.1 - T.1) +
              tetBary3 S (tetAffineMap T S x) • (T.2.2.2 - T.1) := hAffEval S T (tetAffineMap T S x)
        _ = T.1 + (tetBary1 T x • (T.2.1 - T.1) +
                   tetBary2 T x • (T.2.2.1 - T.1) +
                   tetBary3 T x • (T.2.2.2 - T.1)) := by rw [hb1, hb2, hb3]; abel
        _ = T.1 + (x - T.1) := by rw [hSum]
        _ = x := by abel
    have hNegHalfIff : ∀ (n x v₀ : R3) (d : ℝ), 0 < d →
        (inner ℝ (-n) x ≤ inner ℝ (-n) v₀ ↔ 0 ≤ inner ℝ n (x - v₀) / d) := by
      intro n x v₀ d hd
      rw [le_div_iff₀ hd, zero_mul, inner_neg_left, inner_neg_left, inner_sub_right]
      constructor <;> intro h <;> linarith
    have hPosHalfIff : ∀ (n x v₀ : R3) (r d : ℝ), 0 < d →
        (inner ℝ n x ≤ inner ℝ n v₀ + r * d ↔ inner ℝ n (x - v₀) / d ≤ r) := by
      intro n x v₀ r d hd
      rw [div_le_iff₀ hd, inner_sub_right]
      constructor <;> intro h <;> linarith
    have hTetCellBary : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
        x ∈ polyCellSet (tetCell T) ↔
          0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x ∧
          tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
      intro T hDT x
      have hMem : x ∈ polyCellSet (tetCell T) ↔
          inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 ∧
          inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 ∧
          inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 ∧
          inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T := by
        simp [polyCellSet, tetCell]
      rw [hMem,
          hNegHalfIff (tetNormal1 T) x T.1 (tetDet T) hDT,
          hNegHalfIff (tetNormal2 T) x T.1 (tetDet T) hDT,
          hNegHalfIff (tetNormal3 T) x T.1 (tetDet T) hDT]
      have hFourth : (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
          tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
        rw [show inner ℝ (tetNormal0 T) T.1 + tetDet T =
            inner ℝ (tetNormal0 T) T.1 + 1 * tetDet T by ring,
          hPosHalfIff (tetNormal0 T) x T.1 1 (tetDet T) hDT]
        dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]
        rw [inner_add_left, inner_add_left, add_div, add_div]
      rw [hFourth]; rfl
    have hMapTetCell : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S → ∀ x : R3,
        x ∈ polyCellSet (tetCell T) ↔ tetAffineMap T S x ∈ polyCellSet (tetCell S) := by
      intro T S hDT hDS x
      obtain ⟨hb1, hb2, hb3⟩ := hBaryPres T S hDS x
      rw [hTetCellBary T hDT x, hTetCellBary S hDS (tetAffineMap T S x), hb1, hb2, hb3]

    let B : Set R3 := box3D R₀ z_a z_b
    let O_box : Set R3 := openBox3D R₀ z_a z_b
    let Ψ : R3 → R3 := fun x =>
      if h : ∃ p ∈ L, x ∈ polyCellSet (tetCell p.1) then
        tetAffineMap (Classical.choose h).1 (Classical.choose h).2 x
      else x
    let Ψ_inv : R3 → R3 := fun y =>
      if h : ∃ p ∈ L, y ∈ polyCellSet (tetCell p.2) then
        tetAffineMap (Classical.choose h).2 (Classical.choose h).1 y
      else y

    have hEqΨ : ∀ p ∈ L, Set.EqOn Ψ (tetAffineMap p.1 p.2) (polyCellSet (tetCell p.1)) := by
      intro p hp x hx
      have h : ∃ q ∈ L, x ∈ polyCellSet (tetCell q.1) := ⟨p, hp, hx⟩
      dsimp only [Ψ]
      simp only [h, ↓reduceDIte]
      obtain ⟨hq, hxq⟩ := Classical.choose_spec h
      exact hDomOverlap (Classical.choose h) hq p hp x hxq hx
    have hEqΨinv : ∀ p ∈ L, Set.EqOn Ψ_inv (tetAffineMap p.2 p.1) (polyCellSet (tetCell p.2)) := by
      intro p hp y hy
      have h : ∃ q ∈ L, y ∈ polyCellSet (tetCell q.2) := ⟨p, hp, hy⟩
      dsimp only [Ψ_inv]
      simp only [h, ↓reduceDIte]
      obtain ⟨hq, hyq⟩ := Classical.choose_spec h
      exact hTgtOverlap (Classical.choose h) hq p hp y hyq hy

    have hB_dom : B = {x : R3 | ∃ p ∈ L, x ∈ polyCellSet (tetCell p.1)} := by
      dsimp only [B]
      rw [hPartDom.2.2]
      ext x
      simp only [Set.mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩; exact ⟨p, hp, hx⟩
      · rintro ⟨p, hp, hx⟩; exact ⟨tetCell p.1, ⟨p, hp, rfl⟩, hx⟩
    have hB_tgt : B = {y : R3 | ∃ p ∈ L, y ∈ polyCellSet (tetCell p.2)} := by
      dsimp only [B]
      rw [hPartTgt.2.2]
      ext y
      simp only [Set.mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩; exact ⟨p, hp, hy⟩
      · rintro ⟨p, hp, hy⟩; exact ⟨tetCell p.2, ⟨p, hp, rfl⟩, hy⟩

    have hLeftInv : ∀ x : R3, Ψ_inv (Ψ x) = x := by
      intro x
      by_cases hxB : x ∈ B
      · rw [hB_dom] at hxB
        rcases hxB with ⟨p, hp, hxp⟩
        have hΨx : Ψ x = tetAffineMap p.1 p.2 x := hEqΨ p hp hxp
        have hyp : tetAffineMap p.1 p.2 x ∈ polyCellSet (tetCell p.2) :=
          (hMapTetCell p.1 p.2 (hDet p hp).1 (hDet p hp).2 x).mp hxp
        rw [hΨx, hEqΨinv p hp hyp]
        exact hAffLeftInv p.1 p.2 (hDet p hp).1 (hDet p hp).2 x
      · have hn1 : ¬ ∃ p ∈ L, x ∈ polyCellSet (tetCell p.1) := by
          rw [hB_dom] at hxB; exact hxB
        have hn2 : ¬ ∃ p ∈ L, x ∈ polyCellSet (tetCell p.2) := by
          rw [hB_tgt] at hxB; exact hxB
        have hΨx : Ψ x = x := by dsimp only [Ψ]; simp only [hn1, ↓reduceDIte]
        rw [hΨx]
        dsimp only [Ψ_inv]; simp only [hn2, ↓reduceDIte]

    have hRightInv : ∀ y : R3, Ψ (Ψ_inv y) = y := by
      intro y
      by_cases hyB : y ∈ B
      · rw [hB_tgt] at hyB
        rcases hyB with ⟨p, hp, hyp⟩
        have hΨy : Ψ_inv y = tetAffineMap p.2 p.1 y := hEqΨinv p hp hyp
        have hxp : tetAffineMap p.2 p.1 y ∈ polyCellSet (tetCell p.1) :=
          (hMapTetCell p.2 p.1 (hDet p hp).2 (hDet p hp).1 y).mp hyp
        rw [hΨy, hEqΨ p hp hxp]
        exact hAffLeftInv p.2 p.1 (hDet p hp).2 (hDet p hp).1 y
      · have hn1 : ¬ ∃ p ∈ L, y ∈ polyCellSet (tetCell p.1) := by
          rw [hB_dom] at hyB; exact hyB
        have hn2 : ¬ ∃ p ∈ L, y ∈ polyCellSet (tetCell p.2) := by
          rw [hB_tgt] at hyB; exact hyB
        have hΨy : Ψ_inv y = y := by dsimp only [Ψ_inv]; simp only [hn2, ↓reduceDIte]
        rw [hΨy]
        dsimp only [Ψ]; simp only [hn1, ↓reduceDIte]

    have hFixExt : ∀ x : R3, x ∉ O_box → Ψ x = x ∧ Ψ_inv x = x := by
      intro x hxO
      by_cases hxB : x ∈ B
      · have hxDom := hxB
        rw [hB_dom] at hxDom
        rcases hxDom with ⟨p, hp, hxp⟩
        have hΨx : Ψ x = x := by
          rw [hEqΨ p hp hxp]
          exact hBdryFix p hp x ⟨hxp, hxB, hxO⟩
        refine ⟨hΨx, ?_⟩
        calc Ψ_inv x = Ψ_inv (Ψ x) := by rw [hΨx]
          _ = x := hLeftInv x
      · have hn1 : ¬ ∃ p ∈ L, x ∈ polyCellSet (tetCell p.1) := by
          rw [hB_dom] at hxB; exact hxB
        have hn2 : ¬ ∃ p ∈ L, x ∈ polyCellSet (tetCell p.2) := by
          rw [hB_tgt] at hxB; exact hxB
        exact ⟨by dsimp only [Ψ]; simp only [hn1, ↓reduceDIte],
               by dsimp only [Ψ_inv]; simp only [hn2, ↓reduceDIte]⟩

    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons p H' ih =>
        have hEq : polyCellSet (p :: H') = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet H' := by
          ext x; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

    have hClosedCoverCont : ∀ (M : List (Tet3 × Tet3)) (cellFn : Tet3 × Tet3 → PolyCell3)
        (affFn : Tet3 × Tet3 → (R3 →ᵃ[ℝ] R3)) (F : R3 → R3),
        (∀ p ∈ M, Set.EqOn F (affFn p) (polyCellSet (cellFn p))) →
        IsClosed {x : R3 | ∃ p ∈ M, x ∈ polyCellSet (cellFn p)} ∧
        ContinuousOn F {x : R3 | ∃ p ∈ M, x ∈ polyCellSet (cellFn p)} := by
      intro M cellFn affFn F hEqM
      induction M with
      | nil =>
        have hEmpty : {x : R3 | ∃ p ∈ ([] : List (Tet3 × Tet3)), x ∈ polyCellSet (cellFn p)} = ∅ := by
          ext x; simp
        rw [hEmpty]
        exact ⟨isClosed_empty, continuousOn_empty F⟩
      | cons p M' ih =>
        have hUnion : {x : R3 | ∃ q ∈ p :: M', x ∈ polyCellSet (cellFn q)} =
            polyCellSet (cellFn p) ∪ {x : R3 | ∃ q ∈ M', x ∈ polyCellSet (cellFn q)} := by
          ext x
          change (∃ q ∈ p :: M', x ∈ polyCellSet (cellFn q)) ↔
            x ∈ polyCellSet (cellFn p) ∨ ∃ q ∈ M', x ∈ polyCellSet (cellFn q)
          simp only [List.mem_cons, exists_eq_or_imp]
        rw [hUnion]
        obtain ⟨hClM', hContM'⟩ := ih (fun q hq => hEqM q (List.mem_cons_of_mem p hq))
        have hClP : IsClosed (polyCellSet (cellFn p)) := hClosedCell (cellFn p)
        have hContP : ContinuousOn F (polyCellSet (cellFn p)) :=
          (AffineMap.continuous_of_finiteDimensional (affFn p)).continuousOn.congr
            (hEqM p List.mem_cons_self)
        exact ⟨hClP.union hClM', hContP.union_of_isClosed hContM' hClP hClM'⟩

    obtain ⟨hClosedB, hContOnB_Ψ⟩ :=
      hClosedCoverCont L (fun p => tetCell p.1) (fun p => tetAffineMap p.1 p.2) Ψ hEqΨ
    rw [← hB_dom] at hClosedB hContOnB_Ψ
    have hContOnB_Ψinv : ContinuousOn Ψ_inv B := by
      rw [hB_tgt]
      exact (hClosedCoverCont L (fun p => tetCell p.2) (fun p => tetAffineMap p.2 p.1) Ψ_inv hEqΨinv).2

    have hOpenO : IsOpen O_box := by
      have hEq : O_box =
          {x : R3 | |x 0| < R₀} ∩ {x : R3 | |x 1| < R₀} ∩
          {x : R3 | z_a < x 2} ∩ {x : R3 | x 2 < z_b} := by
        ext x; simp [O_box, openBox3D, and_assoc]
      rw [hEq]
      exact (((isOpen_lt (hCont_coord 0).abs continuous_const).inter
        (isOpen_lt (hCont_coord 1).abs continuous_const)).inter
        (isOpen_lt continuous_const (hCont_coord 2))).inter
        (isOpen_lt (hCont_coord 2) continuous_const)
    have hClosedComplO : IsClosed (O_boxᶜ) := hOpenO.isClosed_compl
    have hUnionUniv : B ∪ O_boxᶜ = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hxO : x ∈ O_box
      · exact Or.inl ⟨le_of_lt hxO.1, le_of_lt hxO.2.1, le_of_lt hxO.2.2.1, le_of_lt hxO.2.2.2⟩
      · exact Or.inr hxO
    have hContΨ : Continuous Ψ := by
      rw [← continuousOn_univ, ← hUnionUniv]
      have hContExt : ContinuousOn Ψ (O_boxᶜ) :=
        continuousOn_id.congr (fun x hx => (hFixExt x hx).1)
      exact hContOnB_Ψ.union_of_isClosed hContExt hClosedB hClosedComplO
    have hContΨinv : Continuous Ψ_inv := by
      rw [← continuousOn_univ, ← hUnionUniv]
      have hContExt : ContinuousOn Ψ_inv (O_boxᶜ) :=
        continuousOn_id.congr (fun x hx => (hFixExt x hx).2)
      exact hContOnB_Ψinv.union_of_isClosed hContExt hClosedB hClosedComplO

    have hSepCoord : ∀ {S₁ S₂ : Set R3} (k : Fin 3) (c : ℝ),
        (∀ x ∈ S₁, x k ≤ c) → (∀ x ∈ S₂, c ≤ x k) →
        Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ k c h₁ h₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
      obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₂
      let δ : ℝ := min ε₁ ε₂ / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith [lt_min hε₁ hε₂]
      let ek : R3 := if k = 0 then BraidClosure.mkR3 δ 0 0
        else if k = 1 then BraidClosure.mkR3 0 δ 0
        else BraidClosure.mkR3 0 0 δ
      have he_norm : ‖ek‖ = δ := by
        have hsq : ‖ek‖ ^ 2 = δ ^ 2 := by
          fin_cases k <;> simp [ek, hNormSqEq, hMk0, hMk1, hMk2]
        nlinarith [norm_nonneg ek]
      have he_coord : ek k = δ := by
        fin_cases k <;> simp [ek, hMk0, hMk1, hMk2]
      have hp : x + ek ∈ S₁ := by
        apply interior_subset (hB₁ ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]
        dsimp only [δ]; linarith [min_le_left ε₁ ε₂]
      have hm : x - ek ∈ S₂ := by
        apply interior_subset (hB₂ ?_)
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he_norm]
        dsimp only [δ]; linarith [min_le_right ε₁ ε₂]
      have hle₁ : x k + δ ≤ c := by
        have h := h₁ (x + ek) hp; rwa [hAddApp, he_coord] at h
      have hle₂ : c ≤ x k - δ := by
        have h := h₂ (x - ek) hm; rwa [hSubApp, he_coord] at h
      linarith

    have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
        IsPolyCellPartition X₁ L₁ →
        IsPolyCellPartition X₂ L₂ →
        Disjoint (interior X₁) (interior X₂) →
        IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
      intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
      have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
        intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
      have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
        intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hP₁.1 H h1
        · exact hP₂.1 H h2
      · intro i j hij
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
            (interior_mono (hSub₂ _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
            (interior_mono (hSub₁ _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact hP₂.2.1 ⟨i.val - L₁.length, by omega⟩ ⟨j.val - L₁.length, by omega⟩
            (fun h => by have hv := Fin.mk.inj h; exact hij (Fin.ext (by omega)))
      · ext x
        simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
        constructor
        · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
          · exact ⟨H, Or.inl hH, hx⟩
          · exact ⟨H, Or.inr hH, hx⟩
        · rintro ⟨H, hH | hH, hx⟩
          · exact Or.inl ⟨H, hH, hx⟩
          · exact Or.inr ⟨H, hH, hx⟩

    have hCubePA_both : ∀ R : ℝ, 0 < R →
        IsPiecewiseAffineMapOn (closedCube3 R) Ψ ∧
        IsPiecewiseAffineMapOn (closedCube3 R) Ψ_inv := by
      intro R hR
      let R' : ℝ := max R (R₀ + |z_a| + |z_b| + 1)
      have hR_le : R ≤ R' := le_max_left _ _
      have hMargin : R₀ + |z_a| + |z_b| + 1 ≤ R' := le_max_right _ _
      have hR'_pos : 0 < R' := lt_of_lt_of_le hR hR_le
      have hR0_lt : R₀ < R' := by linarith [abs_nonneg z_a, abs_nonneg z_b]
      have hzb_lt : z_b < R' := by linarith [abs_nonneg z_a, le_abs_self z_b]
      have hza_gt : -R' < z_a := by linarith [neg_le_abs z_a, abs_nonneg z_b]

      let boxSet := fun a₀ b₀ a₁ b₁ a₂ b₂ : ℝ =>
        {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}
      have hB_eq : B = boxSet (-R₀) R₀ (-R₀) R₀ z_a z_b := by
        ext x
        simp only [B, box3D, boxSet, Set.mem_setOf_eq]
        constructor
        · rintro ⟨h0, h1, h2a, h2b⟩
          exact ⟨(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2, h2a, h2b⟩
        · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨h1a, h1b⟩, h2a, h2b⟩

      have hExtendCube : ∀ (baseCells : List PolyCell3),
          IsPolyCellPartition B baseCells →
          ∃ cells_R' : List PolyCell3,
            IsPolyCellPartition (closedCube3 R') cells_R' ∧
            ∀ H ∈ cells_R', H ∈ baseCells ∨ ∀ x ∈ polyCellSet H, x ∉ O_box := by
        intro baseCells hP0
        rw [hB_eq] at hP0
        have hP_T := hBoxCellPart1 (show -R₀ < R₀ by linarith) (show -R₀ < R₀ by linarith) hzb_lt
        have hP1 := hAppendPart hP0 hP_T
          (hSepCoord 2 z_b (fun _ hx => hx.2.2.2.2.2) (fun _ hx => hx.2.2.2.2.1))
        have hU1 : boxSet (-R₀) R₀ (-R₀) R₀ z_a z_b ∪ boxSet (-R₀) R₀ (-R₀) R₀ z_b R' =
            boxSet (-R₀) R₀ (-R₀) R₀ z_a R' := by
          ext x; simp only [boxSet, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (h | h)
            · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by linarith [h.2.2.2.2.2]⟩
            · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.1], h.2.2.2.2.2⟩
          · intro h
            rcases le_total (x 2) z_b with hle | hge
            · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hle⟩
            · exact Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hge, h.2.2.2.2.2⟩
        rw [hU1] at hP1

        have hP_B := hBoxCellPart1 (show -R₀ < R₀ by linarith) (show -R₀ < R₀ by linarith) hza_gt
        have hP2 := hAppendPart hP1 hP_B
          (hSepCoord 2 z_a (fun _ hx => hx.2.2.2.2.2) (fun _ hx => hx.2.2.2.2.1)).symm
        have hU2 : boxSet (-R₀) R₀ (-R₀) R₀ z_a R' ∪ boxSet (-R₀) R₀ (-R₀) R₀ (-R') z_a =
            boxSet (-R₀) R₀ (-R₀) R₀ (-R') R' := by
          ext x; simp only [boxSet, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (h | h)
            · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.1], h.2.2.2.2.2⟩
            · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by linarith [h.2.2.2.2.2]⟩
          · intro h
            rcases le_total z_a (x 2) with hge | hle
            · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hge, h.2.2.2.2.2⟩
            · exact Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hle⟩
        rw [hU2] at hP2

        have hP_N := hBoxCellPart1 (show -R₀ < R₀ by linarith) hR0_lt (show -R' < R' by linarith)
        have hP3 := hAppendPart hP2 hP_N
          (hSepCoord 1 R₀ (fun _ hx => hx.2.2.2.1) (fun _ hx => hx.2.2.1))
        have hU3 : boxSet (-R₀) R₀ (-R₀) R₀ (-R') R' ∪ boxSet (-R₀) R₀ R₀ R' (-R') R' =
            boxSet (-R₀) R₀ (-R₀) R' (-R') R' := by
          ext x; simp only [boxSet, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (h | h)
            · exact ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2⟩
            · exact ⟨h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
          · intro h
            rcases le_total (x 1) R₀ with hle | hge
            · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, hle, h.2.2.2.2.1, h.2.2.2.2.2⟩
            · exact Or.inr ⟨h.1, h.2.1, hge, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
        rw [hU3] at hP3

        have hP_S := hBoxCellPart1 (show -R₀ < R₀ by linarith) (show -R' < -R₀ by linarith)
          (show -R' < R' by linarith)
        have hP4 := hAppendPart hP3 hP_S
          (hSepCoord 1 (-R₀) (fun _ hx => hx.2.2.2.1) (fun _ hx => hx.2.2.1)).symm
        have hU4 : boxSet (-R₀) R₀ (-R₀) R' (-R') R' ∪ boxSet (-R₀) R₀ (-R') (-R₀) (-R') R' =
            boxSet (-R₀) R₀ (-R') R' (-R') R' := by
          ext x; simp only [boxSet, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (h | h)
            · exact ⟨h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
            · exact ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2⟩
          · intro h
            rcases le_total (-R₀) (x 1) with hge | hle
            · exact Or.inl ⟨h.1, h.2.1, hge, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
            · exact Or.inr ⟨h.1, h.2.1, h.2.2.1, hle, h.2.2.2.2.1, h.2.2.2.2.2⟩
        rw [hU4] at hP4

        have hP_E := hBoxCellPart1 hR0_lt (show -R' < R' by linarith) (show -R' < R' by linarith)
        have hP5 := hAppendPart hP4 hP_E
          (hSepCoord 0 R₀ (fun _ hx => hx.2.1) (fun _ hx => hx.1))
        have hU5 : boxSet (-R₀) R₀ (-R') R' (-R') R' ∪ boxSet R₀ R' (-R') R' (-R') R' =
            boxSet (-R₀) R' (-R') R' (-R') R' := by
          ext x; simp only [boxSet, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (h | h)
            · exact ⟨h.1, by linarith [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
            · exact ⟨by linarith [h.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
          · intro h
            rcases le_total (x 0) R₀ with hle | hge
            · exact Or.inl ⟨h.1, hle, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
            · exact Or.inr ⟨hge, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
        rw [hU5] at hP5

        have hP_W := hBoxCellPart1 (show -R' < -R₀ by linarith) (show -R' < R' by linarith)
          (show -R' < R' by linarith)
        have hP6 := hAppendPart hP5 hP_W
          (hSepCoord 0 (-R₀) (fun _ hx => hx.2.1) (fun _ hx => hx.1)).symm
        have hU6 : boxSet (-R₀) R' (-R') R' (-R') R' ∪ boxSet (-R') (-R₀) (-R') R' (-R') R' =
            closedCube3 R' := by
          ext x
          simp only [boxSet, closedCube3, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (h | h)
            · intro i
              fin_cases i
              · change |x 0| ≤ R'; exact abs_le.mpr ⟨by linarith [h.1], h.2.1⟩
              · change |x 1| ≤ R'; exact abs_le.mpr ⟨h.2.2.1, h.2.2.2.1⟩
              · change |x 2| ≤ R'; exact abs_le.mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
            · intro i
              fin_cases i
              · change |x 0| ≤ R'; exact abs_le.mpr ⟨h.1, by linarith [h.2.1]⟩
              · change |x 1| ≤ R'; exact abs_le.mpr ⟨h.2.2.1, h.2.2.2.1⟩
              · change |x 2| ≤ R'; exact abs_le.mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
          · intro hx
            have h0 := abs_le.mp (hx 0)
            have h1 := abs_le.mp (hx 1)
            have h2 := abs_le.mp (hx 2)
            rcases le_total (-R₀) (x 0) with hge | hle
            · exact Or.inl ⟨hge, h0.2, h1.1, h1.2, h2.1, h2.2⟩
            · exact Or.inr ⟨h0.1, hle, h1.1, h1.2, h2.1, h2.2⟩
        rw [hU6] at hP6
        refine ⟨_, hP6, ?_⟩
        intro H hH
        simp only [List.mem_append, List.mem_singleton] at hH
        rcases hH with ((((((hBase | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
        · exact Or.inl hBase
        all_goals
          right
          intro x hx hxO
          rcases hxO with ⟨hx0_abs, hx1_abs, hx2a, hx2b⟩
          obtain ⟨hx0a, hx0b⟩ := abs_lt.mp hx0_abs
          obtain ⟨hx1a, hx1b⟩ := abs_lt.mp hx1_abs
          rw [hBoxCellSet] at hx
          linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]

      obtain ⟨cells_R'₁, hPartR'₁, hMemR'₁⟩ := hExtendCube _ hPartDom
      obtain ⟨cells_R'₂, hPartR'₂, hMemR'₂⟩ := hExtendCube _ hPartTgt

      have hPA_R'_Ψ : IsPiecewiseAffineMapOn (closedCube3 R') Ψ := by
        refine ⟨hContΨ.continuousOn, cells_R'₁, hPartR'₁, ?_⟩
        intro H hH
        rcases hMemR'₁ H hH with hDom | hExt
        · rcases List.mem_map.mp hDom with ⟨p, hp, rfl⟩
          exact ⟨tetAffineMap p.1 p.2, hEqΨ p hp⟩
        · exact ⟨AffineMap.id ℝ R3, fun x hx => (hFixExt x (hExt x hx)).1⟩
      have hPA_R'_Ψinv : IsPiecewiseAffineMapOn (closedCube3 R') Ψ_inv := by
        refine ⟨hContΨinv.continuousOn, cells_R'₂, hPartR'₂, ?_⟩
        intro H hH
        rcases hMemR'₂ H hH with hTgt | hExt
        · rcases List.mem_map.mp hTgt with ⟨p, hp, rfl⟩
          exact ⟨tetAffineMap p.2 p.1, hEqΨinv p hp⟩
        · exact ⟨AffineMap.id ℝ R3, fun x hx => (hFixExt x (hExt x hx)).2⟩

      have hPA_id_R : IsPiecewiseAffineMapOn (closedCube3 R) (fun x => x) := by
        refine ⟨continuousOn_id, [mkBoxCell (-R) R (-R) R (-R) R], hCubePart R hR, ?_⟩
        intro H _
        exact ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩
      have hInj_id : Set.InjOn (fun x : R3 => x) (closedCube3 R) := fun _ _ _ _ h => h
      have hMaps_id : Set.MapsTo (fun x : R3 => x) (closedCube3 R) (closedCube3 R') :=
        fun x hx i => le_trans (hx i) hR_le
      exact ⟨hPA_comp (closedCube3 R) (closedCube3 R') (fun x => x) Ψ hPA_id_R hInj_id hMaps_id hPA_R'_Ψ,
             hPA_comp (closedCube3 R) (closedCube3 R') (fun x => x) Ψ_inv hPA_id_R hInj_id hMaps_id hPA_R'_Ψinv⟩

    exact ⟨Ψ, Ψ_inv, ⟨hContΨ, hContΨinv, hLeftInv, hRightInv, hCubePA_both⟩, hEqΨ, hEqΨinv, hFixExt⟩

  
  
  
  have hOrtho : ∀ (K : List (R3 × R3 × R3)) (e_dir : R3),
      IsPoly2Sphere K → IsGenericHeightDir K e_dir → sphereSaddleMult K e_dir = 0 →
      ∃ (O O_inv : R3 → R3) (K' : List (R3 × R3 × R3)),
        IsGlobalPLHomeoR3 O O_inv ∧
        surfCarrier K' = O '' surfCarrier K ∧
        IsPoly2Sphere K' ∧
        IsGenericHeightDir K' (BraidClosure.mkR3 0 0 1) ∧
        sphereSaddleMult K' (BraidClosure.mkR3 0 0 1) = 0 := by
    intro K e_dir hSphere hGen hZero
    have he_sq : e_dir 0 ^ 2 + e_dir 1 ^ 2 + e_dir 2 ^ 2 = 1 := by
      have h1 : ‖e_dir‖ ^ 2 = 1 := by rw [hGen.1]; norm_num
      linarith [hNormSqEq e_dir]
    let a_ref : R3 :=
      if |e_dir 0| ≤ 1 / 2 then BraidClosure.mkR3 1 0 0 else BraidClosure.mkR3 0 1 0
    let c : R3 := crossR3 a_ref e_dir
    have hc_pos : 0 < ‖c‖ := by
      have hc_sq : 1 / 4 ≤ ‖c‖ ^ 2 := by
        rw [hNormSqEq c]
        dsimp only [c, a_ref, crossR3]
        split_ifs with h0
        · obtain ⟨hlo, hhi⟩ := abs_le.mp h0
          rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
          nlinarith [sq_nonneg (e_dir 0)]
        · have hgt : 1 / 2 < |e_dir 0| := not_le.mp h0
          have hsq0 : 1 / 4 < e_dir 0 ^ 2 := by
            rcases lt_abs.mp hgt with hp | hn <;> nlinarith
          rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
          nlinarith [sq_nonneg (e_dir 2)]
      nlinarith [norm_nonneg c]
    have hc_ne : ‖c‖ ≠ 0 := ne_of_gt hc_pos
    let u₁ : R3 := ‖c‖⁻¹ • c
    have hu₁_norm : ‖u₁‖ = 1 := by
      dsimp only [u₁]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hc_pos))]
      exact inv_mul_cancel₀ hc_ne
    have hu₁_sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 = 1 := by
      have h1 : ‖u₁‖ ^ 2 = 1 := by rw [hu₁_norm]; norm_num
      linarith [hNormSqEq u₁]
    have hc_orth : inner ℝ c e_dir = 0 := by
      dsimp only [c, crossR3]
      rw [hInnerEq, hMk0, hMk1, hMk2]
      ring
    have hu₁_e : u₁ 0 * e_dir 0 + u₁ 1 * e_dir 1 + u₁ 2 * e_dir 2 = 0 := by
      have h0 : inner ℝ u₁ e_dir = 0 := by
        dsimp only [u₁]
        rw [real_inner_smul_left, hc_orth, mul_zero]
      linarith [hInnerEq u₁ e_dir]
    let u₂ : R3 := crossR3 e_dir u₁
    have hu₂_e : u₂ 0 * e_dir 0 + u₂ 1 * e_dir 1 + u₂ 2 * e_dir 2 = 0 := by
      dsimp only [u₂, crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hu₂_u₁ : u₂ 0 * u₁ 0 + u₂ 1 * u₁ 1 + u₂ 2 * u₁ 2 = 0 := by
      dsimp only [u₂, crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hu₂_sq : u₂ 0 ^ 2 + u₂ 1 ^ 2 + u₂ 2 ^ 2 = 1 := by
      have hLag : u₂ 0 ^ 2 + u₂ 1 ^ 2 + u₂ 2 ^ 2 =
          (e_dir 0 ^ 2 + e_dir 1 ^ 2 + e_dir 2 ^ 2) * (u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2) -
          (u₁ 0 * e_dir 0 + u₁ 1 * e_dir 1 + u₁ 2 * e_dir 2) ^ 2 := by
        dsimp only [u₂, crossR3]; rw [hMk0, hMk1, hMk2]; ring
      rw [hLag, he_sq, hu₁_sq, hu₁_e]
      norm_num

    let O_lin : R3 →ₗ[ℝ] R3 := {
      toFun := fun y => BraidClosure.mkR3 (inner ℝ u₁ y) (inner ℝ u₂ y) (inner ℝ e_dir y)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right]
    }
    let O_inv_lin : R3 →ₗ[ℝ] R3 := {
      toFun := fun z => (z 0) • u₁ + (z 1) • u₂ + (z 2) • e_dir
      map_add' := fun x y => by
        ext i; simp only [hAddApp, hSmulApp]; ring
      map_smul' := fun r z => by
        ext i; simp only [RingHom.id_apply, hAddApp, hSmulApp]; ring
    }
    have hRight_O : ∀ z : R3, O_lin (O_inv_lin z) = z := by
      intro z
      have hExpand : ∀ v : R3, inner ℝ v (O_inv_lin z) =
          z 0 * (v 0 * u₁ 0 + v 1 * u₁ 1 + v 2 * u₁ 2) +
          z 1 * (v 0 * u₂ 0 + v 1 * u₂ 1 + v 2 * u₂ 2) +
          z 2 * (v 0 * e_dir 0 + v 1 * e_dir 1 + v 2 * e_dir 2) := by
        intro v
        change inner ℝ v ((z 0) • u₁ + (z 1) • u₂ + (z 2) • e_dir) = _
        rw [inner_add_right, inner_add_right,
          real_inner_smul_right (x := v) (y := u₁) (r := z 0),
          real_inner_smul_right (x := v) (y := u₂) (r := z 1),
          real_inner_smul_right (x := v) (y := e_dir) (r := z 2),
          hInnerEq v u₁, hInnerEq v u₂, hInnerEq v e_dir]
      refine hExtR3 ?_ ?_ ?_
      · change inner ℝ u₁ (O_inv_lin z) = z 0
        rw [hExpand u₁]
        linear_combination z 0 * hu₁_sq + z 1 * hu₂_u₁ + z 2 * hu₁_e
      · change inner ℝ u₂ (O_inv_lin z) = z 1
        rw [hExpand u₂]
        linear_combination z 1 * hu₂_sq + z 0 * hu₂_u₁ + z 2 * hu₂_e
      · change inner ℝ e_dir (O_inv_lin z) = z 2
        rw [hExpand e_dir]
        linear_combination z 2 * he_sq + z 0 * hu₁_e + z 1 * hu₂_e

    have hInj_Oinv : Function.Injective O_inv_lin :=
      Function.LeftInverse.injective hRight_O
    have hSurj_Oinv : Function.Surjective O_inv_lin :=
      LinearMap.surjective_of_injective hInj_Oinv
    have hLeft_O : ∀ y : R3, O_inv_lin (O_lin y) = y := by
      intro y
      obtain ⟨z, rfl⟩ := hSurj_Oinv y
      rw [hRight_O z]

    let O : R3 → R3 := O_lin
    let O_inv : R3 → R3 := O_inv_lin
    have hCont_O : Continuous O := LinearMap.continuous_of_finiteDimensional O_lin
    have hCont_Oinv : Continuous O_inv := LinearMap.continuous_of_finiteDimensional O_inv_lin
    have hInj_O : Function.Injective O := Function.LeftInverse.injective hLeft_O
    have hConvImg : ∀ S : Set R3, O '' convexHull ℝ S = convexHull ℝ (O '' S) :=
      fun S => O_lin.toAffineMap.image_convexHull S
    have hPL_O : IsGlobalPLHomeoR3 O O_inv := by
      refine ⟨hCont_O, hCont_Oinv, hLeft_O, hRight_O, ?_⟩
      intro R hR
      have hPart := hCubePart R hR
      exact ⟨⟨hCont_O.continuousOn, _, hPart, fun _ _ => ⟨O_lin.toAffineMap, fun _ _ => rfl⟩⟩,
             ⟨hCont_Oinv.continuousOn, _, hPart, fun _ _ => ⟨O_inv_lin.toAffineMap, fun _ _ => rfl⟩⟩⟩

    let ϕ : R3 × R3 × R3 → R3 × R3 × R3 := fun t => (O t.1, O t.2.1, O t.2.2)
    have hFlatMap_ϕ : ∀ M : List (R3 × R3 × R3),
        (M.map ϕ).flatMap surfTriVertList = (M.flatMap surfTriVertList).map O := by
      intro M
      induction M with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.map_cons, List.flatMap_cons, ih, List.map_append]
        rfl
    let K' : List (R3 × R3 × R3) := K.map ϕ
    have hVertsImg : ∀ t : R3 × R3 × R3, surfTriVerts (ϕ t) = O '' surfTriVerts t := by
      intro t
      ext y
      simp [surfTriVerts, ϕ]
    have hHullImg : ∀ t : R3 × R3 × R3, surfTriHull (ϕ t) = O '' surfTriHull t := by
      intro t
      unfold surfTriHull
      rw [hVertsImg t, hConvImg]
    have hSegImg : ∀ a b : R3, segment ℝ (O a) (O b) = O '' segment ℝ a b := by
      intro a b
      rw [segment_eq_image ℝ (O a) (O b), segment_eq_image ℝ a b, ← Set.image_comp]
      refine Set.image_congr fun θ _ => ?_
      dsimp only [Function.comp_apply, O]
      rw [map_add, map_smul, map_smul]
    have hEdgesImg : ∀ t : R3 × R3 × R3, surfTriEdges (ϕ t) = O '' surfTriEdges t := by
      intro t
      unfold surfTriEdges
      dsimp only [ϕ]
      rw [Set.image_union, Set.image_union, hSegImg, hSegImg, hSegImg]
    have hOpenImg : ∀ t : R3 × R3 × R3, surfTriOpen (ϕ t) = O '' surfTriOpen t := by
      intro t
      unfold surfTriOpen
      rw [hHullImg t, hEdgesImg t, ← Set.image_sdiff hInj_O]
    have hCarrier_K' : surfCarrier K' = O '' surfCarrier K := by
      ext y
      simp only [surfCarrier, K', Set.mem_iUnion, List.mem_map, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
        rw [hHullImg t] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
      · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
        refine ⟨ϕ t, ⟨t, ht, rfl⟩, ?_⟩
        rw [hHullImg t]
        exact ⟨x, hx, rfl⟩

    have hConf_K' : IsConformingTriList K' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hNil
        exact hSphere.1.1 (List.map_eq_nil_iff.mp hNil)
      · intro t' ht' hCol'
        rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
        apply hSphere.1.2.1 t ht
        rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol' ⊢
        rcases hCol' with ⟨p₀, v, hLine⟩
        refine ⟨O_inv p₀, O_inv v, fun x hx => ?_⟩
        have hOx : O x ∈ surfTriVerts (ϕ t) := by
          rw [hVertsImg t]; exact Set.mem_image_of_mem O hx
        obtain ⟨r, hr⟩ := hLine (O x) hOx
        refine ⟨r, ?_⟩
        have h1 : O_inv_lin (O_lin x) = O_inv_lin (r • v + p₀) :=
          congrArg O_inv_lin hr
        rw [hLeft_O x, map_add, map_smul] at h1
        exact h1
      · rw [List.pairwise_map]
        refine hSphere.1.2.2.1.imp ?_
        intro t₁ t₂ hDisj
        rw [hOpenImg t₁, hOpenImg t₂, Set.disjoint_left]
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        exact Set.disjoint_left.mp hDisj hx₁ (hInj_O hEq.symm ▸ hx₂)
      · intro t₁' ht₁' t₂' ht₂'
        rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
        rw [hHullImg t₁, hHullImg t₂, ← Set.image_inter hInj_O,
            hSphere.1.2.2.2 t₁ ht₁ t₂ ht₂,
            hConvImg,
            Set.image_inter hInj_O, ← hVertsImg t₁, ← hVertsImg t₂]

    have hSphere_K' : IsPoly2Sphere K' := by
      obtain ⟨domTris, f, hConf_dom, hCar_dom, hCont_f, hInj_f, hAff_f, hImg_f⟩ := hSphere.2
      refine ⟨hConf_K', domTris, O ∘ f, hConf_dom, hCar_dom,
        hCont_O.comp_continuousOn hCont_f, hInj_O.comp_injOn hInj_f, ?_, ?_⟩
      · intro d hd
        obtain ⟨A, hEqA⟩ := hAff_f d hd
        exact ⟨O_lin.toAffineMap.comp A, fun x hx => congrArg O (hEqA hx)⟩
      · rw [Set.image_comp, hImg_f, hCarrier_K']

    let e₃ : R3 := BraidClosure.mkR3 0 0 1
    have hInner_e₃ : ∀ y : R3, inner ℝ e₃ (O y) = inner ℝ e_dir y := by
      intro y
      rw [hInnerEq e₃ (O y), hMk0, hMk1, hMk2]
      change 0 * (O_lin y) 0 + 0 * (O_lin y) 1 + 1 * inner ℝ e_dir y = inner ℝ e_dir y
      ring
    have hFlatVerts : K'.flatMap surfTriVertList = (K.flatMap surfTriVertList).map O :=
      hFlatMap_ϕ K
    have hGen_K' : IsGenericHeightDir K' e₃ := by
      refine ⟨?_, ?_⟩
      · have hsq : ‖e₃‖ ^ 2 = 1 := by
          rw [hNormSqEq e₃]; dsimp only [e₃]; rw [hMk0, hMk1, hMk2]; norm_num
        nlinarith [norm_nonneg e₃]
      · intro u' hu' v' hv' hEqIn
        rw [hFlatVerts] at hu' hv'
        rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
        rw [hInner_e₃ u, hInner_e₃ v] at hEqIn
        exact congrArg O (hGen.2 u hu v hv hEqIn)

    have hDecEq : ∀ (P Q : Prop) (dP : Decidable P) (dQ : Decidable Q),
        (P ↔ Q) → @decide P dP = @decide Q dQ := by
      intro P Q dP dQ hPQ
      cases dP with
      | isFalse hnp =>
        cases dQ with
        | isFalse _ => rfl
        | isTrue hq => exact absurd (hPQ.mpr hq) hnp
      | isTrue hp =>
        cases dQ with
        | isFalse hnq => exact absurd (hPQ.mp hp) hnq
        | isTrue _ => rfl
    have hFilterMapLen : ∀ {α β : Type} (g : α → β) (p : β → Bool) (q : α → Bool) (M : List α),
        (∀ a ∈ M, p (g a) = q a) → ((M.map g).filter p).length = (M.filter q).length := by
      intro α β g p q M
      induction M with
      | nil => intro _; simp
      | cons a as ih =>
        intro hEq
        have ha : p (g a) = q a := hEq a List.mem_cons_self
        simp only [List.map_cons, List.filter_cons, ha]
        cases q a <;> simp [ih (fun x hx => hEq x (List.mem_cons_of_mem a hx))]

    have hMidCountEq : ∀ v : R3, surfMidTriCount K' e₃ (O v) = surfMidTriCount K e_dir v := by
      intro v
      unfold surfMidTriCount
      refine hFilterMapLen ϕ _ _ K ?_
      intro t _
      apply hDecEq
      have hVList : surfTriVertList (ϕ t) = (surfTriVertList t).map O := rfl
      rw [hVList]
      refine ⟨?_, ?_⟩
      · rintro ⟨hv_mem, ⟨u', hu'_mem, hu'_lt⟩, ⟨w', hw'_mem, hw'_lt⟩⟩
        rcases List.mem_map.mp hv_mem with ⟨v₀, hv₀, hv₀_eq⟩
        have hv₀_v : v₀ = v := hInj_O hv₀_eq
        subst hv₀_v
        rcases List.mem_map.mp hu'_mem with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp hw'_mem with ⟨w, hw, rfl⟩
        rw [hInner_e₃ u, hInner_e₃ v₀] at hu'_lt
        rw [hInner_e₃ v₀, hInner_e₃ w] at hw'_lt
        exact ⟨hv₀, ⟨u, hu, hu'_lt⟩, ⟨w, hw, hw'_lt⟩⟩
      · rintro ⟨hv_mem, ⟨u, hu, hu_lt⟩, ⟨w, hw, hw_lt⟩⟩
        refine ⟨List.mem_map_of_mem hv_mem,
          ⟨O u, List.mem_map_of_mem hu, ?_⟩,
          ⟨O w, List.mem_map_of_mem hw, ?_⟩⟩
        · rwa [hInner_e₃ u, hInner_e₃ v]
        · rwa [hInner_e₃ v, hInner_e₃ w]

    have hMemVertFinset : ∀ (M : List (R3 × R3 × R3)) (v : R3),
        v ∈ surfVertFinset M ↔ v ∈ M.flatMap surfTriVertList := by
      intro M v
      letI : DecidableEq R3 := Classical.decEq R3
      exact List.mem_toFinset

    have hNoSaddle_K : ∀ v ∈ K.flatMap surfTriVertList, ¬ (4 ≤ surfMidTriCount K e_dir v) := by
      intro v hv h4
      have hv_sad : v ∈ surfSaddleFinset K e_dir :=
        Finset.mem_filter.mpr ⟨(hMemVertFinset K v).mpr hv, h4⟩
      have hle : surfMidTriCount K e_dir v / 2 - 1 ≤ sphereSaddleMult K e_dir := by
        unfold sphereSaddleMult
        exact Finset.single_le_sum (f := fun x => surfMidTriCount K e_dir x / 2 - 1)
          (fun _ _ => Nat.zero_le _) hv_sad
      omega

    have hSaddleEmpty_K' : surfSaddleFinset K' e₃ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v' hv'
      obtain ⟨hv'_vert, h4'⟩ := Finset.mem_filter.mp hv'
      have hv'_list : v' ∈ K'.flatMap surfTriVertList := (hMemVertFinset K' v').mp hv'_vert
      rw [hFlatVerts] at hv'_list
      rcases List.mem_map.mp hv'_list with ⟨v, hv, rfl⟩
      rw [hMidCountEq v] at h4'
      exact hNoSaddle_K v hv h4'

    have hZero_K' : sphereSaddleMult K' e₃ = 0 := by
      unfold sphereSaddleMult
      rw [hSaddleEmpty_K', Finset.sum_empty]

    exact ⟨O, O_inv, K', hPL_O, hCarrier_K', hSphere_K', hGen_K', hZero_K'⟩

  
  
  
  have hBicone : ∀ (R₀ z_lo z_hi : ℝ) (Q₀ : List (ℝ × ℝ)) (v_bot v_top : R3),
      2 < R₀ → z_lo < z_hi → v_bot 2 < z_lo → z_hi < v_top 2 →
      |v_bot 0| < R₀ / 2 → |v_bot 1| < R₀ / 2 →
      |v_top 0| < R₀ / 2 → |v_top 1| < R₀ / 2 →
      IsSimplePoly2D Q₀ →
      (∀ p ∈ Q₀, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      ∃ Ψ Ψ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Ψ Ψ_inv ∧
        Ψ '' extrudedBiconeSurf Q₀ z_lo z_hi v_bot v_top = plCubeBdry 1 := by
    intro R₀ z_lo z_hi Q₀ v_bot v_top hR₀ hz_lh hv_bot_z hv_top_z
      hvbx hvby hvtx hvty hSimp hBound

    
    let clamp01 : ℝ → ℝ := fun u => max 0 (min 1 u)
    let segTerm : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun al ar bl br z => (br - bl) * clamp01 ((z - al) / (ar - al))
    let zeta6 : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ → ℝ :=
      fun a b z =>
        b.1 + min 0 (z - a.1) +
        segTerm a.1 a.2.1 b.1 b.2.1 z +
        segTerm a.2.1 a.2.2.1 b.2.1 b.2.2.1 z +
        segTerm a.2.2.1 a.2.2.2.1 b.2.2.1 b.2.2.2.1 z +
        segTerm a.2.2.2.1 a.2.2.2.2.1 b.2.2.2.1 b.2.2.2.2.1 z +
        segTerm a.2.2.2.2.1 a.2.2.2.2.2 b.2.2.2.2.1 b.2.2.2.2.2 z +
        max 0 (z - a.2.2.2.2.2)

    have hSegLo : ∀ {al ar bl br z : ℝ}, al < ar → z ≤ al → segTerm al ar bl br z = 0 := by
      intro al ar bl br z hlt hle
      have hdiv : (z - al) / (ar - al) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      dsimp only [segTerm, clamp01]
      rw [min_eq_right (by linarith), max_eq_left hdiv, mul_zero]
    have hSegHi : ∀ {al ar bl br z : ℝ}, al < ar → ar ≤ z → segTerm al ar bl br z = br - bl := by
      intro al ar bl br z hlt hge
      have hdiv : 1 ≤ (z - al) / (ar - al) :=
        (one_le_div (by linarith)).mpr (by linarith)
      dsimp only [segTerm, clamp01]
      rw [min_eq_left hdiv, max_eq_right (by norm_num), mul_one]

    have hSegInterval : ∀ {al ar bl br z : ℝ}, al < ar → bl < br → al ≤ z → z ≤ ar →
        let w := bl + (br - bl) * ((z - al) / (ar - al))
        segTerm al ar bl br z = (br - bl) * ((z - al) / (ar - al)) ∧
        bl ≤ w ∧ w ≤ br ∧
        al + (ar - al) * ((w - bl) / (br - bl)) = z := by
      intro al ar bl br z ha hb hlo hhi
      have h0 : 0 ≤ (z - al) / (ar - al) := div_nonneg (by linarith) (by linarith)
      have h1 : (z - al) / (ar - al) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hseg : segTerm al ar bl br z = (br - bl) * ((z - al) / (ar - al)) := by
        dsimp only [segTerm, clamp01]
        rw [min_eq_right h1, max_eq_right h0]
      refine ⟨hseg, by nlinarith, by nlinarith, ?_⟩
      have ha_ne : ar - al ≠ 0 := ne_of_gt (by linarith)
      have hb_ne : br - bl ≠ 0 := ne_of_gt (by linarith)
      field_simp [ha_ne, hb_ne]
      ring

    have hZetaEval : ∀ (a b : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ),
        a.1 < a.2.1 → a.2.1 < a.2.2.1 → a.2.2.1 < a.2.2.2.1 →
        a.2.2.2.1 < a.2.2.2.2.1 → a.2.2.2.2.1 < a.2.2.2.2.2 →
        b.1 < b.2.1 → b.2.1 < b.2.2.1 → b.2.2.1 < b.2.2.2.1 →
        b.2.2.2.1 < b.2.2.2.2.1 → b.2.2.2.2.1 < b.2.2.2.2.2 →
        (∀ z : ℝ, zeta6 b a (zeta6 a b z) = z) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          zeta6 a b ((1 - α) * a.2.1 + α * a.2.2.1) = (1 - α) * b.2.1 + α * b.2.2.1 ∧
          zeta6 a b ((1 - α) * a.2.2.1 + α * a.2.2.2.1) = (1 - α) * b.2.2.1 + α * b.2.2.2.1 ∧
          zeta6 a b ((1 - α) * a.2.2.2.1 + α * a.2.2.2.2.1) =
            (1 - α) * b.2.2.2.1 + α * b.2.2.2.2.1) ∧
        (∀ z : ℝ, b.2.2.1 ≤ zeta6 a b z ∧ zeta6 a b z ≤ b.2.2.2.1 ↔
          a.2.2.1 ≤ z ∧ z ≤ a.2.2.2.1) := by
      intro a b ha01 ha12 ha23 ha34 ha45 hb01 hb12 hb23 hb34 hb45
      have hForm : ∀ (u v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ),
          u.1 < u.2.1 → u.2.1 < u.2.2.1 → u.2.2.1 < u.2.2.2.1 →
          u.2.2.2.1 < u.2.2.2.2.1 → u.2.2.2.2.1 < u.2.2.2.2.2 →
          (∀ z ≤ u.1, zeta6 u v z = v.1 + (z - u.1)) ∧
          (∀ z, u.1 ≤ z → z ≤ u.2.1 →
            zeta6 u v z = v.1 + (v.2.1 - v.1) * ((z - u.1) / (u.2.1 - u.1))) ∧
          (∀ z, u.2.1 ≤ z → z ≤ u.2.2.1 →
            zeta6 u v z = v.2.1 + (v.2.2.1 - v.2.1) * ((z - u.2.1) / (u.2.2.1 - u.2.1))) ∧
          (∀ z, u.2.2.1 ≤ z → z ≤ u.2.2.2.1 →
            zeta6 u v z = v.2.2.1 + (v.2.2.2.1 - v.2.2.1) * ((z - u.2.2.1) / (u.2.2.2.1 - u.2.2.1))) ∧
          (∀ z, u.2.2.2.1 ≤ z → z ≤ u.2.2.2.2.1 →
            zeta6 u v z =
              v.2.2.2.1 + (v.2.2.2.2.1 - v.2.2.2.1) * ((z - u.2.2.2.1) / (u.2.2.2.2.1 - u.2.2.2.1))) ∧
          (∀ z, u.2.2.2.2.1 ≤ z → z ≤ u.2.2.2.2.2 →
            zeta6 u v z =
              v.2.2.2.2.1 +
                (v.2.2.2.2.2 - v.2.2.2.2.1) * ((z - u.2.2.2.2.1) / (u.2.2.2.2.2 - u.2.2.2.2.1))) ∧
          (∀ z, u.2.2.2.2.2 ≤ z → zeta6 u v z = v.2.2.2.2.2 + (z - u.2.2.2.2.2)) := by
        intro u v hu01 hu12 hu23 hu34 hu45
        have hMidRaw : ∀ {ul ur vl vr z : ℝ}, ul < ur → ul ≤ z → z ≤ ur →
            segTerm ul ur vl vr z = (vr - vl) * ((z - ul) / (ur - ul)) := by
          intro ul ur vl vr z hlt hlo hhi
          dsimp only [segTerm, clamp01]
          rw [min_eq_right ((div_le_one (by linarith)).mpr (by linarith)),
              max_eq_right (div_nonneg (by linarith) (by linarith))]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          dsimp only [zeta6]
          rw [min_eq_right (by linarith), max_eq_left (by linarith),
              hSegLo hu01 hz, hSegLo hu12 (by linarith), hSegLo hu23 (by linarith),
              hSegLo hu34 (by linarith), hSegLo hu45 (by linarith)]
          ring
        · intro z hlo hhi
          dsimp only [zeta6]
          rw [min_eq_left (by linarith), max_eq_left (by linarith),
              hMidRaw hu01 hlo hhi, hSegLo hu12 hhi, hSegLo hu23 (by linarith),
              hSegLo hu34 (by linarith), hSegLo hu45 (by linarith)]
          ring
        · intro z hlo hhi
          dsimp only [zeta6]
          rw [min_eq_left (by linarith), max_eq_left (by linarith),
              hSegHi hu01 hlo, hMidRaw hu12 hlo hhi, hSegLo hu23 hhi,
              hSegLo hu34 (by linarith), hSegLo hu45 (by linarith)]
          ring
        · intro z hlo hhi
          dsimp only [zeta6]
          rw [min_eq_left (by linarith), max_eq_left (by linarith),
              hSegHi hu01 (by linarith), hSegHi hu12 hlo, hMidRaw hu23 hlo hhi,
              hSegLo hu34 hhi, hSegLo hu45 (by linarith)]
          ring
        · intro z hlo hhi
          dsimp only [zeta6]
          rw [min_eq_left (by linarith), max_eq_left (by linarith),
              hSegHi hu01 (by linarith), hSegHi hu12 (by linarith), hSegHi hu23 hlo,
              hMidRaw hu34 hlo hhi, hSegLo hu45 hhi]
          ring
        · intro z hlo hhi
          dsimp only [zeta6]
          rw [min_eq_left (by linarith), max_eq_left (by linarith),
              hSegHi hu01 (by linarith), hSegHi hu12 (by linarith), hSegHi hu23 (by linarith),
              hSegHi hu34 hlo, hMidRaw hu45 hlo hhi]
          ring
        · intro z hz
          dsimp only [zeta6]
          rw [min_eq_left (by linarith), max_eq_right (by linarith),
              hSegHi hu01 (by linarith), hSegHi hu12 (by linarith), hSegHi hu23 (by linarith),
              hSegHi hu34 (by linarith), hSegHi hu45 hz]
          ring

      obtain ⟨hFA_lo, hFA0, hFA1, hFA2, hFA3, hFA4, hFA_hi⟩ :=
        hForm a b ha01 ha12 ha23 ha34 ha45
      obtain ⟨hFB_lo, hFB0, hFB1, hFB2, hFB3, hFB4, hFB_hi⟩ :=
        hForm b a hb01 hb12 hb23 hb34 hb45

      have hInvAB : ∀ z : ℝ, zeta6 b a (zeta6 a b z) = z := by
        intro z
        rcases le_total z a.1 with h0 | h0
        · rw [hFA_lo z h0, hFB_lo _ (by linarith)]; ring
        · rcases le_total z a.2.1 with h1 | h1
          · obtain ⟨_, hw0, hw1, hback⟩ := hSegInterval ha01 hb01 h0 h1
            rw [hFA0 z h0 h1, hFB0 _ hw0 hw1, hback]
          · rcases le_total z a.2.2.1 with h2 | h2
            · obtain ⟨_, hw0, hw1, hback⟩ := hSegInterval ha12 hb12 h1 h2
              rw [hFA1 z h1 h2, hFB1 _ hw0 hw1, hback]
            · rcases le_total z a.2.2.2.1 with h3 | h3
              · obtain ⟨_, hw0, hw1, hback⟩ := hSegInterval ha23 hb23 h2 h3
                rw [hFA2 z h2 h3, hFB2 _ hw0 hw1, hback]
              · rcases le_total z a.2.2.2.2.1 with h4 | h4
                · obtain ⟨_, hw0, hw1, hback⟩ := hSegInterval ha34 hb34 h3 h4
                  rw [hFA3 z h3 h4, hFB3 _ hw0 hw1, hback]
                · rcases le_total z a.2.2.2.2.2 with h5 | h5
                  · obtain ⟨_, hw0, hw1, hback⟩ := hSegInterval ha45 hb45 h4 h5
                    rw [hFA4 z h4 h5, hFB4 _ hw0 hw1, hback]
                  · rw [hFA_hi z h5, hFB_hi _ (by linarith)]; ring

      have hAffSeg : ∀ {al ar bl br α : ℝ}, al < ar → α ∈ Set.Icc (0 : ℝ) 1 →
          al ≤ (1 - α) * al + α * ar ∧ (1 - α) * al + α * ar ≤ ar ∧
          bl + (br - bl) * ((((1 - α) * al + α * ar) - al) / (ar - al)) =
            (1 - α) * bl + α * br := by
        intro al ar bl br α hlt ⟨hα0, hα1⟩
        refine ⟨by nlinarith, by nlinarith, ?_⟩
        have hne : ar - al ≠ 0 := ne_of_gt (by linarith)
        field_simp [hne]; ring

      refine ⟨hInvAB, ?_, ?_⟩
      · intro α hα
        obtain ⟨h1a, h1b, heq1⟩ := hAffSeg (bl := b.2.1) (br := b.2.2.1) ha12 hα
        obtain ⟨h2a, h2b, heq2⟩ := hAffSeg (bl := b.2.2.1) (br := b.2.2.2.1) ha23 hα
        obtain ⟨h3a, h3b, heq3⟩ := hAffSeg (bl := b.2.2.2.1) (br := b.2.2.2.2.1) ha34 hα
        exact ⟨(hFA1 _ h1a h1b).trans heq1,
               (hFA2 _ h2a h2b).trans heq2,
               (hFA3 _ h3a h3b).trans heq3⟩
      · intro z
        constructor
        · rintro ⟨hw_lo, hw_hi⟩
          obtain ⟨_, hbw_lo, hbw_hi, _⟩ := hSegInterval hb23 ha23 hw_lo hw_hi
          have hz_eq := hInvAB z
          rw [hFB2 (zeta6 a b z) hw_lo hw_hi] at hz_eq
          exact ⟨hz_eq ▸ hbw_lo, hz_eq ▸ hbw_hi⟩
        · rintro ⟨hz_lo, hz_hi⟩
          obtain ⟨_, hwa_lo, hwa_hi, _⟩ := hSegInterval ha23 hb23 hz_lo hz_hi
          rw [hFA2 z hz_lo hz_hi]
          exact ⟨hwa_lo, hwa_hi⟩

    let t_knots : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
      (v_bot 2 - 1, v_bot 2, z_lo, z_hi, v_top 2, v_top 2 + 1)
    let s_knots : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
      (-2, -1, -(1 / 2), 1 / 2, 1, 2)

    obtain ⟨hZeta_left, hZeta_aff, hZeta_mid⟩ :=
      hZetaEval t_knots s_knots
        (by dsimp [t_knots]; linarith) (by dsimp [t_knots]; linarith)
        (by dsimp [t_knots]; linarith) (by dsimp [t_knots]; linarith)
        (by dsimp [t_knots]; linarith)
        (by dsimp [s_knots]; norm_num) (by dsimp [s_knots]; norm_num)
        (by dsimp [s_knots]; norm_num) (by dsimp [s_knots]; norm_num)
        (by dsimp [s_knots]; norm_num)
    obtain ⟨hZeta_right, _, _⟩ :=
      hZetaEval s_knots t_knots
        (by dsimp [s_knots]; norm_num) (by dsimp [s_knots]; norm_num)
        (by dsimp [s_knots]; norm_num) (by dsimp [s_knots]; norm_num)
        (by dsimp [s_knots]; norm_num)
        (by dsimp [t_knots]; linarith) (by dsimp [t_knots]; linarith)
        (by dsimp [t_knots]; linarith) (by dsimp [t_knots]; linarith)
        (by dsimp [t_knots]; linarith)

    have hGPA_zeta : ∀ (u v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ),
        IsGlobalPA (fun x : R3 => zeta6 u v (x 2)) := by
      intro u v
      have hSeg : ∀ al ar bl br : ℝ, IsGlobalPA (fun x : R3 => segTerm al ar bl br (x 2)) := by
        intro al ar bl br
        have hlin : IsGlobalPA (fun x : R3 => (x 2 - al) / (ar - al)) := by
          have hEq : (fun x : R3 => (x 2 - al) / (ar - al)) =
              (fun x : R3 => (ar - al)⁻¹ * (x 2 - al)) := by
            funext x; exact div_eq_inv_mul _ _
          rw [hEq]
          exact hGPA_smul _ _ (hGPA_sub hGPA_coord2 (hGPA_const al))
        exact hGPA_smul (br - bl) _ (hGPA_max (hGPA_const 0) (hGPA_min (hGPA_const 1) hlin))
      dsimp only [zeta6]
      exact hGPA_add
        (hGPA_add
          (hGPA_add
            (hGPA_add
              (hGPA_add
                (hGPA_add
                  (hGPA_add (hGPA_const v.1)
                    (hGPA_min (hGPA_const 0) (hGPA_sub hGPA_coord2 (hGPA_const u.1))))
                  (hSeg u.1 u.2.1 v.1 v.2.1))
                (hSeg u.2.1 u.2.2.1 v.2.1 v.2.2.1))
              (hSeg u.2.2.1 u.2.2.2.1 v.2.2.1 v.2.2.2.1))
            (hSeg u.2.2.2.1 u.2.2.2.2.1 v.2.2.2.1 v.2.2.2.2.1))
          (hSeg u.2.2.2.2.1 u.2.2.2.2.2 v.2.2.2.2.1 v.2.2.2.2.2))
        (hGPA_max (hGPA_const 0) (hGPA_sub hGPA_coord2 (hGPA_const u.2.2.2.2.2)))

    let Φ_vert : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 1) (zeta6 t_knots s_knots (x 2))
    let Φ_vert_inv : R3 → R3 := fun y => BraidClosure.mkR3 (y 0) (y 1) (zeta6 s_knots t_knots (y 2))
    have hPL_vert : IsGlobalPLHomeoR3 Φ_vert Φ_vert_inv := by
      refine hGlobalPL_of_GPA hGPA_coord0 hGPA_coord1 (hGPA_zeta t_knots s_knots)
        hGPA_coord0 hGPA_coord1 (hGPA_zeta s_knots t_knots) ?_ ?_
      · intro x
        ext i
        fin_cases i <;> simp [hMk0, hMk1, hMk2, hZeta_left]
      · intro y
        ext i
        fin_cases i <;> simp [hMk0, hMk1, hMk2, hZeta_right]

    let v_bot' : R3 := BraidClosure.mkR3 (v_bot 0) (v_bot 1) (-1)
    let v_top' : R3 := BraidClosure.mkR3 (v_top 0) (v_top 1) 1

    have hImg_vert : Φ_vert '' extrudedBiconeSurf Q₀ z_lo z_hi v_bot v_top =
        extrudedBiconeSurf Q₀ (-1 / 2) (1 / 2) v_bot' v_top' := by
      have hNegHalf : -(1 / 2 : ℝ) = -1 / 2 := by ring
      have hConeBot : Φ_vert '' coneSet3D v_bot (liftPt2D z_lo '' polyEdgeSet2D Q₀) =
          coneSet3D v_bot' (liftPt2D (-1 / 2) '' polyEdgeSet2D Q₀) := by
        ext y
        simp only [coneSet3D, Set.mem_image, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨x, ⟨_, ⟨p, hp, rfl⟩, hx_seg⟩, rfl⟩
          rw [segment_eq_image] at hx_seg
          rcases hx_seg with ⟨α, hα, rfl⟩
          refine ⟨liftPt2D (-1 / 2) p, ⟨p, hp, rfl⟩, ?_⟩
          rw [segment_eq_image]
          refine ⟨α, hα, ?_⟩
          have hz_seg : ((1 - α) • v_bot + α • liftPt2D z_lo p) 2 =
              (1 - α) * t_knots.2.1 + α * t_knots.2.2.1 := by
            simp [liftPt2D, hAddApp, hSmulApp, hMk2, t_knots]
          refine hExtR3 ?_ ?_ ?_
          · simp [Φ_vert, v_bot', liftPt2D, hAddApp, hSmulApp, hMk0]
          · simp [Φ_vert, v_bot', liftPt2D, hAddApp, hSmulApp, hMk1]
          · rw [show (Φ_vert ((1 - α) • v_bot + α • liftPt2D z_lo p)) 2 =
              zeta6 t_knots s_knots (((1 - α) • v_bot + α • liftPt2D z_lo p) 2) from
              hMk2 _ _ _, hz_seg, (hZeta_aff α hα).1]
            simp only [v_bot', liftPt2D, hAddApp, hSmulApp, hMk2, s_knots]; ring
        · rintro ⟨_, ⟨p, hp, rfl⟩, hy_seg⟩
          rw [segment_eq_image] at hy_seg
          rcases hy_seg with ⟨α, hα, rfl⟩
          refine ⟨(1 - α) • v_bot + α • liftPt2D z_lo p,
            ⟨liftPt2D z_lo p, ⟨p, hp, rfl⟩, ?_⟩, ?_⟩
          · rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
          · have hz_seg : ((1 - α) • v_bot + α • liftPt2D z_lo p) 2 =
                (1 - α) * t_knots.2.1 + α * t_knots.2.2.1 := by
              simp [liftPt2D, hAddApp, hSmulApp, hMk2, t_knots]
            refine hExtR3 ?_ ?_ ?_
            · simp [Φ_vert, v_bot', liftPt2D, hAddApp, hSmulApp, hMk0]
            · simp [Φ_vert, v_bot', liftPt2D, hAddApp, hSmulApp, hMk1]
            · rw [show (Φ_vert ((1 - α) • v_bot + α • liftPt2D z_lo p)) 2 =
                zeta6 t_knots s_knots (((1 - α) • v_bot + α • liftPt2D z_lo p) 2) from
                hMk2 _ _ _, hz_seg, (hZeta_aff α hα).1]
              simp only [v_bot', liftPt2D, hAddApp, hSmulApp, hMk2, s_knots]; ring
      have hConeTop : Φ_vert '' coneSet3D v_top (liftPt2D z_hi '' polyEdgeSet2D Q₀) =
          coneSet3D v_top' (liftPt2D (1 / 2) '' polyEdgeSet2D Q₀) := by
        ext y
        simp only [coneSet3D, Set.mem_image, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨x, ⟨_, ⟨p, hp, rfl⟩, hx_seg⟩, rfl⟩
          rw [segment_eq_image] at hx_seg
          rcases hx_seg with ⟨α, hα, rfl⟩
          refine ⟨liftPt2D (1 / 2) p, ⟨p, hp, rfl⟩, ?_⟩
          rw [segment_eq_image]
          refine ⟨α, hα, ?_⟩
          have hz_seg : ((1 - α) • v_top + α • liftPt2D z_hi p) 2 =
              (1 - (1 - α)) * t_knots.2.2.2.1 + (1 - α) * t_knots.2.2.2.2.1 := by
            simp [liftPt2D, hAddApp, hSmulApp, hMk2, t_knots]; ring
          have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
          refine hExtR3 ?_ ?_ ?_
          · simp [Φ_vert, v_top', liftPt2D, hAddApp, hSmulApp, hMk0]
          · simp [Φ_vert, v_top', liftPt2D, hAddApp, hSmulApp, hMk1]
          · rw [show (Φ_vert ((1 - α) • v_top + α • liftPt2D z_hi p)) 2 =
              zeta6 t_knots s_knots (((1 - α) • v_top + α • liftPt2D z_hi p) 2) from
              hMk2 _ _ _, hz_seg, (hZeta_aff (1 - α) h1α).2.2]
            simp only [v_top', liftPt2D, hAddApp, hSmulApp, hMk2, s_knots]; ring
        · rintro ⟨_, ⟨p, hp, rfl⟩, hy_seg⟩
          rw [segment_eq_image] at hy_seg
          rcases hy_seg with ⟨α, hα, rfl⟩
          refine ⟨(1 - α) • v_top + α • liftPt2D z_hi p,
            ⟨liftPt2D z_hi p, ⟨p, hp, rfl⟩, ?_⟩, ?_⟩
          · rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
          · have hz_seg : ((1 - α) • v_top + α • liftPt2D z_hi p) 2 =
                (1 - (1 - α)) * t_knots.2.2.2.1 + (1 - α) * t_knots.2.2.2.2.1 := by
              simp [liftPt2D, hAddApp, hSmulApp, hMk2, t_knots]; ring
            have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
            refine hExtR3 ?_ ?_ ?_
            · simp [Φ_vert, v_top', liftPt2D, hAddApp, hSmulApp, hMk0]
            · simp [Φ_vert, v_top', liftPt2D, hAddApp, hSmulApp, hMk1]
            · rw [show (Φ_vert ((1 - α) • v_top + α • liftPt2D z_hi p)) 2 =
                zeta6 t_knots s_knots (((1 - α) • v_top + α • liftPt2D z_hi p) 2) from
                hMk2 _ _ _, hz_seg, (hZeta_aff (1 - α) h1α).2.2]
              simp only [v_top', liftPt2D, hAddApp, hSmulApp, hMk2, s_knots]; ring
      have hCylMid : Φ_vert '' {x : R3 | z_lo ≤ x 2 ∧ x 2 ≤ z_hi ∧ (x 0, x 1) ∈ polyEdgeSet2D Q₀} =
          {y : R3 | -1 / 2 ≤ y 2 ∧ y 2 ≤ 1 / 2 ∧ (y 0, y 1) ∈ polyEdgeSet2D Q₀} := by
        ext y
        constructor
        · rintro ⟨x, ⟨hxlo, hxhi, hx_ed⟩, rfl⟩
          have hw := (hZeta_mid (x 2)).mpr ⟨hxlo, hxhi⟩
          dsimp [s_knots] at hw
          exact ⟨by dsimp [Φ_vert]; rw [hMk2]; linarith [hw.1],
                 by dsimp [Φ_vert]; rw [hMk2]; exact hw.2,
                 by dsimp [Φ_vert]; rwa [hMk0, hMk1]⟩
        · rintro ⟨hylo, hyhi, hy_ed⟩
          refine ⟨Φ_vert_inv y, ?_, hPL_vert.2.2.2.1 y⟩
          have hz_eq := hZeta_right (y 2)
          have hw_mid : s_knots.2.2.1 ≤ zeta6 t_knots s_knots (zeta6 s_knots t_knots (y 2)) ∧
              zeta6 t_knots s_knots (zeta6 s_knots t_knots (y 2)) ≤ s_knots.2.2.2.1 := by
            rw [hz_eq]; dsimp [s_knots]; exact ⟨by linarith, hyhi⟩
          have ht_mid := (hZeta_mid (zeta6 s_knots t_knots (y 2))).mp hw_mid
          dsimp [t_knots] at ht_mid
          exact ⟨by dsimp [Φ_vert_inv]; rw [hMk2]; exact ht_mid.1,
                 by dsimp [Φ_vert_inv]; rw [hMk2]; exact ht_mid.2,
                 by dsimp [Φ_vert_inv]; rwa [hMk0, hMk1]⟩
      unfold extrudedBiconeSurf
      rw [Set.image_union, Set.image_union, hConeBot, hCylMid, hConeTop]

    
    obtain ⟨Ψ_box, Ψ_box_inv, hPL_box, hImg_box⟩ :=
      normalized_extruded_bicone_to_square_drum hPL_comp hBoxExt hWind hPoly2D
        R₀ (v_bot 0) (v_bot 1) (v_top 0) (v_top 1) Q₀
        hR₀ hvbx hvby hvtx hvty hSimp hBound

    
    let S_drum : Set R3 :=
      {y : R3 | max (max (|y 0|) (|y 1|)) (|y 2| + (1 / 2) * max (|y 0|) (|y 1|)) = 1}

    have hSqLoopSet : polyEdgeSet2D (squareLoop2D 1) = {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} := by
      ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨i_val, hi_lt⟩, hi⟩
        have hi4 : i_val < 4 := by simpa [squareLoop2D] using hi_lt
        rw [segment_eq_image] at hi
        rcases hi with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rcases i_val with _ | _ | _ | _ | k
        · simp only [squareLoop2D, List.getElem_cons_zero, List.getElem_cons_succ]
          change max (|(1 - t) * 1 + t * 1|) (|(1 - t) * (-1) + t * 1|) = 1
          have h1 : (1 - t) * 1 + t * 1 = 1 := by ring
          have h2 : |(1 - t) * (-1) + t * 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [h1, abs_one, max_eq_left h2]
        · simp only [squareLoop2D, List.getElem_cons_zero, List.getElem_cons_succ]
          change max (|(1 - t) * 1 + t * (-1)|) (|(1 - t) * 1 + t * 1|) = 1
          have h1 : |(1 - t) * 1 + t * (-1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : (1 - t) * 1 + t * 1 = 1 := by ring
          rw [h2, abs_one, max_eq_right h1]
        · simp only [squareLoop2D, List.getElem_cons_zero, List.getElem_cons_succ]
          change max (|(1 - t) * (-1) + t * (-1)|) (|(1 - t) * 1 + t * (-1)|) = 1
          have h1 : |(1 - t) * (-1) + t * (-1)| = 1 := by
            rw [show (1 - t) * (-1) + t * (-1) = -1 by ring]; norm_num
          have h2 : |(1 - t) * 1 + t * (-1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [h1, max_eq_left h2]
        · simp only [squareLoop2D, List.getElem_cons_zero, List.getElem_cons_succ]
          change max (|(1 - t) * (-1) + t * 1|) (|(1 - t) * (-1) + t * (-1)|) = 1
          have h1 : |(1 - t) * (-1) + t * 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |(1 - t) * (-1) + t * (-1)| = 1 := by
            rw [show (1 - t) * (-1) + t * (-1) = -1 by ring]; norm_num
          rw [h2, max_eq_right h1]
        · omega
      · intro hm
        have hle1 : |p.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hm)
        have hle2 : |p.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hm)
        obtain ⟨h1a, h1b⟩ := abs_le.mp hle1
        obtain ⟨h2a, h2b⟩ := abs_le.mp hle2
        rcases max_choice (|p.1|) (|p.2|) with hc1 | hc2
        · have habs1 : |p.1| = 1 := hc1.symm.trans hm
          rcases eq_or_eq_neg_of_abs_eq habs1 with hp1 | hp1
          · refine ⟨⟨0, by decide⟩, ?_⟩
            rw [segment_eq_image]
            refine ⟨(p.2 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            ext <;> simp [squareLoop2D, hp1] <;> ring
          · refine ⟨⟨2, by decide⟩, ?_⟩
            rw [segment_eq_image]
            refine ⟨(1 - p.2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            ext <;> simp [squareLoop2D, hp1] <;> ring
        · have habs2 : |p.2| = 1 := hc2.symm.trans hm
          rcases eq_or_eq_neg_of_abs_eq habs2 with hp2 | hp2
          · refine ⟨⟨1, by decide⟩, ?_⟩
            rw [segment_eq_image]
            refine ⟨(1 - p.1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            ext <;> simp [squareLoop2D, hp2] <;> ring
          · refine ⟨⟨3, by decide⟩, ?_⟩
            rw [segment_eq_image]
            refine ⟨(p.1 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            ext <;> simp [squareLoop2D, hp2] <;> ring

    have hDrumEq :
        extrudedBiconeSurf (squareLoop2D 1) (-1 / 2) (1 / 2)
          (BraidClosure.mkR3 0 0 (-1)) (BraidClosure.mkR3 0 0 1) = S_drum := by
      ext y
      unfold extrudedBiconeSurf
      rw [hSqLoopSet]
      let r : ℝ := max (|y 0|) (|y 1|)
      have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
      constructor
      · rintro ((hy_bot | hy_mid) | hy_top)
        · simp only [coneSet3D, Set.mem_iUnion, Set.mem_image] at hy_bot
          rcases hy_bot with ⟨_, ⟨p, hp, rfl⟩, hy_seg⟩
          rw [segment_eq_image] at hy_seg
          rcases hy_seg with ⟨t, ⟨ht0, ht1⟩, hy_eq⟩
          have hy0 : y 0 = t * p.1 := by
            have := congrArg (fun v : R3 => v 0) hy_eq
            simpa [liftPt2D, hAddApp, hSmulApp, hMk0] using this.symm
          have hy1 : y 1 = t * p.2 := by
            have := congrArg (fun v : R3 => v 1) hy_eq
            simpa [liftPt2D, hAddApp, hSmulApp, hMk1] using this.symm
          have hy2 : y 2 = -1 + (1 / 2) * t := by
            have := congrArg (fun v : R3 => v 2) hy_eq
            simp only [liftPt2D, hAddApp, hSmulApp, hMk2] at this
            linarith
          have hr_eq : r = t := by
            dsimp only [r]
            rw [hy0, hy1, abs_mul, abs_mul, abs_of_nonneg ht0, ← mul_max_of_nonneg _ _ ht0]
            have hp_eq : max (|p.1|) (|p.2|) = 1 := hp
            rw [hp_eq, mul_one]
          have hy2_abs : |y 2| = 1 - (1 / 2) * t := by
            rw [hy2, abs_of_nonpos (by linarith)]; ring
          change max r (|y 2| + (1 / 2) * r) = 1
          rw [hr_eq, hy2_abs]
          have hsum : 1 - (1 / 2) * t + (1 / 2) * t = 1 := by ring
          rw [hsum, max_eq_right ht1]
        · rcases hy_mid with ⟨hlo, hhi, hr1⟩
          have hr_eq : r = 1 := hr1
          have hz_abs : |y 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hhi⟩
          change max r (|y 2| + (1 / 2) * r) = 1
          rw [hr_eq]
          exact max_eq_left (by linarith)
        · simp only [coneSet3D, Set.mem_iUnion, Set.mem_image] at hy_top
          rcases hy_top with ⟨_, ⟨p, hp, rfl⟩, hy_seg⟩
          rw [segment_eq_image] at hy_seg
          rcases hy_seg with ⟨t, ⟨ht0, ht1⟩, hy_eq⟩
          have hy0 : y 0 = t * p.1 := by
            have := congrArg (fun v : R3 => v 0) hy_eq
            simpa [liftPt2D, hAddApp, hSmulApp, hMk0] using this.symm
          have hy1 : y 1 = t * p.2 := by
            have := congrArg (fun v : R3 => v 1) hy_eq
            simpa [liftPt2D, hAddApp, hSmulApp, hMk1] using this.symm
          have hy2 : y 2 = 1 - (1 / 2) * t := by
            have := congrArg (fun v : R3 => v 2) hy_eq
            simp only [liftPt2D, hAddApp, hSmulApp, hMk2] at this
            linarith
          have hr_eq : r = t := by
            dsimp only [r]
            rw [hy0, hy1, abs_mul, abs_mul, abs_of_nonneg ht0, ← mul_max_of_nonneg _ _ ht0]
            have hp_eq : max (|p.1|) (|p.2|) = 1 := hp
            rw [hp_eq, mul_one]
          have hy2_abs : |y 2| = 1 - (1 / 2) * t := by
            rw [hy2, abs_of_nonneg (by linarith)]
          change max r (|y 2| + (1 / 2) * r) = 1
          rw [hr_eq, hy2_abs]
          have hsum : 1 - (1 / 2) * t + (1 / 2) * t = 1 := by ring
          rw [hsum, max_eq_right ht1]
      · intro hy_drum
        change max r (|y 2| + (1 / 2) * r) = 1 at hy_drum
        have hr_le1 : r ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hy_drum)
        by_cases hz_mid : |y 2| ≤ 1 / 2
        · left; right
          obtain ⟨hz_lo, hz_hi⟩ := abs_le.mp hz_mid
          have hr_eq1 : r = 1 := by
            rcases max_choice r (|y 2| + (1 / 2) * r) with hc | hc
            · exact hc.symm.trans hy_drum
            · have hsum : |y 2| + (1 / 2) * r = 1 := hc.symm.trans hy_drum
              linarith
          exact ⟨by linarith, hz_hi, hr_eq1⟩
        · have hz_gt : 1 / 2 < |y 2| := not_le.mp hz_mid
          have hsum1 : |y 2| + (1 / 2) * r = 1 := by
            rcases max_choice r (|y 2| + (1 / 2) * r) with hc | hc
            · have hr1 : r = 1 := hc.symm.trans hy_drum
              have hle : |y 2| + (1 / 2) * r ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hy_drum)
              linarith
            · exact hc.symm.trans hy_drum
          let p_witness : ℝ × ℝ := if r = 0 then (1, 0) else (y 0 / r, y 1 / r)
          have hp_mem : max (|p_witness.1|) (|p_witness.2|) = 1 := by
            dsimp only [p_witness]
            split_ifs with hr_z
            · simp
            · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_z)
              have hr_inv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr (le_of_lt hr_pos)
              simp only [div_eq_inv_mul, abs_mul, abs_of_nonneg hr_inv_nn,
                ← mul_max_of_nonneg _ _ hr_inv_nn]
              exact inv_mul_cancel₀ hr_z
          have hrp : r * p_witness.1 = y 0 ∧ r * p_witness.2 = y 1 := by
            dsimp only [p_witness]
            split_ifs with hr_z
            · have hy0_z : y 0 = 0 := by
                have hle : |y 0| ≤ r := le_max_left _ _
                exact abs_eq_zero.mp (le_antisymm (hr_z ▸ hle) (abs_nonneg _))
              have hy1_z : y 1 = 0 := by
                have hle : |y 1| ≤ r := le_max_right _ _
                exact abs_eq_zero.mp (le_antisymm (hr_z ▸ hle) (abs_nonneg _))
              simp [hr_z, hy0_z, hy1_z]
            · exact ⟨mul_div_cancel₀ _ hr_z, mul_div_cancel₀ _ hr_z⟩
          rcases lt_abs.mp hz_gt with hz_pos | hz_neg
          · right
            simp only [coneSet3D, Set.mem_iUnion, Set.mem_image]
            refine ⟨liftPt2D (1 / 2) p_witness, ⟨p_witness, hp_mem, rfl⟩, ?_⟩
            rw [segment_eq_image]
            refine ⟨r, ⟨hr0, hr_le1⟩, ?_⟩
            have hy2_eq : y 2 = 1 - (1 / 2) * r := by
              rw [abs_of_pos (by linarith)] at hsum1; linarith
            refine hExtR3 ?_ ?_ ?_
            · simp [liftPt2D, hAddApp, hSmulApp, hMk0, hrp.1]
            · simp [liftPt2D, hAddApp, hSmulApp, hMk1, hrp.2]
            · simp only [liftPt2D, hAddApp, hSmulApp, hMk2]; linarith
          · left; left
            simp only [coneSet3D, Set.mem_iUnion, Set.mem_image]
            refine ⟨liftPt2D (-1 / 2) p_witness, ⟨p_witness, hp_mem, rfl⟩, ?_⟩
            rw [segment_eq_image]
            refine ⟨r, ⟨hr0, hr_le1⟩, ?_⟩
            have hy2_eq : y 2 = -1 + (1 / 2) * r := by
              rw [abs_of_neg (by linarith)] at hsum1; linarith
            refine hExtR3 ?_ ?_ ?_
            · simp [liftPt2D, hAddApp, hSmulApp, hMk0, hrp.1]
            · simp [liftPt2D, hAddApp, hSmulApp, hMk1, hrp.2]
            · simp only [liftPt2D, hAddApp, hSmulApp, hMk2]; linarith

    
    let rXY : R3 → ℝ := fun x => max (|x 0|) (|x 1|)
    let deltaDrum : R3 → ℝ := fun x => max 0 (min ((1 / 2) * rXY x) (1 - (1 / 2) * rXY x))
    let fPos : ℝ → ℝ → ℝ := fun d z => min (2 * z) (min (z + d) (max z ((2 / 3) * z + 2 / 3)))
    let gPos : ℝ → ℝ → ℝ := fun d w => max ((1 / 2) * w) (max (w - d) (min w ((3 / 2) * w - 1)))
    let drumZ : R3 → ℝ := fun x =>
      fPos (deltaDrum x) (max 0 (x 2)) - fPos (deltaDrum x) (max 0 (-x 2))
    let drumZInv : R3 → ℝ := fun y =>
      gPos (deltaDrum y) (max 0 (y 2)) - gPos (deltaDrum y) (max 0 (-y 2))
    let Φ_drum : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 1) (drumZ x)
    let Φ_drum_inv : R3 → R3 := fun y => BraidClosure.mkR3 (y 0) (y 1) (drumZInv y)

    have hDeltaBounds : ∀ x : R3, 0 ≤ deltaDrum x ∧ deltaDrum x ≤ 1 / 2 := by
      intro x
      refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
      have h1 : min ((1 / 2) * rXY x) (1 - (1 / 2) * rXY x) ≤ (1 / 2) * rXY x := min_le_left _ _
      have h2 : min ((1 / 2) * rXY x) (1 - (1 / 2) * rXY x) ≤ 1 - (1 / 2) * rXY x := min_le_right _ _
      linarith

    have hFG_props : ∀ d : ℝ, 0 ≤ d → d ≤ 1 / 2 →
        fPos d 0 = 0 ∧ gPos d 0 = 0 ∧
        (∀ z : ℝ, 0 ≤ z → 0 ≤ fPos d z ∧ gPos d (fPos d z) = z) ∧
        (∀ w : ℝ, 0 ≤ w → 0 ≤ gPos d w ∧ fPos d (gPos d w) = w) ∧
        (∀ z : ℝ, 0 ≤ z → z ≤ d → fPos d z = 2 * z) ∧
        (∀ z : ℝ, d ≤ z → z ≤ 2 - 3 * d → fPos d z = z + d) ∧
        (∀ w : ℝ, 0 ≤ w → w ≤ 2 * d → gPos d w = (1 / 2) * w) ∧
        (∀ w : ℝ, 2 * d ≤ w → w ≤ 2 - 2 * d → gPos d w = w - d) := by
      intro d hd0 hd12
      have hf1 : ∀ z : ℝ, 0 ≤ z → z ≤ d → fPos d z = 2 * z := by
        intro z hz0 hzd
        exact min_eq_left (le_min (by linarith) (le_max_of_le_right (by linarith)))
      have hf2 : ∀ z : ℝ, d ≤ z → z ≤ 2 - 3 * d → fPos d z = z + d := by
        intro z hzd hz2
        dsimp only [fPos]
        rw [min_eq_left (a := z + d) (le_max_of_le_right (by linarith))]
        exact min_eq_right (by linarith)
      have hf3 : ∀ z : ℝ, 2 - 3 * d ≤ z → z ≤ 2 → fPos d z = (2 / 3) * z + 2 / 3 := by
        intro z hzlo hzhi
        dsimp only [fPos]
        rw [max_eq_right (by linarith), min_eq_right (a := z + d) (by linarith)]
        exact min_eq_right (by linarith)
      have hf4 : ∀ z : ℝ, 2 ≤ z → fPos d z = z := by
        intro z hz2
        dsimp only [fPos]
        rw [max_eq_left (by linarith), min_eq_right (a := z + d) (by linarith)]
        exact min_eq_right (by linarith)
      have hg1 : ∀ w : ℝ, 0 ≤ w → w ≤ 2 * d → gPos d w = (1 / 2) * w := by
        intro w hw0 hwd
        exact max_eq_left (max_le (by linarith) (min_le_of_right_le (by linarith)))
      have hg2 : ∀ w : ℝ, 2 * d ≤ w → w ≤ 2 - 2 * d → gPos d w = w - d := by
        intro w hwd hw2
        dsimp only [gPos]
        rw [max_eq_left (a := w - d) (min_le_of_right_le (by linarith))]
        exact max_eq_right (by linarith)
      have hg3 : ∀ w : ℝ, 2 - 2 * d ≤ w → w ≤ 2 → gPos d w = (3 / 2) * w - 1 := by
        intro w hwlo hwhi
        dsimp only [gPos]
        rw [min_eq_right (by linarith), max_eq_right (a := w - d) (by linarith)]
        exact max_eq_right (by linarith)
      have hg4 : ∀ w : ℝ, 2 ≤ w → gPos d w = w := by
        intro w hw2
        dsimp only [gPos]
        rw [min_eq_left (by linarith), max_eq_right (a := w - d) (by linarith)]
        exact max_eq_right (by linarith)
      refine ⟨by rw [hf1 0 le_rfl hd0]; ring, by rw [hg1 0 le_rfl (by linarith)]; ring,
        ?_, ?_, hf1, hf2, hg1, hg2⟩
      · intro z hz0
        rcases le_total z d with h1 | h1
        · rw [hf1 z hz0 h1]
          exact ⟨by linarith, by rw [hg1 (2 * z) (by linarith) (by linarith)]; ring⟩
        · rcases le_total z (2 - 3 * d) with h2 | h2
          · rw [hf2 z h1 h2]
            exact ⟨by linarith, by rw [hg2 (z + d) (by linarith) (by linarith)]; ring⟩
          · rcases le_total z 2 with h3 | h3
            · rw [hf3 z h2 h3]
              exact ⟨by linarith, by rw [hg3 ((2 / 3) * z + 2 / 3) (by linarith) (by linarith)]; ring⟩
            · rw [hf4 z h3]
              exact ⟨by linarith, hg4 z h3⟩
      · intro w hw0
        rcases le_total w (2 * d) with h1 | h1
        · rw [hg1 w hw0 h1]
          exact ⟨by linarith, by rw [hf1 ((1 / 2) * w) (by linarith) (by linarith)]; ring⟩
        · rcases le_total w (2 - 2 * d) with h2 | h2
          · rw [hg2 w h1 h2]
            exact ⟨by linarith, by rw [hf2 (w - d) (by linarith) (by linarith)]; ring⟩
          · rcases le_total w 2 with h3 | h3
            · rw [hg3 w h2 h3]
              exact ⟨by linarith, by rw [hf3 ((3 / 2) * w - 1) (by linarith) (by linarith)]; ring⟩
            · rw [hg4 w h3]
              exact ⟨by linarith, hf4 w h3⟩

    have hGPA_rXY : IsGlobalPA rXY :=
      hGPA_max (hGPA_abs hGPA_coord0) (hGPA_abs hGPA_coord1)
    have hGPA_delta : IsGlobalPA deltaDrum :=
      hGPA_max (hGPA_const 0)
        (hGPA_min (hGPA_smul (1 / 2) _ hGPA_rXY)
          (hGPA_sub (hGPA_const 1) (hGPA_smul (1 / 2) _ hGPA_rXY)))
    have hGPA_fPos : ∀ {hz : R3 → ℝ}, IsGlobalPA hz →
        IsGlobalPA (fun x : R3 => fPos (deltaDrum x) (hz x)) := by
      intro hz h_z
      exact hGPA_min (hGPA_smul 2 _ h_z)
        (hGPA_min (hGPA_add h_z hGPA_delta)
          (hGPA_max h_z (hGPA_add (hGPA_smul (2 / 3) _ h_z) (hGPA_const (2 / 3)))))
    have hGPA_gPos : ∀ {hw : R3 → ℝ}, IsGlobalPA hw →
        IsGlobalPA (fun y : R3 => gPos (deltaDrum y) (hw y)) := by
      intro hw h_w
      exact hGPA_max (hGPA_smul (1 / 2) _ h_w)
        (hGPA_max (hGPA_sub h_w hGPA_delta)
          (hGPA_min h_w (hGPA_sub (hGPA_smul (3 / 2) _ h_w) (hGPA_const 1))))
    have hGPA_zp : IsGlobalPA (fun x : R3 => max 0 (x 2)) := hGPA_max (hGPA_const 0) hGPA_coord2
    have hGPA_zm : IsGlobalPA (fun x : R3 => max 0 (-x 2)) :=
      hGPA_max (hGPA_const 0) (hGPA_neg hGPA_coord2)
    have hGPA_drumZ : IsGlobalPA drumZ := hGPA_sub (hGPA_fPos hGPA_zp) (hGPA_fPos hGPA_zm)
    have hGPA_drumZInv : IsGlobalPA drumZInv := hGPA_sub (hGPA_gPos hGPA_zp) (hGPA_gPos hGPA_zm)

    have hOddInv : ∀ {d t : ℝ}, 0 ≤ d → d ≤ 1 / 2 →
        (let w := fPos d (max 0 t) - fPos d (max 0 (-t))
         gPos d (max 0 w) - gPos d (max 0 (-w)) = t ∧ |w| = fPos d (|t|)) ∧
        (let z := gPos d (max 0 t) - gPos d (max 0 (-t))
         fPos d (max 0 z) - fPos d (max 0 (-z)) = t ∧ |z| = gPos d (|t|)) := by
      intro d t hd0 hd12
      obtain ⟨hf0, hg0, hgf, hfg, _, _, _, _⟩ := hFG_props d hd0 hd12
      refine ⟨?_, ?_⟩
      · rcases le_total 0 t with ht | ht
        · have hw : fPos d (max 0 t) - fPos d (max 0 (-t)) = fPos d t := by
            rw [max_eq_right ht, max_eq_left (by linarith), hf0, sub_zero]
          obtain ⟨hfw_nn, hgfw⟩ := hgf t ht
          dsimp only; rw [hw, max_eq_right hfw_nn, max_eq_left (by linarith), hg0, sub_zero,
            abs_of_nonneg hfw_nn, abs_of_nonneg ht]
          exact ⟨hgfw, rfl⟩
        · have hw : fPos d (max 0 t) - fPos d (max 0 (-t)) = -fPos d (-t) := by
            rw [max_eq_left ht, max_eq_right (by linarith), hf0, zero_sub]
          obtain ⟨hfw_nn, hgfw⟩ := hgf (-t) (by linarith)
          dsimp only; rw [hw, max_eq_left (by linarith), neg_neg, max_eq_right hfw_nn, hg0,
            zero_sub, hgfw, neg_neg, abs_neg, abs_of_nonneg hfw_nn, abs_of_nonpos ht]
          exact ⟨rfl, rfl⟩
      · rcases le_total 0 t with ht | ht
        · have hz : gPos d (max 0 t) - gPos d (max 0 (-t)) = gPos d t := by
            rw [max_eq_right ht, max_eq_left (by linarith), hg0, sub_zero]
          obtain ⟨hgt_nn, hfgt⟩ := hfg t ht
          dsimp only; rw [hz, max_eq_right hgt_nn, max_eq_left (by linarith), hf0, sub_zero,
            abs_of_nonneg hgt_nn, abs_of_nonneg ht]
          exact ⟨hfgt, rfl⟩
        · have hz : gPos d (max 0 t) - gPos d (max 0 (-t)) = -gPos d (-t) := by
            rw [max_eq_left ht, max_eq_right (by linarith), hg0, zero_sub]
          obtain ⟨hgt_nn, hfgt⟩ := hfg (-t) (by linarith)
          dsimp only; rw [hz, max_eq_left (by linarith), neg_neg, max_eq_right hgt_nn, hf0,
            zero_sub, hfgt, neg_neg, abs_neg, abs_of_nonneg hgt_nn, abs_of_nonpos ht]
          exact ⟨rfl, rfl⟩

    have hPL_drum : IsGlobalPLHomeoR3 Φ_drum Φ_drum_inv := by
      refine hGlobalPL_of_GPA hGPA_coord0 hGPA_coord1 hGPA_drumZ
        hGPA_coord0 hGPA_coord1 hGPA_drumZInv ?_ ?_
      · intro x
        have hd := hDeltaBounds x
        have hdel : deltaDrum (BraidClosure.mkR3 (x 0) (x 1) (drumZ x)) = deltaDrum x := rfl
        ext i
        fin_cases i
        · rfl
        · rfl
        · change drumZInv (BraidClosure.mkR3 (x 0) (x 1) (drumZ x)) = x 2
          dsimp only [drumZInv, drumZ]
          rw [hdel, hMk2]
          exact (hOddInv hd.1 hd.2).1.1
      · intro y
        have hd := hDeltaBounds y
        have hdel : deltaDrum (BraidClosure.mkR3 (y 0) (y 1) (drumZInv y)) = deltaDrum y := rfl
        ext i
        fin_cases i
        · rfl
        · rfl
        · change drumZ (BraidClosure.mkR3 (y 0) (y 1) (drumZInv y)) = y 2
          dsimp only [drumZ, drumZInv]
          rw [hdel, hMk2]
          exact (hOddInv hd.1 hd.2).2.1

    have hCubeBdryIff : ∀ y : R3, y ∈ plCubeBdry 1 ↔ max (rXY y) (|y 2|) = 1 := by
      intro y
      simp only [plCubeBdry, closedCube3, openCube3, Set.mem_diff, Set.mem_setOf_eq, rXY]
      constructor
      · rintro ⟨hcl, hnop⟩
        have h0 := hcl 0; have h1 := hcl 1; have h2 := hcl 2
        have hle : max (max (|y 0|) (|y 1|)) (|y 2|) ≤ 1 := max_le (max_le h0 h1) h2
        rcases lt_or_eq_of_le hle with hlt | heq
        · exfalso; apply hnop; intro i
          fin_cases i
          · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt
          · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt
          · exact lt_of_le_of_lt (le_max_right _ _) hlt
        · exact heq
      · intro heq
        have h0 : |y 0| ≤ 1 :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_eq heq)
        have h1 : |y 1| ≤ 1 :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_eq heq)
        have h2 : |y 2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq heq)
        refine ⟨fun i => by fin_cases i <;> assumption, fun hop => ?_⟩
        have hlt : max (max (|y 0|) (|y 1|)) (|y 2|) < 1 :=
          max_lt (max_lt (hop 0) (hop 1)) (hop 2)
        linarith

    have hImg_drum : Φ_drum '' S_drum = plCubeBdry 1 := by
      ext y
      constructor
      · rintro ⟨x, hx_drum, rfl⟩
        rw [hCubeBdryIff]
        change max (rXY x) (|drumZ x|) = 1
        change max (rXY x) (|x 2| + (1 / 2) * rXY x) = 1 at hx_drum
        have hr0 : 0 ≤ rXY x := le_trans (abs_nonneg _) (le_max_left _ _)
        have hr1 : rXY x ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hx_drum)
        have hd_eq : deltaDrum x = (1 / 2) * rXY x := by
          dsimp only [deltaDrum]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        obtain ⟨hd0, hd12⟩ := hDeltaBounds x
        obtain ⟨_, _, _, _, hf1, hf2, _, _⟩ := hFG_props (deltaDrum x) hd0 hd12
        have habsZ : |drumZ x| = fPos (deltaDrum x) (|x 2|) :=
          (hOddInv (t := x 2) hd0 hd12).1.2
        rw [habsZ]
        rcases max_choice (rXY x) (|x 2| + (1 / 2) * rXY x) with hc | hc
        · have hr_eq1 : rXY x = 1 := hc.symm.trans hx_drum
          have hsum_le : |x 2| + (1 / 2) * rXY x ≤ 1 :=
            le_trans (le_max_right _ _) (le_of_eq hx_drum)
          have hd_half : deltaDrum x = 1 / 2 := by rw [hd_eq, hr_eq1]; ring
          have hz_le : |x 2| ≤ deltaDrum x := by linarith
          rw [hf1 (|x 2|) (abs_nonneg _) hz_le, hr_eq1]
          exact max_eq_left (by linarith)
        · have hsum_eq : |x 2| + (1 / 2) * rXY x = 1 := hc.symm.trans hx_drum
          have hz_eq : |x 2| = 1 - deltaDrum x := by linarith [hd_eq]
          rw [hz_eq, hf2 (1 - deltaDrum x) (by linarith) (by linarith)]
          have h1 : 1 - deltaDrum x + deltaDrum x = 1 := by ring
          rw [h1]
          exact max_eq_right hr1
      · intro hy_bdry
        rw [hCubeBdryIff] at hy_bdry
        refine ⟨Φ_drum_inv y, ?_, hPL_drum.2.2.2.1 y⟩
        change max (rXY y) (|drumZInv y| + (1 / 2) * rXY y) = 1
        have hr0 : 0 ≤ rXY y := le_trans (abs_nonneg _) (le_max_left _ _)
        have hr1 : rXY y ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hy_bdry)
        have hd_eq : deltaDrum y = (1 / 2) * rXY y := by
          dsimp only [deltaDrum]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        obtain ⟨hd0, hd12⟩ := hDeltaBounds y
        obtain ⟨_, _, _, _, _, _, hg1, hg2⟩ := hFG_props (deltaDrum y) hd0 hd12
        have habsZ : |drumZInv y| = gPos (deltaDrum y) (|y 2|) :=
          (hOddInv (t := y 2) hd0 hd12).2.2
        rw [habsZ]
        rcases max_choice (rXY y) (|y 2|) with hc | hc
        · have hr_eq1 : rXY y = 1 := hc.symm.trans hy_bdry
          have hy2_le : |y 2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hy_bdry)
          have hd_half : deltaDrum y = 1 / 2 := by rw [hd_eq, hr_eq1]; ring
          rw [hg1 (|y 2|) (abs_nonneg _) (by linarith), hr_eq1]
          exact max_eq_left (by linarith)
        · have hy2_eq : |y 2| = 1 := hc.symm.trans hy_bdry
          rw [hy2_eq, hg2 1 (by linarith) (by linarith), hd_eq]
          have h1 : 1 - (1 / 2) * rXY y + (1 / 2) * rXY y = 1 := by ring
          rw [h1]
          exact max_eq_right hr1

    let Ψ : R3 → R3 := Φ_drum ∘ (Ψ_box ∘ Φ_vert)
    let Ψ_inv : R3 → R3 := (Φ_vert_inv ∘ Ψ_box_inv) ∘ Φ_drum_inv
    have hPL_Ψ : IsGlobalPLHomeoR3 Ψ Ψ_inv :=
      hPL_comp (Ψ_box ∘ Φ_vert) (Φ_vert_inv ∘ Ψ_box_inv) Φ_drum Φ_drum_inv
        (hPL_comp Φ_vert Φ_vert_inv Ψ_box Ψ_box_inv hPL_vert hPL_box) hPL_drum
    refine ⟨Ψ, Ψ_inv, hPL_Ψ, ?_⟩
    dsimp only [Ψ]
    rw [Set.image_comp, Set.image_comp, hImg_vert, hImg_box, hDrumEq, hImg_drum]

  exact ⟨hPL_comp, hBoxExt, hPoly2D, hOrtho, hBicone⟩

