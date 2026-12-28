import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part025
import Submission.ConwayDiagram.ZeroHandle.Part028

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem conforming_face_tri_scaled_cone_bijection : ∀ (n : ℕ) (v : Fin n) (L : (Fin n → ℝ) →ₗ[ℝ] R3)
      (S_star : Set (Fin n → ℝ))
      (tris_act : List (R3 × R3 × R3))
      (τ_of : R3 → ℝ) (w_of : R3 → (Fin n → ℝ))
      (X_dom : Set R3),
      let Y_cone : Set R3 :=
        {y : R3 | ∃ d ∈ tris_act, ∃ b₁ b₂ b₃ : ℝ,
          0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₁ + b₂ + b₃ ≤ 1 ∧
          y = b₁ • (τ_of d.1 • d.1) + b₂ • (τ_of d.2.1 • d.2.1) + b₃ • (τ_of d.2.2 • d.2.2)}
      L (Pi.single v 1) = 0 →
      IsConformingTriList tris_act →
      (∀ d ∈ tris_act, ∃ k : Fin 3, ∃ σ : ℝ,
        (σ = 1 ∨ σ = -1) ∧ ∀ q ∈ surfTriVerts d, q ∈ closedCube3 1 ∧ q k = σ) →
      X_dom = {x : R3 | x ∈ closedCube3 1 ∧
        (x = 0 ∨ (bdryCubeNorm x)⁻¹ • x ∈ surfCarrier tris_act)} →
      (∀ d ∈ tris_act, ∀ q ∈ surfTriVerts d,
        0 < τ_of q ∧ (w_of q) v = 0 ∧ L (w_of q) = τ_of q • q) →
      (∀ d ∈ tris_act, ∀ c₀ c₁ c₂ c₃ : ℝ,
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
        c₀ • Pi.single v 1 + c₁ • w_of d.1 + c₂ • w_of d.2.1 + c₃ • w_of d.2.2 ∈ S_star) →
      ∃ (ψ : R3 → (Fin n → ℝ)) (G : R3 → R3),
        IsZHChartPAOn X_dom ψ ∧
        IsPiecewiseAffineMapOn Y_cone G ∧
        Set.MapsTo ψ X_dom S_star ∧
        Set.MapsTo G Y_cone X_dom ∧
        (∀ x ∈ X_dom, L (ψ x) ∈ Y_cone ∧ G (L (ψ x)) = x ∧ (ψ x) v = 1 - bdryCubeNorm x) ∧
        (∀ y ∈ Y_cone, L (ψ (G y)) = y) ∧
        G 0 = 0 ∧
        ((∀ d ∈ tris_act, ∀ q ∈ surfTriVerts d, 0 ≤ q 2) →
          ∀ x ∈ X_dom, (L (ψ x)) 2 = 0 ↔ x 2 = 0) :=
by
  classical
  intro n v L S_star tris_act τ_of w_of X_dom Y_cone hLv0 hConf hFaces hX_dom hVertProps hConeCombStar

  
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (c : ℝ) (a : R3) (i : Fin 3), (c • a) i = c * a i := fun _ _ _ => rfl
  have hZeroApp : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hInnerEq : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change b 0 * a 0 + b 1 * a 1 + b 2 * a 2 = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
    ring

  have hContCoord : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hContInner : ∀ p : R3, Continuous (fun z : R3 => inner ℝ p z) := by
    intro p
    have hEq : (fun z : R3 => inner ℝ p z) =
        fun z : R3 => p 0 * z 0 + p 1 * z 1 + p 2 * z 2 := by
      funext z
      exact hInnerEq p z
    rw [hEq]
    exact ((continuous_const.mul (hContCoord 0)).add
      (continuous_const.mul (hContCoord 1))).add (continuous_const.mul (hContCoord 2))

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext z; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p H' ih =>
      have hEq : polyCellSet (p :: H') = {z : R3 | inner ℝ p.1 z ≤ p.2} ∩ polyCellSet H' := by
        ext z
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (hContInner p.1) continuous_const).inter ih

  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hxp : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hyp : inner ℝ p.1 y ≤ p.2 := hy p hp
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hxp ha) (mul_le_mul_of_nonneg_left hyp hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hCoord_le_norm : ∀ (z : R3) (i : Fin 3), |z i| ≤ bdryCubeNorm z := by
    intro z i
    dsimp only [bdryCubeNorm]
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _

  have hNorm_nonneg : ∀ z : R3, 0 ≤ bdryCubeNorm z :=
    fun z => le_trans (abs_nonneg (z 0)) (hCoord_le_norm z 0)

  have hNorm_le_iff : ∀ (z : R3) (R : ℝ), bdryCubeNorm z ≤ R ↔ z ∈ closedCube3 R := by
    intro z R
    constructor
    · intro h i
      exact le_trans (hCoord_le_norm z i) h
    · intro h
      exact max_le (max_le (h 0) (h 1)) (h 2)

  have hNorm_eq_zero : ∀ z : R3, bdryCubeNorm z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h0
      ext i
      have hi : |z i| ≤ 0 := h0 ▸ hCoord_le_norm z i
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg (z i)))
    · rintro rfl
      change max (max (|(0 : ℝ)|) (|(0 : ℝ)|)) (|(0 : ℝ)|) = 0
      simp

  have hNorm_pos_of_ne : ∀ z : R3, z ≠ 0 → 0 < bdryCubeNorm z :=
    fun z hz => lt_of_le_of_ne (hNorm_nonneg z) (fun h => hz ((hNorm_eq_zero z).mp h.symm))

  have hNorm_smul : ∀ (c : ℝ), 0 ≤ c → ∀ z : R3, bdryCubeNorm (c • z) = c * bdryCubeNorm z := by
    intro c hc z
    dsimp only [bdryCubeNorm]
    have habs : ∀ i : Fin 3, |(c • z) i| = c * |z i| := by
      intro i
      rw [hSmulApp, abs_mul, abs_of_nonneg hc]
    rw [habs 0, habs 1, habs 2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

  
  have hFaceDetNe : ∀ (u₁ u₂ u₃ : R3) (k : Fin 3) (σ : ℝ),
      (σ = 1 ∨ σ = -1) → u₁ k = σ → u₂ k = σ → u₃ k = σ →
      ¬ Collinear ℝ ({u₁, u₂, u₃} : Set R3) →
      det3Vec u₁ u₂ u₃ ≠ 0 := by
    intro u₁ u₂ u₃ k σ hσ hu₁ hu₂ hu₃ hNotCol hDet0
    apply hNotCol
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    let a : R3 := u₂ - u₁
    let b : R3 := u₃ - u₁
    have hu₂_eq : ∀ i : Fin 3, u₂ i = u₁ i + a i := fun i => by dsimp [a]; ring
    have hu₃_eq : ∀ i : Fin 3, u₃ i = u₁ i + b i := fun i => by dsimp [b]; ring
    have ha_k : a k = 0 := by dsimp [a]; rw [hu₂, hu₁, sub_self]
    have hb_k : b k = 0 := by dsimp [b]; rw [hu₃, hu₁, sub_self]
    have hProp : ∀ i j : Fin 3, a i * b j = a j * b i := by
      fin_cases k
      · change u₁ 0 = σ at hu₁; change a 0 = 0 at ha_k; change b 0 = 0 at hb_k
        have hCross : a 1 * b 2 = a 2 * b 1 := by
          have hd : σ * (a 1 * b 2 - a 2 * b 1) = 0 := by
            calc σ * (a 1 * b 2 - a 2 * b 1)
                = det3Vec u₁ u₂ u₃ := by
                    unfold det3Vec
                    rw [hu₂_eq 0, hu₂_eq 1, hu₂_eq 2, hu₃_eq 0, hu₃_eq 1, hu₃_eq 2,
                      hu₁, ha_k, hb_k]
                    ring
              _ = 0 := hDet0
          rcases mul_eq_zero.mp hd with h0 | h0
          · exact absurd h0 hσ_ne
          · linarith
        intro i j
        fin_cases i <;> fin_cases j <;> simp_all [hCross, hCross.symm]
      · change u₁ 1 = σ at hu₁; change a 1 = 0 at ha_k; change b 1 = 0 at hb_k
        have hCross : a 0 * b 2 = a 2 * b 0 := by
          have hd : (-σ) * (a 0 * b 2 - a 2 * b 0) = 0 := by
            calc (-σ) * (a 0 * b 2 - a 2 * b 0)
                = det3Vec u₁ u₂ u₃ := by
                    unfold det3Vec
                    rw [hu₂_eq 0, hu₂_eq 1, hu₂_eq 2, hu₃_eq 0, hu₃_eq 1, hu₃_eq 2,
                      hu₁, ha_k, hb_k]
                    ring
              _ = 0 := hDet0
          rcases mul_eq_zero.mp hd with h0 | h0
          · exact absurd (neg_eq_zero.mp h0) hσ_ne
          · linarith
        intro i j
        fin_cases i <;> fin_cases j <;> simp_all [hCross, hCross.symm]
      · change u₁ 2 = σ at hu₁; change a 2 = 0 at ha_k; change b 2 = 0 at hb_k
        have hCross : a 0 * b 1 = a 1 * b 0 := by
          have hd : σ * (a 0 * b 1 - a 1 * b 0) = 0 := by
            calc σ * (a 0 * b 1 - a 1 * b 0)
                = det3Vec u₁ u₂ u₃ := by
                    unfold det3Vec
                    rw [hu₂_eq 0, hu₂_eq 1, hu₂_eq 2, hu₃_eq 0, hu₃_eq 1, hu₃_eq 2,
                      hu₁, ha_k, hb_k]
                    ring
              _ = 0 := hDet0
          rcases mul_eq_zero.mp hd with h0 | h0
          · exact absurd h0 hσ_ne
          · linarith
        intro i j
        fin_cases i <;> fin_cases j <;> simp_all [hCross, hCross.symm]
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hAll0 : ∀ i : Fin 3, a i = 0
    · have hu₂₁ : u₂ = u₁ := by
        ext i
        rw [hu₂_eq i, hAll0 i, add_zero]
      refine ⟨u₁, b, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨0, by simp [hu₂₁, vadd_eq_add]⟩
      · refine ⟨1, ?_⟩
        rw [vadd_eq_add, one_smul]
        ext i
        rw [hAddApp, hu₃_eq i]
        ring
    · push_neg at hAll0
      obtain ⟨i₀, hi₀⟩ := hAll0
      let r : ℝ := b i₀ / a i₀
      have hr_eq : r • a = b := by
        ext j
        rw [hSmulApp]
        dsimp only [r]
        calc (b i₀ / a i₀) * a j
            = (a j * b i₀) / a i₀ := by ring
          _ = (a i₀ * b j) / a i₀ := by rw [hProp j i₀]
          _ = b j := mul_div_cancel_left₀ (b j) hi₀
      refine ⟨u₁, a, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · refine ⟨1, ?_⟩
        rw [vadd_eq_add, one_smul]
        ext i
        rw [hAddApp, hu₂_eq i]
        ring
      · refine ⟨r, ?_⟩
        rw [vadd_eq_add, hr_eq]
        ext i
        rw [hAddApp, hu₃_eq i]
        ring

  let orientTri : R3 × R3 × R3 → R3 × R3 × R3 := fun d =>
    if 0 < det3Vec d.1 d.2.1 d.2.2 then d else (d.1, d.2.2, d.2.1)
  let T_dom : R3 × R3 × R3 → Tet3 := fun d =>
    let t := orientTri d
    (0, t.1, t.2.1, t.2.2)
  let T_tgt : R3 × R3 × R3 → Tet3 := fun d =>
    let t := orientTri d
    (0, τ_of t.1 • t.1, τ_of t.2.1 • t.2.1, τ_of t.2.2 • t.2.2)

  have hDetSwap : ∀ a b c : R3, det3Vec a c b = - det3Vec a b c := by
    intro a b c
    unfold det3Vec
    ring

  have hDetScale : ∀ (c₁ c₂ c₃ : ℝ) (u₁ u₂ u₃ : R3),
      det3Vec (c₁ • u₁) (c₂ • u₂) (c₃ • u₃) = c₁ * c₂ * c₃ * det3Vec u₁ u₂ u₃ := by
    intro c₁ c₂ c₃ u₁ u₂ u₃
    unfold det3Vec
    simp only [hSmulApp]
    ring

  have hOrientVerts : ∀ d : R3 × R3 × R3, surfTriVerts (orientTri d) = surfTriVerts d := by
    intro d
    dsimp only [orientTri]
    split_ifs
    · rfl
    · ext z
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

  have hOrientHull : ∀ d : R3 × R3 × R3, surfTriHull (orientTri d) = surfTriHull d := by
    intro d
    unfold surfTriHull
    rw [hOrientVerts d]

  have hOrientEdges : ∀ d : R3 × R3 × R3, surfTriEdges (orientTri d) = surfTriEdges d := by
    intro d
    dsimp only [orientTri]
    split_ifs
    · rfl
    · ext z
      simp only [surfTriEdges, Set.mem_union,
        segment_symm ℝ d.1 d.2.2, segment_symm ℝ d.2.2 d.2.1, segment_symm ℝ d.2.1 d.1]
      tauto

  have hOrientOpen : ∀ d : R3 × R3 × R3, surfTriOpen (orientTri d) = surfTriOpen d := by
    intro d
    unfold surfTriOpen
    rw [hOrientHull d, hOrientEdges d]

  have hOrientDetPos : ∀ d ∈ tris_act,
      0 < det3Vec (orientTri d).1 (orientTri d).2.1 (orientTri d).2.2 := by
    intro d hd
    obtain ⟨k, σ, hσ, hFV⟩ := hFaces d hd
    have h1 := hFV d.1 (by simp [surfTriVerts])
    have h2 := hFV d.2.1 (by simp [surfTriVerts])
    have h3 := hFV d.2.2 (by simp [surfTriVerts])
    have hNe : det3Vec d.1 d.2.1 d.2.2 ≠ 0 :=
      hFaceDetNe d.1 d.2.1 d.2.2 k σ hσ h1.2 h2.2 h3.2 (hConf.2.1 d hd)
    dsimp only [orientTri]
    split_ifs with hPos
    · exact hPos
    · dsimp only
      rw [hDetSwap]
      have hLt : det3Vec d.1 d.2.1 d.2.2 < 0 := lt_of_le_of_ne (not_lt.mp hPos) hNe
      linarith

  have hDetDomPos : ∀ d ∈ tris_act, 0 < tetDet (T_dom d) := by
    intro d hd
    simp only [T_dom, tetDet, sub_zero]
    exact hOrientDetPos d hd

  have hOrientVertProps : ∀ d ∈ tris_act,
      (0 < τ_of (orientTri d).1 ∧ (w_of (orientTri d).1) v = 0 ∧
        L (w_of (orientTri d).1) = τ_of (orientTri d).1 • (orientTri d).1) ∧
      (0 < τ_of (orientTri d).2.1 ∧ (w_of (orientTri d).2.1) v = 0 ∧
        L (w_of (orientTri d).2.1) = τ_of (orientTri d).2.1 • (orientTri d).2.1) ∧
      (0 < τ_of (orientTri d).2.2 ∧ (w_of (orientTri d).2.2) v = 0 ∧
        L (w_of (orientTri d).2.2) = τ_of (orientTri d).2.2 • (orientTri d).2.2) := by
    intro d hd
    have hm1 : (orientTri d).1 ∈ surfTriVerts d := by
      rw [← hOrientVerts d]; simp [surfTriVerts]
    have hm2 : (orientTri d).2.1 ∈ surfTriVerts d := by
      rw [← hOrientVerts d]; simp [surfTriVerts]
    have hm3 : (orientTri d).2.2 ∈ surfTriVerts d := by
      rw [← hOrientVerts d]; simp [surfTriVerts]
    exact ⟨hVertProps d hd _ hm1, hVertProps d hd _ hm2, hVertProps d hd _ hm3⟩

  have hDetTgtPos : ∀ d ∈ tris_act, 0 < tetDet (T_tgt d) := by
    intro d hd
    obtain ⟨⟨hτ₁, _, _⟩, ⟨hτ₂, _, _⟩, ⟨hτ₃, _, _⟩⟩ := hOrientVertProps d hd
    simp only [T_tgt, tetDet, sub_zero, hDetScale]
    exact mul_pos (mul_pos (mul_pos hτ₁ hτ₂) hτ₃) (hOrientDetPos d hd)

  
  have hNorm1Dot0 : ∀ u₁ u₂ u₃ z : R3,
      inner ℝ (tetNormal1 ((0 : R3), u₁, u₂, u₃)) z = det3Vec z u₂ u₃ := by
    intro u₁ u₂ u₃ z
    unfold tetNormal1 crossR3 det3Vec
    simp only [sub_zero, hInnerEq, hMk0, hMk1, hMk2]
    ring

  have hNorm2Dot0 : ∀ u₁ u₂ u₃ z : R3,
      inner ℝ (tetNormal2 ((0 : R3), u₁, u₂, u₃)) z = det3Vec u₁ z u₃ := by
    intro u₁ u₂ u₃ z
    unfold tetNormal2 crossR3 det3Vec
    simp only [sub_zero, hInnerEq, hMk0, hMk1, hMk2]
    ring

  have hNorm3Dot0 : ∀ u₁ u₂ u₃ z : R3,
      inner ℝ (tetNormal3 ((0 : R3), u₁, u₂, u₃)) z = det3Vec u₁ u₂ z := by
    intro u₁ u₂ u₃ z
    unfold tetNormal3 crossR3 det3Vec
    simp only [sub_zero, hInnerEq, hMk0, hMk1, hMk2]
    ring

  have hBaryComb0 : ∀ (u₁ u₂ u₃ : R3), 0 < tetDet ((0 : R3), u₁, u₂, u₃) →
      ∀ (c₁ c₂ c₃ : ℝ),
        let T : Tet3 := ((0 : R3), u₁, u₂, u₃)
        let z : R3 := c₁ • u₁ + c₂ • u₂ + c₃ • u₃
        tetBary1 T z = c₁ ∧ tetBary2 T z = c₂ ∧ tetBary3 T z = c₃ := by
    intro u₁ u₂ u₃ hDT c₁ c₂ c₃
    have hD_ne : det3Vec u₁ u₂ u₃ ≠ 0 := by
      simpa only [tetDet, sub_zero] using ne_of_gt hDT
    refine ⟨?_, ?_, ?_⟩
    · unfold tetBary1 tetDet
      simp only [sub_zero, hNorm1Dot0]
      have hNum : det3Vec (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) u₂ u₃ = c₁ * det3Vec u₁ u₂ u₃ := by
        unfold det3Vec
        simp only [hAddApp, hSmulApp]
        ring
      rw [hNum]
      exact mul_div_cancel_right₀ c₁ hD_ne
    · unfold tetBary2 tetDet
      simp only [sub_zero, hNorm2Dot0]
      have hNum : det3Vec u₁ (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) u₃ = c₂ * det3Vec u₁ u₂ u₃ := by
        unfold det3Vec
        simp only [hAddApp, hSmulApp]
        ring
      rw [hNum]
      exact mul_div_cancel_right₀ c₂ hD_ne
    · unfold tetBary3 tetDet
      simp only [sub_zero, hNorm3Dot0]
      have hNum : det3Vec u₁ u₂ (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) = c₃ * det3Vec u₁ u₂ u₃ := by
        unfold det3Vec
        simp only [hAddApp, hSmulApp]
        ring
      rw [hNum]
      exact mul_div_cancel_right₀ c₃ hD_ne

  have hCramerVec0 : ∀ (u₁ u₂ u₃ : R3), 0 < tetDet ((0 : R3), u₁, u₂, u₃) →
      ∀ z : R3,
        let T : Tet3 := ((0 : R3), u₁, u₂, u₃)
        tetBary1 T z • u₁ + tetBary2 T z • u₂ + tetBary3 T z • u₃ = z := by
    intro u₁ u₂ u₃ hDT z
    have hD_ne : det3Vec u₁ u₂ u₃ ≠ 0 := by
      simpa only [tetDet, sub_zero] using ne_of_gt hDT
    ext i
    simp only [hAddApp, hSmulApp]
    unfold tetBary1 tetBary2 tetBary3 tetDet
    simp only [sub_zero, hNorm1Dot0, hNorm2Dot0, hNorm3Dot0]
    have hPoly : det3Vec z u₂ u₃ * u₁ i + det3Vec u₁ z u₃ * u₂ i + det3Vec u₁ u₂ z * u₃ i =
        z i * det3Vec u₁ u₂ u₃ := by
      fin_cases i
      · change det3Vec z u₂ u₃ * u₁ 0 + det3Vec u₁ z u₃ * u₂ 0 + det3Vec u₁ u₂ z * u₃ 0 =
          z 0 * det3Vec u₁ u₂ u₃
        unfold det3Vec; ring
      · change det3Vec z u₂ u₃ * u₁ 1 + det3Vec u₁ z u₃ * u₂ 1 + det3Vec u₁ u₂ z * u₃ 1 =
          z 1 * det3Vec u₁ u₂ u₃
        unfold det3Vec; ring
      · change det3Vec z u₂ u₃ * u₁ 2 + det3Vec u₁ z u₃ * u₂ 2 + det3Vec u₁ u₂ z * u₃ 2 =
          z 2 * det3Vec u₁ u₂ u₃
        unfold det3Vec; ring
    calc (det3Vec z u₂ u₃ / det3Vec u₁ u₂ u₃) * u₁ i +
          (det3Vec u₁ z u₃ / det3Vec u₁ u₂ u₃) * u₂ i +
          (det3Vec u₁ u₂ z / det3Vec u₁ u₂ u₃) * u₃ i
        = (det3Vec z u₂ u₃ * u₁ i + det3Vec u₁ z u₃ * u₂ i + det3Vec u₁ u₂ z * u₃ i) /
            det3Vec u₁ u₂ u₃ := by ring
      _ = (z i * det3Vec u₁ u₂ u₃) / det3Vec u₁ u₂ u₃ := by rw [hPoly]
      _ = z i := mul_div_cancel_right₀ (z i) hD_ne

  have hTetCellBary : ∀ (T : Tet3), 0 < tetDet T → ∀ z : R3,
      z ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary1 T z ∧ 0 ≤ tetBary2 T z ∧ 0 ≤ tetBary3 T z ∧
          tetBary1 T z + tetBary2 T z + tetBary3 T z ≤ 1 := by
    intro T hDT z
    simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_setOf_eq]
    have hNegIff : ∀ n_vec : R3,
        inner ℝ (-n_vec) z ≤ inner ℝ (-n_vec) T.1 ↔
          0 ≤ inner ℝ n_vec (z - T.1) / tetDet T := by
      intro n_vec
      rw [inner_neg_left, inner_neg_left, le_div_iff₀ hDT, zero_mul, inner_sub_right]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have hSumIff : inner ℝ (tetNormal0 T) z ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔
        tetBary1 T z + tetBary2 T z + tetBary3 T z ≤ 1 := by
      unfold tetBary1 tetBary2 tetBary3
      rw [← add_div, ← add_div, div_le_iff₀ hDT, one_mul]
      have h0_eq : inner ℝ (tetNormal1 T) (z - T.1) + inner ℝ (tetNormal2 T) (z - T.1) +
            inner ℝ (tetNormal3 T) (z - T.1) =
          inner ℝ (tetNormal0 T) z - inner ℝ (tetNormal0 T) T.1 := by
        rw [← inner_sub_right]
        unfold tetNormal0
        simp only [inner_add_left]
      rw [h0_eq]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    unfold tetBary1 tetBary2 tetBary3
    rw [hNegIff (tetNormal1 T), hNegIff (tetNormal2 T), hNegIff (tetNormal3 T)]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => hSumIff

  have hZeroInTet0 : ∀ (u₁ u₂ u₃ : R3), 0 < tetDet ((0 : R3), u₁, u₂, u₃) →
      let T : Tet3 := ((0 : R3), u₁, u₂, u₃)
      (0 : R3) ∈ polyCellSet (tetCell T) ∧
      u₁ ∈ polyCellSet (tetCell T) ∧
      u₂ ∈ polyCellSet (tetCell T) ∧
      u₃ ∈ polyCellSet (tetCell T) := by
    intro u₁ u₂ u₃ hDT
    let T : Tet3 := ((0 : R3), u₁, u₂, u₃)
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨b1, b2, b3⟩ := hBaryComb0 u₁ u₂ u₃ hDT 0 0 0
      have hz : (0 : ℝ) • u₁ + (0 : ℝ) • u₂ + (0 : ℝ) • u₃ = 0 := by simp
      rw [hz] at b1 b2 b3
      rw [hTetCellBary T hDT]
      rw [b1, b2, b3]; norm_num
    · obtain ⟨b1, b2, b3⟩ := hBaryComb0 u₁ u₂ u₃ hDT 1 0 0
      have hz : (1 : ℝ) • u₁ + (0 : ℝ) • u₂ + (0 : ℝ) • u₃ = u₁ := by simp
      rw [hz] at b1 b2 b3
      rw [hTetCellBary T hDT]
      rw [b1, b2, b3]; norm_num
    · obtain ⟨b1, b2, b3⟩ := hBaryComb0 u₁ u₂ u₃ hDT 0 1 0
      have hz : (0 : ℝ) • u₁ + (1 : ℝ) • u₂ + (0 : ℝ) • u₃ = u₂ := by simp
      rw [hz] at b1 b2 b3
      rw [hTetCellBary T hDT]
      rw [b1, b2, b3]; norm_num
    · obtain ⟨b1, b2, b3⟩ := hBaryComb0 u₁ u₂ u₃ hDT 0 0 1
      have hz : (0 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 : ℝ) • u₃ = u₃ := by simp
      rw [hz] at b1 b2 b3
      rw [hTetCellBary T hDT]
      rw [b1, b2, b3]; norm_num

  have hConv3 : ∀ {C : Set R3}, Convex ℝ C → ∀ {u₁ u₂ u₃ : R3},
      u₁ ∈ C → u₂ ∈ C → u₃ ∈ C →
      ∀ {μ₁ μ₂ μ₃ : ℝ}, 0 ≤ μ₁ → 0 ≤ μ₂ → 0 ≤ μ₃ → μ₁ + μ₂ + μ₃ = 1 →
        μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ ∈ C := by
    intro C hConv u₁ u₂ u₃ hu₁ hu₂ hu₃ μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃ hsum
    by_cases h12 : μ₁ + μ₂ = 0
    · have h1_0 : μ₁ = 0 := le_antisymm (by linarith) hμ₁
      have h2_0 : μ₂ = 0 := le_antisymm (by linarith) hμ₂
      have h3_1 : μ₃ = 1 := by linarith
      simpa [h1_0, h2_0, h3_1] using hu₃
    · have hs_pos : 0 < μ₁ + μ₂ := lt_of_le_of_ne (add_nonneg hμ₁ hμ₂) (Ne.symm h12)
      let s : ℝ := μ₁ + μ₂
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hm12 : (μ₁ / s) • u₁ + (μ₂ / s) • u₂ ∈ C := by
        refine hConv hu₁ hu₂ (div_nonneg hμ₁ (le_of_lt hs_pos))
          (div_nonneg hμ₂ (le_of_lt hs_pos)) ?_
        dsimp only [s]
        rw [← add_div, div_self hs_ne]
      have hEq : s • ((μ₁ / s) • u₁ + (μ₂ / s) • u₂) + μ₃ • u₃ =
          μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
      rw [← hEq]
      exact hConv hm12 hu₃ (le_of_lt hs_pos) hμ₃ (by dsimp [s]; linarith)

  have hConeCubeNorm : ∀ d ∈ tris_act, ∀ l₁ l₂ l₃ : ℝ,
      0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ l₃ →
      let t := orientTri d
      bdryCubeNorm (l₁ • t.1 + l₂ • t.2.1 + l₃ • t.2.2) = l₁ + l₂ + l₃ := by
    intro d hd l₁ l₂ l₃ hl₁ hl₂ hl₃
    let t := orientTri d
    obtain ⟨k, σ, hσ, hFV⟩ := hFaces d hd
    have hq₁ := hFV t.1 (by rw [← hOrientVerts d]; simp [t, surfTriVerts])
    have hq₂ := hFV t.2.1 (by rw [← hOrientVerts d]; simp [t, surfTriVerts])
    have hq₃ := hFV t.2.2 (by rw [← hOrientVerts d]; simp [t, surfTriVerts])
    apply le_antisymm
    · rw [hNorm_le_iff]
      intro i
      simp only [hAddApp, hSmulApp]
      have hb₁ : |t.1 i| ≤ 1 := hq₁.1 i
      have hb₂ : |t.2.1 i| ≤ 1 := hq₂.1 i
      have hb₃ : |t.2.2 i| ≤ 1 := hq₃.1 i
      calc |l₁ * t.1 i + l₂ * t.2.1 i + l₃ * t.2.2 i|
          ≤ |l₁ * t.1 i + l₂ * t.2.1 i| + |l₃ * t.2.2 i| := abs_add_le _ _
        _ ≤ |l₁ * t.1 i| + |l₂ * t.2.1 i| + |l₃ * t.2.2 i| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = l₁ * |t.1 i| + l₂ * |t.2.1 i| + l₃ * |t.2.2 i| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hl₁, abs_of_nonneg hl₂, abs_of_nonneg hl₃]
        _ ≤ l₁ * 1 + l₂ * 1 + l₃ * 1 :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb₁ hl₁)
              (mul_le_mul_of_nonneg_left hb₂ hl₂)) (mul_le_mul_of_nonneg_left hb₃ hl₃)
        _ = l₁ + l₂ + l₃ := by ring
    · have hk_val : (l₁ • t.1 + l₂ • t.2.1 + l₃ • t.2.2) k = (l₁ + l₂ + l₃) * σ := by
        simp only [hAddApp, hSmulApp, hq₁.2, hq₂.2, hq₃.2]
        ring
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hlsum_nonneg : 0 ≤ l₁ + l₂ + l₃ := by linarith
      calc l₁ + l₂ + l₃
          = |(l₁ + l₂ + l₃) * σ| := by rw [abs_mul, abs_of_nonneg hlsum_nonneg, hσ_abs, mul_one]
        _ = |(l₁ • t.1 + l₂ • t.2.1 + l₃ • t.2.2) k| := by rw [hk_val]
        _ ≤ bdryCubeNorm (l₁ • t.1 + l₂ • t.2.1 + l₃ • t.2.2) := hCoord_le_norm _ k

  
  have hScaledCone : ∀ d ∈ tris_act, ∀ c₁ c₂ c₃ : ℝ,
      0 < c₁ → 0 < c₂ → 0 < c₃ →
      let t := orientTri d
      let T_c : Tet3 := ((0 : R3), c₁ • t.1, c₂ • t.2.1, c₃ • t.2.2)
      0 < tetDet T_c ∧
      (interior (polyCellSet (tetCell T_c))).Nonempty ∧
      (∀ z ∈ interior (polyCellSet (tetCell T_c)), (bdryCubeNorm z)⁻¹ • z ∈ surfTriOpen d) ∧
      (∀ z ∈ polyCellSet (tetCell T_c), z ≠ 0 → (bdryCubeNorm z)⁻¹ • z ∈ surfTriHull d) := by
    intro d hd c₁ c₂ c₃ hc₁ hc₂ hc₃
    let t := orientTri d
    let T_c : Tet3 := ((0 : R3), c₁ • t.1, c₂ • t.2.1, c₃ • t.2.2)
    have hDT_c : 0 < tetDet T_c := by
      simp only [T_c, tetDet, sub_zero, hDetScale]
      exact mul_pos (mul_pos (mul_pos hc₁ hc₂) hc₃) (hOrientDetPos d hd)
    have hContB1 : Continuous (tetBary1 T_c) := by
      unfold tetBary1
      exact ((hContInner (tetNormal1 T_c)).comp (continuous_id.sub continuous_const)).div_const _
    have hContB2 : Continuous (tetBary2 T_c) := by
      unfold tetBary2
      exact ((hContInner (tetNormal2 T_c)).comp (continuous_id.sub continuous_const)).div_const _
    have hContB3 : Continuous (tetBary3 T_c) := by
      unfold tetBary3
      exact ((hContInner (tetNormal3 T_c)).comp (continuous_id.sub continuous_const)).div_const _
    have hIntNe : (interior (polyCellSet (tetCell T_c))).Nonempty := by
      let U_c : Set R3 :=
        ({z : R3 | 0 < tetBary1 T_c z} ∩ {z : R3 | 0 < tetBary2 T_c z}) ∩
        ({z : R3 | 0 < tetBary3 T_c z} ∩
          {z : R3 | tetBary1 T_c z + tetBary2 T_c z + tetBary3 T_c z < 1})
      have hOpenU : IsOpen U_c :=
        ((isOpen_lt continuous_const hContB1).inter (isOpen_lt continuous_const hContB2)).inter
          ((isOpen_lt continuous_const hContB3).inter
            (isOpen_lt ((hContB1.add hContB2).add hContB3) continuous_const))
      have hSubU : U_c ⊆ polyCellSet (tetCell T_c) := by
        rintro z ⟨⟨h1, h2⟩, ⟨h3, hsum⟩⟩
        rw [hTetCellBary T_c hDT_c]
        exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt hsum⟩
      let z_c : R3 :=
        (1 / 4 : ℝ) • (c₁ • t.1) + (1 / 4 : ℝ) • (c₂ • t.2.1) + (1 / 4 : ℝ) • (c₃ • t.2.2)
      obtain ⟨hb1, hb2, hb3⟩ := hBaryComb0 (c₁ • t.1) (c₂ • t.2.1) (c₃ • t.2.2) hDT_c
        (1 / 4) (1 / 4) (1 / 4)
      have hzc_U : z_c ∈ U_c := by
        dsimp only [U_c, Set.mem_inter_iff, Set.mem_setOf_eq]
        change (0 < tetBary1 T_c z_c ∧ 0 < tetBary2 T_c z_c) ∧
          (0 < tetBary3 T_c z_c ∧ tetBary1 T_c z_c + tetBary2 T_c z_c + tetBary3 T_c z_c < 1)
        rw [hb1, hb2, hb3]
        norm_num
      exact ⟨z_c, interior_maximal hSubU hOpenU hzc_U⟩
    have hv1_hull : t.1 ∈ surfTriHull t :=
      subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts])
    have hv2_hull : t.2.1 ∈ surfTriHull t :=
      subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts])
    have hv3_hull : t.2.2 ∈ surfTriHull t :=
      subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts])
    have hConvHull : Convex ℝ (surfTriHull t) := convex_convexHull ℝ (surfTriVerts t)
    refine ⟨hDT_c, hIntNe, ?_, ?_⟩
    · intro z hz_int
      let b₁ : ℝ := tetBary1 T_c z
      let b₂ : ℝ := tetBary2 T_c z
      let b₃ : ℝ := tetBary3 T_c z
      have hz_eq : b₁ • (c₁ • t.1) + b₂ • (c₂ • t.2.1) + b₃ • (c₃ • t.2.2) = z :=
        hCramerVec0 (c₁ • t.1) (c₂ • t.2.1) (c₃ • t.2.2) hDT_c z
      let w_sum : R3 := (c₁ • t.1) + (c₂ • t.2.1) + (c₃ • t.2.2)
      let g : ℝ → R3 := fun s => z + s • w_sum
      have hg_cont : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
      have hg0 : g 0 ∈ interior (polyCellSet (tetCell T_c)) := by simpa [g] using hz_int
      obtain ⟨ε, hε, hBall⟩ :=
        Metric.mem_nhds_iff.mp (hg_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hg0))
      let δ : ℝ := ε / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hInBall : -δ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
        dsimp [δ]; linarith
      have hg_cell : g (-δ) ∈ polyCellSet (tetCell T_c) := interior_subset (hBall hInBall)
      have hg_comb : g (-δ) =
          (b₁ - δ) • (c₁ • t.1) + (b₂ - δ) • (c₂ • t.2.1) + (b₃ - δ) • (c₃ • t.2.2) := by
        dsimp only [g, w_sum]
        rw [← hz_eq]
        ext i
        simp only [hAddApp, hSmulApp]
        ring
      obtain ⟨hb1_δ, hb2_δ, hb3_δ⟩ := hBaryComb0 (c₁ • t.1) (c₂ • t.2.1) (c₃ • t.2.2) hDT_c
        (b₁ - δ) (b₂ - δ) (b₃ - δ)
      obtain ⟨hle1, hle2, hle3, _⟩ := (hTetCellBary T_c hDT_c (g (-δ))).mp hg_cell
      rw [hg_comb] at hle1 hle2 hle3
      have hb₁_pos : 0 < b₁ := by linarith [hb1_δ ▸ hle1]
      have hb₂_pos : 0 < b₂ := by linarith [hb2_δ ▸ hle2]
      have hb₃_pos : 0 < b₃ := by linarith [hb3_δ ▸ hle3]
      let a₁ : ℝ := b₁ * c₁
      let a₂ : ℝ := b₂ * c₂
      let a₃ : ℝ := b₃ * c₃
      have ha₁_pos : 0 < a₁ := mul_pos hb₁_pos hc₁
      have ha₂_pos : 0 < a₂ := mul_pos hb₂_pos hc₂
      have ha₃_pos : 0 < a₃ := mul_pos hb₃_pos hc₃
      have hz_a : z = a₁ • t.1 + a₂ • t.2.1 + a₃ • t.2.2 := by
        rw [← hz_eq, smul_smul, smul_smul, smul_smul]
      have hR_eq : bdryCubeNorm z = a₁ + a₂ + a₃ := by
        rw [hz_a]
        exact hConeCubeNorm d hd a₁ a₂ a₃ (le_of_lt ha₁_pos) (le_of_lt ha₂_pos) (le_of_lt ha₃_pos)
      let R : ℝ := bdryCubeNorm z
      have hR_pos : 0 < R := by dsimp [R]; linarith
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      let μ₁ : ℝ := R⁻¹ * a₁
      let μ₂ : ℝ := R⁻¹ * a₂
      let μ₃ : ℝ := R⁻¹ * a₃
      have hμ₁_pos : 0 < μ₁ := mul_pos (inv_pos.mpr hR_pos) ha₁_pos
      have hμ₂_pos : 0 < μ₂ := mul_pos (inv_pos.mpr hR_pos) ha₂_pos
      have hμ₃_pos : 0 < μ₃ := mul_pos (inv_pos.mpr hR_pos) ha₃_pos
      have hμ_sum : μ₁ + μ₂ + μ₃ = 1 := by
        dsimp only [μ₁, μ₂, μ₃]
        calc R⁻¹ * a₁ + R⁻¹ * a₂ + R⁻¹ * a₃ = R⁻¹ * (a₁ + a₂ + a₃) := by ring
          _ = R⁻¹ * R := by rw [← hR_eq]
          _ = 1 := inv_mul_cancel₀ hR_ne
      let u : R3 := R⁻¹ • z
      have hu_eq : u = μ₁ • t.1 + μ₂ • t.2.1 + μ₃ • t.2.2 := by
        dsimp only [u, μ₁, μ₂, μ₃]
        rw [hz_a, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      have hu_hull : u ∈ surfTriHull t := by
        rw [hu_eq]
        exact hConv3 hConvHull hv1_hull hv2_hull hv3_hull
          (le_of_lt hμ₁_pos) (le_of_lt hμ₂_pos) (le_of_lt hμ₃_pos) hμ_sum
      have hDT_dom : 0 < tetDet (T_dom d) := hDetDomPos d hd
      obtain ⟨hu_b1, hu_b2, hu_b3⟩ := hBaryComb0 t.1 t.2.1 t.2.2 hDT_dom μ₁ μ₂ μ₃
      rw [← hu_eq] at hu_b1 hu_b2 hu_b3
      have hu_not_edges : u ∉ surfTriEdges t := by
        rintro ((⟨α, β, _, _, _, hseg⟩ | ⟨α, β, _, _, _, hseg⟩) | ⟨α, β, _, _, _, hseg⟩)
        · have hseg3 : α • t.1 + β • t.2.1 + (0 : ℝ) • t.2.2 = u := by simpa using hseg
          have hb0 := (hBaryComb0 t.1 t.2.1 t.2.2 hDT_dom α β 0).2.2
          change tetBary3 (T_dom d) (α • t.1 + β • t.2.1 + (0 : ℝ) • t.2.2) = 0 at hb0
          rw [hseg3, hu_b3] at hb0
          linarith
        · have hseg1 : (0 : ℝ) • t.1 + α • t.2.1 + β • t.2.2 = u := by simpa using hseg
          have hb0 := (hBaryComb0 t.1 t.2.1 t.2.2 hDT_dom 0 α β).1
          change tetBary1 (T_dom d) ((0 : ℝ) • t.1 + α • t.2.1 + β • t.2.2) = 0 at hb0
          rw [hseg1, hu_b1] at hb0
          linarith
        · have hseg2 : β • t.1 + (0 : ℝ) • t.2.1 + α • t.2.2 = u := by
            rw [← hseg]; simp only [zero_smul, add_zero]; abel
          have hb0 := (hBaryComb0 t.1 t.2.1 t.2.2 hDT_dom β 0 α).2.1
          change tetBary2 (T_dom d) (β • t.1 + (0 : ℝ) • t.2.1 + α • t.2.2) = 0 at hb0
          rw [hseg2, hu_b2] at hb0
          linarith
      rw [← hOrientOpen d]
      exact ⟨hu_hull, hu_not_edges⟩
    · intro z hz_cell hz0
      obtain ⟨hb₁, hb₂, hb₃, _⟩ := (hTetCellBary T_c hDT_c z).mp hz_cell
      have hz_eq : tetBary1 T_c z • (c₁ • t.1) + tetBary2 T_c z • (c₂ • t.2.1) +
          tetBary3 T_c z • (c₃ • t.2.2) = z :=
        hCramerVec0 (c₁ • t.1) (c₂ • t.2.1) (c₃ • t.2.2) hDT_c z
      let a₁ : ℝ := tetBary1 T_c z * c₁
      let a₂ : ℝ := tetBary2 T_c z * c₂
      let a₃ : ℝ := tetBary3 T_c z * c₃
      have ha₁ : 0 ≤ a₁ := mul_nonneg hb₁ (le_of_lt hc₁)
      have ha₂ : 0 ≤ a₂ := mul_nonneg hb₂ (le_of_lt hc₂)
      have ha₃ : 0 ≤ a₃ := mul_nonneg hb₃ (le_of_lt hc₃)
      have hz_a : z = a₁ • t.1 + a₂ • t.2.1 + a₃ • t.2.2 := by
        rw [← hz_eq, smul_smul, smul_smul, smul_smul]
      have hR_eq : bdryCubeNorm z = a₁ + a₂ + a₃ := by
        rw [hz_a]
        exact hConeCubeNorm d hd a₁ a₂ a₃ ha₁ ha₂ ha₃
      let R : ℝ := bdryCubeNorm z
      have hR_pos : 0 < R := hNorm_pos_of_ne z hz0
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      have hu_eq : R⁻¹ • z = (R⁻¹ * a₁) • t.1 + (R⁻¹ * a₂) • t.2.1 + (R⁻¹ * a₃) • t.2.2 := by
        rw [hz_a, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      rw [← hOrientHull d]
      change R⁻¹ • z ∈ surfTriHull t
      rw [hu_eq]
      refine hConv3 hConvHull hv1_hull hv2_hull hv3_hull
        (mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos)) ha₁)
        (mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos)) ha₂)
        (mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos)) ha₃) ?_
      calc R⁻¹ * a₁ + R⁻¹ * a₂ + R⁻¹ * a₃ = R⁻¹ * (a₁ + a₂ + a₃) := by ring
        _ = R⁻¹ * R := by rw [← hR_eq]
        _ = 1 := inv_mul_cancel₀ hR_ne

  have hPairDisjOpen : ∀ (i j : ℕ) (hi : i < tris_act.length) (hj : j < tris_act.length),
      i ≠ j → Disjoint (surfTriOpen (tris_act[i]'hi)) (surfTriOpen (tris_act[j]'hj)) := by
    intro i j hi hj hij
    have hPW := List.pairwise_iff_getElem.mp hConf.2.2.1
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hPW i j hi hj hlt
    · exact (hPW j i hj hi hgt).symm

  have hTdomScaled : ∀ d : R3 × R3 × R3,
      ((0 : R3), (1 : ℝ) • (orientTri d).1, (1 : ℝ) • (orientTri d).2.1,
        (1 : ℝ) • (orientTri d).2.2) = T_dom d := by
    intro d
    simp only [T_dom, one_smul]

  let cells_dom : List PolyCell3 := tris_act.map (fun d => tetCell (T_dom d))
  have hPart_dom : IsPolyCellPartition X_dom cells_dom := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
      have hsc := (hScaledCone d hd 1 1 1 zero_lt_one zero_lt_one zero_lt_one).2.1
      rwa [hTdomScaled d] at hsc
    · intro i j hij
      have hi : i.val < tris_act.length := by simpa only [cells_dom, List.length_map] using i.isLt
      have hj : j.val < tris_act.length := by simpa only [cells_dom, List.length_map] using j.isLt
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      change Disjoint (interior (polyCellSet ((tris_act.map (fun d => tetCell (T_dom d)))[i.val]'i.isLt)))
        (interior (polyCellSet ((tris_act.map (fun d => tetCell (T_dom d)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      rw [Set.disjoint_left]
      intro z hzi hzj
      have hsc_i := (hScaledCone (tris_act[i.val]'hi) (List.getElem_mem hi)
        1 1 1 zero_lt_one zero_lt_one zero_lt_one).2.2.1
      have hsc_j := (hScaledCone (tris_act[j.val]'hj) (List.getElem_mem hj)
        1 1 1 zero_lt_one zero_lt_one zero_lt_one).2.2.1
      rw [hTdomScaled] at hsc_i hsc_j
      exact Set.disjoint_left.mp (hPairDisjOpen i.val j.val hi hj hij_val)
        (hsc_i z hzi) (hsc_j z hzj)
    · rw [hX_dom]
      ext x
      simp only [cells_dom, List.mem_map, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx_cube, hx_ray⟩
        by_cases hx0 : x = 0
        · subst hx0
          obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil tris_act hConf.1
          exact ⟨tetCell (T_dom d₀), ⟨d₀, hd₀, rfl⟩,
            (hZeroInTet0 (orientTri d₀).1 (orientTri d₀).2.1 (orientTri d₀).2.2
              (hDetDomPos d₀ hd₀)).1⟩
        · rcases hx_ray with rfl | hu_carr
          · exact absurd rfl hx0
          · simp only [surfCarrier, Set.mem_iUnion, exists_prop] at hu_carr
            obtain ⟨d, hd, hu_hull⟩ := hu_carr
            let r : ℝ := bdryCubeNorm x
            have hr_pos : 0 < r := hNorm_pos_of_ne x hx0
            have hr_ne : r ≠ 0 := ne_of_gt hr_pos
            have hr_le1 : r ≤ 1 := (hNorm_le_iff x 1).mpr hx_cube
            obtain ⟨hz0_in, hq1_in, hq2_in, hq3_in⟩ :=
              hZeroInTet0 (orientTri d).1 (orientTri d).2.1 (orientTri d).2.2 (hDetDomPos d hd)
            have hVertsSub : surfTriVerts (orientTri d) ⊆ polyCellSet (tetCell (T_dom d)) := by
              intro q hq
              simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
              rcases hq with rfl | rfl | rfl
              · exact hq1_in
              · exact hq2_in
              · exact hq3_in
            rw [← hOrientHull d] at hu_hull
            have hu_in : r⁻¹ • x ∈ polyCellSet (tetCell (T_dom d)) :=
              convexHull_min hVertsSub (hConvCell (tetCell (T_dom d))) hu_hull
            have hx_comb : (1 - r) • (0 : R3) + r • (r⁻¹ • x) = x := by
              rw [smul_zero, zero_add, smul_inv_smul₀ hr_ne]
            refine ⟨tetCell (T_dom d), ⟨d, hd, rfl⟩, ?_⟩
            rw [← hx_comb]
            exact hConvCell (tetCell (T_dom d)) hz0_in hu_in
              (by linarith) (le_of_lt hr_pos) (by ring)
      · rintro ⟨_, ⟨d, hd, rfl⟩, hx_cell⟩
        obtain ⟨hb₁, hb₂, hb₃, hbsum⟩ := (hTetCellBary (T_dom d) (hDetDomPos d hd) x).mp hx_cell
        have hx_eq : tetBary1 (T_dom d) x • (orientTri d).1 +
            tetBary2 (T_dom d) x • (orientTri d).2.1 +
            tetBary3 (T_dom d) x • (orientTri d).2.2 = x :=
          hCramerVec0 (orientTri d).1 (orientTri d).2.1 (orientTri d).2.2 (hDetDomPos d hd) x
        have hNorm_x : bdryCubeNorm x =
            tetBary1 (T_dom d) x + tetBary2 (T_dom d) x + tetBary3 (T_dom d) x := by
          calc bdryCubeNorm x
              = bdryCubeNorm (tetBary1 (T_dom d) x • (orientTri d).1 +
                  tetBary2 (T_dom d) x • (orientTri d).2.1 +
                  tetBary3 (T_dom d) x • (orientTri d).2.2) := by rw [hx_eq]
            _ = tetBary1 (T_dom d) x + tetBary2 (T_dom d) x + tetBary3 (T_dom d) x :=
                  hConeCubeNorm d hd _ _ _ hb₁ hb₂ hb₃
        have hx_cube : x ∈ closedCube3 1 :=
          (hNorm_le_iff x 1).mp (hNorm_x.symm ▸ hbsum)
        refine ⟨hx_cube, ?_⟩
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          have hsc := (hScaledCone d hd 1 1 1 zero_lt_one zero_lt_one zero_lt_one).2.2.2
          rw [hTdomScaled d] at hsc
          have hu_hull : (bdryCubeNorm x)⁻¹ • x ∈ surfTriHull d := hsc x hx_cell hx0
          simp only [surfCarrier, Set.mem_iUnion, exists_prop]
          exact ⟨d, hd, hu_hull⟩

  let cells_tgt : List PolyCell3 := tris_act.map (fun d => tetCell (T_tgt d))
  have hPart_tgt : IsPolyCellPartition Y_cone cells_tgt := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
      obtain ⟨⟨hτ₁, _, _⟩, ⟨hτ₂, _, _⟩, ⟨hτ₃, _, _⟩⟩ := hOrientVertProps d hd
      exact (hScaledCone d hd _ _ _ hτ₁ hτ₂ hτ₃).2.1
    · intro i j hij
      have hi : i.val < tris_act.length := by simpa only [cells_tgt, List.length_map] using i.isLt
      have hj : j.val < tris_act.length := by simpa only [cells_tgt, List.length_map] using j.isLt
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      change Disjoint (interior (polyCellSet ((tris_act.map (fun d => tetCell (T_tgt d)))[i.val]'i.isLt)))
        (interior (polyCellSet ((tris_act.map (fun d => tetCell (T_tgt d)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      rw [Set.disjoint_left]
      intro z hzi hzj
      obtain ⟨⟨hτi1, _, _⟩, ⟨hτi2, _, _⟩, ⟨hτi3, _, _⟩⟩ :=
        hOrientVertProps (tris_act[i.val]'hi) (List.getElem_mem hi)
      obtain ⟨⟨hτj1, _, _⟩, ⟨hτj2, _, _⟩, ⟨hτj3, _, _⟩⟩ :=
        hOrientVertProps (tris_act[j.val]'hj) (List.getElem_mem hj)
      have hsc_i := (hScaledCone (tris_act[i.val]'hi) (List.getElem_mem hi)
        _ _ _ hτi1 hτi2 hτi3).2.2.1 z hzi
      have hsc_j := (hScaledCone (tris_act[j.val]'hj) (List.getElem_mem hj)
        _ _ _ hτj1 hτj2 hτj3).2.2.1 z hzj
      exact Set.disjoint_left.mp (hPairDisjOpen i.val j.val hi hj hij_val) hsc_i hsc_j
    · ext y
      simp only [Y_cone, cells_tgt, List.mem_map, Set.mem_setOf_eq]
      constructor
      · rintro ⟨d, hd, b₁, b₂, b₃, hb₁, hb₂, hb₃, hbsum, rfl⟩
        refine ⟨tetCell (T_tgt d), ⟨d, hd, rfl⟩, ?_⟩
        have hDT_t : 0 < tetDet (T_tgt d) := hDetTgtPos d hd
        rw [hTetCellBary (T_tgt d) hDT_t]
        by_cases hPos : 0 < det3Vec d.1 d.2.1 d.2.2
        · have hOri : orientTri d = d := if_pos hPos
          obtain ⟨e1, e2, e3⟩ := hBaryComb0 (τ_of (orientTri d).1 • (orientTri d).1)
            (τ_of (orientTri d).2.1 • (orientTri d).2.1)
            (τ_of (orientTri d).2.2 • (orientTri d).2.2) hDT_t b₁ b₂ b₃
          change tetBary1 (T_tgt d) _ = b₁ at e1
          change tetBary2 (T_tgt d) _ = b₂ at e2
          change tetBary3 (T_tgt d) _ = b₃ at e3
          simp only [hOri] at e1 e2 e3
          rw [e1, e2, e3]
          exact ⟨hb₁, hb₂, hb₃, hbsum⟩
        · have hOri : orientTri d = (d.1, d.2.2, d.2.1) := if_neg hPos
          obtain ⟨e1, e2, e3⟩ := hBaryComb0 (τ_of (orientTri d).1 • (orientTri d).1)
            (τ_of (orientTri d).2.1 • (orientTri d).2.1)
            (τ_of (orientTri d).2.2 • (orientTri d).2.2) hDT_t b₁ b₃ b₂
          change tetBary1 (T_tgt d) _ = b₁ at e1
          change tetBary2 (T_tgt d) _ = b₃ at e2
          change tetBary3 (T_tgt d) _ = b₂ at e3
          simp only [hOri] at e1 e2 e3
          have hSwap : b₁ • (τ_of d.1 • d.1) + b₂ • (τ_of d.2.1 • d.2.1) +
              b₃ • (τ_of d.2.2 • d.2.2) =
            b₁ • (τ_of d.1 • d.1) + b₃ • (τ_of d.2.2 • d.2.2) +
              b₂ • (τ_of d.2.1 • d.2.1) := by abel
          rw [hSwap, e1, e2, e3]
          exact ⟨hb₁, hb₃, hb₂, by linarith⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, hy_cell⟩
        have hDT_t : 0 < tetDet (T_tgt d) := hDetTgtPos d hd
        obtain ⟨hβ₁, hβ₂, hβ₃, hβsum⟩ := (hTetCellBary (T_tgt d) hDT_t y).mp hy_cell
        let β₁ : ℝ := tetBary1 (T_tgt d) y
        let β₂ : ℝ := tetBary2 (T_tgt d) y
        let β₃ : ℝ := tetBary3 (T_tgt d) y
        have hy_eq : β₁ • (τ_of (orientTri d).1 • (orientTri d).1) +
            β₂ • (τ_of (orientTri d).2.1 • (orientTri d).2.1) +
            β₃ • (τ_of (orientTri d).2.2 • (orientTri d).2.2) = y :=
          hCramerVec0 _ _ _ hDT_t y
        by_cases hPos : 0 < det3Vec d.1 d.2.1 d.2.2
        · have hOri : orientTri d = d := if_pos hPos
          simp only [hOri] at hy_eq
          exact ⟨d, hd, β₁, β₂, β₃, hβ₁, hβ₂, hβ₃, hβsum, hy_eq.symm⟩
        · have hOri : orientTri d = (d.1, d.2.2, d.2.1) := if_neg hPos
          simp only [hOri] at hy_eq
          refine ⟨d, hd, β₁, β₃, β₂, hβ₁, hβ₃, hβ₂, by linarith, ?_⟩
          rw [← hy_eq]
          abel

  
  let lin_ψ : (R3 × R3 × R3) → (R3 →ₗ[ℝ] (Fin n → ℝ)) := fun d =>
    let t := orientTri d
    let T := T_dom d
    { toFun := fun x =>
        (inner ℝ (tetNormal1 T) x / tetDet T) • (w_of t.1 - Pi.single v 1) +
        (inner ℝ (tetNormal2 T) x / tetDet T) • (w_of t.2.1 - Pi.single v 1) +
        (inner ℝ (tetNormal3 T) x / tetDet T) • (w_of t.2.2 - Pi.single v 1)
      map_add' := fun x y => by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add] }

  let A_ψ : (R3 × R3 × R3) → (R3 →ᵃ[ℝ] (Fin n → ℝ)) := fun d =>
    (lin_ψ d).toAffineMap + AffineMap.const ℝ R3 (Pi.single v (1 : ℝ) : Fin n → ℝ)

  have hAψ_bary : ∀ (d : R3 × R3 × R3) (x : R3),
      let t := orientTri d
      let T := T_dom d
      A_ψ d x = tetBary0 T x • Pi.single v 1 +
        tetBary1 T x • w_of t.1 + tetBary2 T x • w_of t.2.1 + tetBary3 T x • w_of t.2.2 := by
    intro d x
    ext i
    change ((lin_ψ d) x + (Pi.single v (1 : ℝ) : Fin n → ℝ)) i = _
    unfold tetBary0 tetBary1 tetBary2 tetBary3
    simp only [lin_ψ, T_dom, LinearMap.coe_mk, AddHom.coe_mk, sub_zero,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

  have hAψ_zero : ∀ d : R3 × R3 × R3, A_ψ d 0 = Pi.single v 1 := by
    intro d
    change (lin_ψ d) 0 + Pi.single v 1 = Pi.single v 1
    rw [map_zero, zero_add]

  have hAψ_vert : ∀ d ∈ tris_act, ∀ q ∈ surfTriVerts d, A_ψ d q = w_of q := by
    intro d hd q hq
    rw [← hOrientVerts d] at hq
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    have hDT : 0 < tetDet (T_dom d) := hDetDomPos d hd
    rcases hq with rfl | rfl | rfl
    · obtain ⟨b1, b2, b3⟩ := hBaryComb0 (orientTri d).1 (orientTri d).2.1 (orientTri d).2.2
        hDT 1 0 0
      have hz : (1 : ℝ) • (orientTri d).1 + (0 : ℝ) • (orientTri d).2.1 +
          (0 : ℝ) • (orientTri d).2.2 = (orientTri d).1 := by simp
      rw [hz] at b1 b2 b3
      rw [hAψ_bary d (orientTri d).1]
      unfold tetBary0
      change (1 - tetBary1 (T_dom d) (orientTri d).1 - tetBary2 (T_dom d) (orientTri d).1 -
          tetBary3 (T_dom d) (orientTri d).1) • Pi.single v 1 +
        tetBary1 (T_dom d) (orientTri d).1 • w_of (orientTri d).1 +
        tetBary2 (T_dom d) (orientTri d).1 • w_of (orientTri d).2.1 +
        tetBary3 (T_dom d) (orientTri d).1 • w_of (orientTri d).2.2 = w_of (orientTri d).1
      rw [b1, b2, b3]
      simp
    · obtain ⟨b1, b2, b3⟩ := hBaryComb0 (orientTri d).1 (orientTri d).2.1 (orientTri d).2.2
        hDT 0 1 0
      have hz : (0 : ℝ) • (orientTri d).1 + (1 : ℝ) • (orientTri d).2.1 +
          (0 : ℝ) • (orientTri d).2.2 = (orientTri d).2.1 := by simp
      rw [hz] at b1 b2 b3
      rw [hAψ_bary d (orientTri d).2.1]
      unfold tetBary0
      change (1 - tetBary1 (T_dom d) (orientTri d).2.1 - tetBary2 (T_dom d) (orientTri d).2.1 -
          tetBary3 (T_dom d) (orientTri d).2.1) • Pi.single v 1 +
        tetBary1 (T_dom d) (orientTri d).2.1 • w_of (orientTri d).1 +
        tetBary2 (T_dom d) (orientTri d).2.1 • w_of (orientTri d).2.1 +
        tetBary3 (T_dom d) (orientTri d).2.1 • w_of (orientTri d).2.2 = w_of (orientTri d).2.1
      rw [b1, b2, b3]
      simp
    · obtain ⟨b1, b2, b3⟩ := hBaryComb0 (orientTri d).1 (orientTri d).2.1 (orientTri d).2.2
        hDT 0 0 1
      have hz : (0 : ℝ) • (orientTri d).1 + (0 : ℝ) • (orientTri d).2.1 +
          (1 : ℝ) • (orientTri d).2.2 = (orientTri d).2.2 := by simp
      rw [hz] at b1 b2 b3
      rw [hAψ_bary d (orientTri d).2.2]
      unfold tetBary0
      change (1 - tetBary1 (T_dom d) (orientTri d).2.2 - tetBary2 (T_dom d) (orientTri d).2.2 -
          tetBary3 (T_dom d) (orientTri d).2.2) • Pi.single v 1 +
        tetBary1 (T_dom d) (orientTri d).2.2 • w_of (orientTri d).1 +
        tetBary2 (T_dom d) (orientTri d).2.2 • w_of (orientTri d).2.1 +
        tetBary3 (T_dom d) (orientTri d).2.2 • w_of (orientTri d).2.2 = w_of (orientTri d).2.2
      rw [b1, b2, b3]
      simp

  let F_d : (R3 × R3 × R3) → (R3 →ₗ[ℝ] R3) := fun d => tetLinearPart (T_dom d) (T_tgt d)
  let N_d : (R3 × R3 × R3) → (R3 →ₗ[ℝ] R3) := fun d => tetLinearPart (T_tgt d) (T_dom d)

  have hTetLin0 : ∀ (u₁ u₂ u₃ s₁ s₂ s₃ z : R3),
      let T : Tet3 := ((0 : R3), u₁, u₂, u₃)
      let S : Tet3 := ((0 : R3), s₁, s₂, s₃)
      tetLinearPart T S z = tetBary1 T z • s₁ + tetBary2 T z • s₂ + tetBary3 T z • s₃ := by
    intro u₁ u₂ u₃ s₁ s₂ s₃ z
    let T : Tet3 := ((0 : R3), u₁, u₂, u₃)
    change (inner ℝ (tetNormal1 T) z / tetDet T) • (s₁ - 0) +
      (inner ℝ (tetNormal2 T) z / tetDet T) • (s₂ - 0) +
      (inner ℝ (tetNormal3 T) z / tetDet T) • (s₃ - 0) = _
    unfold tetBary1 tetBary2 tetBary3
    simp only [T, sub_zero]

  have hL_Aψ : ∀ d ∈ tris_act, ∀ x : R3, L (A_ψ d x) = F_d d x := by
    intro d hd x
    obtain ⟨⟨_, _, hLw1⟩, ⟨_, _, hLw2⟩, ⟨_, _, hLw3⟩⟩ := hOrientVertProps d hd
    rw [hAψ_bary d x]
    simp only [map_add, map_smul, hLv0, hLw1, hLw2, hLw3, smul_zero, zero_add]
    exact (hTetLin0 _ _ _ _ _ _ x).symm

  have hNF_id : ∀ d ∈ tris_act, ∀ x : R3, N_d d (F_d d x) = x := by
    intro d hd x
    have hFx : F_d d x = tetBary1 (T_dom d) x • (τ_of (orientTri d).1 • (orientTri d).1) +
        tetBary2 (T_dom d) x • (τ_of (orientTri d).2.1 • (orientTri d).2.1) +
        tetBary3 (T_dom d) x • (τ_of (orientTri d).2.2 • (orientTri d).2.2) :=
      hTetLin0 _ _ _ _ _ _ x
    obtain ⟨b1, b2, b3⟩ := hBaryComb0 _ _ _ (hDetTgtPos d hd)
      (tetBary1 (T_dom d) x) (tetBary2 (T_dom d) x) (tetBary3 (T_dom d) x)
    change N_d d (F_d d x) = x
    dsimp only [N_d]
    rw [hTetLin0, hFx]
    change tetBary1 (T_tgt d) _ • (orientTri d).1 +
      tetBary2 (T_tgt d) _ • (orientTri d).2.1 +
      tetBary3 (T_tgt d) _ • (orientTri d).2.2 = x
    rw [b1, b2, b3]
    exact hCramerVec0 _ _ _ (hDetDomPos d hd) x

  have hFN_id : ∀ d ∈ tris_act, ∀ y : R3, F_d d (N_d d y) = y := by
    intro d hd y
    have hNy : N_d d y = tetBary1 (T_tgt d) y • (orientTri d).1 +
        tetBary2 (T_tgt d) y • (orientTri d).2.1 +
        tetBary3 (T_tgt d) y • (orientTri d).2.2 :=
      hTetLin0 _ _ _ _ _ _ y
    obtain ⟨b1, b2, b3⟩ := hBaryComb0 _ _ _ (hDetDomPos d hd)
      (tetBary1 (T_tgt d) y) (tetBary2 (T_tgt d) y) (tetBary3 (T_tgt d) y)
    dsimp only [F_d]
    rw [hTetLin0, hNy]
    change tetBary1 (T_dom d) _ • (τ_of (orientTri d).1 • (orientTri d).1) +
      tetBary2 (T_dom d) _ • (τ_of (orientTri d).2.1 • (orientTri d).2.1) +
      tetBary3 (T_dom d) _ • (τ_of (orientTri d).2.2 • (orientTri d).2.2) = y
    rw [b1, b2, b3]
    exact hCramerVec0 _ _ _ (hDetTgtPos d hd) y

  have hFd_maps : ∀ d ∈ tris_act, ∀ x ∈ polyCellSet (tetCell (T_dom d)),
      F_d d x ∈ polyCellSet (tetCell (T_tgt d)) := by
    intro d hd x hx
    obtain ⟨hb₁, hb₂, hb₃, hbsum⟩ := (hTetCellBary (T_dom d) (hDetDomPos d hd) x).mp hx
    rw [hTetCellBary (T_tgt d) (hDetTgtPos d hd)]
    have hFx : F_d d x = tetBary1 (T_dom d) x • (τ_of (orientTri d).1 • (orientTri d).1) +
        tetBary2 (T_dom d) x • (τ_of (orientTri d).2.1 • (orientTri d).2.1) +
        tetBary3 (T_dom d) x • (τ_of (orientTri d).2.2 • (orientTri d).2.2) :=
      hTetLin0 _ _ _ _ _ _ x
    obtain ⟨e1, e2, e3⟩ := hBaryComb0 _ _ _ (hDetTgtPos d hd)
      (tetBary1 (T_dom d) x) (tetBary2 (T_dom d) x) (tetBary3 (T_dom d) x)
    rw [hFx]
    change 0 ≤ tetBary1 (T_tgt d) _ ∧ 0 ≤ tetBary2 (T_tgt d) _ ∧
      0 ≤ tetBary3 (T_tgt d) _ ∧
      tetBary1 (T_tgt d) _ + tetBary2 (T_tgt d) _ + tetBary3 (T_tgt d) _ ≤ 1
    rw [e1, e2, e3]
    exact ⟨hb₁, hb₂, hb₃, hbsum⟩

  have hNd_maps : ∀ d ∈ tris_act, ∀ y ∈ polyCellSet (tetCell (T_tgt d)),
      N_d d y ∈ polyCellSet (tetCell (T_dom d)) := by
    intro d hd y hy
    obtain ⟨hb₁, hb₂, hb₃, hbsum⟩ := (hTetCellBary (T_tgt d) (hDetTgtPos d hd) y).mp hy
    rw [hTetCellBary (T_dom d) (hDetDomPos d hd)]
    have hNy : N_d d y = tetBary1 (T_tgt d) y • (orientTri d).1 +
        tetBary2 (T_tgt d) y • (orientTri d).2.1 +
        tetBary3 (T_tgt d) y • (orientTri d).2.2 :=
      hTetLin0 _ _ _ _ _ _ y
    obtain ⟨e1, e2, e3⟩ := hBaryComb0 _ _ _ (hDetDomPos d hd)
      (tetBary1 (T_tgt d) y) (tetBary2 (T_tgt d) y) (tetBary3 (T_tgt d) y)
    rw [hNy]
    change 0 ≤ tetBary1 (T_dom d) _ ∧ 0 ≤ tetBary2 (T_dom d) _ ∧
      0 ≤ tetBary3 (T_dom d) _ ∧
      tetBary1 (T_dom d) _ + tetBary2 (T_dom d) _ + tetBary3 (T_dom d) _ ≤ 1
    rw [e1, e2, e3]
    exact ⟨hb₁, hb₂, hb₃, hbsum⟩

  have hNd_vert : ∀ d ∈ tris_act, ∀ q ∈ surfTriVerts d, N_d d q = (τ_of q)⁻¹ • q := by
    intro d hd q hq
    obtain ⟨⟨hτ₁, _, _⟩, ⟨hτ₂, _, _⟩, ⟨hτ₃, _, _⟩⟩ := hOrientVertProps d hd
    have hDT_t : 0 < tetDet (T_tgt d) := hDetTgtPos d hd
    rw [← hOrientVerts d] at hq
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · obtain ⟨e1, e2, e3⟩ := hBaryComb0 _ _ _ hDT_t (τ_of (orientTri d).1)⁻¹ 0 0
      have hz : (τ_of (orientTri d).1)⁻¹ • (τ_of (orientTri d).1 • (orientTri d).1) +
          (0 : ℝ) • (τ_of (orientTri d).2.1 • (orientTri d).2.1) +
          (0 : ℝ) • (τ_of (orientTri d).2.2 • (orientTri d).2.2) = (orientTri d).1 := by
        simp [inv_smul_smul₀ (ne_of_gt hτ₁)]
      change tetBary1 (T_tgt d) _ = _ at e1
      change tetBary2 (T_tgt d) _ = _ at e2
      change tetBary3 (T_tgt d) _ = _ at e3
      rw [hz] at e1 e2 e3
      dsimp only [N_d]
      rw [hTetLin0, e1, e2, e3]
      simp
    · obtain ⟨e1, e2, e3⟩ := hBaryComb0 _ _ _ hDT_t 0 (τ_of (orientTri d).2.1)⁻¹ 0
      have hz : (0 : ℝ) • (τ_of (orientTri d).1 • (orientTri d).1) +
          (τ_of (orientTri d).2.1)⁻¹ • (τ_of (orientTri d).2.1 • (orientTri d).2.1) +
          (0 : ℝ) • (τ_of (orientTri d).2.2 • (orientTri d).2.2) = (orientTri d).2.1 := by
        simp [inv_smul_smul₀ (ne_of_gt hτ₂)]
      change tetBary1 (T_tgt d) _ = _ at e1
      change tetBary2 (T_tgt d) _ = _ at e2
      change tetBary3 (T_tgt d) _ = _ at e3
      rw [hz] at e1 e2 e3
      dsimp only [N_d]
      rw [hTetLin0, e1, e2, e3]
      simp
    · obtain ⟨e1, e2, e3⟩ := hBaryComb0 _ _ _ hDT_t 0 0 (τ_of (orientTri d).2.2)⁻¹
      have hz : (0 : ℝ) • (τ_of (orientTri d).1 • (orientTri d).1) +
          (0 : ℝ) • (τ_of (orientTri d).2.1 • (orientTri d).2.1) +
          (τ_of (orientTri d).2.2)⁻¹ • (τ_of (orientTri d).2.2 • (orientTri d).2.2) =
            (orientTri d).2.2 := by
        simp [inv_smul_smul₀ (ne_of_gt hτ₃)]
      change tetBary1 (T_tgt d) _ = _ at e1
      change tetBary2 (T_tgt d) _ = _ at e2
      change tetBary3 (T_tgt d) _ = _ at e3
      rw [hz] at e1 e2 e3
      dsimp only [N_d]
      rw [hTetLin0, e1, e2, e3]
      simp

  have hAψ_aff_comb : ∀ (d : R3 × R3 × R3) (z₁ z₂ : R3) (a b : ℝ),
      a + b = 1 → A_ψ d (a • z₁ + b • z₂) = a • A_ψ d z₁ + b • A_ψ d z₂ := by
    intro d z₁ z₂ a b hab
    change (lin_ψ d) (a • z₁ + b • z₂) + Pi.single v 1 =
      a • ((lin_ψ d) z₁ + Pi.single v 1) + b • ((lin_ψ d) z₂ + Pi.single v 1)
    rw [map_add, map_smul, map_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (lin_ψ d z₁ i) + b * (lin_ψ d z₂ i) + (Pi.single v (1 : ℝ) : Fin n → ℝ) i
        = a * (lin_ψ d z₁ i) + b * (lin_ψ d z₂ i) +
            (a + b) * (Pi.single v (1 : ℝ) : Fin n → ℝ) i := by rw [hab, one_mul]
      _ = a * (lin_ψ d z₁ i + (Pi.single v (1 : ℝ) : Fin n → ℝ) i) +
            b * (lin_ψ d z₂ i + (Pi.single v (1 : ℝ) : Fin n → ℝ) i) := by ring

  have hAgree_ψ : ∀ d₁ ∈ tris_act, ∀ d₂ ∈ tris_act, ∀ x : R3,
      x ∈ polyCellSet (tetCell (T_dom d₁)) →
      x ∈ polyCellSet (tetCell (T_dom d₂)) →
      A_ψ d₁ x = A_ψ d₂ x := by
    intro d₁ hd₁ d₂ hd₂ x hx₁ hx₂
    let E_ψ : Set R3 := {z : R3 | A_ψ d₁ z = A_ψ d₂ z}
    have hConvE : Convex ℝ E_ψ := by
      intro z₁ hz₁ z₂ hz₂ a b _ _ hab
      change A_ψ d₁ (a • z₁ + b • z₂) = A_ψ d₂ (a • z₁ + b • z₂)
      rw [hAψ_aff_comb d₁ z₁ z₂ a b hab, hAψ_aff_comb d₂ z₁ z₂ a b hab, hz₁, hz₂]
    have h0_E : (0 : R3) ∈ E_ψ := by
      change A_ψ d₁ 0 = A_ψ d₂ 0
      rw [hAψ_zero d₁, hAψ_zero d₂]
    by_cases hx0 : x = 0
    · subst hx0; exact h0_E
    · have hx_dom : x ∈ X_dom := by
        rw [hPart_dom.2.2]
        exact ⟨tetCell (T_dom d₁), List.mem_map.mpr ⟨d₁, hd₁, rfl⟩, hx₁⟩
      have hx_cube : x ∈ closedCube3 1 := by
        rw [hX_dom] at hx_dom
        exact hx_dom.1
      let r : ℝ := bdryCubeNorm x
      have hr_pos : 0 < r := hNorm_pos_of_ne x hx0
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_le1 : r ≤ 1 := (hNorm_le_iff x 1).mpr hx_cube
      have hsc₁ := (hScaledCone d₁ hd₁ 1 1 1 zero_lt_one zero_lt_one zero_lt_one).2.2.2
      have hsc₂ := (hScaledCone d₂ hd₂ 1 1 1 zero_lt_one zero_lt_one zero_lt_one).2.2.2
      rw [hTdomScaled] at hsc₁ hsc₂
      have hu_inter : r⁻¹ • x ∈ surfTriHull d₁ ∩ surfTriHull d₂ :=
        ⟨hsc₁ x hx₁ hx0, hsc₂ x hx₂ hx0⟩
      rw [hConf.2.2.2 d₁ hd₁ d₂ hd₂] at hu_inter
      have hSubE : surfTriVerts d₁ ∩ surfTriVerts d₂ ⊆ E_ψ := by
        rintro q ⟨hq₁, hq₂⟩
        change A_ψ d₁ q = A_ψ d₂ q
        rw [hAψ_vert d₁ hd₁ q hq₁, hAψ_vert d₂ hd₂ q hq₂]
      have hu_E : r⁻¹ • x ∈ E_ψ := convexHull_min hSubE hConvE hu_inter
      have hx_comb : (1 - r) • (0 : R3) + r • (r⁻¹ • x) = x := by
        rw [smul_zero, zero_add, smul_inv_smul₀ hr_ne]
      have hx_E : x ∈ E_ψ := by
        rw [← hx_comb]
        exact hConvE h0_E hu_E (by linarith) (le_of_lt hr_pos) (by ring)
      exact hx_E

  have hAgree_G : ∀ d₁ ∈ tris_act, ∀ d₂ ∈ tris_act, ∀ y : R3,
      y ∈ polyCellSet (tetCell (T_tgt d₁)) →
      y ∈ polyCellSet (tetCell (T_tgt d₂)) →
      N_d d₁ y = N_d d₂ y := by
    intro d₁ hd₁ d₂ hd₂ y hy₁ hy₂
    by_cases hy0 : y = 0
    · subst hy0; simp [map_zero]
    · let R : ℝ := bdryCubeNorm y
      have hR_pos : 0 < R := hNorm_pos_of_ne y hy0
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      obtain ⟨⟨hτ₁1, _, _⟩, ⟨hτ₁2, _, _⟩, ⟨hτ₁3, _, _⟩⟩ := hOrientVertProps d₁ hd₁
      obtain ⟨⟨hτ₂1, _, _⟩, ⟨hτ₂2, _, _⟩, ⟨hτ₂3, _, _⟩⟩ := hOrientVertProps d₂ hd₂
      have hu_inter : R⁻¹ • y ∈ surfTriHull d₁ ∩ surfTriHull d₂ :=
        ⟨(hScaledCone d₁ hd₁ _ _ _ hτ₁1 hτ₁2 hτ₁3).2.2.2 y hy₁ hy0,
         (hScaledCone d₂ hd₂ _ _ _ hτ₂1 hτ₂2 hτ₂3).2.2.2 y hy₂ hy0⟩
      rw [hConf.2.2.2 d₁ hd₁ d₂ hd₂] at hu_inter
      let E_N : Set R3 := {z : R3 | N_d d₁ z = N_d d₂ z}
      have hConvEN : Convex ℝ E_N := by
        intro z₁ hz₁ z₂ hz₂ a b _ _ _
        change N_d d₁ (a • z₁ + b • z₂) = N_d d₂ (a • z₁ + b • z₂)
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hz₁, hz₂]
      have hSubEN : surfTriVerts d₁ ∩ surfTriVerts d₂ ⊆ E_N := by
        rintro q ⟨hq₁, hq₂⟩
        change N_d d₁ q = N_d d₂ q
        rw [hNd_vert d₁ hd₁ q hq₁, hNd_vert d₂ hd₂ q hq₂]
      have hu_EN : N_d d₁ (R⁻¹ • y) = N_d d₂ (R⁻¹ • y) :=
        convexHull_min hSubEN hConvEN hu_inter
      have hy_comb : R • (R⁻¹ • y) = y := smul_inv_smul₀ hR_ne y
      calc N_d d₁ y
          = N_d d₁ (R • (R⁻¹ • y)) := by rw [hy_comb]
        _ = R • N_d d₁ (R⁻¹ • y) := map_smul (N_d d₁) R (R⁻¹ • y)
        _ = R • N_d d₂ (R⁻¹ • y) := by rw [hu_EN]
        _ = N_d d₂ (R • (R⁻¹ • y)) := (map_smul (N_d d₂) R (R⁻¹ • y)).symm
        _ = N_d d₂ y := by rw [hy_comb]

  let ψ : R3 → (Fin n → ℝ) := fun x =>
    match tris_act.find? (fun d => decide (x ∈ polyCellSet (tetCell (T_dom d)))) with
    | some d => A_ψ d x
    | none => Pi.single v 1

  let G : R3 → R3 := fun y =>
    match tris_act.find? (fun d => decide (y ∈ polyCellSet (tetCell (T_tgt d)))) with
    | some d => N_d d y
    | none => 0

  have hEqOn_ψ : ∀ d ∈ tris_act, Set.EqOn ψ (A_ψ d) (polyCellSet (tetCell (T_dom d))) := by
    intro d hd x hx
    dsimp only [ψ]
    cases hFind : tris_act.find? (fun d' => decide (x ∈ polyCellSet (tetCell (T_dom d')))) with
    | none =>
      exfalso
      exact List.find?_eq_none.mp hFind d hd (decide_eq_true hx)
    | some d' =>
      have hSome : decide (x ∈ polyCellSet (tetCell (T_dom d'))) = true :=
        @List.find?_some _ (fun d'' => decide (x ∈ polyCellSet (tetCell (T_dom d'')))) _ _ hFind
      exact hAgree_ψ d' (List.mem_of_find?_eq_some hFind) d hd x
        (decide_eq_true_eq.mp hSome) hx

  have hEqOn_G : ∀ d ∈ tris_act,
      Set.EqOn G (N_d d).toAffineMap (polyCellSet (tetCell (T_tgt d))) := by
    intro d hd y hy
    change G y = N_d d y
    dsimp only [G]
    cases hFind : tris_act.find? (fun d' => decide (y ∈ polyCellSet (tetCell (T_tgt d')))) with
    | none =>
      exfalso
      exact List.find?_eq_none.mp hFind d hd (decide_eq_true hy)
    | some d' =>
      have hSome : decide (y ∈ polyCellSet (tetCell (T_tgt d'))) = true :=
        @List.find?_some _ (fun d'' => decide (y ∈ polyCellSet (tetCell (T_tgt d'')))) _ _ hFind
      exact hAgree_G d' (List.mem_of_find?_eq_some hFind) d hd y
        (decide_eq_true_eq.mp hSome) hy

  have hClosedCoverCont : ∀ {β : Type} [TopologicalSpace β] (f : R3 → β)
      (cellOf : (R3 × R3 × R3) → PolyCell3),
      (∀ d ∈ tris_act, ContinuousOn f (polyCellSet (cellOf d))) →
      ∀ (L_sub : List (R3 × R3 × R3)), (∀ d ∈ L_sub, d ∈ tris_act) →
        IsClosed {z : R3 | ∃ d ∈ L_sub, z ∈ polyCellSet (cellOf d)} ∧
        ContinuousOn f {z : R3 | ∃ d ∈ L_sub, z ∈ polyCellSet (cellOf d)} := by
    intro β _ f cellOf hEach L_sub hSub
    induction L_sub with
    | nil =>
      have hEmpty : {z : R3 | ∃ d ∈ ([] : List (R3 × R3 × R3)), z ∈ polyCellSet (cellOf d)} = ∅ := by
        ext z; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty f⟩
    | cons d ds ih =>
      obtain ⟨hCl_ds, hCont_ds⟩ := ih (fun d' hd' => hSub d' (List.mem_cons_of_mem d hd'))
      have hCl_d : IsClosed (polyCellSet (cellOf d)) := hClosedCell (cellOf d)
      have hCont_d : ContinuousOn f (polyCellSet (cellOf d)) :=
        hEach d (hSub d List.mem_cons_self)
      have hSetEq : {z : R3 | ∃ d' ∈ d :: ds, z ∈ polyCellSet (cellOf d')} =
          polyCellSet (cellOf d) ∪ {z : R3 | ∃ d' ∈ ds, z ∈ polyCellSet (cellOf d')} := by
        ext z
        simp [List.mem_cons, or_and_right, exists_or]
      rw [hSetEq]
      exact ⟨hCl_d.union hCl_ds, hCont_d.union_of_isClosed hCont_ds hCl_d hCl_ds⟩

  have hPA_ψ : IsZHChartPAOn X_dom ψ := by
    have hCont_ψ : ContinuousOn ψ X_dom := by
      have hX_eq : X_dom = {x : R3 | ∃ d ∈ tris_act, x ∈ polyCellSet (tetCell (T_dom d))} := by
        rw [hPart_dom.2.2]
        ext x
        simp [cells_dom]
      rw [hX_eq]
      refine (hClosedCoverCont ψ (fun d => tetCell (T_dom d)) (fun d hd => ?_)
        tris_act (fun _ h => h)).2
      exact (A_ψ d).continuous_of_finiteDimensional.continuousOn.congr (hEqOn_ψ d hd)
    refine ⟨hCont_ψ, cells_dom, hPart_dom, fun H hH => ?_⟩
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    exact ⟨A_ψ d, hEqOn_ψ d hd⟩

  have hPA_G : IsPiecewiseAffineMapOn Y_cone G := by
    have hCont_G : ContinuousOn G Y_cone := by
      have hY_eq : Y_cone = {y : R3 | ∃ d ∈ tris_act, y ∈ polyCellSet (tetCell (T_tgt d))} := by
        rw [hPart_tgt.2.2]
        ext y
        simp [cells_tgt]
      rw [hY_eq]
      refine (hClosedCoverCont G (fun d => tetCell (T_tgt d)) (fun d hd => ?_)
        tris_act (fun _ h => h)).2
      exact ((N_d d).toAffineMap).continuous_of_finiteDimensional.continuousOn.congr (hEqOn_G d hd)
    refine ⟨hCont_G, cells_tgt, hPart_tgt, fun H hH => ?_⟩
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    exact ⟨(N_d d).toAffineMap, hEqOn_G d hd⟩

  have hMaps_ψ : Set.MapsTo ψ X_dom S_star := by
    intro x hx_dom
    rw [hPart_dom.2.2] at hx_dom
    rcases hx_dom with ⟨_, hH, hx_cell⟩
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    rw [hEqOn_ψ d hd hx_cell, hAψ_bary d x]
    obtain ⟨hb₁, hb₂, hb₃, hbsum⟩ := (hTetCellBary (T_dom d) (hDetDomPos d hd) x).mp hx_cell
    let b₀ : ℝ := tetBary0 (T_dom d) x
    let b₁ : ℝ := tetBary1 (T_dom d) x
    let b₂ : ℝ := tetBary2 (T_dom d) x
    let b₃ : ℝ := tetBary3 (T_dom d) x
    have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; unfold tetBary0; linarith
    have hbsum1 : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp [b₀, b₁, b₂, b₃]; unfold tetBary0; ring
    by_cases hPos : 0 < det3Vec d.1 d.2.1 d.2.2
    · have hOri : orientTri d = d := if_pos hPos
      simp only [hOri]
      exact hConeCombStar d hd b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbsum1
    · have hOri : orientTri d = (d.1, d.2.2, d.2.1) := if_neg hPos
      simp only [hOri]
      have hPerm : b₀ • Pi.single v 1 + b₁ • w_of d.1 + b₂ • w_of d.2.2 + b₃ • w_of d.2.1 =
          b₀ • Pi.single v 1 + b₁ • w_of d.1 + b₃ • w_of d.2.1 + b₂ • w_of d.2.2 := by abel
      rw [hPerm]
      exact hConeCombStar d hd b₀ b₁ b₃ b₂ hb₀ hb₁ hb₃ hb₂ (by linarith)

  have hMaps_G : Set.MapsTo G Y_cone X_dom := by
    intro y hy_cone
    rw [hPart_tgt.2.2] at hy_cone
    rcases hy_cone with ⟨_, hH, hy_cell⟩
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    have hGy : G y = N_d d y := hEqOn_G d hd hy_cell
    rw [hGy, hPart_dom.2.2]
    exact ⟨tetCell (T_dom d), List.mem_map.mpr ⟨d, hd, rfl⟩, hNd_maps d hd y hy_cell⟩

  have hDom_props : ∀ x ∈ X_dom,
      L (ψ x) ∈ Y_cone ∧ G (L (ψ x)) = x ∧ (ψ x) v = 1 - bdryCubeNorm x := by
    intro x hx_dom
    rw [hPart_dom.2.2] at hx_dom
    rcases hx_dom with ⟨_, hH, hx_cell⟩
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    have hψx : ψ x = A_ψ d x := hEqOn_ψ d hd hx_cell
    have hLψx : L (ψ x) = F_d d x := by rw [hψx, hL_Aψ d hd x]
    have hFx_cell : F_d d x ∈ polyCellSet (tetCell (T_tgt d)) := hFd_maps d hd x hx_cell
    refine ⟨?_, ?_, ?_⟩
    · rw [hLψx, hPart_tgt.2.2]
      exact ⟨tetCell (T_tgt d), List.mem_map.mpr ⟨d, hd, rfl⟩, hFx_cell⟩
    · rw [hLψx]
      have hGF : G (F_d d x) = N_d d (F_d d x) := hEqOn_G d hd hFx_cell
      rw [hGF, hNF_id d hd x]
    · obtain ⟨⟨_, hw1_v, _⟩, ⟨_, hw2_v, _⟩, ⟨_, hw3_v, _⟩⟩ := hOrientVertProps d hd
      obtain ⟨hb₁, hb₂, hb₃, _⟩ := (hTetCellBary (T_dom d) (hDetDomPos d hd) x).mp hx_cell
      have hx_eq : tetBary1 (T_dom d) x • (orientTri d).1 +
          tetBary2 (T_dom d) x • (orientTri d).2.1 +
          tetBary3 (T_dom d) x • (orientTri d).2.2 = x :=
        hCramerVec0 (orientTri d).1 (orientTri d).2.1 (orientTri d).2.2 (hDetDomPos d hd) x
      have hNorm_x : bdryCubeNorm x =
          tetBary1 (T_dom d) x + tetBary2 (T_dom d) x + tetBary3 (T_dom d) x := by
        calc bdryCubeNorm x
            = bdryCubeNorm (tetBary1 (T_dom d) x • (orientTri d).1 +
                tetBary2 (T_dom d) x • (orientTri d).2.1 +
                tetBary3 (T_dom d) x • (orientTri d).2.2) := by rw [hx_eq]
          _ = tetBary1 (T_dom d) x + tetBary2 (T_dom d) x + tetBary3 (T_dom d) x :=
                hConeCubeNorm d hd _ _ _ hb₁ hb₂ hb₃
      rw [hψx, hAψ_bary d x]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, hw1_v, hw2_v, hw3_v, mul_one, mul_zero, add_zero]
      unfold tetBary0
      rw [hNorm_x]
      ring

  have hTgt_right : ∀ y ∈ Y_cone, L (ψ (G y)) = y := by
    intro y hy_cone
    rw [hPart_tgt.2.2] at hy_cone
    rcases hy_cone with ⟨_, hH, hy_cell⟩
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    have hGy : G y = N_d d y := hEqOn_G d hd hy_cell
    have hNy_cell : N_d d y ∈ polyCellSet (tetCell (T_dom d)) := hNd_maps d hd y hy_cell
    rw [hGy, hEqOn_ψ d hd hNy_cell, hL_Aψ d hd (N_d d y), hFN_id d hd y]

  have hG0 : G 0 = 0 := by
    dsimp only [G]
    cases tris_act.find? (fun d => decide ((0 : R3) ∈ polyCellSet (tetCell (T_tgt d)))) with
    | none => rfl
    | some d => exact map_zero (N_d d)

  have hFloor_iff : (∀ d ∈ tris_act, ∀ q ∈ surfTriVerts d, 0 ≤ q 2) →
      ∀ x ∈ X_dom, (L (ψ x)) 2 = 0 ↔ x 2 = 0 := by
    intro hZ2 x hx_dom
    rw [hPart_dom.2.2] at hx_dom
    rcases hx_dom with ⟨_, hH, hx_cell⟩
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    obtain ⟨⟨hτ₁, _, _⟩, ⟨hτ₂, _, _⟩, ⟨hτ₃, _, _⟩⟩ := hOrientVertProps d hd
    obtain ⟨hb₁, hb₂, hb₃, _⟩ := (hTetCellBary (T_dom d) (hDetDomPos d hd) x).mp hx_cell
    have hq₁_z : 0 ≤ (orientTri d).1 2 :=
      hZ2 d hd (orientTri d).1 (by rw [← hOrientVerts d]; simp [surfTriVerts])
    have hq₂_z : 0 ≤ (orientTri d).2.1 2 :=
      hZ2 d hd (orientTri d).2.1 (by rw [← hOrientVerts d]; simp [surfTriVerts])
    have hq₃_z : 0 ≤ (orientTri d).2.2 2 :=
      hZ2 d hd (orientTri d).2.2 (by rw [← hOrientVerts d]; simp [surfTriVerts])
    let s₁ : ℝ := tetBary1 (T_dom d) x * ((orientTri d).1 2)
    let s₂ : ℝ := tetBary2 (T_dom d) x * ((orientTri d).2.1 2)
    let s₃ : ℝ := tetBary3 (T_dom d) x * ((orientTri d).2.2 2)
    have hs₁ : 0 ≤ s₁ := mul_nonneg hb₁ hq₁_z
    have hs₂ : 0 ≤ s₂ := mul_nonneg hb₂ hq₂_z
    have hs₃ : 0 ≤ s₃ := mul_nonneg hb₃ hq₃_z
    have hts₁ : 0 ≤ τ_of (orientTri d).1 * s₁ := mul_nonneg (le_of_lt hτ₁) hs₁
    have hts₂ : 0 ≤ τ_of (orientTri d).2.1 * s₂ := mul_nonneg (le_of_lt hτ₂) hs₂
    have hts₃ : 0 ≤ τ_of (orientTri d).2.2 * s₃ := mul_nonneg (le_of_lt hτ₃) hs₃
    have hx_eq : tetBary1 (T_dom d) x • (orientTri d).1 +
        tetBary2 (T_dom d) x • (orientTri d).2.1 +
        tetBary3 (T_dom d) x • (orientTri d).2.2 = x :=
      hCramerVec0 (orientTri d).1 (orientTri d).2.1 (orientTri d).2.2 (hDetDomPos d hd) x
    have hx2_eq : x 2 = s₁ + s₂ + s₃ := by
      rw [← hx_eq]
      simp only [hAddApp, hSmulApp, s₁, s₂, s₃]
    have hLψ_eq : (L (ψ x)) 2 =
        τ_of (orientTri d).1 * s₁ + τ_of (orientTri d).2.1 * s₂ + τ_of (orientTri d).2.2 * s₃ := by
      rw [hEqOn_ψ d hd hx_cell, hL_Aψ d hd x]
      dsimp only [F_d]
      rw [hTetLin0]
      simp only [hAddApp, hSmulApp, s₁, s₂, s₃]
      ring
    rw [hLψ_eq, hx2_eq]
    constructor
    · intro h0
      have ht1_0 : τ_of (orientTri d).1 * s₁ = 0 := by linarith
      have ht2_0 : τ_of (orientTri d).2.1 * s₂ = 0 := by linarith
      have ht3_0 : τ_of (orientTri d).2.2 * s₃ = 0 := by linarith
      have hs1_0 : s₁ = 0 :=
        (mul_eq_zero.mp ht1_0).resolve_left (ne_of_gt hτ₁)
      have hs2_0 : s₂ = 0 :=
        (mul_eq_zero.mp ht2_0).resolve_left (ne_of_gt hτ₂)
      have hs3_0 : s₃ = 0 :=
        (mul_eq_zero.mp ht3_0).resolve_left (ne_of_gt hτ₃)
      linarith
    · intro h0
      have hs1_0 : s₁ = 0 := by linarith
      have hs2_0 : s₂ = 0 := by linarith
      have hs3_0 : s₃ = 0 := by linarith
      rw [hs1_0, hs2_0, hs3_0]
      ring

  exact ⟨ψ, G, hPA_ψ, hPA_G, hMaps_ψ, hMaps_G, hDom_props, hTgt_right, hG0, hFloor_iff⟩


theorem star_shaped_simplicial_cone_cube_and_halfcube_charts : ∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
      (K.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      (∃ t ∈ K.tets, v ∈ zhTetFinset t) →
      0 < δ →
      L_v (Pi.single v 1) = 0 →
      Set.InjOn L_v (K.closedStar v) →
      (∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) →
      ((closedCube3 δ ⊆ L_v '' K.closedStar v →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
       ((L_v '' K.closedStar v ⊆ {x : R3 | 0 ≤ x 2} ∧
         {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K.closedStar v ∧
         K.closedStar v ∩ K.bdryCarrier = {w ∈ K.closedStar v | (L_v w) 2 = 0}) →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn H_plus ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) H_plus ∧
          Set.MapsTo ψ_v H_plus (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' (K.closedStar v ∩ K.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2})) :=
by
  classical
  intro K v L_v δ _hNodup hCard4 _hHasV hδ hLv0 hInjLv hDetLv

  have hCont_Lv : Continuous L_v := by
    have hEq : (L_v : (Fin K.n → ℝ) → R3) =
        fun w => ∑ i : Fin K.n, w i • L_v (Pi.single i 1) := by
      funext w
      have hw_sum : w = ∑ i : Fin K.n, w i • Pi.single i (1 : ℝ) := by
        ext k
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      conv_lhs => rw [hw_sum]
      rw [map_sum]
      simp only [map_smul]
    rw [hEq]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

  have hCoord_le_norm : ∀ (x : R3) (i : Fin 3), |x i| ≤ bdryCubeNorm x := by
    intro x i
    dsimp only [bdryCubeNorm]
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _

  have hNorm_nonneg : ∀ x : R3, 0 ≤ bdryCubeNorm x :=
    fun x => le_trans (abs_nonneg (x 0)) (hCoord_le_norm x 0)

  have hNorm_le_iff : ∀ (x : R3) (R : ℝ), bdryCubeNorm x ≤ R ↔ x ∈ closedCube3 R := by
    intro x R
    constructor
    · intro h i
      exact le_trans (hCoord_le_norm x i) h
    · intro h
      exact max_le (max_le (h 0) (h 1)) (h 2)

  have hNorm_lt_iff : ∀ (x : R3) (R : ℝ), bdryCubeNorm x < R ↔ x ∈ openCube3 R := by
    intro x R
    constructor
    · intro h i
      exact lt_of_le_of_lt (hCoord_le_norm x i) h
    · intro h
      exact max_lt (max_lt (h 0) (h 1)) (h 2)

  have hNorm_eq_zero : ∀ x : R3, bdryCubeNorm x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h0
      ext i
      have hi : |x i| ≤ 0 := h0 ▸ hCoord_le_norm x i
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg (x i)))
    · rintro rfl
      change max (max (|(0 : ℝ)|) (|(0 : ℝ)|)) (|(0 : ℝ)|) = 0
      simp

  have hNorm_pos_of_ne : ∀ x : R3, x ≠ 0 → 0 < bdryCubeNorm x := by
    intro x hx
    exact lt_of_le_of_ne (hNorm_nonneg x) (fun h => hx ((hNorm_eq_zero x).mp h.symm))

  have hNorm_smul : ∀ (c : ℝ), 0 ≤ c → ∀ x : R3, bdryCubeNorm (c • x) = c * bdryCubeNorm x := by
    intro c hc x
    dsimp only [bdryCubeNorm]
    have habs : ∀ i : Fin 3, |(c • x) i| = c * |x i| := by
      intro i
      change |c * x i| = c * |x i|
      rw [abs_mul, abs_of_nonneg hc]
    rw [habs 0, habs 1, habs 2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

  have hBdry1_iff : ∀ u : R3, u ∈ plCubeBdry 1 ↔ bdryCubeNorm u = 1 := by
    intro u
    change u ∈ closedCube3 1 ∧ u ∉ openCube3 1 ↔ bdryCubeNorm u = 1
    rw [← hNorm_le_iff, ← hNorm_lt_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  have hRayToBdry1 : ∀ x : R3, x ≠ 0 → (bdryCubeNorm x)⁻¹ • x ∈ plCubeBdry 1 := by
    intro x hx
    have hr : 0 < bdryCubeNorm x := hNorm_pos_of_ne x hx
    rw [hBdry1_iff, hNorm_smul (bdryCubeNorm x)⁻¹ (inv_nonneg.mpr (le_of_lt hr)),
      inv_mul_cancel₀ (ne_of_gt hr)]

  have hMemSurfCarrier : ∀ {L : List (R3 × R3 × R3)} {u : R3},
      u ∈ surfCarrier L ↔ ∃ d ∈ L, u ∈ surfTriHull d := by
    intro L u
    simp [surfCarrier]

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

  have hTriHullBary : ∀ (d : R3 × R3 × R3) (u : R3),
      u ∈ surfTriHull d →
      ∃ μ₁ μ₂ μ₃ : ℝ, 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₃ ∧ μ₁ + μ₂ + μ₃ = 1 ∧
        u = μ₁ • d.1 + μ₂ • d.2.1 + μ₃ • d.2.2 := by
    intro d u hu
    let B : Set R3 := {z : R3 | ∃ μ₁ μ₂ μ₃ : ℝ,
      0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₃ ∧ μ₁ + μ₂ + μ₃ = 1 ∧
      z = μ₁ • d.1 + μ₂ • d.2.1 + μ₃ • d.2.2}
    have hSub : surfTriVerts d ⊆ B := by
      intro q hq
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ B := by
      rintro x ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, rfl⟩
        y ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbsum, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₁ + β * b₁, α * a₂ + β * b₂, α * a₃ + β * b₃,
        add_nonneg (mul_nonneg hα ha₁) (mul_nonneg hβ hb₁),
        add_nonneg (mul_nonneg hα ha₂) (mul_nonneg hβ hb₂),
        add_nonneg (mul_nonneg hα ha₃) (mul_nonneg hβ hb₃),
        by nlinarith, ?_⟩
      ext i
      change α * (a₁ * d.1 i + a₂ * d.2.1 i + a₃ * d.2.2 i) +
          β * (b₁ * d.1 i + b₂ * d.2.1 i + b₃ * d.2.2 i) =
        (α * a₁ + β * b₁) * d.1 i + (α * a₂ + β * b₂) * d.2.1 i +
          (α * a₃ + β * b₃) * d.2.2 i
      ring
    exact convexHull_min hSub hConv hu

  obtain ⟨conePlanes, hStdMem, hLinkProj, hRayUniq, hTriSingleCone⟩ :=
    simplicial_star_cone_normals_and_ray_uniqueness K v L_v hCard4 hLv0 hInjLv hDetLv
  obtain ⟨hFilterPlus, ⟨cells_std, hPart_std⟩, hTetAff⟩ :=
    upper_half_cube_bdry_filter_and_std_tet_affine

  let RayHitDom : R3 → Prop :=
    fun q => q ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ c • q ∈ L_v '' K.closedStar v
  let tw_of : R3 → ℝ × (Fin K.n → ℝ) := fun q =>
    if hq : RayHitDom q then Classical.choose (hRayUniq q hq.1 hq.2) else (1, 0)
  let τ_of : R3 → ℝ := fun q => (tw_of q).1
  let w_of : R3 → (Fin K.n → ℝ) := fun q => (tw_of q).2

  have hRaySpec : ∀ {q : R3}, RayHitDom q →
      (0 < τ_of q ∧ w_of q ∈ K.closedStar v ∧ (w_of q) v = 0 ∧ L_v (w_of q) = τ_of q • q) ∧
      (∀ (τ' : ℝ) (w' : Fin K.n → ℝ),
        0 < τ' → w' ∈ K.closedStar v → w' v = 0 → L_v w' = τ' • q →
        τ' = τ_of q ∧ w' = w_of q) := by
    intro q hq
    have htw_eq : tw_of q = Classical.choose (hRayUniq q hq.1 hq.2) := by
      dsimp only [tw_of]
      simp only [hq, ↓reduceDIte]
    have hspec := Classical.choose_spec (hRayUniq q hq.1 hq.2)
    refine ⟨?_, ?_⟩
    · dsimp only [τ_of, w_of]
      rw [htw_eq]
      exact hspec.1
    · intro τ' w' hτ' hw' hw'0 hLw'
      have heq : (τ', w') = tw_of q := by
        rw [htw_eq]
        exact hspec.2 (τ', w') ⟨hτ', hw', hw'0, hLw'⟩
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

  
  have hBuild : ∀ (P : R3 → Prop) (tris_act : List (R3 × R3 × R3)),
      P 0 →
      (∀ (c : ℝ), 0 < c → ∀ x : R3, P (c • x) ↔ P x) →
      (∀ w ∈ K.closedStar v, P (L_v w)) →
      ({x : R3 | x ∈ closedCube3 δ ∧ P x} ⊆ L_v '' K.closedStar v) →
      IsConformingTriList tris_act →
      surfCarrier tris_act = {u : R3 | u ∈ plCubeBdry 1 ∧ P u} →
      (∀ d ∈ tris_act, ∃ k : Fin 3, ∃ σ : ℝ,
        (σ = 1 ∨ σ = -1) ∧ ∀ q ∈ surfTriVerts d, q ∈ closedCube3 1 ∧ q k = σ) →
      (∀ d ∈ tris_act, ∀ p ∈ conePlanes,
        (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)) →
      let X_dom := {x : R3 | x ∈ closedCube3 1 ∧ P x}
      ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
        ContinuousOn φ_v (K.closedStar v) ∧
        IsZHChartPAOn X_dom ψ_v ∧
        (∀ t ∈ K.tets, v ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
        Set.MapsTo φ_v (K.closedStar v) X_dom ∧
        Set.MapsTo ψ_v X_dom (K.closedStar v) ∧
        (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
        (∀ x ∈ X_dom, φ_v (ψ_v x) = x) ∧
        φ_v (Pi.single v 1) = 0 ∧
        φ_v '' {w ∈ K.closedStar v | w v = 0} =
          {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ P x} ∧
        ((∀ d ∈ tris_act, ∀ q ∈ surfTriVerts d, 0 ≤ q 2) →
          ∀ x ∈ X_dom, (L_v (ψ_v x)) 2 = 0 ↔ x 2 = 0) := by
    intro P tris_act hP0 hP_ray hP_star hδ_sub hConf_act hCarr_act hFaces_act hPlanes_act
    let X_dom : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ P x}
    let Y_cone : Set R3 :=
      {y : R3 | ∃ d ∈ tris_act, ∃ b₁ b₂ b₃ : ℝ,
        0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₁ + b₂ + b₃ ≤ 1 ∧
        y = b₁ • (τ_of d.1 • d.1) + b₂ • (τ_of d.2.1 • d.2.1) + b₃ • (τ_of d.2.2 • d.2.2)}

    have hX_dom_eq : X_dom = {x : R3 | x ∈ closedCube3 1 ∧
        (x = 0 ∨ (bdryCubeNorm x)⁻¹ • x ∈ surfCarrier tris_act)} := by
      ext x
      simp only [X_dom, hCarr_act, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx1, hxP⟩
        refine ⟨hx1, ?_⟩
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          have hr : 0 < bdryCubeNorm x := hNorm_pos_of_ne x hx0
          exact ⟨hRayToBdry1 x hx0, (hP_ray (bdryCubeNorm x)⁻¹ (inv_pos.mpr hr) x).mpr hxP⟩
      · rintro ⟨hx1, rfl | hu⟩
        · exact ⟨hx1, hP0⟩
        · have hx0 : x ≠ 0 := by
            rintro rfl
            have hnorm1 : bdryCubeNorm ((bdryCubeNorm (0 : R3))⁻¹ • (0 : R3)) = 1 :=
              (hBdry1_iff _).mp hu.1
            simp only [smul_zero, (hNorm_eq_zero 0).mpr rfl] at hnorm1
            norm_num at hnorm1
          have hr : 0 < bdryCubeNorm x := hNorm_pos_of_ne x hx0
          exact ⟨hx1, (hP_ray (bdryCubeNorm x)⁻¹ (inv_pos.mpr hr) x).mp hu.2⟩

    have hSurfRayDom : ∀ u ∈ surfCarrier tris_act, RayHitDom u := by
      intro u hu
      have hu_mem : u ∈ plCubeBdry 1 ∧ P u := by rwa [hCarr_act] at hu
      have hu_norm : bdryCubeNorm u = 1 := (hBdry1_iff u).mp hu_mem.1
      have hu_ne : u ≠ 0 := fun h0 => by
        rw [h0, (hNorm_eq_zero 0).mpr rfl] at hu_norm
        norm_num at hu_norm
      have hδu_cube : δ • u ∈ closedCube3 δ := by
        rw [← hNorm_le_iff, hNorm_smul δ (le_of_lt hδ), hu_norm, mul_one]
      have hδu_P : P (δ • u) := (hP_ray δ hδ u).mpr hu_mem.2
      exact ⟨hu_ne, δ, hδ, hδ_sub ⟨hδu_cube, hδu_P⟩⟩

    have hVertRayDom : ∀ d ∈ tris_act, ∀ q ∈ surfTriVerts d, RayHitDom q := by
      intro d hd q hq
      apply hSurfRayDom
      rw [hMemSurfCarrier]
      exact ⟨d, hd, subset_convexHull ℝ (surfTriVerts d) hq⟩

    have hVertProps : ∀ d ∈ tris_act, ∀ q ∈ surfTriVerts d,
        0 < τ_of q ∧ (w_of q) v = 0 ∧ L_v (w_of q) = τ_of q • q := by
      intro d hd q hq
      obtain ⟨⟨hτ, _, hw0, hLw⟩, _⟩ := hRaySpec (hVertRayDom d hd q hq)
      exact ⟨hτ, hw0, hLw⟩

    have hConeCombStar : ∀ d ∈ tris_act, ∀ c₀ c₁ c₂ c₃ : ℝ,
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
        c₀ • Pi.single v 1 + c₁ • w_of d.1 + c₂ • w_of d.2.1 + c₃ • w_of d.2.2 ∈
          K.closedStar v := by
      intro d hd c₀ c₁ c₂ c₃ hc₀ hc₁ hc₂ hc₃ hcsum
      have hv1 : d.1 ∈ surfTriHull d :=
        subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
      have hv2 : d.2.1 ∈ surfTriHull d :=
        subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
      have hv3 : d.2.2 ∈ surfTriHull d :=
        subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
      have hConvHull : Convex ℝ (surfTriHull d) := convex_convexHull ℝ (surfTriVerts d)
      let m12 : R3 := (1 / 2 : ℝ) • d.1 + (1 / 2 : ℝ) • d.2.1
      have hm12 : m12 ∈ surfTriHull d :=
        hConvHull hv1 hv2 (by norm_num) (by norm_num) (by norm_num)
      let q_c : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
      have hqc_eq : (2 / 3 : ℝ) • m12 + (1 / 3 : ℝ) • d.2.2 = q_c := by
        ext i
        change (2 / 3 : ℝ) * ((1 / 2 : ℝ) * d.1 i + (1 / 2 : ℝ) * d.2.1 i) +
            (1 / 3 : ℝ) * d.2.2 i =
          (1 / 3 : ℝ) * d.1 i + (1 / 3 : ℝ) * d.2.1 i + (1 / 3 : ℝ) * d.2.2 i
        ring
      have hqc_hull : q_c ∈ surfTriHull d :=
        hqc_eq ▸ hConvHull hm12 hv3 (by norm_num) (by norm_num) (by norm_num)
      have hqc_dom : RayHitDom q_c :=
        hSurfRayDom q_c (hMemSurfCarrier.mpr ⟨d, hd, hqc_hull⟩)
      obtain ⟨t_d, ht_d, hv_td, hAllVerts⟩ :=
        hTriSingleCone d (hConf_act.2.1 d hd) (hFaces_act d hd) hqc_dom.2 (hPlanes_act d hd)
      have hw_mem_td : ∀ q ∈ surfTriVerts d,
          w_of q ∈ zhSimplexCarrier K.n (zhTetFinset t_d) := by
        intro q hq
        obtain ⟨τ', w', hτ', hw'_simp, hw'0, hLw'⟩ := hAllVerts q hq
        have hw'_star : w' ∈ K.closedStar v := ⟨t_d, ht_d, hv_td, hw'_simp⟩
        have hEq_w : w' = w_of q :=
          ((hRaySpec (hVertRayDom d hd q hq)).2 τ' w' hτ' hw'_star hw'0 hLw').2
        exact hEq_w ▸ hw'_simp
      have hw1 := hw_mem_td d.1 (by simp [surfTriVerts])
      have hw2 := hw_mem_td d.2.1 (by simp [surfTriVerts])
      have hw3 := hw_mem_td d.2.2 (by simp [surfTriVerts])
      have hw0 := hSingleMemSimp hv_td
      exact ⟨t_d, ht_d, hv_td,
        hComb4Simp hw0 hw1 hw2 hw3 hc₀ hc₁ hc₂ hc₃ hcsum⟩

    obtain ⟨ψ_v, G, hPA_ψ, hPA_G, hMaps_ψ, hMaps_G, hDom_props, hTgt_right, hG0, hZ2_iff⟩ :=
      conforming_face_tri_scaled_cone_bijection K.n v L_v (K.closedStar v) tris_act
        τ_of w_of X_dom hLv0 hConf_act hFaces_act hX_dom_eq hVertProps hConeCombStar

    have hY_eq : Y_cone = L_v '' K.closedStar v := by
      apply Set.Subset.antisymm
      · intro y hy
        exact ⟨ψ_v (G y), hMaps_ψ (hMaps_G hy), hTgt_right y hy⟩
      · rintro _ ⟨w, hw, rfl⟩
        let y : R3 := L_v w
        change y ∈ Y_cone
        by_cases hy0 : y = 0
        · obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil tris_act hConf_act.1
          exact ⟨d₀, hd₀, 0, 0, 0, le_rfl, le_rfl, le_rfl, by norm_num, by simp [hy0]⟩
        · have hr_pos : 0 < bdryCubeNorm y := hNorm_pos_of_ne y hy0
          let r : ℝ := bdryCubeNorm y
          let u : R3 := r⁻¹ • y
          have hu_bdry : u ∈ plCubeBdry 1 := hRayToBdry1 y hy0
          have hu_P : P u := (hP_ray r⁻¹ (inv_pos.mpr hr_pos) y).mpr (hP_star w hw)
          have hu_carr : u ∈ surfCarrier tris_act := by
            rw [hCarr_act]
            exact ⟨hu_bdry, hu_P⟩
          obtain ⟨d, hd, hu_hull⟩ := hMemSurfCarrier.mp hu_carr
          obtain ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hμsum, hu_eq⟩ := hTriHullBary d u hu_hull
          obtain ⟨hτ₁, hw1_0, hLw1⟩ := hVertProps d hd d.1 (by simp [surfTriVerts])
          obtain ⟨hτ₂, hw2_0, hLw2⟩ := hVertProps d hd d.2.1 (by simp [surfTriVerts])
          obtain ⟨hτ₃, hw3_0, hLw3⟩ := hVertProps d hd d.2.2 (by simp [surfTriVerts])
          let a₁ : ℝ := μ₁ / τ_of d.1
          let a₂ : ℝ := μ₂ / τ_of d.2.1
          let a₃ : ℝ := μ₃ / τ_of d.2.2
          have ha₁ : 0 ≤ a₁ := div_nonneg hμ₁ (le_of_lt hτ₁)
          have ha₂ : 0 ≤ a₂ := div_nonneg hμ₂ (le_of_lt hτ₂)
          have ha₃ : 0 ≤ a₃ := div_nonneg hμ₃ (le_of_lt hτ₃)
          let S : ℝ := a₁ + a₂ + a₃
          have hS_pos : 0 < S := by
            by_contra hS_le
            rw [not_lt] at hS_le
            have ha1_0 : a₁ = 0 := le_antisymm (by dsimp [S] at hS_le; linarith) ha₁
            have ha2_0 : a₂ = 0 := le_antisymm (by dsimp [S] at hS_le; linarith) ha₂
            have ha3_0 : a₃ = 0 := le_antisymm (by dsimp [S] at hS_le; linarith) ha₃
            have hμ1_0 : μ₁ = 0 := by
              have : a₁ * τ_of d.1 = μ₁ := div_mul_cancel₀ μ₁ (ne_of_gt hτ₁)
              nlinarith
            have hμ2_0 : μ₂ = 0 := by
              have : a₂ * τ_of d.2.1 = μ₂ := div_mul_cancel₀ μ₂ (ne_of_gt hτ₂)
              nlinarith
            have hμ3_0 : μ₃ = 0 := by
              have : a₃ * τ_of d.2.2 = μ₃ := div_mul_cancel₀ μ₃ (ne_of_gt hτ₃)
              nlinarith
            linarith
          let w_u : Fin K.n → ℝ :=
            (0 : ℝ) • Pi.single v 1 + (a₁ / S) • w_of d.1 +
              (a₂ / S) • w_of d.2.1 + (a₃ / S) • w_of d.2.2
          have hwu_star : w_u ∈ K.closedStar v := by
            refine hConeCombStar d hd 0 (a₁ / S) (a₂ / S) (a₃ / S) le_rfl
              (div_nonneg ha₁ (le_of_lt hS_pos))
              (div_nonneg ha₂ (le_of_lt hS_pos))
              (div_nonneg ha₃ (le_of_lt hS_pos)) ?_
            have hS_ne : S ≠ 0 := ne_of_gt hS_pos
            calc 0 + a₁ / S + a₂ / S + a₃ / S = (a₁ + a₂ + a₃) / S := by ring
              _ = S / S := rfl
              _ = 1 := div_self hS_ne
          have hwu_v0 : w_u v = 0 := by
            change 0 * (Pi.single v (1 : ℝ) : Fin K.n → ℝ) v +
              (a₁ / S) * (w_of d.1) v + (a₂ / S) * (w_of d.2.1) v +
              (a₃ / S) * (w_of d.2.2) v = 0
            rw [hw1_0, hw2_0, hw3_0]
            ring
          have hL_wu : L_v w_u = S⁻¹ • u := by
            dsimp only [w_u]
            simp only [map_add, map_smul, hLv0, hLw1, hLw2, hLw3, smul_zero, zero_add,
              smul_smul]
            have hc1 : (a₁ / S) * τ_of d.1 = S⁻¹ * μ₁ := by
              dsimp only [a₁]
              field_simp [ne_of_gt hτ₁, ne_of_gt hS_pos]
            have hc2 : (a₂ / S) * τ_of d.2.1 = S⁻¹ * μ₂ := by
              dsimp only [a₂]
              field_simp [ne_of_gt hτ₂, ne_of_gt hS_pos]
            have hc3 : (a₃ / S) * τ_of d.2.2 = S⁻¹ * μ₃ := by
              dsimp only [a₃]
              field_simp [ne_of_gt hτ₃, ne_of_gt hS_pos]
            rw [hc1, hc2, hc3, hu_eq]
            ext i
            change (S⁻¹ * μ₁) * d.1 i + (S⁻¹ * μ₂) * d.2.1 i + (S⁻¹ * μ₃) * d.2.2 i =
              S⁻¹ * (μ₁ * d.1 i + μ₂ * d.2.1 i + μ₃ * d.2.2 i)
            ring
          obtain ⟨hwv_lt1, w₀, hw₀_star, hw₀_v0, hLw_proj⟩ := hLinkProj w hw hy0
          have h1wv_pos : 0 < 1 - w v := by linarith
          have hwv_nonneg : 0 ≤ w v := by
            rcases hw with ⟨t_w, _, _, hw_simp⟩
            exact hw_simp.1 v
          have hru_eq_y : r • u = y := by
            dsimp only [u]
            rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
          have hLw0_u : L_v w₀ = (r / (1 - w v)) • u := by
            have h1 : (1 - w v) • L_v w₀ = r • u := by
              rw [← hLw_proj, hru_eq_y]
            calc L_v w₀ = (1 - w v)⁻¹ • ((1 - w v) • L_v w₀) := by
                  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt h1wv_pos), one_smul]
              _ = (1 - w v)⁻¹ • (r • u) := by rw [h1]
              _ = (r / (1 - w v)) • u := by
                  rw [smul_smul, inv_mul_eq_div]
          have hu_dom : RayHitDom u := hSurfRayDom u hu_carr
          have hEq_wu : S⁻¹ = τ_of u :=
            ((hRaySpec hu_dom).2 S⁻¹ w_u (inv_pos.mpr hS_pos) hwu_star hwu_v0 hL_wu).1
          have hEq_w0 : r / (1 - w v) = τ_of u :=
            ((hRaySpec hu_dom).2 (r / (1 - w v)) w₀ (div_pos hr_pos h1wv_pos)
              hw₀_star hw₀_v0 hLw0_u).1
          have hInvEq : S⁻¹ = r / (1 - w v) := hEq_wu.trans hEq_w0.symm
          have hrS_eq : r * S = 1 - w v := by
            have hS_ne : S ≠ 0 := ne_of_gt hS_pos
            have h1wv_ne : 1 - w v ≠ 0 := ne_of_gt h1wv_pos
            field_simp [hS_ne, h1wv_ne] at hInvEq
            linarith
          have hrS_le1 : r * S ≤ 1 := by linarith
          refine ⟨d, hd, r * a₁, r * a₂, r * a₃,
            mul_nonneg (le_of_lt hr_pos) ha₁,
            mul_nonneg (le_of_lt hr_pos) ha₂,
            mul_nonneg (le_of_lt hr_pos) ha₃,
            by dsimp only [S] at hrS_le1; linarith, ?_⟩
          have hm1 : (r * a₁) * τ_of d.1 = r * μ₁ := by
            dsimp only [a₁]
            rw [mul_assoc, div_mul_cancel₀ μ₁ (ne_of_gt hτ₁)]
          have hm2 : (r * a₂) * τ_of d.2.1 = r * μ₂ := by
            dsimp only [a₂]
            rw [mul_assoc, div_mul_cancel₀ μ₂ (ne_of_gt hτ₂)]
          have hm3 : (r * a₃) * τ_of d.2.2 = r * μ₃ := by
            dsimp only [a₃]
            rw [mul_assoc, div_mul_cancel₀ μ₃ (ne_of_gt hτ₃)]
          rw [← hru_eq_y, hu_eq]
          ext i
          change r * (μ₁ * d.1 i + μ₂ * d.2.1 i + μ₃ * d.2.2 i) =
            (r * a₁) * (τ_of d.1 * d.1 i) + (r * a₂) * (τ_of d.2.1 * d.2.1 i) +
              (r * a₃) * (τ_of d.2.2 * d.2.2 i)
          calc r * (μ₁ * d.1 i + μ₂ * d.2.1 i + μ₃ * d.2.2 i)
              = (r * μ₁) * d.1 i + (r * μ₂) * d.2.1 i + (r * μ₃) * d.2.2 i := by ring
            _ = ((r * a₁) * τ_of d.1) * d.1 i + ((r * a₂) * τ_of d.2.1) * d.2.1 i +
                ((r * a₃) * τ_of d.2.2) * d.2.2 i := by rw [hm1, hm2, hm3]
            _ = (r * a₁) * (τ_of d.1 * d.1 i) + (r * a₂) * (τ_of d.2.1 * d.2.1 i) +
                (r * a₃) * (τ_of d.2.2 * d.2.2 i) := by ring

    let φ_v : (Fin K.n → ℝ) → R3 := fun w => G (L_v w)
    have hMaps_Lv : Set.MapsTo L_v (K.closedStar v) Y_cone := by
      intro w hw
      rw [hY_eq]
      exact Set.mem_image_of_mem L_v hw

    have hCont_φ : ContinuousOn φ_v (K.closedStar v) :=
      hPA_G.1.comp hCont_Lv.continuousOn hMaps_Lv

    have hMaps_φ : Set.MapsTo φ_v (K.closedStar v) X_dom :=
      hMaps_G.comp hMaps_Lv

    have hSimplexPA : ∀ t ∈ K.tets, v ∈ zhTetFinset t →
        IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t) := by
      intro t ht hv_t
      obtain ⟨E, E_inv, hLeft_E, hRight_E, hE_formula⟩ :=
        hTetAff (L_v (Pi.single t.1 1)) (L_v (Pi.single t.2.1 1))
          (L_v (Pi.single t.2.2.1 1)) (L_v (Pi.single t.2.2.2 1)) (hDetLv t ht hv_t)
      have hLv_embed : ∀ u : R3, L_v (zhStdTetEmbed K.n t u) = E u := by
        intro u
        rw [hE_formula u]
        dsimp only [zhStdTetEmbed, zhTetBaryComb]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_add, map_smul]
      have hCompEq : φ_v ∘ zhStdTetEmbed K.n t = G ∘ E := by
        funext u
        change G (L_v (zhStdTetEmbed K.n t u)) = G (E u)
        rw [hLv_embed u]
      rw [hCompEq]
      have hGE_Einv : (G ∘ E) ∘ E_inv = G := by
        funext y
        change G (E (E_inv y)) = G y
        rw [hRight_E y]
      have hPA_pull : IsPiecewiseAffineMapOn (E_inv '' Y_cone) (G ∘ E) := by
        refine poly_cell_partition_restriction_and_pullback.2
          Y_cone E_inv E (G ∘ E) hRight_E hLeft_E ?_
        rwa [hGE_Einv]
      have hStd_sub : stdTetSet3 ⊆ E_inv '' Y_cone := by
        intro u hu
        have hw_star : zhStdTetEmbed K.n t u ∈ K.closedStar v :=
          ⟨t, ht, hv_t, hStdMem t ht u hu⟩
        have hEu_Y : E u ∈ Y_cone := by
          rw [← hLv_embed u]
          exact hMaps_Lv hw_star
        exact ⟨E u, hEu_Y, hLeft_E u⟩
      exact poly_cell_partition_restriction_and_pullback.1
        stdTetSet3 (E_inv '' Y_cone) cells_std (G ∘ E) hPart_std hStd_sub hPA_pull

    have hLeft_inv : ∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w := by
      intro w hw
      have hLw_Y : L_v w ∈ Y_cone := hMaps_Lv hw
      have hψ_star : ψ_v (φ_v w) ∈ K.closedStar v := hMaps_ψ (hMaps_φ hw)
      have hL_eq : L_v (ψ_v (φ_v w)) = L_v w := hTgt_right (L_v w) hLw_Y
      exact hInjLv hψ_star hw hL_eq

    have hRight_inv : ∀ x ∈ X_dom, φ_v (ψ_v x) = x :=
      fun x hx => (hDom_props x hx).2.1

    have hφ_apex : φ_v (Pi.single v 1) = 0 := by
      change G (L_v (Pi.single v 1)) = 0
      rw [hLv0, hG0]

    have hLink_img : φ_v '' {w ∈ K.closedStar v | w v = 0} =
        {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ P x} := by
      ext x
      constructor
      · rintro ⟨w, ⟨hw_star, hw_v0⟩, rfl⟩
        have hx_dom : φ_v w ∈ X_dom := hMaps_φ hw_star
        have hψ_eq : ψ_v (φ_v w) = w := hLeft_inv w hw_star
        have hv_val : (ψ_v (φ_v w)) v = 1 - bdryCubeNorm (φ_v w) :=
          (hDom_props (φ_v w) hx_dom).2.2
        rw [hψ_eq, hw_v0] at hv_val
        have hnorm1 : bdryCubeNorm (φ_v w) = 1 := by linarith
        exact ⟨(hBdry1_iff (φ_v w)).mpr hnorm1, hx_dom.2⟩
      · rintro ⟨hx_bdry, hx_P⟩
        have hx_dom : x ∈ X_dom := ⟨hx_bdry.1, hx_P⟩
        have hnorm1 : bdryCubeNorm x = 1 := (hBdry1_iff x).mp hx_bdry
        refine ⟨ψ_v x, ⟨hMaps_ψ hx_dom, ?_⟩, hRight_inv x hx_dom⟩
        rw [(hDom_props x hx_dom).2.2, hnorm1, sub_self]

    exact ⟨φ_v, ψ_v, hCont_φ, hPA_ψ, hSimplexPA, hMaps_φ, hMaps_ψ,
      hLeft_inv, hRight_inv, hφ_apex, hLink_img, hZ2_iff⟩

  refine ⟨?_, ?_⟩
  · 
    intro hCube_sub
    obtain ⟨tris, hConf, hCarr, hFaces, hPlanes⟩ :=
      cube_bdry_sign_definite_conforming_triangulation conePlanes
    have hδ_sub : {x : R3 | x ∈ closedCube3 δ ∧ True} ⊆ L_v '' K.closedStar v :=
      fun x hx => hCube_sub hx.1
    have hCarr_true : surfCarrier tris = {u : R3 | u ∈ plCubeBdry 1 ∧ True} := by
      ext u
      simp [hCarr]
    obtain ⟨φ_v, ψ_v, hCont_φ, hPA_ψ, hSimplexPA, hMaps_φ, hMaps_ψ,
        hLeft_inv, hRight_inv, hφ_apex, hLink_img, _⟩ :=
      hBuild (fun _ => True) tris trivial (fun _ _ _ => Iff.rfl) (fun _ _ => trivial)
        hδ_sub hConf hCarr_true hFaces hPlanes
    have hX1 : {x : R3 | x ∈ closedCube3 1 ∧ True} = closedCube3 1 := by
      ext x
      simp
    have hB1 : {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ True} = closedCube3 1 \ openCube3 1 := by
      ext x
      simp
    rw [hX1] at hPA_ψ hMaps_φ hMaps_ψ hRight_inv
    rw [hB1] at hLink_img
    exact ⟨φ_v, ψ_v, hCont_φ, hPA_ψ, hSimplexPA, hMaps_φ, hMaps_ψ,
      hLeft_inv, hRight_inv, hφ_apex, hLink_img⟩

  · 
    rintro ⟨hStar_upper, hHalfCube_sub, hBdry_eq⟩
    let e2_plane : R3 × ℝ := (BraidClosure.mkR3 0 0 1, (0 : ℝ))
    let planes_plus : List (R3 × ℝ) := e2_plane :: conePlanes
    obtain ⟨tris, hConf_all, hCarr_all, hFaces_all, hPlanes_all⟩ :=
      cube_bdry_sign_definite_conforming_triangulation planes_plus
    obtain ⟨tris_plus, hConf_plus, hCarr_plus, hFaces_plus, hVerts_nonneg, hPlanes_plus⟩ :=
      hFilterPlus planes_plus tris (by simp [planes_plus, e2_plane]) hConf_all hCarr_all
        hFaces_all hPlanes_all
    have hP0 : (0 : ℝ) ≤ (0 : R3) 2 := le_rfl
    have hP_ray : ∀ (c : ℝ), 0 < c → ∀ x : R3, 0 ≤ (c • x) 2 ↔ 0 ≤ x 2 := by
      intro c hc x
      change 0 ≤ c * x 2 ↔ 0 ≤ x 2
      exact mul_nonneg_iff_of_pos_left hc
    have hP_star : ∀ w ∈ K.closedStar v, 0 ≤ (L_v w) 2 :=
      fun w hw => hStar_upper (Set.mem_image_of_mem L_v hw)
    have hPlanes_cone : ∀ d ∈ tris_plus, ∀ p ∈ conePlanes,
        (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x) :=
      fun d hd p hp => hPlanes_plus d hd p (by simp [planes_plus, hp])
    obtain ⟨φ_v, ψ_v, hCont_φ, hPA_ψ, hSimplexPA, hMaps_φ, hMaps_ψ,
        hLeft_inv, hRight_inv, hφ_apex, hLink_img, hZ2_iff⟩ :=
      hBuild (fun x => 0 ≤ x 2) tris_plus hP0 hP_ray hP_star
        hHalfCube_sub hConf_plus hCarr_plus hFaces_plus hPlanes_cone
    have hZ2_zero := hZ2_iff hVerts_nonneg
    have hFloor_img : φ_v '' (K.closedStar v ∩ K.bdryCarrier) =
        {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
      rw [hBdry_eq]
      ext x
      constructor
      · rintro ⟨w, ⟨hw_star, hw_z0⟩, rfl⟩
        have hx_hp : φ_v w ∈ {z : R3 | z ∈ closedCube3 1 ∧ 0 ≤ z 2} := hMaps_φ hw_star
        refine ⟨hx_hp.1, ?_⟩
        rw [← hZ2_zero (φ_v w) hx_hp, hLeft_inv w hw_star]
        exact hw_z0
      · rintro ⟨hx1, hx2⟩
        have hx_hp : x ∈ {z : R3 | z ∈ closedCube3 1 ∧ 0 ≤ z 2} :=
          ⟨hx1, le_of_eq hx2.symm⟩
        refine ⟨ψ_v x, ⟨hMaps_ψ hx_hp, ?_⟩, hRight_inv x hx_hp⟩
        exact (hZ2_zero x hx_hp).mpr hx2
    exact ⟨φ_v, ψ_v, hCont_φ, hPA_ψ, hSimplexPA, hMaps_φ, hMaps_ψ,
      hLeft_inv, hRight_inv, hφ_apex, hFloor_img, hLink_img⟩


theorem pullback_kuhn_shell_triangulation : ∀ (h h_inv : R3 → R3) (ι₃ : Torus3 → R3),
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      ContinuousOn ι₃ (punctureBox3 (1 / 32))ᶜ →
      Set.MapsTo ι₃ (punctureBox3 (1 / 32))ᶜ (openCube3 2) →
      (∀ x ∈ closedCube3 (1 / 8), ι₃ (torus3Proj x) = x) →
      (∀ p ∈ (punctureBox3 (1 / 32))ᶜ,
        ∃ (U : Set Torus3) (ψ_loc : R3 → Torus3),
          IsOpen U ∧ p ∈ U ∧ U ⊆ (punctureBox3 (1 / 32))ᶜ ∧
          IsOpen (ι₃ '' U) ∧
          ContinuousOn ψ_loc (ι₃ '' U) ∧
          (∀ q ∈ U, ψ_loc (ι₃ q) = q) ∧
          (∀ y ∈ ι₃ '' U, ι₃ (ψ_loc y) = y)) →
      ∃ (K₀ : ZHCombMan3)
        (Q_buf : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n))
        (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
        (ψ_buf : R3 → (Fin K₀.n → ℝ))
        (φ_buf : (Fin K₀.n → ℝ) → R3)
        (A_t0 : R3 →ᵃ[ℝ] R3)
        (w_t0 : Fin 4 → R3)
        (Φ₀ : (Fin K₀.n → ℝ) → Torus3)
        (Φ₀_inv : Torus3 → (Fin K₀.n → ℝ)),
        IsZHOrientablePLMan3 K₀ ∧
        IsPBTCValidBuffer K₀ Q_buf t₀ ψ_buf φ_buf A_t0 ∧
        ContinuousOn Φ₀ K₀.carrier ∧
        ContinuousOn Φ₀_inv (Φ₀ '' K₀.carrier) ∧
        Set.MapsTo Φ₀_inv (Φ₀ '' K₀.carrier) K₀.carrier ∧
        (∀ w ∈ K₀.carrier, Φ₀_inv (Φ₀ w) = w) ∧
        (∀ p ∈ Φ₀ '' K₀.carrier, Φ₀ (Φ₀_inv p) = p) ∧
        Φ₀ '' K₀.bdryCarrier ⊆ pbtcOpenPuncture3 (1 / 16) \ punctureBox3 (3 / 64) ∧
        (pbtcOpenPuncture3 (1 / 16))ᶜ ⊆ Φ₀ '' (K₀.carrier \ K₀.bdryCarrier) ∧
        (∀ t ∈ Q_buf, ∀ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
          Φ₀ w ∉ pbtcOpenPuncture3 (1 / 4)) ∧
        ((1 / 4 : ℝ) • ∑ j : Fin 4, w_t0 j) = h 0 ∧
        Φ₀ (zhTetBaryComb K₀.n t₀ (fun _ => 1 / 4)) = 0 ∧
        (∀ lam : Fin 4 → ℝ,
          (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
          Φ₀ (zhTetBaryComb K₀.n t₀ lam) = torus3Proj (h_inv (∑ j : Fin 4, lam j • w_t0 j))) :=
by
  classical
  intro h h_inv ι₃ hCont_h hCont_hinv hLeft_h hRight_h hCont_ι₃ hMaps_ι₃ hSec_ι₃ hLoc_ι₃

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hq1_sub : ∀ a b : ℝ, q1 (a - b) = q1 a - q1 b :=
    fun a b => QuotientAddGroup.mk_sub _ a b
  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := by
    intro k
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
  have hq1_norm : ∀ u : ℝ, |u| ≤ 1 / 2 → ‖q1 u‖ = |u| := by
    intro u hu
    exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by rwa [abs_one])
  have hCenter_eq : pbtcPunctureCenter = (q1 (1 / 2), q1 (1 / 2), q1 (1 / 2)) := rfl

  have hDist_punc : ∀ p : Torus3,
      dist p pbtcPunctureCenter =
        max ‖p.1 - q1 (1 / 2)‖ (max ‖p.2.1 - q1 (1 / 2)‖ ‖p.2.2 - q1 (1 / 2)‖) := by
    intro p
    rw [hCenter_eq, Prod.dist_eq, Prod.dist_eq]
    simp only [dist_eq_norm]

  have hLift_coord : ∀ a : AddCircle (1 : ℝ),
      ∃ s : ℝ, q1 s = a ∧ |s - 1 / 2| = ‖a - q1 (1 / 2)‖ := by
    intro a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    let m : ℤ := round (t - 1 / 2)
    let s : ℝ := t - (m : ℝ)
    have hs_q1 : q1 s = q1 t := by
      change q1 (t - (m : ℝ)) = q1 t
      rw [hq1_sub, hq1_int m, sub_zero]
    have hs_sub : s - 1 / 2 = (t - 1 / 2) - (m : ℝ) := by dsimp [s]; ring
    have hs_abs_le : |s - 1 / 2| ≤ 1 / 2 := by
      rw [hs_sub]
      exact abs_sub_round (t - 1 / 2)
    have hs_diff_q1 : q1 t - q1 (1 / 2) = q1 (s - 1 / 2) := by
      rw [← hs_q1, ← hq1_sub]
    refine ⟨s, hs_q1, ?_⟩
    rw [hs_diff_q1, hq1_norm (s - 1 / 2) hs_abs_le]

  have hPuncClosed : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      punctureBox3 r = Metric.closedBall pbtcPunctureCenter r := by
    intro r _ hr_hi
    ext p
    rw [Metric.mem_closedBall, hDist_punc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hcoord : ∀ i : Fin 3, ‖q1 (x i) - q1 (1 / 2)‖ ≤ r := by
        intro i
        rw [← hq1_sub, hq1_norm (x i - 1 / 2) (le_trans (hx i) hr_hi)]
        exact hx i
      exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
    · intro hp
      obtain ⟨s₀, hs₀_eq, hs₀_abs⟩ := hLift_coord p.1
      obtain ⟨s₁, hs₁_eq, hs₁_abs⟩ := hLift_coord p.2.1
      obtain ⟨s₂, hs₂_eq, hs₂_abs⟩ := hLift_coord p.2.2
      have h0 : ‖p.1 - q1 (1 / 2)‖ ≤ r := le_trans (le_max_left _ _) hp
      have h1 : ‖p.2.1 - q1 (1 / 2)‖ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hp)
      have h2 : ‖p.2.2 - q1 (1 / 2)‖ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp)
      refine ⟨BraidClosure.mkR3 s₀ s₁ s₂, ?_, ?_⟩
      · intro i
        fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact hs₀_abs.trans_le h0
        · exact hs₁_abs.trans_le h1
        · exact hs₂_abs.trans_le h2
      · rcases p with ⟨p₀, p₁, p₂⟩
        dsimp [torus3Proj, BraidClosure.mkR3]
        exact Prod.ext hs₀_eq (Prod.ext hs₁_eq hs₂_eq)

  have hPuncOpen : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      pbtcOpenPuncture3 r = Metric.ball pbtcPunctureCenter r := by
    intro r _ hr_hi
    ext p
    rw [Metric.mem_ball, hDist_punc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hcoord : ∀ i : Fin 3, ‖q1 (x i) - q1 (1 / 2)‖ < r := by
        intro i
        rw [← hq1_sub, hq1_norm (x i - 1 / 2) (le_trans (le_of_lt (hx i)) hr_hi)]
        exact hx i
      exact max_lt (hcoord 0) (max_lt (hcoord 1) (hcoord 2))
    · intro hp
      obtain ⟨s₀, hs₀_eq, hs₀_abs⟩ := hLift_coord p.1
      obtain ⟨s₁, hs₁_eq, hs₁_abs⟩ := hLift_coord p.2.1
      obtain ⟨s₂, hs₂_eq, hs₂_abs⟩ := hLift_coord p.2.2
      have h0 : ‖p.1 - q1 (1 / 2)‖ < r := lt_of_le_of_lt (le_max_left _ _) hp
      have h1 : ‖p.2.1 - q1 (1 / 2)‖ < r := lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) hp)
      have h2 : ‖p.2.2 - q1 (1 / 2)‖ < r := lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_right _ _) hp)
      refine ⟨BraidClosure.mkR3 s₀ s₁ s₂, ?_, ?_⟩
      · intro i
        fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact hs₀_abs.trans_lt h0
        · exact hs₁_abs.trans_lt h1
        · exact hs₂_abs.trans_lt h2
      · rcases p with ⟨p₀, p₁, p₂⟩
        dsimp [torus3Proj, BraidClosure.mkR3]
        exact Prod.ext hs₀_eq (Prod.ext hs₁_eq hs₂_eq)

  have hOrigin_sep : ∀ x ∈ closedCube3 (1 / 8),
      3 / 8 ≤ dist (torus3Proj x) pbtcPunctureCenter := by
    intro x hx
    have hx0 : |x 0| ≤ 1 / 8 := hx 0
    rcases abs_le.mp hx0 with ⟨hx0_lo, hx0_hi⟩
    have hnorm0 : 3 / 8 ≤ ‖q1 (x 0) - q1 (1 / 2)‖ := by
      rcases le_or_gt 0 (x 0) with hnn | hneg
      · have habs : |x 0 - 1 / 2| = 1 / 2 - x 0 := by
          rw [abs_of_nonpos (by linarith)]
          ring
        rw [← hq1_sub, hq1_norm (x 0 - 1 / 2) (by rw [habs]; linarith), habs]
        linarith
      · have hq1_shift : q1 (x 0) - q1 (1 / 2) = q1 (x 0 + 1 / 2) := by
          have hsub1 : (x 0 + 1 / 2) - (x 0 - 1 / 2) = ((1 : ℤ) : ℝ) := by
            push_cast
            ring
          have h1 : q1 (x 0 + 1 / 2) - q1 (x 0 - 1 / 2) = 0 := by
            rw [← hq1_sub, hsub1, hq1_int 1]
          rw [← hq1_sub, (sub_eq_zero.mp h1).symm]
        have habs : |x 0 + 1 / 2| = 1 / 2 + x 0 := by
          rw [abs_of_pos (by linarith)]
          ring
        rw [hq1_shift, hq1_norm (x 0 + 1 / 2) (by rw [habs]; linarith), habs]
        linarith
    rw [hDist_punc]
    exact le_trans hnorm0 (le_max_left _ _)

  have hGeneric_cut : ∀ {N : ℕ} (u₀ : Fin N → ℝ),
      ∃ c ∈ Set.Ioo (13 / 256 : ℝ) (15 / 256), ∀ v : Fin N, u₀ v ≠ c := by
    intro N u₀
    have hInf : ((Set.Ioo (13 / 256 : ℝ) (15 / 256)) \ Set.range u₀).Infinite :=
      (Set.Ioo_infinite (by norm_num : (13 / 256 : ℝ) < 15 / 256)).sdiff (Set.finite_range u₀)
    obtain ⟨c, hc_mem, hc_not_range⟩ := hInf.nonempty
    exact ⟨c, hc_mem, fun v hEq => hc_not_range ⟨v, hEq⟩⟩

  obtain ⟨hKuhn_part, K_col, m_col, Q_col, t₀_col, ψ_col, φ_col, A_t0,
      hInj_mcol, hNodup_col, hNoOrph_col, hBounds_col, hTets_col, hCover_col,
      hQcol_props, ht₀_col_mem, ht₀_col_map, hPA_ψcol, hCont_φcol,
      hMaps_ψcol, hMaps_φcol, hLeft_col, hRight_col, hInter_col,
      hInj_At0, hSub_At0, hAt0_embed⟩ :=
    kuhn_grid_partition_and_buffer_chart

  have hPunc32_eq : punctureBox3 (1 / 32) = Metric.closedBall pbtcPunctureCenter (1 / 32) :=
    hPuncClosed (1 / 32) (by norm_num) (by norm_num)
  have hCont_ι₃' : ContinuousOn ι₃ (Metric.closedBall pbtcPunctureCenter (1 / 32))ᶜ := by
    rwa [← hPunc32_eq]
  have hMaps_ι₃' : Set.MapsTo ι₃ (Metric.closedBall pbtcPunctureCenter (1 / 32))ᶜ (openCube3 2) := by
    rwa [← hPunc32_eq]
  have hLoc_ι₃' : ∀ p ∈ (Metric.closedBall pbtcPunctureCenter (1 / 32))ᶜ,
      ∃ (U : Set Torus3) (ψ_loc : R3 → Torus3),
        IsOpen U ∧ p ∈ U ∧ U ⊆ (Metric.closedBall pbtcPunctureCenter (1 / 32))ᶜ ∧
        IsOpen (ι₃ '' U) ∧
        ContinuousOn ψ_loc (ι₃ '' U) ∧
        (∀ q ∈ U, ψ_loc (ι₃ q) = q) ∧
        (∀ y ∈ ι₃ '' U, ι₃ (ψ_loc y) = y) := by
    simpa only [← hPunc32_eq] using hLoc_ι₃

  obtain ⟨ε, K_raw, m_of, ι_col, Φ_raw, Φ_raw_inv,
      hε_pos, hNodup_raw, hNoOrph_raw, hTets_raw, hStar24_raw, hOsc_raw,
      hCont_Φraw, _, _, hLeft_Φraw, _,
      hExtCov_raw, hInj_ιcol, hVert_ιcol, hMapTets_col, hFull_Qcol, hEval_col⟩ :=
    etale_pullback_kuhn_raw_complex h h_inv ι₃ K_col m_col Q_col
      hCont_h hCont_hinv hLeft_h hRight_h
      hCont_ι₃' hMaps_ι₃' hSec_ι₃ hOrigin_sep hLoc_ι₃'
      hInj_mcol hNodup_col hNoOrph_col hBounds_col hTets_col hCover_col hQcol_props
      (fun c₀ ε' hε' => ⟨(hKuhn_part c₀ ε' hε').2.1, (hKuhn_part c₀ ε' hε').2.2⟩)

  let w_t0 : Fin 4 → R3 := fun j => pkstGridPt (h 0) ε (pkstIdTetVert j)
  have hw_bary : ((1 / 4 : ℝ) • ∑ j : Fin 4, w_t0 j) = h 0 :=
    (hKuhn_part (h 0) ε hε_pos).1

  let u₀ : Fin K_raw.n → ℝ := fun v => dist (Φ_raw (Pi.single v 1)) pbtcPunctureCenter
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, hc_reg⟩ := hGeneric_cut u₀

  have hStar_above_c : ∀ v : Fin K_raw.n, c < u₀ v → IsPKSTFullStar24 K_raw m_of v := by
    intro v hv
    exact hStar24_raw v (lt_trans hc_lo hv)

  have hCol_above_c : ∀ v : Fin K_col.n, m_of (ι_col v) = m_col v ∧ c < u₀ (ι_col v) := by
    intro v
    rcases hVert_ιcol v with ⟨hm_eq, hmem_cube16⟩
    refine ⟨hm_eq, ?_⟩
    rcases hmem_cube16 with ⟨x, hx16, hx_eq⟩
    have hx8 : x ∈ closedCube3 (1 / 8) := fun i => le_trans (le_of_lt (hx16 i)) (by norm_num)
    have hsep : 3 / 8 ≤ u₀ (ι_col v) := by
      dsimp [u₀]
      rw [← hx_eq]
      exact hOrigin_sep x hx8
    linarith

  obtain ⟨K₀, ι_col₀, φ_buf, ι_carr,
      hNe_K₀, hNodup_K₀, hCard4_K₀, hNoOrph_K₀, hFaceMult_K₀, hOri_K₀,
      hValidBuf_K₀, hInj_ιcol₀, hPush_comm, hInj_ιcarr,
      hImgCarr_K₀, hImgBdry_K₀, hStars_K₀⟩ :=
    kuhn_superlevel_133_truncation_and_local_stars
      K_raw m_of u₀ c K_col m_col Q_col t₀_col ψ_col φ_col A_t0 ι_col
      hNodup_raw hNoOrph_raw hTets_raw hc_reg hStar_above_c
      hInj_mcol hNodup_col (fun t ht => (hQcol_props t ht).1) ht₀_col_mem
      hPA_ψcol hCont_φcol hMaps_ψcol hMaps_φcol hLeft_col hRight_col hInter_col
      hInj_At0 hSub_At0 hAt0_embed hInj_ιcol hCol_above_c hMapTets_col hFull_Qcol

  let Q_buf := Q_col.map (pbtcMapTet ι_col₀)
  let t₀ := pbtcMapTet ι_col₀ t₀_col
  let ψ_buf := pbtcPushLinear ι_col₀ ∘ ψ_col

  have hMan_K₀ : IsZHOrientablePLMan3 K₀ := by
    refine ⟨hNe_K₀, hNodup_K₀, hCard4_K₀, hNoOrph_K₀, hFaceMult_K₀, hOri_K₀, ?_⟩
    intro v
    rcases hStars_K₀ v with ⟨hInt_L, hBdry_L⟩
    refine ⟨?_, ?_⟩
    · intro hv_int
      obtain ⟨L_v, δ, hδ, hLv0, hLv_inj, hLv_det, hLv_cube⟩ := hInt_L hv_int
      exact (star_shaped_simplicial_cone_cube_and_halfcube_charts
        K₀ v L_v δ hNodup_K₀ hCard4_K₀ (hNoOrph_K₀ v) hδ hLv0 hLv_inj hLv_det).1 hLv_cube
    · intro hv_bdry
      obtain ⟨L_v, δ, hδ, hLv0, hLv_inj, hLv_det, hLv_sub, hLv_hplus, hLv_bdry⟩ := hBdry_L hv_bdry
      exact (star_shaped_simplicial_cone_cube_and_halfcube_charts
        K₀ v L_v δ hNodup_K₀ hCard4_K₀ (hNoOrph_K₀ v) hδ hLv0 hLv_inj hLv_det).2
        ⟨hLv_sub, hLv_hplus, hLv_bdry⟩

  let Φ₀ : (Fin K₀.n → ℝ) → Torus3 := fun w => Φ_raw (ι_carr w)

  have hCont_ιcarr : Continuous ι_carr := by
    have hEq : (ι_carr : (Fin K₀.n → ℝ) → (Fin K_raw.n → ℝ)) =
        fun w => ∑ i : Fin K₀.n, w i • ι_carr (Pi.single i 1) := by
      funext w
      have hw_sum : w = ∑ i : Fin K₀.n, w i • Pi.single i (1 : ℝ) := by
        ext k
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      conv_lhs => rw [hw_sum]
      rw [map_sum]
      simp only [map_smul]
    rw [hEq]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

  have hMaps_ιcarr : Set.MapsTo ι_carr K₀.carrier K_raw.carrier := by
    intro w hw
    have hmem : ι_carr w ∈ ι_carr '' K₀.carrier := Set.mem_image_of_mem ι_carr hw
    rw [hImgCarr_K₀] at hmem
    exact hmem.1

  have hCont_Φ₀ : ContinuousOn Φ₀ K₀.carrier :=
    hCont_Φraw.comp hCont_ιcarr.continuousOn hMaps_ιcarr

  have hInj_Φ₀ : Set.InjOn Φ₀ K₀.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    dsimp [Φ₀] at hEq
    have hEq_raw : ι_carr w₁ = ι_carr w₂ := by
      calc ι_carr w₁ = Φ_raw_inv (Φ_raw (ι_carr w₁)) := (hLeft_Φraw _ (hMaps_ιcarr hw₁)).symm
        _ = Φ_raw_inv (Φ_raw (ι_carr w₂)) := by rw [hEq]
        _ = ι_carr w₂ := hLeft_Φraw _ (hMaps_ιcarr hw₂)
    exact hInj_ιcarr hw₁ hw₂ hEq_raw

  have hComp_simp : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    have hClosed : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          (⋂ i : Fin n₀, {w : Fin n₀ → ℝ | 0 ≤ w i}) ∩
          ({w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} ∩
           ⋂ i : Fin n₀, {w : Fin n₀ → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp [zhSimplexCarrier]
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
         (isClosed_iInter fun i => ?_))
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n₀ => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
      hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ k : Fin n₀, w k :=
      Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
    linarith [hw.2.1]

  have hComp_K₀ : IsCompact K₀.carrier := by
    have hEq : K₀.carrier = ⋃ t ∈ K₀.tets.toFinset, zhSimplexCarrier K₀.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K₀.tets.toFinset.finite_toSet.isCompact_biUnion fun t _ =>
      hComp_simp K₀.n (zhTetFinset t)

  let Φ₀_inv : Torus3 → (Fin K₀.n → ℝ) := fun p =>
    if hp : ∃ w ∈ K₀.carrier, Φ₀ w = p then Classical.choose hp else 0

  have hLeft_Φ₀ : ∀ w ∈ K₀.carrier, Φ₀_inv (Φ₀ w) = w := by
    intro w hw
    have hex : ∃ w' ∈ K₀.carrier, Φ₀ w' = Φ₀ w := ⟨w, hw, rfl⟩
    dsimp [Φ₀_inv]
    simp only [hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨hw', hEq⟩
    exact hInj_Φ₀ hw' hw hEq

  have hMaps_Φ₀inv : Set.MapsTo Φ₀_inv (Φ₀ '' K₀.carrier) K₀.carrier := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hLeft_Φ₀ w hw]
    exact hw

  have hRight_Φ₀ : ∀ p ∈ Φ₀ '' K₀.carrier, Φ₀ (Φ₀_inv p) = p := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hLeft_Φ₀ w hw]

  have hCont_Φ₀inv : ContinuousOn Φ₀_inv (Φ₀ '' K₀.carrier) := by
    rw [continuousOn_iff_isClosed]
    intro F hClosed_F
    have hComp_KF : IsCompact (K₀.carrier ∩ F) := hComp_K₀.inter_right hClosed_F
    have hClosed_img : IsClosed (Φ₀ '' (K₀.carrier ∩ F)) :=
      (hComp_KF.image_of_continuousOn (hCont_Φ₀.mono Set.inter_subset_left)).isClosed
    refine ⟨Φ₀ '' (K₀.carrier ∩ F), hClosed_img, ?_⟩
    ext p
    constructor
    · rintro ⟨hpF, w, hw, rfl⟩
      rw [Set.mem_preimage, hLeft_Φ₀ w hw] at hpF
      exact ⟨⟨w, ⟨hw, hpF⟩, rfl⟩, Set.mem_image_of_mem Φ₀ hw⟩
    · rintro ⟨⟨w, ⟨hw, hwF⟩, rfl⟩, _⟩
      refine ⟨?_, Set.mem_image_of_mem Φ₀ hw⟩
      rw [Set.mem_preimage, hLeft_Φ₀ w hw]
      exact hwF

  let u_PL : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ v : Fin K_raw.n, w v * u₀ v

  have hSimplex_uPL_sum : ∀ {s : Finset (Fin K_raw.n)} {w : Fin K_raw.n → ℝ},
      w ∈ zhSimplexCarrier K_raw.n s →
      u_PL w = ∑ v ∈ s, w v * u₀ v ∧ ∑ v ∈ s, w v = 1 := by
    intro s w hw
    refine ⟨?_, ?_⟩
    · dsimp [u_PL]
      symm
      refine Finset.sum_subset (Finset.subset_univ s) ?_
      intro v _ hvs
      rw [hw.2.2 v hvs, zero_mul]
    · rw [← hw.2.1]
      refine Finset.sum_subset (Finset.subset_univ s) ?_
      intro v _ hvs
      exact hw.2.2 v hvs

  have hExists_pos_wt : ∀ {s : Finset (Fin K_raw.n)} {w : Fin K_raw.n → ℝ},
      w ∈ zhSimplexCarrier K_raw.n s → ∃ v ∈ s, 0 < w v := by
    intro s w hw
    obtain ⟨_, hw_sum_s⟩ := hSimplex_uPL_sum hw
    by_contra h_all0
    push Not at h_all0
    have h0 : ∀ v ∈ s, w v = 0 := fun v hv => le_antisymm (h_all0 v hv) (hw.1 v)
    have hsum0 : ∑ v ∈ s, w v = 0 := Finset.sum_eq_zero h0
    linarith

  have hBdry_collar : Φ₀ '' K₀.bdryCarrier ⊆ pbtcOpenPuncture3 (1 / 16) \ punctureBox3 (3 / 64) := by
    rw [hPuncOpen (1 / 16) (by norm_num) (by norm_num),
        hPuncClosed (3 / 64) (by norm_num) (by norm_num)]
    rintro _ ⟨w, hw_bdry, rfl⟩
    have hw_img : ι_carr w ∈ ι_carr '' K₀.bdryCarrier := Set.mem_image_of_mem ι_carr hw_bdry
    rw [hImgBdry_K₀] at hw_img
    rcases hw_img with ⟨⟨t_raw, ht_raw, hw_simp⟩, hu_eq_c⟩
    set w_raw := ι_carr w
    change u_PL w_raw = c at hu_eq_c
    obtain ⟨hu_sum_s, hw_sum_s⟩ := hSimplex_uPL_sum hw_simp
    obtain ⟨v_pos, hv_pos_mem, hv_pos_gt⟩ := hExists_pos_wt hw_simp
    have hex_lt : ∃ a ∈ zhTetFinset t_raw, u₀ a < c := by
      by_contra h_ge
      push Not at h_ge
      have h_gt : ∀ v ∈ zhTetFinset t_raw, c < u₀ v :=
        fun v hv => lt_of_le_of_ne (h_ge v hv) (hc_reg v).symm
      have hsum_lt : ∑ v ∈ zhTetFinset t_raw, w_raw v * c <
          ∑ v ∈ zhTetFinset t_raw, w_raw v * u₀ v := by
        refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v_pos, hv_pos_mem, ?_⟩
        · exact mul_le_mul_of_nonneg_left (le_of_lt (h_gt v hv)) (hw_simp.1 v)
        · exact mul_lt_mul_of_pos_left (h_gt v_pos hv_pos_mem) hv_pos_gt
      rw [← Finset.sum_mul, hw_sum_s, one_mul, ← hu_sum_s, hu_eq_c] at hsum_lt
      exact lt_irrefl c hsum_lt
    have hex_gt : ∃ b ∈ zhTetFinset t_raw, c < u₀ b := by
      by_contra h_le
      push Not at h_le
      have h_lt : ∀ v ∈ zhTetFinset t_raw, u₀ v < c :=
        fun v hv => lt_of_le_of_ne (h_le v hv) (hc_reg v)
      have hsum_lt : ∑ v ∈ zhTetFinset t_raw, w_raw v * u₀ v <
          ∑ v ∈ zhTetFinset t_raw, w_raw v * c := by
        refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v_pos, hv_pos_mem, ?_⟩
        · exact mul_le_mul_of_nonneg_left (le_of_lt (h_lt v hv)) (hw_simp.1 v)
        · exact mul_lt_mul_of_pos_left (h_lt v_pos hv_pos_mem) hv_pos_gt
      rw [← Finset.sum_mul, hw_sum_s, one_mul, ← hu_sum_s, hu_eq_c] at hsum_lt
      exact lt_irrefl c hsum_lt
    obtain ⟨a, ha_mem, ha_lt⟩ := hex_lt
    obtain ⟨b, hb_mem, hb_gt⟩ := hex_gt
    have hosc_a := abs_lt.mp (hOsc_raw t_raw ht_raw a ha_mem w_raw hw_simp)
    have hosc_b := abs_lt.mp (hOsc_raw t_raw ht_raw b hb_mem w_raw hw_simp)
    have hua : dist (Φ_raw (Pi.single a 1)) pbtcPunctureCenter = u₀ a := rfl
    have hub : dist (Φ_raw (Pi.single b 1)) pbtcPunctureCenter = u₀ b := rfl
    rw [hua] at hosc_a
    rw [hub] at hosc_b
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball]
      dsimp [Φ₀, w_raw] at hosc_a ⊢
      linarith [hosc_a.2]
    · rw [Metric.mem_closedBall, not_le]
      dsimp [Φ₀, w_raw] at hosc_b ⊢
      linarith [hosc_b.1]

  have hExt_cov : (pbtcOpenPuncture3 (1 / 16))ᶜ ⊆ Φ₀ '' (K₀.carrier \ K₀.bdryCarrier) := by
    rw [hPuncOpen (1 / 16) (by norm_num) (by norm_num)]
    intro p hp_compl
    have hp_ge : 1 / 16 ≤ dist p pbtcPunctureCenter := by
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at hp_compl
      exact hp_compl
    obtain ⟨t_raw, ht_raw, w_raw, hw_simp, hΦ_eq, hv_gt⟩ := hExtCov_raw p hp_ge
    obtain ⟨hu_sum_s, hw_sum_s⟩ := hSimplex_uPL_sum hw_simp
    obtain ⟨v_pos, hv_pos_mem, hv_pos_gt⟩ := hExists_pos_wt hw_simp
    have hu_gt_c : c < u_PL w_raw := by
      have h_gt : ∀ v ∈ zhTetFinset t_raw, c < u₀ v := by
        intro v hv
        have hv31 : 31 / 512 < u₀ v := hv_gt v hv
        linarith
      have hsum_lt : ∑ v ∈ zhTetFinset t_raw, w_raw v * c <
          ∑ v ∈ zhTetFinset t_raw, w_raw v * u₀ v := by
        refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v_pos, hv_pos_mem, ?_⟩
        · exact mul_le_mul_of_nonneg_left (le_of_lt (h_gt v hv)) (hw_simp.1 v)
        · exact mul_lt_mul_of_pos_left (h_gt v_pos hv_pos_mem) hv_pos_gt
      rwa [← Finset.sum_mul, hw_sum_s, one_mul, ← hu_sum_s] at hsum_lt
    have hw_in_img : w_raw ∈ ι_carr '' K₀.carrier := by
      rw [hImgCarr_K₀]
      exact ⟨⟨t_raw, ht_raw, hw_simp⟩, le_of_lt hu_gt_c⟩
    rcases hw_in_img with ⟨w, hw_carr, hw_eq⟩
    have hw_not_bdry : w ∉ K₀.bdryCarrier := by
      intro hw_bdry
      have hmem_b : ι_carr w ∈ ι_carr '' K₀.bdryCarrier := Set.mem_image_of_mem ι_carr hw_bdry
      rw [hw_eq, hImgBdry_K₀] at hmem_b
      linarith [hmem_b.2]
    exact ⟨w, ⟨hw_carr, hw_not_bdry⟩, by dsimp [Φ₀]; rw [hw_eq, hΦ_eq]⟩

  have hPush_single : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀) (i : Fin m₀),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro m₀ n₀ ι i
    change (∑ k : Fin m₀, ((Pi.single i (1 : ℝ) : Fin m₀ → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin n₀ → ℝ)) =
      Pi.single (ι i) (1 : ℝ)
    simp [Pi.single_apply]

  have hPush_bary : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀)
      (t : Fin m₀ × Fin m₀ × Fin m₀ × Fin m₀) (lam : Fin 4 → ℝ),
      pbtcPushLinear ι (zhTetBaryComb m₀ t lam) =
        zhTetBaryComb n₀ (pbtcMapTet ι t) lam := by
    intro m₀ n₀ ι t lam
    unfold zhTetBaryComb pbtcMapTet
    simp only [map_add, map_smul, hPush_single]

  have hKuhnTet_nodup : ∀ (m : PKSTZ3) (k : Fin 6),
      let qt := pkstKuhnTet m k
      [qt.1, qt.2.1, qt.2.2.1, qt.2.2.2].Nodup := by
    rintro ⟨m₀, m₁, m₂⟩ k
    dsimp only
    fin_cases k <;> simp [pkstKuhnTet, pkstZAdd]

  have hSimp_to_bary : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (w : Fin n₀ → ℝ),
      [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup →
      w ∈ zhSimplexCarrier n₀ (zhTetFinset t) →
      ∃ lam : Fin 4 → ℝ,
        (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ w = zhTetBaryComb n₀ t lam := by
    intro n₀ t w hnd hw
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
    let lam : Fin 4 → ℝ := ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2]
    refine ⟨lam, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> exact hw.1 _
    · rw [Fin.sum_univ_four]
      dsimp [lam]
      have hcard_eq : ∑ i ∈ zhTetFinset t, w i = 1 := by
        rw [← hw.2.1]
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        exact hw.2.2 i hi
      rw [← hcard_eq]
      dsimp [zhTetFinset]
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
      ring
    · ext i
      change w i =
        lam 0 * (Pi.single t.1 (1 : ℝ) : Fin n₀ → ℝ) i +
        lam 1 * (Pi.single t.2.1 (1 : ℝ) : Fin n₀ → ℝ) i +
        lam 2 * (Pi.single t.2.2.1 (1 : ℝ) : Fin n₀ → ℝ) i +
        lam 3 * (Pi.single t.2.2.2 (1 : ℝ) : Fin n₀ → ℝ) i
      dsimp [lam]
      simp only [Pi.single_apply]
      by_cases hi0 : i = t.1
      · subst hi0; simp [h01, h02, h03]
      · by_cases hi1 : i = t.2.1
        · subst hi1; simp [Ne.symm h01, h12, h13]
        · by_cases hi2 : i = t.2.2.1
          · subst hi2; simp [Ne.symm h02, Ne.symm h12, h23]
          · by_cases hi3 : i = t.2.2.2
            · subst hi3; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]
            · have hnot : i ∉ zhTetFinset t := by
                simp [zhTetFinset, hi0, hi1, hi2, hi3]
              rw [hw.2.2 i hnot]
              simp [hi0, hi1, hi2, hi3]

  have hEval_col_K₀ : ∀ (t_c : Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n),
      t_c ∈ K_col.tets →
      ∀ lam : Fin 4 → ℝ, (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
        let y_lam :=
          lam 0 • pkstGridPt (h 0) ε (m_col t_c.1) +
          lam 1 • pkstGridPt (h 0) ε (m_col t_c.2.1) +
          lam 2 • pkstGridPt (h 0) ε (m_col t_c.2.2.1) +
          lam 3 • pkstGridPt (h 0) ε (m_col t_c.2.2.2)
        h_inv y_lam ∈ openCube3 (1 / 16) ∧
        Φ₀ (zhTetBaryComb K₀.n (pbtcMapTet ι_col₀ t_c) lam) = torus3Proj (h_inv y_lam) := by
    intro t_c ht_c lam hlam0 hlam1
    dsimp only [Φ₀]
    rw [← hPush_bary ι_col₀ t_c lam, hPush_comm, hPush_bary ι_col t_c lam]
    exact hEval_col t_c ht_c lam hlam0 hlam1

  have hQbuf_out : ∀ t ∈ Q_buf, ∀ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
      Φ₀ w ∉ pbtcOpenPuncture3 (1 / 4) := by
    rw [hPuncOpen (1 / 4) (by norm_num) (by norm_num)]
    intro t ht w hw
    rcases List.mem_map.mp ht with ⟨t_c, ht_c_Q, rfl⟩
    have ht_c_col : t_c ∈ K_col.tets := (hQcol_props t_c ht_c_Q).1
    obtain ⟨m, k, hqt⟩ := hTets_col t_c ht_c_col
    have hnd_qt := hKuhnTet_nodup m k
    have hlist_eq : ([t_c.1, t_c.2.1, t_c.2.2.1, t_c.2.2.2].map (m_col)) =
        [(pkstKuhnTet m k).1, (pkstKuhnTet m k).2.1,
         (pkstKuhnTet m k).2.2.1, (pkstKuhnTet m k).2.2.2] := by
      dsimp [pkstMapTet] at hqt
      rw [← hqt]
      rfl
    have hnd_tc : [t_c.1, t_c.2.1, t_c.2.2.1, t_c.2.2.2].Nodup :=
      List.Nodup.of_map m_col (by rwa [hlist_eq])
    have hnd_t : [(pbtcMapTet ι_col₀ t_c).1, (pbtcMapTet ι_col₀ t_c).2.1,
        (pbtcMapTet ι_col₀ t_c).2.2.1, (pbtcMapTet ι_col₀ t_c).2.2.2].Nodup := by
      change ([t_c.1, t_c.2.1, t_c.2.2.1, t_c.2.2.2].map ι_col₀).Nodup
      exact hnd_tc.map hInj_ιcol₀
    obtain ⟨lam, hlam0, hlam1, rfl⟩ := hSimp_to_bary (pbtcMapTet ι_col₀ t_c) w hnd_t hw
    obtain ⟨hy_in16, hΦ_val⟩ := hEval_col_K₀ t_c ht_c_col lam hlam0 hlam1
    rw [hΦ_val, Metric.mem_ball, not_lt]
    have hy_in8 : _ ∈ closedCube3 (1 / 8) := fun i => le_trans (le_of_lt (hy_in16 i)) (by norm_num)
    have hsep := hOrigin_sep _ hy_in8
    linarith

  have hEval_t0 : ∀ lam : Fin 4 → ℝ,
      (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
      Φ₀ (zhTetBaryComb K₀.n t₀ lam) = torus3Proj (h_inv (∑ j : Fin 4, lam j • w_t0 j)) := by
    intro lam hlam0 hlam1
    have ht₀_col_tets : t₀_col ∈ K_col.tets := (hQcol_props t₀_col ht₀_col_mem).1
    obtain ⟨_, hΦ_val⟩ := hEval_col_K₀ t₀_col ht₀_col_tets lam hlam0 hlam1
    dsimp only [t₀]
    rw [hΦ_val]
    have hm0 : m_col t₀_col.1 = pkstIdTetVert 0 := by
      have := congrArg Prod.fst ht₀_col_map
      simpa [pkstMapTet, pkstKuhnTet, pkstIdTetVert] using this
    have hm1 : m_col t₀_col.2.1 = pkstIdTetVert 1 := by
      have := congrArg (fun q => q.2.1) ht₀_col_map
      simpa [pkstMapTet, pkstKuhnTet, pkstZAdd, pkstIdTetVert] using this
    have hm2 : m_col t₀_col.2.2.1 = pkstIdTetVert 2 := by
      have := congrArg (fun q => q.2.2.1) ht₀_col_map
      simpa [pkstMapTet, pkstKuhnTet, pkstZAdd, pkstIdTetVert] using this
    have hm3 : m_col t₀_col.2.2.2 = pkstIdTetVert 3 := by
      have := congrArg (fun q => q.2.2.2) ht₀_col_map
      simpa [pkstMapTet, pkstKuhnTet, pkstZAdd, pkstIdTetVert] using this
    congr 2
    rw [Fin.sum_univ_four, hm0, hm1, hm2, hm3]

  have hCenter_t0 : Φ₀ (zhTetBaryComb K₀.n t₀ (fun _ => 1 / 4)) = 0 := by
    rw [hEval_t0 (fun _ => 1 / 4) (fun _ => by norm_num) (by rw [Fin.sum_univ_four]; norm_num)]
    rw [← Finset.smul_sum, hw_bary, hLeft_h 0]
    dsimp [torus3Proj]
    simp

  exact ⟨K₀, Q_buf, t₀, ψ_buf, φ_buf, A_t0, w_t0, Φ₀, Φ₀_inv,
    hMan_K₀, hValidBuf_K₀, hCont_Φ₀, hCont_Φ₀inv, hMaps_Φ₀inv, hLeft_Φ₀, hRight_Φ₀,
    hBdry_collar, hExt_cov, hQbuf_out, hw_bary, hCenter_t0, hEval_t0⟩


theorem pecs_comb_2sphere_puncture_contractible : CombDisk2SquareParamProp → PECSPunctured2SphereContractibleProp :=
by
  intro hDiskParam

  
  
  
  have hPillar1 : ∀ (S : PBTCCombSurf2), IsPBTCComb2Sphere S →
      ∀ f₀ ∈ S.tris,
        let tris_rem := (S.tris.erase f₀).map pbtcTriFinset
        let cyc := [f₀.1, f₀.2.1, f₀.2.2]
        IsCombDisk2 S.n tris_rem ∧
        IsBdryCycleWalk2 S.n tris_rem cyc ∧
        (pbtcTriFinset f₀).card = 3 ∧
        (∀ c ∈ tris_rem, ¬ (pbtcTriFinset f₀ ⊆ c)) ∧
        S.carrier = surf2Carrier S.n tris_rem ∪ zhSimplexCarrier S.n (pbtcTriFinset f₀) ∧
        surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n (pbtcTriFinset f₀) =
          surf2BdryCarrier S.n tris_rem ∧
        surf2BdryCarrier S.n tris_rem =
          zhSimplexCarrier S.n {f₀.1, f₀.2.1} ∪
          zhSimplexCarrier S.n {f₀.2.1, f₀.2.2} ∪
          zhSimplexCarrier S.n {f₀.2.2, f₀.1} := by
    intro S hSph f₀ hf₀
    rcases hSph with ⟨⟨hNeS, hNodupMap, hCard3S, hVertCov, hEdge2, _hOri, hLkPre⟩, hPreS, hEulerS⟩
    let a₀ : Fin S.n := f₀.1
    let a₁ : Fin S.n := f₀.2.1
    let a₂ : Fin S.n := f₀.2.2
    let τ₀ : Finset (Fin S.n) := pbtcTriFinset f₀
    let tris_all : List (Finset (Fin S.n)) := S.tris.map pbtcTriFinset
    let tris_rem : List (Finset (Fin S.n)) := (S.tris.erase f₀).map pbtcTriFinset
    let cyc : List (Fin S.n) := [a₀, a₁, a₂]
    change IsCombDisk2 S.n tris_rem ∧
      IsBdryCycleWalk2 S.n tris_rem cyc ∧
      τ₀.card = 3 ∧
      (∀ c ∈ tris_rem, ¬ (τ₀ ⊆ c)) ∧
      S.carrier = surf2Carrier S.n tris_rem ∪ zhSimplexCarrier S.n τ₀ ∧
      surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n τ₀ = surf2BdryCarrier S.n tris_rem ∧
      surf2BdryCarrier S.n tris_rem =
        zhSimplexCarrier S.n {a₀, a₁} ∪ zhSimplexCarrier S.n {a₁, a₂} ∪ zhSimplexCarrier S.n {a₂, a₀}

    have hMapErase : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
        (L : List α) (g : α → β) (a : α),
        (L.map g).Nodup → a ∈ L → (L.erase a).map g = (L.map g).erase (g a) := by
      intro α β _ _ L g a
      induction L with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        intro hnd ha
        rw [List.map_cons, List.nodup_cons] at hnd
        by_cases hxa : x = a
        · subst hxa
          simp [List.erase_cons_head]
        · have ha' : a ∈ xs := by
            rcases List.mem_cons.mp ha with rfl | hmem
            · exact absurd rfl hxa
            · exact hmem
          have hgx : g x ≠ g a := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem ha')
          rw [List.erase_cons_tail (fun h => hxa (eq_of_beq h)), List.map_cons, List.map_cons,
            List.erase_cons_tail (fun h => hgx (eq_of_beq h)), ih hnd.2 ha']

    have hFilterErase : ∀ {α : Type} [DecidableEq α]
        (L : List α) (p : α → Bool) (a : α),
        L.Nodup → a ∈ L →
        (L.erase a).filter p = if p a then (L.filter p).erase a else L.filter p := by
      intro α _ L p a
      induction L with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        intro hnd ha
        rw [List.nodup_cons] at hnd
        by_cases hxa : x = a
        · subst hxa
          rw [List.erase_cons_head, List.filter_cons]
          cases hp : p x <;> simp [List.erase_cons_head]
        · have ha' : a ∈ xs := by
            rcases List.mem_cons.mp ha with rfl | hmem
            · exact absurd rfl hxa
            · exact hmem
          have hnb : ¬ (x == a) = true := fun h => hxa (eq_of_beq h)
          rw [List.erase_cons_tail hnb, List.filter_cons, List.filter_cons, ih hnd.2 ha']
          cases hpx : p x <;> cases hpa : p a <;> simp [List.erase_cons_tail hnb]

    have hCardτ₀ : τ₀.card = 3 := hCard3S f₀ hf₀
    have hτ₀_eq : τ₀ = ({a₀, a₁, a₂} : Finset (Fin S.n)) := rfl
    have hτ₀_mem_all : τ₀ ∈ tris_all := List.mem_map_of_mem hf₀
    have hCardAll : ∀ c ∈ tris_all, c.card = 3 := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
      exact hCard3S f hf
    have hRemEq : tris_rem = tris_all.erase τ₀ := hMapErase S.tris pbtcTriFinset f₀ hNodupMap hf₀
    have hNodupRem : tris_rem.Nodup := by rw [hRemEq]; exact hNodupMap.erase τ₀
    have hCardRem : ∀ c ∈ tris_rem, c.card = 3 := by
      intro c hc
      rw [hRemEq] at hc
      exact hCardAll c (List.mem_of_mem_erase hc)
    have hLenRem : tris_rem.length + 1 = S.tris.length := by
      rw [hRemEq]
      have h1 := List.length_erase_add_one hτ₀_mem_all
      have h2 : tris_all.length = S.tris.length := List.length_map _
      omega
    have hNonSub : ∀ c ∈ tris_rem, ¬ (τ₀ ⊆ c) := by
      intro c hc hsub
      rw [hRemEq] at hc
      obtain ⟨hc_ne, hc_all⟩ := (List.Nodup.mem_erase_iff hNodupMap).mp hc
      have hc_eq : τ₀ = c := Finset.eq_of_subset_of_card_le hsub (by rw [hCardAll c hc_all, hCardτ₀])
      exact hc_ne hc_eq.symm

    have ha₀₁ : a₀ ≠ a₁ := by
      intro h
      have hsub : τ₀ ⊆ ({a₁, a₂} : Finset (Fin S.n)) := by
        intro x hx; rw [hτ₀_eq, h] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
      have hle : τ₀.card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le a₁ {a₂}) (by simp))
      omega
    have ha₁₂ : a₁ ≠ a₂ := by
      intro h
      have hsub : τ₀ ⊆ ({a₀, a₂} : Finset (Fin S.n)) := by
        intro x hx; rw [hτ₀_eq, h] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
      have hle : τ₀.card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le a₀ {a₂}) (by simp))
      omega
    have ha₀₂ : a₀ ≠ a₂ := by
      intro h
      have hsub : τ₀ ⊆ ({a₁, a₂} : Finset (Fin S.n)) := by
        intro x hx; rw [hτ₀_eq, h] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp
        · exact hx
      have hle : τ₀.card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le a₁ {a₂}) (by simp))
      omega

    have hPair01 : ({a₀, a₁} : Finset (Fin S.n)).card = 2 := Finset.card_pair ha₀₁
    have hPair12 : ({a₁, a₂} : Finset (Fin S.n)).card = 2 := Finset.card_pair ha₁₂
    have hPair20 : ({a₂, a₀} : Finset (Fin S.n)).card = 2 := Finset.card_pair ha₀₂.symm

    have hSub2τ₀ : ∀ e : Finset (Fin S.n),
        (e.card = 2 ∧ e ⊆ τ₀) ↔
          (e = ({a₀, a₁} : Finset (Fin S.n)) ∨
           e = ({a₁, a₂} : Finset (Fin S.n)) ∨
           e = ({a₂, a₀} : Finset (Fin S.n))) := by
      intro e
      constructor
      · rintro ⟨hc2, hsub⟩
        have hnot_all : ¬ (τ₀ ⊆ e) := by
          intro hall
          have := Finset.card_le_card hall
          omega
        by_cases ha₂_in : a₂ ∈ e
        · by_cases ha₀_in : a₀ ∈ e
          · by_cases ha₁_in : a₁ ∈ e
            · exfalso
              apply hnot_all
              intro x hx
              rw [hτ₀_eq] at hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact ha₀_in
              · rcases Finset.mem_insert.mp hx with rfl | hx
                · exact ha₁_in
                · rw [Finset.mem_singleton.mp hx]; exact ha₂_in
            · right; right
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                have hxτ := hsub hx
                rw [hτ₀_eq] at hxτ
                rcases Finset.mem_insert.mp hxτ with rfl | hxτ
                · simp
                · rcases Finset.mem_insert.mp hxτ with rfl | hxτ
                  · exact absurd hx ha₁_in
                  · rw [Finset.mem_singleton.mp hxτ]; simp
              · rw [hPair20, hc2]
          · right; left
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              have hxτ := hsub hx
              rw [hτ₀_eq] at hxτ
              rcases Finset.mem_insert.mp hxτ with rfl | hxτ
              · exact absurd hx ha₀_in
              · exact hxτ
            · rw [hPair12, hc2]
        · left
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            have hxτ := hsub hx
            rw [hτ₀_eq] at hxτ
            rcases Finset.mem_insert.mp hxτ with rfl | hxτ
            · simp
            · rcases Finset.mem_insert.mp hxτ with rfl | hxτ
              · simp
              · rw [Finset.mem_singleton.mp hxτ] at hx
                exact absurd hx ha₂_in
          · rw [hPair01, hc2]
      · rintro (rfl | rfl | rfl)
        · refine ⟨hPair01, fun x hx => ?_⟩
          rw [hτ₀_eq]; rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
        · refine ⟨hPair12, fun x hx => ?_⟩
          rw [hτ₀_eq]; rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
        · refine ⟨hPair20, fun x hx => ?_⟩
          rw [hτ₀_eq]; rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all

    have hSingleInSimp : ∀ (s : Finset (Fin S.n)) (u : Fin S.n),
        u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier S.n s := by
      intro s u hu
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · by_cases hiu : i = u
        · subst hiu; simp
        · simp [hiu]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hbu; simp [hbu]
        · intro hnu; exact absurd (Finset.mem_univ u) hnu
      · have hiu : i ≠ u := fun h => hi (h ▸ hu)
        simp [hiu]

    have hPreToConn : ∀ (cells : List (Finset (Fin S.n))),
        cells ≠ [] →
        (∀ s ∈ cells, s.Nonempty) →
        IsPreconnected {w : Fin S.n → ℝ | ∃ s ∈ cells, w ∈ zhSimplexCarrier S.n s} →
        IsSimpleGraphConn (Finset.univ.filter (fun u => ∃ s ∈ cells, u ∈ s)) cells := by
      intro cells hne_c hne_s hPreX
      let V := Finset.univ.filter (fun u => ∃ s ∈ cells, u ∈ s)
      let Adj : Fin S.n → Fin S.n → Prop := fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c
      have hV_ne : V.Nonempty := by
        obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil cells hne_c
        obtain ⟨u₀, hu₀⟩ := hne_s s₀ hs₀
        exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, s₀, hs₀, hu₀⟩⟩
      refine ⟨hV_ne, fun u hu v hv => ?_⟩
      by_contra hNotRel
      let C : Finset (Fin S.n) :=
        @Finset.filter (Fin S.n) (fun x => Relation.ReflTransGen Adj u x)
          (Classical.decPred _) Finset.univ
      have hmemC : ∀ x : Fin S.n, x ∈ C ↔ Relation.ReflTransGen Adj u x := by
        intro x
        simp [C]
      have huC : u ∈ C := (hmemC u).mpr Relation.ReflTransGen.refl
      have hvC : v ∉ C := fun h => hNotRel ((hmemC v).mp h)
      let f_C : (Fin S.n → ℝ) → ℝ := fun w => ∑ i ∈ C, w i
      have hCont_fC : Continuous f_C :=
        continuous_finsetSum C (fun i _ => continuous_apply i)
      let U₁ : Set (Fin S.n → ℝ) := {w | (1 / 2 : ℝ) < f_C w}
      let U₂ : Set (Fin S.n → ℝ) := {w | f_C w < (1 / 2 : ℝ)}
      have hOpen₁ : IsOpen U₁ := isOpen_lt continuous_const hCont_fC
      have hOpen₂ : IsOpen U₂ := isOpen_lt hCont_fC continuous_const
      have hDisjU : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]
        intro w hw₁ hw₂
        change (1 / 2 : ℝ) < f_C w at hw₁
        change f_C w < (1 / 2 : ℝ) at hw₂
        linarith
      let X : Set (Fin S.n → ℝ) := {w | ∃ s ∈ cells, w ∈ zhSimplexCarrier S.n s}
      have hSubU : X ⊆ U₁ ∪ U₂ := by
        rintro w ⟨s, hs, hw⟩
        by_cases hex : ∃ x ∈ s, x ∈ C
        · left
          rcases hex with ⟨x₀, hx₀s, hx₀C⟩
          have hsC : s ⊆ C := by
            intro y hys
            exact (hmemC y).mpr (Relation.ReflTransGen.tail ((hmemC x₀).mp hx₀C) ⟨s, hs, hx₀s, hys⟩)
          have hf1 : f_C w = 1 := by
            calc f_C w = ∑ i ∈ C, w i := rfl
              _ = ∑ i ∈ Finset.univ, w i :=
                  Finset.sum_subset (Finset.subset_univ C)
                    (fun i _ hiC => hw.2.2 i (fun his => hiC (hsC his)))
              _ = 1 := hw.2.1
          change (1 / 2 : ℝ) < f_C w
          linarith
        · right
          have hf0 : f_C w = 0 := by
            apply Finset.sum_eq_zero
            intro i hiC
            exact hw.2.2 i (fun his => hex ⟨i, his, hiC⟩)
          change f_C w < (1 / 2 : ℝ)
          linarith
      rcases (Finset.mem_filter.mp hu).2 with ⟨s_u, hs_u, hu_su⟩
      rcases (Finset.mem_filter.mp hv).2 with ⟨s_v, hs_v, hv_sv⟩
      have hwu_X : Pi.single u (1 : ℝ) ∈ X := ⟨s_u, hs_u, hSingleInSimp s_u u hu_su⟩
      have hwv_X : Pi.single v (1 : ℝ) ∈ X := ⟨s_v, hs_v, hSingleInSimp s_v v hv_sv⟩
      have hwu_U₁ : Pi.single u (1 : ℝ) ∈ U₁ := by
        change (1 / 2 : ℝ) < ∑ i ∈ C, Pi.single u (1 : ℝ) i
        rw [Finset.sum_eq_single u (fun b _ hbu => by simp [hbu])
          (fun hnu => absurd huC hnu), Pi.single_eq_same]
        norm_num
      have hX_sub_U₁ : X ⊆ U₁ :=
        hPreX.subset_left_of_subset_union hOpen₁ hOpen₂ hDisjU hSubU ⟨Pi.single u 1, hwu_X, hwu_U₁⟩
      have hwv_U₁ : Pi.single v (1 : ℝ) ∈ U₁ := hX_sub_U₁ hwv_X
      change (1 / 2 : ℝ) < ∑ i ∈ C, Pi.single v (1 : ℝ) i at hwv_U₁
      have hsum_v : (∑ i ∈ C, Pi.single v (1 : ℝ) i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hiC
        have hiv : i ≠ v := fun h => hvC (h ▸ hiC)
        simp [hiv]
      rw [hsum_v] at hwv_U₁
      linarith

    have hMultAllEq : ∀ e : Finset (Fin S.n),
        (tris_all.filter (fun c => decide (e ⊆ c))).length =
          (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length := by
      intro e
      dsimp only [tris_all]
      rw [List.filter_map, List.length_map]
      rfl

    have hEdgeSetIff : ∀ e : Finset (Fin S.n),
        e ∈ S.edgeSet ↔ (e.card = 2 ∧ ∃ c ∈ tris_all, e ⊆ c) := by
      intro e
      unfold PBTCCombSurf2.edgeSet
      rw [Finset.mem_filter, Finset.mem_powersetCard, ← hMultAllEq e, List.length_pos_iff_exists_mem]
      constructor
      · rintro ⟨⟨_, hc2⟩, c, hc_filt⟩
        rcases List.mem_filter.mp hc_filt with ⟨hc_all, hdec⟩
        exact ⟨hc2, c, hc_all, of_decide_eq_true hdec⟩
      · rintro ⟨hc2, c, hc_all, hsub⟩
        exact ⟨⟨Finset.subset_univ e, hc2⟩, c, List.mem_filter.mpr ⟨hc_all, decide_eq_true hsub⟩⟩

    have hMultRemSplit : ∀ e ∈ S.edgeSet,
        (e ⊆ τ₀ → (tris_rem.filter (fun c => decide (e ⊆ c))).length = 1) ∧
        (¬ (e ⊆ τ₀) → (tris_rem.filter (fun c => decide (e ⊆ c))).length = 2) := by
      intro e he
      have hAll2 : (tris_all.filter (fun c => decide (e ⊆ c))).length = 2 := by
        rw [hMultAllEq e]
        exact hEdge2 e he
      have hFE := hFilterErase tris_all (fun c => decide (e ⊆ c)) τ₀ hNodupMap hτ₀_mem_all
      rw [← hRemEq] at hFE
      refine ⟨fun hsub => ?_, fun hnsub => ?_⟩
      · have hdec : decide (e ⊆ τ₀) = true := decide_eq_true hsub
        rw [hFE, hdec]
        simp only [↓reduceIte]
        have hmem_f : τ₀ ∈ tris_all.filter (fun c => decide (e ⊆ c)) :=
          List.mem_filter.mpr ⟨hτ₀_mem_all, hdec⟩
        have hlen1 := List.length_erase_add_one hmem_f
        omega
      · have hdec : decide (e ⊆ τ₀) = false := decide_eq_false hnsub
        rw [hFE, hdec]
        simp [hAll2]

    have hEdgesEq : surf2Edges S.n tris_rem = S.edgeSet := by
      ext e
      rw [hEdgeSetIff]
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hc2, c, hc_rem, hsub⟩
        rw [hRemEq] at hc_rem
        exact ⟨hc2, c, List.mem_of_mem_erase hc_rem, hsub⟩
      · rintro ⟨hc2, c, hc_all, hsub⟩
        have he_S : e ∈ S.edgeSet := (hEdgeSetIff e).mpr ⟨hc2, c, hc_all, hsub⟩
        have hpos : 0 < (tris_rem.filter (fun c' => decide (e ⊆ c'))).length := by
          by_cases heτ : e ⊆ τ₀
          · rw [(hMultRemSplit e he_S).1 heτ]; omega
          · rw [(hMultRemSplit e he_S).2 heτ]; omega
        obtain ⟨c', hc'_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
        rcases List.mem_filter.mp hc'_filt with ⟨hc'_rem, hdec'⟩
        exact ⟨hc2, c', hc'_rem, of_decide_eq_true hdec'⟩

    have hEdge12 : ∀ e ∈ surf2Edges S.n tris_rem,
        (tris_rem.filter (fun c => decide (e ⊆ c))).length = 1 ∨
        (tris_rem.filter (fun c => decide (e ⊆ c))).length = 2 := by
      intro e he
      rw [hEdgesEq] at he
      by_cases heτ : e ⊆ τ₀
      · exact Or.inl ((hMultRemSplit e he).1 heτ)
      · exact Or.inr ((hMultRemSplit e he).2 heτ)

    have hBdryEdgesIff : ∀ e : Finset (Fin S.n),
        e ∈ surf2BdryEdges S.n tris_rem ↔
          (e = ({a₀, a₁} : Finset (Fin S.n)) ∨
           e = ({a₁, a₂} : Finset (Fin S.n)) ∨
           e = ({a₂, a₀} : Finset (Fin S.n))) := by
      intro e
      rw [← hSub2τ₀ e]
      simp only [surf2BdryEdges, Finset.mem_filter, hEdgesEq]
      constructor
      · rintro ⟨heS, hlen1⟩
        have hc2 : e.card = 2 := ((hEdgeSetIff e).mp heS).1
        refine ⟨hc2, ?_⟩
        by_contra hnsub
        have hlen2 := (hMultRemSplit e heS).2 hnsub
        omega
      · rintro ⟨hc2, hsub⟩
        have heS : e ∈ S.edgeSet := (hEdgeSetIff e).mpr ⟨hc2, τ₀, hτ₀_mem_all, hsub⟩
        exact ⟨heS, (hMultRemSplit e heS).1 hsub⟩

    have hMem01_bdry : ({a₀, a₁} : Finset (Fin S.n)) ∈ surf2BdryEdges S.n tris_rem :=
      (hBdryEdgesIff _).mpr (Or.inl rfl)
    have hMem12_bdry : ({a₁, a₂} : Finset (Fin S.n)) ∈ surf2BdryEdges S.n tris_rem :=
      (hBdryEdgesIff _).mpr (Or.inr (Or.inl rfl))
    have hMem20_bdry : ({a₂, a₀} : Finset (Fin S.n)) ∈ surf2BdryEdges S.n tris_rem :=
      (hBdryEdgesIff _).mpr (Or.inr (Or.inr rfl))

    have hBdryNe : (surf2BdryEdges S.n tris_rem).Nonempty := ⟨{a₀, a₁}, hMem01_bdry⟩
    have hRemNe : tris_rem ≠ [] := by
      intro hnil
      have he_edges : ({a₀, a₁} : Finset (Fin S.n)) ∈ surf2Edges S.n tris_rem :=
        (Finset.mem_filter.mp hMem01_bdry).1
      rcases (Finset.mem_filter.mp he_edges).2.2 with ⟨c, hc, _⟩
      rw [hnil] at hc
      cases hc

    have hBdryVertIff : ∀ v : Fin S.n,
        (∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) ↔ v ∈ τ₀ := by
      intro v
      constructor
      · rintro ⟨e, he, hv⟩
        rcases (hBdryEdgesIff e).mp he with rfl | rfl | rfl
        · rw [hτ₀_eq]; rcases Finset.mem_insert.mp hv with rfl | hv <;> simp_all
        · rw [hτ₀_eq]; rcases Finset.mem_insert.mp hv with rfl | hv <;> simp_all
        · rw [hτ₀_eq]; rcases Finset.mem_insert.mp hv with rfl | hv <;> simp_all
      · intro hv
        rw [hτ₀_eq] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨{a₀, a₁}, hMem01_bdry, by simp⟩
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ⟨{a₁, a₂}, hMem12_bdry, by simp⟩
          · rw [Finset.mem_singleton.mp hv]
            exact ⟨{a₂, a₀}, hMem20_bdry, by simp⟩

    have hBdryConn : ∀ u : Fin S.n, (∃ e ∈ surf2BdryEdges S.n tris_rem, u ∈ e) →
        ∀ v : Fin S.n, (∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ surf2BdryEdges S.n tris_rem, a ∈ e ∧ b ∈ e) u v := by
      intro u hu v hv
      by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · have huτ : u ∈ τ₀ := (hBdryVertIff u).mp hu
        have hvτ : v ∈ τ₀ := (hBdryVertIff v).mp hv
        have hpair_sub : ({u, v} : Finset (Fin S.n)) ⊆ τ₀ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact huτ
          · rw [Finset.mem_singleton.mp hx]; exact hvτ
        have hpair_bdry : ({u, v} : Finset (Fin S.n)) ∈ surf2BdryEdges S.n tris_rem :=
          (hBdryEdgesIff _).mpr ((hSub2τ₀ _).mp ⟨Finset.card_pair huv, hpair_sub⟩)
        exact Relation.ReflTransGen.single ⟨{u, v}, hpair_bdry, by simp, by simp⟩

    have hWalk : IsBdryCycleWalk2 S.n tris_rem cyc := by
      refine ⟨by simp [cyc], ?_, ?_, ?_⟩
      · simp [cyc, ha₀₁, ha₁₂, ha₀₂]
      · intro v
        rw [hBdryVertIff v, hτ₀_eq]
        simp [cyc]
      · rintro ⟨kv, hkv⟩
        have hkv3 : kv < 3 := by simpa [cyc] using hkv
        interval_cases kv
        · simpa [cyc] using hMem01_bdry
        · simpa [cyc] using hMem12_bdry
        · simpa [cyc] using hMem20_bdry

    have hVertsEq : surf2Verts S.n tris_rem = Finset.univ := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨f, hf, hvf⟩ := hVertCov v
      have hcard_er : ((pbtcTriFinset f).erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hvf, hCard3S f hf]
      obtain ⟨u, hu_er⟩ := Finset.card_pos.mp (by omega : 0 < ((pbtcTriFinset f).erase v).card)
      have huv : u ≠ v := (Finset.mem_erase.mp hu_er).1
      have huf : u ∈ pbtcTriFinset f := (Finset.mem_erase.mp hu_er).2
      have he_S : ({v, u} : Finset (Fin S.n)) ∈ S.edgeSet := by
        rw [hEdgeSetIff]
        refine ⟨Finset.card_pair huv.symm, pbtcTriFinset f, List.mem_map_of_mem hf, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvf
        · rw [Finset.mem_singleton.mp hx]; exact huf
      rw [← hEdgesEq] at he_S
      rcases (Finset.mem_filter.mp he_S).2.2 with ⟨c, hc_rem, hsub⟩
      exact ⟨c, hc_rem, hsub (by simp)⟩

    have hEuler1 :
        ((surf2Verts S.n tris_rem).card : ℤ) - ((surf2Edges S.n tris_rem).card : ℤ) +
          (tris_rem.length : ℤ) = 1 := by
      rw [hVertsEq, Finset.card_fin, hEdgesEq]
      omega

    have hSkelConn : IsSimpleGraphConn (surf2Verts S.n tris_rem) tris_rem := by
      have hAllNe : tris_all ≠ [] := by
        intro hnil
        exact hNeS (List.map_eq_nil_iff.mp hnil)
      have hAllNonempty : ∀ c ∈ tris_all, c.Nonempty := by
        intro c hc
        exact Finset.card_pos.mp (by rw [hCardAll c hc]; omega)
      have hAllCarrEq :
          {w : Fin S.n → ℝ | ∃ c ∈ tris_all, w ∈ zhSimplexCarrier S.n c} = S.carrier := by
        ext w
        simp [PBTCCombSurf2.carrier, tris_all]
      have hConnAll := hPreToConn tris_all hAllNe hAllNonempty (hAllCarrEq ▸ hPreS)
      have hAllVertsEq : Finset.univ.filter (fun u => ∃ c ∈ tris_all, u ∈ c) = Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨f, hf, huf⟩ := hVertCov u
        exact ⟨pbtcTriFinset f, List.mem_map_of_mem hf, huf⟩
      have hLiftAll : ∀ u v : Fin S.n,
          Relation.ReflTransGen (fun a b => ∃ c ∈ tris_all, a ∈ c ∧ b ∈ c) u v →
          Relation.ReflTransGen (fun a b => ∃ c' ∈ tris_rem, a ∈ c' ∧ b ∈ c') u v := by
        intro u v hRel
        induction hRel with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hstep ih =>
          rcases hstep with ⟨c, hc_all, hx, hy⟩
          by_cases hxy : x = y
          · subst hxy; exact ih
          · have he_S : ({x, y} : Finset (Fin S.n)) ∈ S.edgeSet := by
              rw [hEdgeSetIff]
              refine ⟨Finset.card_pair hxy, c, hc_all, ?_⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hx
              · rw [Finset.mem_singleton.mp hz]; exact hy
            rw [← hEdgesEq] at he_S
            rcases (Finset.mem_filter.mp he_S).2.2 with ⟨c', hc'_rem, hsub'⟩
            exact Relation.ReflTransGen.tail ih ⟨c', hc'_rem, hsub' (by simp), hsub' (by simp)⟩
      rw [hVertsEq]
      exact ⟨hAllVertsEq ▸ hConnAll.1,
        fun u hu v hv => hLiftAll u v (hConnAll.2 u (by rwa [hAllVertsEq]) v (by rwa [hAllVertsEq]))⟩

    have hLinks : ∀ v ∈ surf2Verts S.n tris_rem,
        let lkEdges := (tris_rem.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v _hv
      let lkAll : List (Finset (Fin S.n)) :=
        (tris_all.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
      let lkVertsAll : Finset (Fin S.n) := Finset.univ.filter (fun u => ∃ s ∈ lkAll, u ∈ s)
      let lkEdges : List (Finset (Fin S.n)) :=
        (tris_rem.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
      let lkVerts : Finset (Fin S.n) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      change IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)

      have hLkAllNe : lkAll ≠ [] := by
        obtain ⟨f, hf, hvf⟩ := hVertCov v
        intro hnil
        have hmem : pbtcTriFinset f \ {v} ∈ lkAll := by
          dsimp only [lkAll]
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_map_of_mem hf, decide_eq_true hvf⟩)
        rw [hnil] at hmem
        cases hmem

      have hLkAllCard2 : ∀ s ∈ lkAll, s.card = 2 ∧ v ∉ s := by
        intro s hs
        dsimp only [lkAll] at hs
        rcases List.mem_map.mp hs with ⟨c, hc_filt, rfl⟩
        rcases List.mem_filter.mp hc_filt with ⟨hc_all, hdec⟩
        have hvc : v ∈ c := of_decide_eq_true hdec
        rw [Finset.sdiff_singleton_eq_erase]
        exact ⟨by rw [Finset.card_erase_of_mem hvc, hCardAll c hc_all],
          fun h => (Finset.mem_erase.mp h).1 rfl⟩

      have hLkAllNodup : lkAll.Nodup := by
        dsimp only [lkAll]
        refine (hNodupMap.filter _).map_on ?_
        intro c₁ hc₁ c₂ hc₂ heq
        have hv₁ : v ∈ c₁ := of_decide_eq_true (List.mem_filter.mp hc₁).2
        have hv₂ : v ∈ c₂ := of_decide_eq_true (List.mem_filter.mp hc₂).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at heq
        calc c₁ = insert v (c₁.erase v) := (Finset.insert_erase hv₁).symm
          _ = insert v (c₂.erase v) := by rw [heq]
          _ = c₂ := Finset.insert_erase hv₂

      have hLkAllDeg2 : ∀ u ∈ lkVertsAll,
          (lkAll.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨s_u, hs_u, hu_su⟩
        have huv : u ≠ v := fun h => (hLkAllCard2 s_u hs_u).2 (h ▸ hu_su)
        dsimp only [lkAll] at hs_u
        rcases List.mem_map.mp hs_u with ⟨c_u, hc_u_filt, rfl⟩
        have hc_u_all : c_u ∈ tris_all := (List.mem_filter.mp hc_u_filt).1
        have hv_cu : v ∈ c_u := of_decide_eq_true (List.mem_filter.mp hc_u_filt).2
        have hu_cu : u ∈ c_u := (Finset.mem_sdiff.mp hu_su).1
        have he_vu : ({v, u} : Finset (Fin S.n)) ∈ S.edgeSet := by
          rw [hEdgeSetIff]
          refine ⟨Finset.card_pair huv.symm, c_u, hc_u_all, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hv_cu
          · rw [Finset.mem_singleton.mp hx]; exact hu_cu
        have hlen_vu : (tris_all.filter (fun c => decide (({v, u} : Finset (Fin S.n)) ⊆ c))).length = 2 := by
          rw [hMultAllEq]
          exact hEdge2 {v, u} he_vu
        dsimp only [lkAll]
        rw [List.filter_map, List.length_map, List.filter_filter]
        have hCong :
            tris_all.filter (fun a => ((fun s => decide (u ∈ s)) ∘ fun c => c \ {v}) a && decide (v ∈ a)) =
              tris_all.filter (fun c => decide (({v, u} : Finset (Fin S.n)) ⊆ c)) := by
          apply List.filter_congr
          intro c _
          dsimp only [Function.comp_apply]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨huc, _⟩, hvc⟩ x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hvc
            · rw [Finset.mem_singleton.mp hx]; exact huc
          · intro hsub
            exact ⟨⟨hsub (by simp), huv⟩, hsub (by simp)⟩
        rw [hCong, hlen_vu]

      have hLkAllConn : IsSimpleGraphConn lkVertsAll lkAll := by
        have hLkNonempty : ∀ s ∈ lkAll, s.Nonempty := fun s hs =>
          Finset.card_pos.mp (by rw [(hLkAllCard2 s hs).1]; omega)
        have hLkCarrEq :
            {w : Fin S.n → ℝ | ∃ s ∈ lkAll, w ∈ zhSimplexCarrier S.n s} =
            {w : Fin S.n → ℝ | ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧
              w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {v})} := by
          ext w
          change (∃ s ∈ lkAll, w ∈ zhSimplexCarrier S.n s) ↔
            (∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {v}))
          simp only [lkAll, tris_all, List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨s, ⟨c, ⟨⟨f, hf, rfl⟩, hvf⟩, rfl⟩, hw⟩
            exact ⟨f, hf, hvf, hw⟩
          · rintro ⟨f, hf, hvf, hw⟩
            exact ⟨pbtcTriFinset f \ {v}, ⟨pbtcTriFinset f, ⟨⟨f, hf, rfl⟩, hvf⟩, rfl⟩, hw⟩
        exact hPreToConn lkAll hLkAllNe hLkNonempty (hLkCarrEq ▸ hLkPre v)

      by_cases hvτ : v ∈ τ₀
      · let s₀ : Finset (Fin S.n) := τ₀ \ {v}
        have hs₀_card : s₀.card = 2 := by
          dsimp only [s₀]
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvτ, hCardτ₀]
        obtain ⟨b₁, b₂, hb₁₂, hs₀_eq⟩ := Finset.card_eq_two.mp hs₀_card
        have hτ₀_filt : τ₀ ∈ tris_all.filter (fun c => decide (v ∈ c)) :=
          List.mem_filter.mpr ⟨hτ₀_mem_all, decide_eq_true hvτ⟩
        have hs₀_all : s₀ ∈ lkAll := List.mem_map_of_mem hτ₀_filt
        have hRemFiltEq : tris_rem.filter (fun c => decide (v ∈ c)) =
            (tris_all.filter (fun c => decide (v ∈ c))).erase τ₀ := by
          rw [hRemEq, hFilterErase tris_all (fun c => decide (v ∈ c)) τ₀ hNodupMap hτ₀_mem_all,
            decide_eq_true hvτ]
          simp
        have hLkEdgesEq : lkEdges = lkAll.erase s₀ := by
          dsimp only [lkEdges]
          rw [hRemFiltEq]
          exact hMapErase (tris_all.filter (fun c => decide (v ∈ c))) (fun c => c \ {v})
            τ₀ hLkAllNodup hτ₀_filt
        have hLkEdgesNodup : lkEdges.Nodup := hLkEdgesEq ▸ hLkAllNodup.erase s₀

        have hDegRemSplit : ∀ u ∈ lkVertsAll,
            (u ∈ s₀ → (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) ∧
            (u ∉ s₀ → (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
          intro u hu
          have hAll2 := hLkAllDeg2 u hu
          have hFE := hFilterErase lkAll (fun s => decide (u ∈ s)) s₀ hLkAllNodup hs₀_all
          rw [← hLkEdgesEq] at hFE
          refine ⟨fun hus => ?_, fun hnus => ?_⟩
          · have hdec : decide (u ∈ s₀) = true := decide_eq_true hus
            rw [hFE, hdec]
            simp only [↓reduceIte]
            have hs₀_f : s₀ ∈ lkAll.filter (fun s => decide (u ∈ s)) :=
              List.mem_filter.mpr ⟨hs₀_all, hdec⟩
            have h1 := List.length_erase_add_one hs₀_f
            omega
          · have hdec : decide (u ∈ s₀) = false := decide_eq_false hnus
            rw [hFE, hdec]
            simp [hAll2]

        have hLkVertsEq : lkVerts = lkVertsAll := by
          ext u
          simp only [lkVerts, lkVertsAll, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, hs, hus⟩
            rw [hLkEdgesEq] at hs
            exact ⟨s, List.mem_of_mem_erase hs, hus⟩
          · intro hex
            have hu_all : u ∈ lkVertsAll := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hex⟩
            have hpos : 0 < (lkEdges.filter (fun s => decide (u ∈ s))).length := by
              by_cases hus : u ∈ s₀
              · rw [(hDegRemSplit u hu_all).1 hus]; omega
              · rw [(hDegRemSplit u hu_all).2 hus]; omega
            obtain ⟨s, hs_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
            rcases List.mem_filter.mp hs_filt with ⟨hs_rem, hdec⟩
            exact ⟨s, hs_rem, of_decide_eq_true hdec⟩

        have hb₁_verts : b₁ ∈ lkVerts := by
          rw [hLkVertsEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, s₀, hs₀_all, by rw [hs₀_eq]; simp⟩
        have hb₂_verts : b₂ ∈ lkVerts := by
          rw [hLkVertsEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b₂, s₀, hs₀_all, by rw [hs₀_eq]; simp⟩

        have hDeg1Set :
            lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              ({b₁, b₂} : Finset (Fin S.n)) := by
          ext u
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hu_v, hlen1⟩
            rw [hLkVertsEq] at hu_v
            by_contra hnot_b
            have hnus : u ∉ s₀ := by rwa [hs₀_eq]
            have hlen2 := (hDegRemSplit u hu_v).2 hnus
            omega
          · intro hub
            have hus : u ∈ s₀ := by rwa [hs₀_eq]
            have hu_v : u ∈ lkVerts := by
              rcases Finset.mem_insert.mp hub with rfl | hub
              · exact hb₁_verts
              · rw [Finset.mem_singleton.mp hub]; exact hb₂_verts
            have hu_all : u ∈ lkVertsAll := hLkVertsEq ▸ hu_v
            exact ⟨hu_v, (hDegRemSplit u hu_all).1 hus⟩

        let AdjRem : Fin S.n → Fin S.n → Prop := fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s
        have hPathB : Relation.ReflTransGen AdjRem b₁ b₂ := by
          by_contra hNotB
          let C₁ : Finset (Fin S.n) :=
            @Finset.filter (Fin S.n) (fun u => Relation.ReflTransGen AdjRem b₁ u)
              (Classical.decPred _) lkVerts
          have hmemC₁ : ∀ u : Fin S.n, u ∈ C₁ ↔ (u ∈ lkVerts ∧ Relation.ReflTransGen AdjRem b₁ u) := by
            intro u; simp [C₁]
          have hb₁_C₁ : b₁ ∈ C₁ := (hmemC₁ b₁).mpr ⟨hb₁_verts, Relation.ReflTransGen.refl⟩
          have hb₂_not_C₁ : b₂ ∉ C₁ := fun h => hNotB ((hmemC₁ b₂).mp h).2
          let E_rem : Finset (Finset (Fin S.n)) := lkEdges.toFinset
          have hCardE_deg : ∀ u : Fin S.n,
              (E_rem.filter (fun s => u ∈ s)).card =
                (lkEdges.filter (fun s => decide (u ∈ s))).length := by
            intro u
            have hEqF : E_rem.filter (fun s => u ∈ s) =
                (lkEdges.filter (fun s => decide (u ∈ s))).toFinset := by
              ext s
              simp [E_rem]
            rw [hEqF, List.toFinset_card_of_nodup (hLkEdgesNodup.filter _)]
          let S_inc : ℕ := ∑ u ∈ C₁, ∑ s ∈ E_rem, (if u ∈ s then (1 : ℕ) else 0)
          have hRow : S_inc = 1 + (C₁.erase b₁).card * 2 := by
            dsimp only [S_inc]
            rw [← Finset.add_sum_erase C₁ _ hb₁_C₁]
            have hHead : (∑ s ∈ E_rem, if b₁ ∈ s then (1 : ℕ) else 0) = 1 := by
              rw [Finset.sum_boole, Nat.cast_id, hCardE_deg b₁]
              exact (hDegRemSplit b₁ (hLkVertsEq ▸ hb₁_verts)).1 (by rw [hs₀_eq]; simp)
            have hTail : (∑ u ∈ C₁.erase b₁, ∑ s ∈ E_rem, if u ∈ s then (1 : ℕ) else 0) =
                (C₁.erase b₁).card * 2 := by
              have hEach : ∀ u ∈ C₁.erase b₁,
                  (∑ s ∈ E_rem, if u ∈ s then (1 : ℕ) else 0) = 2 := by
                intro u hu_er
                rcases Finset.mem_erase.mp hu_er with ⟨hub₁, huC₁⟩
                have hub₂ : u ≠ b₂ := fun h => hb₂_not_C₁ (h ▸ huC₁)
                have hnus : u ∉ s₀ := by
                  rw [hs₀_eq]
                  simp [hub₁, hub₂]
                have hu_all : u ∈ lkVertsAll := hLkVertsEq ▸ ((hmemC₁ u).mp huC₁).1
                rw [Finset.sum_boole, Nat.cast_id, hCardE_deg u]
                exact (hDegRemSplit u hu_all).2 hnus
              rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
            rw [hHead, hTail]
          have hColEven : 2 ∣ S_inc := by
            dsimp only [S_inc]
            rw [Finset.sum_comm]
            apply Finset.dvd_sum
            intro s hsE
            have hs_rem : s ∈ lkEdges := List.mem_toFinset.mp hsE
            have hs_all : s ∈ lkAll := by rw [hLkEdgesEq] at hs_rem; exact List.mem_of_mem_erase hs_rem
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hLkAllCard2 s hs_all).1
            rw [Finset.sum_boole, Nat.cast_id]
            by_cases hxC₁ : x ∈ C₁
            · have hy_verts : y ∈ lkVerts :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ y, {x, y}, hs_rem, by simp⟩
              have hyC₁ : y ∈ C₁ := (hmemC₁ y).mpr ⟨hy_verts,
                Relation.ReflTransGen.tail ((hmemC₁ x).mp hxC₁).2 ⟨{x, y}, hs_rem, by simp, by simp⟩⟩
              have hFiltEq : C₁.filter (fun u => u ∈ ({x, y} : Finset (Fin S.n))) = {x, y} := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · exact fun h => h.2
                · rintro (rfl | rfl)
                  · exact ⟨hxC₁, Or.inl rfl⟩
                  · exact ⟨hyC₁, Or.inr rfl⟩
              rw [hFiltEq, Finset.card_pair hxy]
            · have hy_not_C₁ : y ∉ C₁ := by
                intro hyC₁
                have hx_verts : x ∈ lkVerts :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ x, {x, y}, hs_rem, by simp⟩
                exact hxC₁ ((hmemC₁ x).mpr ⟨hx_verts,
                  Relation.ReflTransGen.tail ((hmemC₁ y).mp hyC₁).2 ⟨{x, y}, hs_rem, by simp, by simp⟩⟩)
              have hFiltEmpty : C₁.filter (fun u => u ∈ ({x, y} : Finset (Fin S.n))) = ∅ := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false, not_and]
                intro huC₁ huxy
                rcases huxy with rfl | rfl
                · exact hxC₁ huC₁
                · exact hy_not_C₁ huC₁
              rw [hFiltEmpty, Finset.card_empty]
              exact dvd_zero 2
          rcases hColEven with ⟨k_even, hk_even⟩
          omega

        have hAdjSymm : ∀ {x y : Fin S.n},
            Relation.ReflTransGen AdjRem x y → Relation.ReflTransGen AdjRem y x := by
          intro x y hrel
          induction hrel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨s, hs, ha, hb⟩
            exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨s, hs, hb, ha⟩) ih
        have hPathB_rev : Relation.ReflTransGen AdjRem b₂ b₁ := hAdjSymm hPathB

        have hLiftLk : ∀ u w : Fin S.n,
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkAll, a ∈ s ∧ b ∈ s) u w →
            Relation.ReflTransGen AdjRem u w := by
          intro u w hRel
          induction hRel with
          | refl => exact Relation.ReflTransGen.refl
          | @tail x y _ hstep ih =>
            rcases hstep with ⟨s, hs_all, hx, hy⟩
            by_cases hss₀ : s = s₀
            · subst hss₀
              rw [hs₀_eq] at hx hy
              have hx' : x = b₁ ∨ x = b₂ := by simpa using hx
              have hy' : y = b₁ ∨ y = b₂ := by simpa using hy
              have hxy_rem : Relation.ReflTransGen AdjRem x y := by
                rcases hx' with hxb | hxb
                · rcases hy' with hyb | hyb
                  · rw [hxb, hyb]
                  · rw [hxb, hyb]; exact hPathB
                · rcases hy' with hyb | hyb
                  · rw [hxb, hyb]; exact hPathB_rev
                  · rw [hxb, hyb]
              exact Relation.ReflTransGen.trans ih hxy_rem
            · have hs_rem : s ∈ lkEdges := by
                rw [hLkEdgesEq]
                exact (List.mem_erase_of_ne hss₀).mpr hs_all
              exact Relation.ReflTransGen.tail ih ⟨s, hs_rem, hx, hy⟩

        have hConnRem : IsSimpleGraphConn lkVerts lkEdges := by
          rw [hLkVertsEq]
          exact ⟨hLkAllConn.1, fun u hu w hw => hLiftLk u w (hLkAllConn.2 u hu w hw)⟩

        refine ⟨hConnRem, fun _ => ⟨?_, ?_⟩, fun hnot => absurd ((hBdryVertIff v).mpr hvτ) hnot⟩
        · rw [hDeg1Set, Finset.card_pair hb₁₂]
        · intro u hu_v
          have hu_all : u ∈ lkVertsAll := hLkVertsEq ▸ hu_v
          by_cases hus : u ∈ s₀
          · exact Or.inl ((hDegRemSplit u hu_all).1 hus)
          · exact Or.inr ((hDegRemSplit u hu_all).2 hus)
      · have hRemFiltEq : tris_rem.filter (fun c => decide (v ∈ c)) =
            tris_all.filter (fun c => decide (v ∈ c)) := by
          rw [hRemEq, hFilterErase tris_all (fun c => decide (v ∈ c)) τ₀ hNodupMap hτ₀_mem_all,
            decide_eq_false hvτ]
          simp
        have hLkEdgesEq : lkEdges = lkAll := by dsimp only [lkEdges, lkAll]; rw [hRemFiltEq]
        have hLkVertsEq : lkVerts = lkVertsAll := by dsimp only [lkVerts, lkVertsAll]; rw [hLkEdgesEq]
        refine ⟨by rwa [hLkVertsEq, hLkEdgesEq],
          fun hbdry => absurd ((hBdryVertIff v).mp hbdry) hvτ,
          fun _ u hu => ?_⟩
        rw [hLkEdgesEq]
        exact hLkAllDeg2 u (hLkVertsEq ▸ hu)

    have hCombDisk : IsCombDisk2 S.n tris_rem :=
      ⟨hRemNe, hNodupRem, hCardRem, hEdge12, hLinks, hSkelConn, hBdryNe, hBdryConn, hEuler1⟩

    have hSimpMono : ∀ {s₁ s₂ : Finset (Fin S.n)}, s₁ ⊆ s₂ →
        zhSimplexCarrier S.n s₁ ⊆ zhSimplexCarrier S.n s₂ := by
      intro s₁ s₂ hsub w hw
      exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hi1 => hi (hsub hi1))⟩

    have hCarrUnion : S.carrier = surf2Carrier S.n tris_rem ∪ zhSimplexCarrier S.n τ₀ := by
      ext w
      change (∃ f ∈ S.tris, w ∈ zhSimplexCarrier S.n (pbtcTriFinset f)) ↔
        (∃ c ∈ tris_rem, w ∈ simplexCarrier S.n c) ∨ w ∈ zhSimplexCarrier S.n τ₀
      constructor
      · rintro ⟨f, hf, hw⟩
        by_cases hff₀ : f = f₀
        · subst hff₀; exact Or.inr hw
        · refine Or.inl ⟨pbtcTriFinset f, ?_, hw⟩
          exact List.mem_map_of_mem ((List.mem_erase_of_ne hff₀).mpr hf)
      · rintro (⟨c, hc_rem, hw⟩ | hw)
        · rcases List.mem_map.mp hc_rem with ⟨f, hf_er, rfl⟩
          exact ⟨f, List.mem_of_mem_erase hf_er, hw⟩
        · exact ⟨f₀, hf₀, hw⟩

    have hBdryCarrEq : surf2BdryCarrier S.n tris_rem =
        zhSimplexCarrier S.n {a₀, a₁} ∪ zhSimplexCarrier S.n {a₁, a₂} ∪
          zhSimplexCarrier S.n {a₂, a₀} := by
      ext w
      change (∃ e ∈ surf2BdryEdges S.n tris_rem, w ∈ simplexCarrier S.n e) ↔
        ((w ∈ zhSimplexCarrier S.n {a₀, a₁} ∨ w ∈ zhSimplexCarrier S.n {a₁, a₂}) ∨
          w ∈ zhSimplexCarrier S.n {a₂, a₀})
      simp only [hBdryEdgesIff]
      change (∃ e, (e = {a₀, a₁} ∨ e = {a₁, a₂} ∨ e = {a₂, a₀}) ∧ w ∈ zhSimplexCarrier S.n e) ↔ _
      constructor
      · rintro ⟨e, rfl | rfl | rfl, hw⟩
        · exact Or.inl (Or.inl hw)
        · exact Or.inl (Or.inr hw)
        · exact Or.inr hw
      · rintro ((hw | hw) | hw)
        · exact ⟨{a₀, a₁}, Or.inl rfl, hw⟩
        · exact ⟨{a₁, a₂}, Or.inr (Or.inl rfl), hw⟩
        · exact ⟨{a₂, a₀}, Or.inr (Or.inr rfl), hw⟩

    have hCarrInter : surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n τ₀ =
        surf2BdryCarrier S.n tris_rem := by
      apply Set.Subset.antisymm
      · rintro w ⟨⟨c, hc_rem, hwc⟩, hwτ⟩
        rw [hBdryCarrEq]
        have hnot_sub : ¬ (τ₀ ⊆ c) := hNonSub c hc_rem
        by_cases ha₂_c : a₂ ∈ c
        · by_cases ha₀_c : a₀ ∈ c
          · by_cases ha₁_c : a₁ ∈ c
            · exfalso
              apply hnot_sub
              intro x hx
              rw [hτ₀_eq] at hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact ha₀_c
              · rcases Finset.mem_insert.mp hx with rfl | hx
                · exact ha₁_c
                · rw [Finset.mem_singleton.mp hx]; exact ha₂_c
            · right
              refine ⟨hwτ.1, hwτ.2.1, fun i hi => ?_⟩
              by_cases hi₁ : i = a₁
              · subst hi₁; exact hwc.2.2 a₁ ha₁_c
              · apply hwτ.2.2 i
                intro hiτ
                rw [hτ₀_eq] at hiτ
                rcases Finset.mem_insert.mp hiτ with rfl | hiτ
                · exact hi (by simp)
                · rcases Finset.mem_insert.mp hiτ with rfl | hiτ
                  · exact hi₁ rfl
                  · rw [Finset.mem_singleton.mp hiτ] at hi
                    exact hi (by simp)
          · left; right
            refine ⟨hwτ.1, hwτ.2.1, fun i hi => ?_⟩
            by_cases hi₀ : i = a₀
            · subst hi₀; exact hwc.2.2 a₀ ha₀_c
            · apply hwτ.2.2 i
              intro hiτ
              rw [hτ₀_eq] at hiτ
              rcases Finset.mem_insert.mp hiτ with rfl | hiτ
              · exact hi₀ rfl
              · exact hi hiτ
        · left; left
          refine ⟨hwτ.1, hwτ.2.1, fun i hi => ?_⟩
          by_cases hi₂ : i = a₂
          · subst hi₂; exact hwc.2.2 a₂ ha₂_c
          · apply hwτ.2.2 i
            intro hiτ
            rw [hτ₀_eq] at hiτ
            rcases Finset.mem_insert.mp hiτ with rfl | hiτ
            · exact hi (by simp)
            · rcases Finset.mem_insert.mp hiτ with rfl | hiτ
              · exact hi (by simp)
              · exact hi₂ (Finset.mem_singleton.mp hiτ)
      · rintro w ⟨e, he_bdry, hwe⟩
        have he_edges : e ∈ surf2Edges S.n tris_rem := (Finset.mem_filter.mp he_bdry).1
        rcases (Finset.mem_filter.mp he_edges).2.2 with ⟨c, hc_rem, hec⟩
        have heτ : e ⊆ τ₀ := ((hSub2τ₀ e).mpr ((hBdryEdgesIff e).mp he_bdry)).2
        exact ⟨⟨c, hc_rem, hSimpMono hec hwe⟩, hSimpMono heτ hwe⟩

    exact ⟨hCombDisk, hWalk, hCardτ₀, hNonSub, hCarrUnion, hCarrInter, hBdryCarrEq⟩

  
  
  
  have hPillar2 : ∀ (N : ℕ) (D : Set (Fin N → ℝ)) (f₀ : Fin N × Fin N × Fin N)
      (Φ : ℝ × ℝ → (Fin N → ℝ)) (γ : ℝ → (Fin N → ℝ)),
      (pbtcTriFinset f₀).card = 3 →
      zhSimplexCarrier N {f₀.1, f₀.2.1} ∪
        zhSimplexCarrier N {f₀.2.1, f₀.2.2} ∪
        zhSimplexCarrier N {f₀.2.2, f₀.1} ⊆ D →
      (∀ w ∈ D, min (w f₀.1) (min (w f₀.2.1) (w f₀.2.2)) = 0) →
      ContinuousOn Φ (closedSquare2 1) →
      Set.InjOn Φ (closedSquare2 1) →
      Φ '' (closedSquare2 1) = D →
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
        ((D ∪ zhSimplexCarrier N (pbtcTriFinset f₀)) \ {pecsTriBary N f₀}) →
      IsZHNullhomotopicLoopIn
        ((D ∪ zhSimplexCarrier N (pbtcTriFinset f₀)) \ {pecsTriBary N f₀}) γ := by
    intro N D f₀ Φ γ hCard3 hEdgesInD hMinZeroOnD hContΦ hInjΦ hImgΦ hContγ hLoopγ hMapsγ
    let a₀ : Fin N := f₀.1
    let a₁ : Fin N := f₀.2.1
    let a₂ : Fin N := f₀.2.2
    let τ₀ : Finset (Fin N) := pbtcTriFinset f₀
    let Δ₀ : Set (Fin N → ℝ) := zhSimplexCarrier N τ₀
    let b₀ : Fin N → ℝ := pecsTriBary N f₀
    let X_punc : Set (Fin N → ℝ) := (D ∪ Δ₀) \ {b₀}
    have hτ₀_eq : τ₀ = ({a₀, a₁, a₂} : Finset (Fin N)) := rfl
    have hCardτ₀ : τ₀.card = 3 := hCard3

    have ha₀₁ : a₀ ≠ a₁ := by
      intro h
      have hsub : τ₀ ⊆ ({a₁, a₂} : Finset (Fin N)) := by
        intro x hx; rw [hτ₀_eq, h] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
      have hle : τ₀.card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le a₁ {a₂}) (by simp))
      omega
    have ha₁₂ : a₁ ≠ a₂ := by
      intro h
      have hsub : τ₀ ⊆ ({a₀, a₂} : Finset (Fin N)) := by
        intro x hx; rw [hτ₀_eq, h] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all
      have hle : τ₀.card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le a₀ {a₂}) (by simp))
      omega
    have ha₀₂ : a₀ ≠ a₂ := by
      intro h
      have hsub : τ₀ ⊆ ({a₁, a₂} : Finset (Fin N)) := by
        intro x hx; rw [hτ₀_eq, h] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp
        · exact hx
      have hle : τ₀.card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le a₁ {a₂}) (by simp))
      omega

    have hb₀_a₀ : b₀ a₀ = 1 / 3 := by
      dsimp only [b₀, a₀, a₁, a₂] at *
      simp [pecsTriBary, ha₀₁, ha₀₂]
    have hb₀_a₁ : b₀ a₁ = 1 / 3 := by
      dsimp only [b₀, a₀, a₁, a₂] at *
      simp [pecsTriBary, ha₀₁.symm, ha₁₂]
    have hb₀_a₂ : b₀ a₂ = 1 / 3 := by
      dsimp only [b₀, a₀, a₁, a₂] at *
      simp [pecsTriBary, ha₀₂.symm, ha₁₂.symm]
    have hb₀_out : ∀ i : Fin N, i ∉ τ₀ → b₀ i = 0 := by
      intro i hi
      have hi₀ : i ≠ a₀ := fun h => hi (by rw [hτ₀_eq, h]; simp)
      have hi₁ : i ≠ a₁ := fun h => hi (by rw [hτ₀_eq, h]; simp)
      have hi₂ : i ≠ a₂ := fun h => hi (by rw [hτ₀_eq, h]; simp)
      dsimp only [b₀, a₀, a₁, a₂] at *
      simp [pecsTriBary, hi₀, hi₁, hi₂]

    have hSumτ₀ : ∀ g : Fin N → ℝ, (∀ i ∉ τ₀, g i = 0) →
        ∑ i : Fin N, g i = g a₀ + g a₁ + g a₂ := by
      intro g hg_out
      have hsub : ∑ i : Fin N, g i = ∑ i ∈ τ₀, g i :=
        (Finset.sum_subset (Finset.subset_univ τ₀) (fun i _ hi => hg_out i hi)).symm
      have ha₀_not : a₀ ∉ ({a₁, a₂} : Finset (Fin N)) := by simp [ha₀₁, ha₀₂]
      have ha₁_not : a₁ ∉ ({a₂} : Finset (Fin N)) := by simp [ha₁₂]
      rw [hsub, hτ₀_eq, Finset.sum_insert ha₀_not, Finset.sum_insert ha₁_not,
        Finset.sum_singleton, ← add_assoc]

    have hb₀_sum : ∑ i : Fin N, b₀ i = 1 := by
      rw [hSumτ₀ b₀ hb₀_out, hb₀_a₀, hb₀_a₁, hb₀_a₂]
      norm_num

    let m_fn : (Fin N → ℝ) → ℝ := fun w => min (w a₀) (min (w a₁) (w a₂))
    have hCont_m : Continuous m_fn :=
      (continuous_apply a₀).min ((continuous_apply a₁).min (continuous_apply a₂))
    have hm_b₀ : m_fn b₀ = 1 / 3 := by
      dsimp only [m_fn]
      rw [hb₀_a₀, hb₀_a₁, hb₀_a₂]
      norm_num
    have hb₀_not_D : b₀ ∉ D := by
      intro hbD
      have h0 : m_fn b₀ = 0 := hMinZeroOnD b₀ hbD
      linarith
    have hD_sub_X : D ⊆ X_punc := by
      intro w hw
      exact ⟨Or.inl hw, fun hEq => hb₀_not_D (Set.mem_singleton_iff.mp hEq ▸ hw)⟩

    have hm_bounds : ∀ w ∈ X_punc, 0 ≤ m_fn w ∧ m_fn w < 1 / 3 ∧ 0 < 1 - 3 * m_fn w := by
      rintro w ⟨hw_union, hw_ne⟩
      have hw_ne' : w ≠ b₀ := fun h => hw_ne (Set.mem_singleton_iff.mpr h)
      rcases hw_union with hwD | hwΔ
      · have hm0 : m_fn w = 0 := hMinZeroOnD w hwD
        rw [hm0]
        exact ⟨le_rfl, by norm_num, by norm_num⟩
      · have hm_nonneg : 0 ≤ m_fn w :=
          le_min (hwΔ.1 a₀) (le_min (hwΔ.1 a₁) (hwΔ.1 a₂))
        have hsum3 : w a₀ + w a₁ + w a₂ = 1 := by
          rw [← hSumτ₀ w hwΔ.2.2]
          exact hwΔ.2.1
        have hm_le0 : m_fn w ≤ w a₀ := min_le_left _ _
        have hm_le1 : m_fn w ≤ w a₁ := le_trans (min_le_right _ _) (min_le_left _ _)
        have hm_le2 : m_fn w ≤ w a₂ := le_trans (min_le_right _ _) (min_le_right _ _)
        have hm_le_third : m_fn w ≤ 1 / 3 := by linarith
        have hm_ne_third : m_fn w ≠ 1 / 3 := by
          intro hm_eq
          apply hw_ne'
          funext i
          by_cases hiτ : i ∈ τ₀
          · rw [hτ₀_eq] at hiτ
            rcases Finset.mem_insert.mp hiτ with rfl | hiτ
            · rw [hb₀_a₀]; linarith
            · rcases Finset.mem_insert.mp hiτ with rfl | hiτ
              · rw [hb₀_a₁]; linarith
              · rw [Finset.mem_singleton.mp hiτ, hb₀_a₂]; linarith
          · rw [hwΔ.2.2 i hiτ, hb₀_out i hiτ]
        have hm_lt : m_fn w < 1 / 3 := lt_of_le_of_ne hm_le_third hm_ne_third
        exact ⟨hm_nonneg, hm_lt, by linarith⟩

    let u_proj : (Fin N → ℝ) → (Fin N → ℝ) :=
      fun w => (1 - 3 * m_fn w)⁻¹ • (w - (3 * m_fn w) • b₀)
    let R_punc : ℝ × (Fin N → ℝ) → (Fin N → ℝ) :=
      fun p => (1 - p.1) • p.2 + p.1 • u_proj p.2

    have hCont_uproj : ContinuousOn u_proj X_punc := by
      have hCont_den : ContinuousOn (fun w : Fin N → ℝ => 1 - 3 * m_fn w) X_punc :=
        (continuous_const.sub (continuous_const.mul hCont_m)).continuousOn
      have hCont_inv : ContinuousOn (fun w : Fin N → ℝ => (1 - 3 * m_fn w)⁻¹) X_punc :=
        hCont_den.inv₀ (fun w hw => ne_of_gt (hm_bounds w hw).2.2)
      exact hCont_inv.smul (continuousOn_id.sub
        ((continuous_const.mul hCont_m).continuousOn.smul continuousOn_const))

    have hCont_Rpunc : ContinuousOn R_punc (Set.Icc (0 : ℝ) 1 ×ˢ X_punc) := by
      refine ((continuous_const.sub continuous_fst).continuousOn.smul
        continuous_snd.continuousOn).add
        (continuous_fst.continuousOn.smul
          (hCont_uproj.comp continuous_snd.continuousOn (fun p hp => hp.2)))

    have hRpunc_props : ∀ w ∈ X_punc,
        R_punc (0, w) = w ∧
        R_punc (1, w) ∈ D ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, R_punc (s, w) ∈ X_punc := by
      intro w hw
      obtain ⟨hm0, hm_lt, hd_pos⟩ := hm_bounds w hw
      have hR0 : R_punc (0, w) = w := by
        ext i; simp [R_punc]
      rcases hw.1 with hwD | hwΔ
      · have hm_eq0 : m_fn w = 0 := hMinZeroOnD w hwD
        have hu_eq : u_proj w = w := by
          ext i; simp [u_proj, hm_eq0]
        refine ⟨hR0, ?_, ?_⟩
        · have hR1 : R_punc (1, w) = w := by ext i; simp [R_punc, hu_eq]
          rwa [hR1]
        · intro s _
          have hRs : R_punc (s, w) = w := by
            ext i; simp [R_punc, hu_eq]; ring
          rw [hRs]
          exact hD_sub_X hwD
      · let d : ℝ := 1 - 3 * m_fn w
        have hd_inv_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
        have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        have hu_nonneg : ∀ i : Fin N, 0 ≤ u_proj w i := by
          intro i
          change 0 ≤ d⁻¹ * (w i - 3 * m_fn w * b₀ i)
          apply mul_nonneg (le_of_lt hd_inv_pos)
          by_cases hiτ : i ∈ τ₀
          · rw [hτ₀_eq] at hiτ
            rcases Finset.mem_insert.mp hiτ with rfl | hiτ
            · rw [hb₀_a₀]; linarith [min_le_left (w a₀) (min (w a₁) (w a₂))]
            · rcases Finset.mem_insert.mp hiτ with rfl | hiτ
              · rw [hb₀_a₁]
                linarith [le_trans (min_le_right (w a₀) _) (min_le_left (w a₁) (w a₂))]
              · rw [Finset.mem_singleton.mp hiτ, hb₀_a₂]
                linarith [le_trans (min_le_right (w a₀) _) (min_le_right (w a₁) (w a₂))]
          · rw [hwΔ.2.2 i hiτ, hb₀_out i hiτ]
            norm_num
        have hu_out : ∀ i : Fin N, i ∉ τ₀ → u_proj w i = 0 := by
          intro i hiτ
          change d⁻¹ * (w i - 3 * m_fn w * b₀ i) = 0
          rw [hwΔ.2.2 i hiτ, hb₀_out i hiτ]
          ring
        have hu_sum : ∑ i : Fin N, u_proj w i = 1 := by
          have hcalc : (∑ i : Fin N, u_proj w i) =
              d⁻¹ * ((∑ i : Fin N, w i) - 3 * m_fn w * (∑ i : Fin N, b₀ i)) := by
            dsimp only [u_proj, d]
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
              Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hcalc, hwΔ.2.1, hb₀_sum]
          have hd_mul : d⁻¹ * (1 - 3 * m_fn w * 1) = d⁻¹ * d := by dsimp [d]; ring
          rw [hd_mul]
          exact inv_mul_cancel₀ hd_ne
        have hu_in_D_and_miss : u_proj w ∈ D ∧
            ∀ s ∈ Set.Icc (0 : ℝ) 1, R_punc (s, w) ≠ b₀ := by
          rcases min_choice (w a₀) (min (w a₁) (w a₂)) with hm_a₀ | hm_rest
          · have hm_a₀' : m_fn w = w a₀ := hm_a₀
            have hua₀ : u_proj w a₀ = 0 := by
              change d⁻¹ * (w a₀ - 3 * m_fn w * b₀ a₀) = 0
              rw [hb₀_a₀, hm_a₀']
              ring
            refine ⟨hEdgesInD (Or.inl (Or.inr ⟨hu_nonneg, hu_sum, fun i hi => ?_⟩)),
              fun s hs hEq => ?_⟩
            · by_cases hi0 : i = a₀
              · subst hi0; exact hua₀
              · refine hu_out i (fun hiτ => ?_)
                rw [hτ₀_eq] at hiτ
                rcases Finset.mem_insert.mp hiτ with rfl | hiτ
                · exact hi0 rfl
                · exact hi (by simpa [a₁, a₂] using hiτ)
            · have hval : R_punc (s, w) a₀ = (1 - s) * m_fn w := by
                change (1 - s) * w a₀ + s * u_proj w a₀ = (1 - s) * m_fn w
                rw [hua₀, hm_a₀']
                ring
              have hval_b : R_punc (s, w) a₀ = 1 / 3 := by rw [hEq, hb₀_a₀]
              nlinarith [hs.1, hs.2]
          · rcases min_choice (w a₁) (w a₂) with hm_12 | hm_12
            · have hm_a₁ : m_fn w = w a₁ := hm_rest.trans hm_12
              have hua₁ : u_proj w a₁ = 0 := by
                change d⁻¹ * (w a₁ - 3 * m_fn w * b₀ a₁) = 0
                rw [hb₀_a₁, hm_a₁]
                ring
              refine ⟨hEdgesInD (Or.inr ⟨hu_nonneg, hu_sum, fun i hi => ?_⟩),
                fun s hs hEq => ?_⟩
              · by_cases hi1 : i = a₁
                · subst hi1; exact hua₁
                · refine hu_out i (fun hiτ => ?_)
                  rw [hτ₀_eq] at hiτ
                  rcases Finset.mem_insert.mp hiτ with rfl | hiτ
                  · exact hi (by simp [a₀])
                  · rcases Finset.mem_insert.mp hiτ with rfl | hiτ
                    · exact hi1 rfl
                    · rw [Finset.mem_singleton.mp hiτ] at hi
                      exact hi (by simp [a₂])
              · have hval : R_punc (s, w) a₁ = (1 - s) * m_fn w := by
                  change (1 - s) * w a₁ + s * u_proj w a₁ = (1 - s) * m_fn w
                  rw [hua₁, hm_a₁]
                  ring
                have hval_b : R_punc (s, w) a₁ = 1 / 3 := by rw [hEq, hb₀_a₁]
                nlinarith [hs.1, hs.2]
            · have hm_a₂ : m_fn w = w a₂ := hm_rest.trans hm_12
              have hua₂ : u_proj w a₂ = 0 := by
                change d⁻¹ * (w a₂ - 3 * m_fn w * b₀ a₂) = 0
                rw [hb₀_a₂, hm_a₂]
                ring
              refine ⟨hEdgesInD (Or.inl (Or.inl ⟨hu_nonneg, hu_sum, fun i hi => ?_⟩)),
                fun s hs hEq => ?_⟩
              · by_cases hi2 : i = a₂
                · subst hi2; exact hua₂
                · refine hu_out i (fun hiτ => ?_)
                  rw [hτ₀_eq] at hiτ
                  rcases Finset.mem_insert.mp hiτ with rfl | hiτ
                  · exact hi (by simp [a₀])
                  · rcases Finset.mem_insert.mp hiτ with rfl | hiτ
                    · exact hi (by simp [a₁])
                    · exact hi2 (Finset.mem_singleton.mp hiτ)
              · have hval : R_punc (s, w) a₂ = (1 - s) * m_fn w := by
                  change (1 - s) * w a₂ + s * u_proj w a₂ = (1 - s) * m_fn w
                  rw [hua₂, hm_a₂]
                  ring
                have hval_b : R_punc (s, w) a₂ = 1 / 3 := by rw [hEq, hb₀_a₂]
                nlinarith [hs.1, hs.2]
        refine ⟨hR0, ?_, ?_⟩
        · have hR1 : R_punc (1, w) = u_proj w := by ext i; simp [R_punc]
          rw [hR1]
          exact hu_in_D_and_miss.1
        · intro s hs
          have hRs_Δ : R_punc (s, w) ∈ Δ₀ := by
            refine ⟨fun i => ?_, ?_, fun i hiτ => ?_⟩
            · exact add_nonneg (mul_nonneg (by linarith [hs.2]) (hwΔ.1 i))
                (mul_nonneg hs.1 (hu_nonneg i))
            · simp only [R_punc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.sum_add_distrib, ← Finset.mul_sum, hwΔ.2.1, hu_sum]
              ring
            · change (1 - s) * w i + s * u_proj w i = 0
              rw [hwΔ.2.2 i hiτ, hu_out i hiτ]
              ring
          exact ⟨Or.inr hRs_Δ, fun hmem => hu_in_D_and_miss.2 s hs (Set.mem_singleton_iff.mp hmem)⟩

    have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext q
      change (|q.1| ≤ 1 ∧ |q.2| ≤ 1) ↔ (q.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ q.2 ∈ Set.Icc (-1 : ℝ) 1)
      simp only [Set.mem_Icc, abs_le]
    have hCompSq : IsCompact (closedSquare2 1) := by
      rw [hSqEq]; exact isCompact_Icc.prod isCompact_Icc
    have hClosedSq : IsClosed (closedSquare2 1) := hCompSq.isClosed
    have hZeroInSq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by
      simp [closedSquare2]
    have hScaleSq : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ closedSquare2 1, r • q ∈ closedSquare2 1 := by
      intro r hr q hq
      refine ⟨?_, ?_⟩
      · change |r * q.1| ≤ 1
        rw [abs_mul, abs_of_nonneg hr.1]
        nlinarith [hq.1, abs_nonneg q.1, hr.2]
      · change |r * q.2| ≤ 1
        rw [abs_mul, abs_of_nonneg hr.1]
        nlinarith [hq.2, abs_nonneg q.2, hr.2]

    let Φ_inv : (Fin N → ℝ) → ℝ × ℝ := fun w =>
      @dite _ (∃ q ∈ closedSquare2 1, Φ q = w) (Classical.propDecidable _)
        (fun hw => Classical.choose hw) (fun _ => (0, 0))
    have hΦ_left : ∀ q ∈ closedSquare2 1, Φ_inv (Φ q) = q := by
      intro q hq
      have hex : ∃ q' ∈ closedSquare2 1, Φ q' = Φ q := ⟨q, hq, rfl⟩
      dsimp only [Φ_inv]
      simp only [hex, ↓reduceDIte]
      exact hInjΦ (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2
    have hΦ_right : ∀ w ∈ D, Φ_inv w ∈ closedSquare2 1 ∧ Φ (Φ_inv w) = w := by
      intro w hw
      rw [← hImgΦ] at hw
      rcases hw with ⟨q, hq, rfl⟩
      rw [hΦ_left q hq]
      exact ⟨hq, rfl⟩
    have hCont_Φinv : ContinuousOn Φ_inv D := by
      rw [continuousOn_iff_isClosed]
      intro C hC
      let K_C : Set (ℝ × ℝ) := closedSquare2 1 ∩ C
      have hCompKC : IsCompact K_C :=
        IsCompact.of_isClosed_subset hCompSq (hClosedSq.inter hC) Set.inter_subset_left
      have hClosedImg : IsClosed (Φ '' K_C) :=
        (hCompKC.image_of_continuousOn (hContΦ.mono Set.inter_subset_left)).isClosed
      refine ⟨Φ '' K_C, hClosedImg, ?_⟩
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hwC, hwD⟩
        obtain ⟨hqSq, hΦq⟩ := hΦ_right w hwD
        exact ⟨⟨Φ_inv w, ⟨hqSq, hwC⟩, hΦq⟩, hwD⟩
      · rintro ⟨⟨q, ⟨hqSq, hqC⟩, rfl⟩, hwD⟩
        rw [hΦ_left q hqSq]
        exact ⟨hqC, hwD⟩

    let γ_D : ℝ → (Fin N → ℝ) := fun t => R_punc (1, γ t)
    have hMaps_γD : Set.MapsTo γ_D (Set.Icc (0 : ℝ) 1) D :=
      fun t ht => (hRpunc_props (γ t) (hMapsγ ht)).2.1
    have hCont_γD : ContinuousOn γ_D (Set.Icc (0 : ℝ) 1) :=
      hCont_Rpunc.comp (continuousOn_const.prodMk hContγ)
        (fun t ht => ⟨by norm_num, hMapsγ ht⟩)
    let q_loop : ℝ → ℝ × ℝ := fun t => Φ_inv (γ_D t)
    have hCont_q : ContinuousOn q_loop (Set.Icc (0 : ℝ) 1) :=
      hCont_Φinv.comp hCont_γD hMaps_γD
    have hMaps_q : Set.MapsTo q_loop (Set.Icc (0 : ℝ) 1) (closedSquare2 1) :=
      fun t ht => (hΦ_right (γ_D t) (hMaps_γD ht)).1
    have hLoop_q : q_loop 0 = q_loop 1 := by
      dsimp only [q_loop, γ_D]
      rw [hLoopγ]

    let K₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let K₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let H₁_st : ℝ × ℝ → (Fin N → ℝ) := fun p => R_punc (2 * p.1, γ p.2)
    let H₂_st : ℝ × ℝ → (Fin N → ℝ) := fun p => Φ ((2 - 2 * p.1) • q_loop p.2)
    let H : ℝ × ℝ → (Fin N → ℝ) := fun p =>
      @ite _ (p.1 ≤ (1 / 2 : ℝ)) (Classical.propDecidable _) (H₁_st p) (H₂_st p)

    have hClosedK₁ : IsClosed K₁ := isClosed_Icc.prod isClosed_Icc
    have hClosedK₂ : IsClosed K₂ := isClosed_Icc.prod isClosed_Icc
    have hUnionK : K₁ ∪ K₂ = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext p
      simp only [K₁, K₂, Set.mem_union, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (⟨⟨h0, h1⟩, ht⟩ | ⟨⟨h0, h1⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
      · rintro ⟨⟨h0, h1⟩, ht⟩
        rcases le_total p.1 (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨h0, hle⟩, ht⟩
        · exact Or.inr ⟨⟨hge, h1⟩, ht⟩

    have hCont_H₁st : ContinuousOn H₁_st K₁ := by
      refine hCont_Rpunc.comp
        ((continuous_const.mul continuous_fst).continuousOn.prodMk
          (hContγ.comp continuous_snd.continuousOn (fun p hp => hp.2))) ?_
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      exact ⟨⟨by linarith, by linarith⟩, hMapsγ ht⟩

    have hCont_H₂st : ContinuousOn H₂_st K₂ := by
      refine hContΦ.comp
        (((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn).smul
          (hCont_q.comp continuous_snd.continuousOn (fun p hp => hp.2))) ?_
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      exact hScaleSq (2 - 2 * s) ⟨by linarith, by linarith⟩ (q_loop t) (hMaps_q ht)

    have hEq_K₁ : Set.EqOn H H₁_st K₁ := by
      rintro ⟨s, t⟩ ⟨⟨_, hs1⟩, _⟩
      dsimp only [H]
      simp only [hs1, ↓reduceIte]
    have hEq_K₂ : Set.EqOn H H₂_st K₂ := by
      rintro ⟨s, t⟩ ⟨⟨hs0, _⟩, ht⟩
      dsimp only [H]
      by_cases hs_le : s ≤ 1 / 2
      · simp only [hs_le, ↓reduceIte]
        have hs_eq : s = 1 / 2 := le_antisymm hs_le hs0
        dsimp only [H₁_st, H₂_st]
        rw [hs_eq]
        norm_num
        exact ((hΦ_right (γ_D t) (hMaps_γD ht)).2).symm
      · simp only [hs_le, ↓reduceIte]

    have hCont_H : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [← hUnionK]
      exact (hCont_H₁st.congr hEq_K₁).union_of_isClosed (hCont_H₂st.congr hEq_K₂)
        hClosedK₁ hClosedK₂

    let p₀ : Fin N → ℝ := Φ (0, 0)
    have hp₀_D : p₀ ∈ D := by
      rw [← hImgΦ]
      exact ⟨(0, 0), hZeroInSq, rfl⟩
    refine ⟨H, p₀, hD_sub_X hp₀_D, hCont_H, ?_, ?_, ?_⟩
    · intro s hs t ht
      dsimp only [H]
      by_cases hs_le : s ≤ 1 / 2
      · simp only [hs_le, ↓reduceIte]
        exact (hRpunc_props (γ t) (hMapsγ ht)).2.2 (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · simp only [hs_le, ↓reduceIte]
        apply hD_sub_X
        rw [← hImgΦ]
        exact ⟨(2 - 2 * s) • q_loop t,
          hScaleSq (2 - 2 * s) ⟨by linarith [hs.2], by linarith⟩ (q_loop t) (hMaps_q ht), rfl⟩
    · intro s _
      dsimp only [H, H₁_st, H₂_st]
      by_cases hs_le : s ≤ 1 / 2
      · simp only [hs_le, ↓reduceIte, hLoopγ]
      · simp only [hs_le, ↓reduceIte, hLoop_q]
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H, H₁_st]
        have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [h0_le, ↓reduceIte, mul_zero]
        exact (hRpunc_props (γ t) (hMapsγ ht)).1
      · dsimp only [H, H₂_st, p₀]
        have h1_nle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        simp only [h1_nle, ↓reduceIte]
        norm_num
        rfl

  
  
  
  have hPillar3 : ∀ (S : PBTCCombSurf2) (f₀ : Fin S.n × Fin S.n × Fin S.n)
      (γ : ℝ → (Fin S.n → ℝ)),
      f₀ ∈ S.tris →
      (pbtcTriFinset f₀).card = 3 →
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S.carrier →
      ∃ γ₁ : ℝ → (Fin S.n → ℝ),
        ContinuousOn γ₁ (Set.Icc (0 : ℝ) 1) ∧
        γ₁ 0 = γ₁ 1 ∧
        Set.MapsTo γ₁ (Set.Icc (0 : ℝ) 1) (S.carrier \ {pecsTriBary S.n f₀}) ∧
        (IsZHNullhomotopicLoopIn S.carrier γ₁ → IsZHNullhomotopicLoopIn S.carrier γ) := by
    intro S f₀ γ _hf₀ hCard3 hContγ hLoopγ hMapsγ
    have hn3 : 3 ≤ S.n := by
      have hle := Finset.card_le_card (Finset.subset_univ (pbtcTriFinset f₀))
      rw [hCard3, Finset.card_fin] at hle
      exact hle
    have hn_pos : 0 < S.n := by omega
    have hn_rpos : (0 : ℝ) < (S.n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_rne : (S.n : ℝ) ≠ 0 := ne_of_gt hn_rpos
    have hUnivNe : (Finset.univ : Finset (Fin S.n)).Nonempty :=
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩

    let ε : ℝ := 1 / (2 * (S.n : ℝ))
    have hε_pos : 0 < ε := div_pos zero_lt_one (mul_pos zero_lt_two hn_rpos)
    obtain ⟨δ, hδ_pos, hUnif⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hContγ) ε hε_pos

    have hCoordDist : ∀ (w₁ w₂ : Fin S.n → ℝ) (i : Fin S.n),
        |w₁ i - w₂ i| ≤ dist w₁ w₂ := by
      intro w₁ w₂ i
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (w₁ - w₂) i

    let M : ℕ := Nat.ceil (1 / δ) + 1
    have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hStepLtδ : 1 / (M : ℝ) < δ := by
      rw [div_lt_iff₀ hM_pos, ← div_lt_iff₀' hδ_pos]
      have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
      have hcast : (M : ℝ) = (Nat.ceil (1 / δ) : ℝ) + 1 := by
        dsimp only [M]; push_cast; rfl
      linarith

    have hPigeon : ∀ w ∈ S.carrier, ∃ v : Fin S.n, 1 / (S.n : ℝ) ≤ w v := by
      rintro w ⟨f, _, hw⟩
      by_contra hnot
      have hnot' : ∀ i : Fin S.n, w i < 1 / (S.n : ℝ) :=
        fun i => lt_of_not_ge (fun hge => hnot ⟨i, hge⟩)
      have hsum_lt : (∑ i ∈ (Finset.univ : Finset (Fin S.n)), w i) <
          ∑ _i ∈ (Finset.univ : Finset (Fin S.n)), (1 / (S.n : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hUnivNe (fun i _ => hnot' i)
      rw [hw.2.1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn_rne] at hsum_lt
      linarith

    have hGridMem : ∀ k : ℕ, k ≤ M → (k : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro k hk
      exact ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos),
        (div_le_one hM_pos).mpr (by exact_mod_cast hk)⟩

    let v_raw : ℕ → Fin S.n := fun k =>
      if hk : k < M then
        Classical.choose (hPigeon (γ ((k : ℝ) / (M : ℝ)))
          (hMapsγ (hGridMem k (Nat.le_of_lt hk))))
      else
        ⟨0, hn_pos⟩
    let v_node : ℕ → Fin S.n := fun k => if k < M then v_raw k else v_raw 0
    let p : ℕ → (Fin S.n → ℝ) := fun k => Pi.single (v_node k) (1 : ℝ)

    have hv_node_0 : v_node 0 = v_raw 0 := by
      have h0_lt : 0 < M := by omega
      dsimp only [v_node]; simp only [h0_lt, ↓reduceIte]
    have hv_node_M : v_node M = v_raw 0 := by
      have hM_nlt : ¬ (M < M) := Nat.lt_irrefl M
      dsimp only [v_node]; simp only [hM_nlt, ↓reduceIte]
    have hp_per : p M = p 0 := by
      dsimp only [p]
      rw [hv_node_M, hv_node_0]

    have hNodeGe : ∀ k : ℕ, k ≤ M →
        1 / (S.n : ℝ) ≤ γ ((k : ℝ) / (M : ℝ)) (v_node k) := by
      intro k hk
      rcases lt_or_eq_of_le hk with hlt | rfl
      · dsimp only [v_node, v_raw]
        simp only [hlt, ↓reduceIte, ↓reduceDIte]
        exact Classical.choose_spec (hPigeon (γ ((k : ℝ) / (M : ℝ)))
          (hMapsγ (hGridMem k (Nat.le_of_lt hlt))))
      · rw [hv_node_M, div_self hM_ne, ← hLoopγ]
        have h0_lt : 0 < M := by omega
        have hspec0 := Classical.choose_spec (hPigeon (γ (((0 : ℕ) : ℝ) / (M : ℝ)))
          (hMapsγ (hGridMem 0 (Nat.zero_le M))))
        have hv0 : v_raw 0 = Classical.choose (hPigeon (γ (((0 : ℕ) : ℝ) / (M : ℝ)))
            (hMapsγ (hGridMem 0 (Nat.zero_le M)))) := by
          dsimp only [v_raw]; simp only [h0_lt, ↓reduceDIte]
        rw [hv0]
        simpa using hspec0

    let τ_cl : ℕ → ℝ → ℝ := fun k t => max 0 (min 1 ((M : ℝ) * t - (k : ℝ)))
    let γ₁ : ℝ → (Fin S.n → ℝ) := fun t =>
      p 0 + ∑ k ∈ Finset.range M, τ_cl k t • (p (k + 1) - p k)

    have hCont_γ₁ : Continuous γ₁ := by
      refine continuous_const.add (continuous_finsetSum (Finset.range M) fun k _ => ?_)
      exact (continuous_const.max
        (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))).smul
        continuous_const

    have hLoop_γ₁ : γ₁ 0 = γ₁ 1 := by
      have h0 : γ₁ 0 = p 0 := by
        dsimp only [γ₁]
        have hsum0 : (∑ k ∈ Finset.range M, τ_cl k 0 • (p (k + 1) - p k)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hτ0 : τ_cl k 0 = 0 := by
            dsimp only [τ_cl]
            rw [mul_zero, zero_sub, min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [hτ0, zero_smul]
        rw [hsum0, add_zero]
      have h1 : γ₁ 1 = p 0 := by
        dsimp only [γ₁]
        have hEach1 : ∀ k ∈ Finset.range M,
            τ_cl k 1 • (p (k + 1) - p k) = p (k + 1) - p k := by
          intro k hk
          have hk_lt : k < M := Finset.mem_range.mp hk
          have hk_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk_lt
          have hτ1 : τ_cl k 1 = 1 := by
            dsimp only [τ_cl]
            rw [mul_one, min_eq_left (by linarith), max_eq_right zero_le_one]
          rw [hτ1, one_smul]
        rw [Finset.sum_congr rfl hEach1, Finset.sum_range_sub p M, hp_per, sub_self, add_zero]
      rw [h0, h1]

    have hSegEval : ∀ (k₀ : ℕ), k₀ < M →
        ∀ t ∈ Set.Icc ((k₀ : ℝ) / (M : ℝ)) (((k₀ + 1 : ℕ) : ℝ) / (M : ℝ)),
          let α := (M : ℝ) * t - (k₀ : ℝ)
          α ∈ Set.Icc (0 : ℝ) 1 ∧ γ₁ t = (1 - α) • p k₀ + α • p (k₀ + 1) := by
      intro k₀ hk₀ t ht
      let α : ℝ := (M : ℝ) * t - (k₀ : ℝ)
      have hMt_lo : (k₀ : ℝ) ≤ (M : ℝ) * t := by
        have := (div_le_iff₀ hM_pos).mp ht.1
        linarith
      have hMt_hi : (M : ℝ) * t ≤ (k₀ : ℝ) + 1 := by
        have h1 := (le_div_iff₀ hM_pos).mp ht.2
        have hcast : ((k₀ + 1 : ℕ) : ℝ) = (k₀ : ℝ) + 1 := by push_cast; rfl
        linarith
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
      refine ⟨hα_mem, ?_⟩
      have hRangeEq : Finset.range M = Finset.range ((k₀ + 1) + (M - 1 - k₀)) :=
        congrArg Finset.range (by omega : M = (k₀ + 1) + (M - 1 - k₀))
      dsimp only [γ₁]
      rw [hRangeEq, Finset.sum_range_add, Finset.sum_range_succ]
      have hPre : (∑ k ∈ Finset.range k₀, τ_cl k t • (p (k + 1) - p k)) = p k₀ - p 0 := by
        have hEach : ∀ k ∈ Finset.range k₀,
            τ_cl k t • (p (k + 1) - p k) = p (k + 1) - p k := by
          intro k hk
          have hk_lt : k < k₀ := Finset.mem_range.mp hk
          have hk_le : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hk_lt
          have hτ : τ_cl k t = 1 := by
            dsimp only [τ_cl]
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          rw [hτ, one_smul]
        rw [Finset.sum_congr rfl hEach, Finset.sum_range_sub p k₀]
      have hMid : τ_cl k₀ t = α := by
        dsimp only [τ_cl]
        change max 0 (min 1 α) = α
        rw [min_eq_right hα_mem.2, max_eq_right hα_mem.1]
      have hSuf : (∑ x ∈ Finset.range (M - 1 - k₀),
          τ_cl (k₀ + 1 + x) t • (p (k₀ + 1 + x + 1) - p (k₀ + 1 + x))) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hx_cast : ((k₀ + 1 + x : ℕ) : ℝ) = (k₀ : ℝ) + 1 + (x : ℝ) := by
          push_cast; ring
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
        have hτ0 : τ_cl (k₀ + 1 + x) t = 0 := by
          dsimp only [τ_cl]
          rw [hx_cast, min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hτ0, zero_smul]
      rw [hPre, hMid, hSuf, add_zero]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

    have hCoverIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ k₀ : ℕ, k₀ < M ∧
          t ∈ Set.Icc ((k₀ : ℝ) / (M : ℝ)) (((k₀ + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
      · refine ⟨M - 1, by omega, ?_, ?_⟩
        · exact (div_le_one hM_pos).mpr (by exact_mod_cast (show M - 1 ≤ M by omega))
        · have h1 : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (show M - 1 + 1 = M by omega)
          rw [h1, div_self hM_ne]
      · have hMt0 : 0 ≤ (M : ℝ) * t := mul_nonneg (le_of_lt hM_pos) ht.1
        have hMtM : (M : ℝ) * t < (M : ℝ) := mul_lt_of_lt_one_right hM_pos ht_lt1
        let z : ℤ := Int.floor ((M : ℝ) * t)
        have hz0 : 0 ≤ z := Int.floor_nonneg.mpr hMt0
        have hz_le : (z : ℝ) ≤ (M : ℝ) * t := Int.floor_le ((M : ℝ) * t)
        have hz_lt_r : (z : ℝ) < (M : ℝ) := lt_of_le_of_lt hz_le hMtM
        have hz_lt_z : z < (M : ℤ) := by exact_mod_cast hz_lt_r
        let k₀ : ℕ := z.toNat
        have hk₀_z : (k₀ : ℤ) = z := Int.toNat_of_nonneg hz0
        have hk₀_r : (k₀ : ℝ) = (z : ℝ) := by exact_mod_cast hk₀_z
        have hk₀_lt : k₀ < M := by omega
        refine ⟨k₀, hk₀_lt, ?_, ?_⟩
        · rw [div_le_iff₀ hM_pos, mul_comm, hk₀_r]
          exact hz_le
        · rw [le_div_iff₀ hM_pos, mul_comm]
          have hcast : ((k₀ + 1 : ℕ) : ℝ) = (z : ℝ) + 1 := by
            push_cast; rw [hk₀_r]
          rw [hcast]
          exact le_of_lt (Int.lt_floor_add_one ((M : ℝ) * t))

    have hSingleInSimp : ∀ (s : Finset (Fin S.n)) (u : Fin S.n),
        u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier S.n s := by
      intro s u hu
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · by_cases hiu : i = u
        · subst hiu; simp
        · simp [hiu]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hbu; simp [hbu]
        · intro hnu; exact absurd (Finset.mem_univ u) hnu
      · have hiu : i ≠ u := fun h => hi (h ▸ hu)
        simp [hiu]

    have hSimpConv : ∀ {s : Finset (Fin S.n)} {w₁ w₂ : Fin S.n → ℝ} {r : ℝ},
        w₁ ∈ zhSimplexCarrier S.n s → w₂ ∈ zhSimplexCarrier S.n s →
        r ∈ Set.Icc (0 : ℝ) 1 →
        (1 - r) • w₁ + r • w₂ ∈ zhSimplexCarrier S.n s := by
      intro s w₁ w₂ r hw₁ hw₂ hr
      refine ⟨fun i => add_nonneg (mul_nonneg (by linarith [hr.2]) (hw₁.1 i))
          (mul_nonneg hr.1 (hw₂.1 i)),
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]; ring,
        fun i hi => by change (1 - r) * w₁ i + r * w₂ i = 0; rw [hw₁.2.2 i hi, hw₂.2.2 i hi]; ring⟩

    have hb₀_pos_on_f₀ : ∀ a ∈ pbtcTriFinset f₀, pecsTriBary S.n f₀ a = 1 / 3 := by
      have ha01 : f₀.1 ≠ f₀.2.1 := by
        intro h
        have hsub : pbtcTriFinset f₀ ⊆ {f₀.2.1, f₀.2.2} := by
          intro x hx; dsimp [pbtcTriFinset] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · rw [h]; simp
          · exact hx
        have hle2 : (pbtcTriFinset f₀).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
        omega
      have ha12 : f₀.2.1 ≠ f₀.2.2 := by
        intro h
        have hsub : pbtcTriFinset f₀ ⊆ {f₀.1, f₀.2.2} := by
          intro x hx; dsimp [pbtcTriFinset] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simp
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · rw [h]; simp
            · exact Finset.mem_insert_of_mem hx
        have hle2 : (pbtcTriFinset f₀).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
        omega
      have ha02 : f₀.1 ≠ f₀.2.2 := by
        intro h
        have hsub : pbtcTriFinset f₀ ⊆ {f₀.2.1, f₀.2.2} := by
          intro x hx; dsimp [pbtcTriFinset] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · rw [h]; simp
          · exact hx
        have hle2 : (pbtcTriFinset f₀).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
        omega
      intro a ha
      dsimp [pbtcTriFinset] at ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp [pecsTriBary, ha01, ha02]
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · simp [pecsTriBary, ha01.symm, ha12]
        · rw [Finset.mem_singleton.mp ha]
          simp [pecsTriBary, ha02.symm, ha12.symm]

    have hChordProps : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ₁ t ∈ S.carrier \ {pecsTriBary S.n f₀} ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • γ t + s • γ₁ t ∈ S.carrier := by
      intro t ht
      obtain ⟨k₀, hk₀_lt, ht_seg⟩ := hCoverIcc t ht
      obtain ⟨hα_mem, hγ₁_eq⟩ := hSegEval k₀ hk₀_lt t ht_seg
      let t₀ : ℝ := (k₀ : ℝ) / (M : ℝ)
      let t₁ : ℝ := ((k₀ + 1 : ℕ) : ℝ) / (M : ℝ)
      have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := hGridMem k₀ (Nat.le_of_lt hk₀_lt)
      have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := hGridMem (k₀ + 1) hk₀_lt
      have ht₁_sub_t₀ : t₁ - t₀ = 1 / (M : ℝ) := by
        dsimp only [t₀, t₁]
        push_cast
        ring
      have hdist0 : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht_seg.1])]
        linarith [ht_seg.2, hStepLtδ]
      have hdist1 : dist t t₁ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht_seg.2])]
        linarith [ht_seg.1, hStepLtδ]
      have hClose0 : |γ t (v_node k₀) - γ t₀ (v_node k₀)| < ε :=
        lt_of_le_of_lt (hCoordDist (γ t) (γ t₀) (v_node k₀)) (hUnif t ht t₀ ht₀_Icc hdist0)
      have hClose1 : |γ t (v_node (k₀ + 1)) - γ t₁ (v_node (k₀ + 1))| < ε :=
        lt_of_le_of_lt (hCoordDist (γ t) (γ t₁) (v_node (k₀ + 1))) (hUnif t ht t₁ ht₁_Icc hdist1)
      have hGe0 : 1 / (S.n : ℝ) ≤ γ t₀ (v_node k₀) := hNodeGe k₀ (Nat.le_of_lt hk₀_lt)
      have hGe1 : 1 / (S.n : ℝ) ≤ γ t₁ (v_node (k₀ + 1)) := hNodeGe (k₀ + 1) hk₀_lt
      have hHalfEq : 1 / (S.n : ℝ) - ε = ε := by
        dsimp only [ε]; ring
      have hPos0 : 0 < γ t (v_node k₀) := by
        linarith [(abs_lt.mp hClose0).1, hHalfEq, hε_pos]
      have hPos1 : 0 < γ t (v_node (k₀ + 1)) := by
        linarith [(abs_lt.mp hClose1).1, hHalfEq, hε_pos]

      obtain ⟨f, hf, hγt_f⟩ := hMapsγ ht
      have hv0_in_f : v_node k₀ ∈ pbtcTriFinset f := by
        by_contra hnot
        have hz := hγt_f.2.2 (v_node k₀) hnot
        linarith
      have hv1_in_f : v_node (k₀ + 1) ∈ pbtcTriFinset f := by
        by_contra hnot
        have hz := hγt_f.2.2 (v_node (k₀ + 1)) hnot
        linarith
      have hp0_f : p k₀ ∈ zhSimplexCarrier S.n (pbtcTriFinset f) :=
        hSingleInSimp _ _ hv0_in_f
      have hp1_f : p (k₀ + 1) ∈ zhSimplexCarrier S.n (pbtcTriFinset f) :=
        hSingleInSimp _ _ hv1_in_f
      have hγ₁_f : γ₁ t ∈ zhSimplexCarrier S.n (pbtcTriFinset f) := by
        rw [hγ₁_eq]
        exact hSimpConv hp0_f hp1_f hα_mem

      have hγ₁_ne_b₀ : γ₁ t ≠ pecsTriBary S.n f₀ := by
        let E_supp : Finset (Fin S.n) := {v_node k₀, v_node (k₀ + 1)}
        have hE_le2 : E_supp.card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        have hNotSub : ¬ (pbtcTriFinset f₀ ⊆ E_supp) := by
          intro hsub
          have := Finset.card_le_card hsub
          omega
        obtain ⟨a_star, ha_f₀, ha_notE⟩ := Finset.not_subset.mp hNotSub
        have ha_ne0 : a_star ≠ v_node k₀ := fun h => ha_notE (by simp [E_supp, h])
        have ha_ne1 : a_star ≠ v_node (k₀ + 1) := fun h => ha_notE (by simp [E_supp, h])
        intro hEq
        have hval0 : γ₁ t a_star = 0 := by
          rw [hγ₁_eq]
          dsimp only [p]
          simp [ha_ne0, ha_ne1]
        have hval_third : γ₁ t a_star = 1 / 3 := by
          rw [hEq, hb₀_pos_on_f₀ a_star ha_f₀]
        linarith

      refine ⟨⟨⟨f, hf, hγ₁_f⟩, fun hmem => hγ₁_ne_b₀ (Set.mem_singleton_iff.mp hmem)⟩,
        fun s hs => ⟨f, hf, hSimpConv hγt_f hγ₁_f hs⟩⟩

    refine ⟨γ₁, hCont_γ₁.continuousOn, hLoop_γ₁, fun t ht => (hChordProps t ht).1, ?_⟩
    rintro ⟨H₂, p₀, hp₀, hContH₂, hMemH₂, hPerH₂, hEndH₂⟩
    let K₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let K₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let H₁_st : ℝ × ℝ → (Fin S.n → ℝ) := fun q => (1 - 2 * q.1) • γ q.2 + (2 * q.1) • γ₁ q.2
    let H₂_st : ℝ × ℝ → (Fin S.n → ℝ) := fun q => H₂ (2 * q.1 - 1, q.2)
    let H_cat : ℝ × ℝ → (Fin S.n → ℝ) := fun q =>
      @ite _ (q.1 ≤ (1 / 2 : ℝ)) (Classical.propDecidable _) (H₁_st q) (H₂_st q)

    have hClosedK₁ : IsClosed K₁ := isClosed_Icc.prod isClosed_Icc
    have hClosedK₂ : IsClosed K₂ := isClosed_Icc.prod isClosed_Icc
    have hUnionK : K₁ ∪ K₂ = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext q
      simp only [K₁, K₂, Set.mem_union, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (⟨⟨h0, h1⟩, ht⟩ | ⟨⟨h0, h1⟩, ht⟩) <;> exact ⟨⟨by linarith, by linarith⟩, ht⟩
      · rintro ⟨⟨h0, h1⟩, ht⟩
        rcases le_total q.1 (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨h0, hle⟩, ht⟩
        · exact Or.inr ⟨⟨hge, h1⟩, ht⟩

    have hCont_H₁st : ContinuousOn H₁_st K₁ :=
      (((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn).smul
        (hContγ.comp continuous_snd.continuousOn (fun q hq => hq.2))).add
        (((continuous_const.mul continuous_fst).continuousOn).smul
          (hCont_γ₁.comp continuous_snd).continuousOn)

    have hCont_H₂st : ContinuousOn H₂_st K₂ := by
      refine hContH₂.comp
        (((continuous_const.mul continuous_fst).sub continuous_const).continuousOn.prodMk
          continuous_snd.continuousOn) ?_
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      exact ⟨⟨by linarith, by linarith⟩, ht⟩

    have hEq_K₁ : Set.EqOn H_cat H₁_st K₁ := by
      rintro ⟨s, t⟩ ⟨⟨_, hs1⟩, _⟩
      dsimp only [H_cat]
      simp only [hs1, ↓reduceIte]
    have hEq_K₂ : Set.EqOn H_cat H₂_st K₂ := by
      rintro ⟨s, t⟩ ⟨⟨hs0, _⟩, ht⟩
      dsimp only [H_cat]
      by_cases hs_le : s ≤ 1 / 2
      · simp only [hs_le, ↓reduceIte]
        have hs_eq : s = 1 / 2 := le_antisymm hs_le hs0
        dsimp only [H₁_st, H₂_st]
        rw [hs_eq]
        norm_num
        exact ((hEndH₂ t ht).1).symm
      · simp only [hs_le, ↓reduceIte]

    have hCont_Hcat : ContinuousOn H_cat (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [← hUnionK]
      exact (hCont_H₁st.congr hEq_K₁).union_of_isClosed (hCont_H₂st.congr hEq_K₂)
        hClosedK₁ hClosedK₂

    refine ⟨H_cat, p₀, hp₀, hCont_Hcat, ?_, ?_, ?_⟩
    · intro s hs t ht
      dsimp only [H_cat]
      by_cases hs_le : s ≤ 1 / 2
      · simp only [hs_le, ↓reduceIte]
        exact (hChordProps t ht).2 (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · simp only [hs_le, ↓reduceIte]
        exact hMemH₂ (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
    · intro s hs
      dsimp only [H_cat, H₁_st, H₂_st]
      by_cases hs_le : s ≤ 1 / 2
      · simp only [hs_le, ↓reduceIte, hLoopγ, hLoop_γ₁]
      · simp only [hs_le, ↓reduceIte]
        exact hPerH₂ (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_cat, H₁_st]
        have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [h0_le, ↓reduceIte]
        ext i; simp
      · dsimp only [H_cat, H₂_st]
        have h1_nle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        simp only [h1_nle, ↓reduceIte]
        norm_num
        exact (hEndH₂ t ht).2

  
  
  
  intro S hSph
  have hConj2 : ∀ f₀ ∈ S.tris, ∀ γ : ℝ → (Fin S.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (S.carrier \ {pecsTriBary S.n f₀}) →
      IsZHNullhomotopicLoopIn (S.carrier \ {pecsTriBary S.n f₀}) γ := by
    intro f₀ hf₀ γ hContγ hLoopγ hMapsγ
    obtain ⟨hDisk, hWalk, hCard3, hNonSub, hCarrUnion, hCarrInter, hBdryCarrEq⟩ :=
      hPillar1 S hSph f₀ hf₀
    obtain ⟨_sqTris, Φ, _θ, _hSq, hContΦ, hInjΦ, hImgΦ, _, _, _, _, _, _, _⟩ :=
      hDiskParam S.n ((S.tris.erase f₀).map pbtcTriFinset) [f₀.1, f₀.2.1, f₀.2.2] hDisk hWalk
    let D : Set (Fin S.n → ℝ) := surf2Carrier S.n ((S.tris.erase f₀).map pbtcTriFinset)
    have hEdgesInD :
        zhSimplexCarrier S.n {f₀.1, f₀.2.1} ∪
          zhSimplexCarrier S.n {f₀.2.1, f₀.2.2} ∪
          zhSimplexCarrier S.n {f₀.2.2, f₀.1} ⊆ D := by
      rw [← hBdryCarrEq, ← hCarrInter]
      exact Set.inter_subset_left
    have hMinZeroOnD : ∀ w ∈ D, min (w f₀.1) (min (w f₀.2.1) (w f₀.2.2)) = 0 := by
      rintro w ⟨c, hc_rem, hwc⟩
      have hge0 : 0 ≤ min (w f₀.1) (min (w f₀.2.1) (w f₀.2.2)) :=
        le_min (hwc.1 f₀.1) (le_min (hwc.1 f₀.2.1) (hwc.1 f₀.2.2))
      have hle0 : min (w f₀.1) (min (w f₀.2.1) (w f₀.2.2)) ≤ 0 := by
        by_cases h0 : f₀.1 ∈ c
        · by_cases h1 : f₀.2.1 ∈ c
          · by_cases h2 : f₀.2.2 ∈ c
            · exfalso
              apply hNonSub c hc_rem
              intro x hx
              dsimp [pbtcTriFinset] at hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact h0
              · rcases Finset.mem_insert.mp hx with rfl | hx
                · exact h1
                · rw [Finset.mem_singleton.mp hx]; exact h2
            · calc min (w f₀.1) (min (w f₀.2.1) (w f₀.2.2))
                  ≤ w f₀.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
                _ = 0 := hwc.2.2 f₀.2.2 h2
          · calc min (w f₀.1) (min (w f₀.2.1) (w f₀.2.2))
                ≤ w f₀.2.1 := le_trans (min_le_right _ _) (min_le_left _ _)
              _ = 0 := hwc.2.2 f₀.2.1 h1
        · calc min (w f₀.1) (min (w f₀.2.1) (w f₀.2.2))
              ≤ w f₀.1 := min_le_left _ _
            _ = 0 := hwc.2.2 f₀.1 h0
      exact le_antisymm hle0 hge0
    rw [hCarrUnion] at hMapsγ ⊢
    exact hPillar2 S.n D f₀ Φ γ hCard3 hEdgesInD hMinZeroOnD hContΦ hInjΦ hImgΦ hContγ hLoopγ hMapsγ

  refine ⟨?_, hConj2⟩
  intro γ hContγ hLoopγ hMapsγ
  obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil S.tris hSph.1.1
  have hCard3 : (pbtcTriFinset f₀).card = 3 := hSph.1.2.2.1 f₀ hf₀
  obtain ⟨γ₁, hCont₁, hLoop₁, hMaps₁, hLiftNull⟩ :=
    hPillar3 S f₀ γ hf₀ hCard3 hContγ hLoopγ hMapsγ
  obtain ⟨H_punc, p₀, hp₀, hContH, hMemH, hPerH, hEndH⟩ :=
    hConj2 f₀ hf₀ γ₁ hCont₁ hLoop₁ hMaps₁
  exact hLiftNull ⟨H_punc, p₀, hp₀.1, hContH, fun s hs t ht => (hMemH s hs t ht).1, hPerH, hEndH⟩


theorem pecs_surf2_euler_le_two_and_essential_loop : (∀ (S : PBTCCombSurf2),
      IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) ∧
    (∀ (S : PBTCCombSurf2),
      IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S < 2 →
      ∃ α₀ : ℝ → (Fin S.n → ℝ),
        ContinuousOn α₀ (Set.Icc (0 : ℝ) 1) ∧
        α₀ 0 = α₀ 1 ∧
        Set.MapsTo α₀ (Set.Icc (0 : ℝ) 1) S.carrier ∧
        ¬ IsZHNullhomotopicLoopIn S.carrier α₀) :=
by
  have hZ2_self : ∀ a : ZMod 2, a + a = 0 := by decide
  have hZ2_eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have hZ2_cancel : ∀ x y z : ZMod 2, (x + y) + (y + z) = x + z := by decide
  have hZ2_solve : ∀ a b c : ZMod 2, a + b + c = 0 → a + c = b := by decide
  have hZ2_ne0 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hZ2_sq : ∀ x₁ x₂ x₃ x₄ d : ZMod 2,
      x₁ + x₂ + d = 0 → d + x₃ + x₄ = 0 → x₁ + x₃ = x₄ + x₂ := by decide
  have hS1 : ∀ (S : PBTCCombSurf2),
      IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier →
      let F_set : Finset (Finset (Fin S.n)) := (S.tris.map pbtcTriFinset).toFinset
      3 ≤ S.n ∧
      F_set.Nonempty ∧
      F_set.card = S.tris.length ∧
      (∀ c ∈ F_set, c.card = 3) ∧
      (∀ e : Finset (Fin S.n), e ∈ S.edgeSet ↔ (e.card = 2 ∧ ∃ c ∈ F_set, e ⊆ c)) ∧
      (∀ e ∈ S.edgeSet, (F_set.filter (fun c => e ⊆ c)).card = 2) ∧
      (∀ u v : Fin S.n, Relation.ReflTransGen (fun x y => ∃ e ∈ S.edgeSet, x ∈ e ∧ y ∈ e) u v) ∧
      (∀ c₁ ∈ F_set, ∀ c₂ ∈ F_set,
        Relation.ReflTransGen
          (fun x y => x ∈ F_set ∧ y ∈ F_set ∧ ∃ e ∈ S.edgeSet, e ⊆ x ∧ e ⊆ y) c₁ c₂) := by
    intro S hClosed hPre
    rcases hClosed with ⟨hNe, hNodup, hCard3, hVertCov, hEdge2, _hOrient, hLkPre⟩
    let L_all : List (Finset (Fin S.n)) := S.tris.map pbtcTriFinset
    let F_set : Finset (Finset (Fin S.n)) := L_all.toFinset
    change 3 ≤ S.n ∧ F_set.Nonempty ∧ F_set.card = S.tris.length ∧
      (∀ c ∈ F_set, c.card = 3) ∧
      (∀ e : Finset (Fin S.n), e ∈ S.edgeSet ↔ (e.card = 2 ∧ ∃ c ∈ F_set, e ⊆ c)) ∧
      (∀ e ∈ S.edgeSet, (F_set.filter (fun c => e ⊆ c)).card = 2) ∧
      (∀ u v : Fin S.n, Relation.ReflTransGen (fun x y => ∃ e ∈ S.edgeSet, x ∈ e ∧ y ∈ e) u v) ∧
      (∀ c₁ ∈ F_set, ∀ c₂ ∈ F_set,
        Relation.ReflTransGen
          (fun x y => x ∈ F_set ∧ y ∈ F_set ∧ ∃ e ∈ S.edgeSet, e ⊆ x ∧ e ⊆ y) c₁ c₂)
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil S.tris hNe
    have hc₀_mem : pbtcTriFinset f₀ ∈ F_set :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hf₀)
    have hF_ne : F_set.Nonempty := ⟨pbtcTriFinset f₀, hc₀_mem⟩
    have hN3 : 3 ≤ S.n := by
      have hle : (pbtcTriFinset f₀).card ≤ (Finset.univ : Finset (Fin S.n)).card :=
        Finset.card_le_univ _
      simpa [hCard3 f₀ hf₀] using hle
    have hF_card : F_set.card = S.tris.length := by
      dsimp only [F_set, L_all]
      rw [List.toFinset_card_of_nodup hNodup, List.length_map]
    have hF_card3 : ∀ c ∈ F_set, c.card = 3 := by
      intro c hc
      rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨f, hf, rfl⟩
      exact hCard3 f hf
    have hEdgeIff : ∀ e : Finset (Fin S.n), e ∈ S.edgeSet ↔ (e.card = 2 ∧ ∃ c ∈ F_set, e ⊆ c) := by
      intro e
      simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, List.length_pos_iff_exists_mem, List.mem_filter,
        decide_eq_true_eq, F_set, L_all, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hc2, f, hf, hsub⟩
        exact ⟨hc2, pbtcTriFinset f, ⟨f, hf, rfl⟩, hsub⟩
      · rintro ⟨hc2, _, ⟨f, hf, rfl⟩, hsub⟩
        exact ⟨hc2, f, hf, hsub⟩
    have hEdgeMult2 : ∀ e ∈ S.edgeSet, (F_set.filter (fun c => e ⊆ c)).card = 2 := by
      intro e he
      have hSetEq : F_set.filter (fun c => e ⊆ c) =
          (L_all.filter (fun c => decide (e ⊆ c))).toFinset := by
        ext c
        simp [F_set, List.mem_toFinset]
      rw [hSetEq, List.toFinset_card_of_nodup (hNodup.filter _), List.filter_map, List.length_map]
      exact hEdge2 e he
    have hSingleSimp : ∀ (v : Fin S.n) (s : Finset (Fin S.n)),
        v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier S.n s := by
      intro v s hvs
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = v <;> simp [hi]
      · simp
      · intro i his
        have hne : i ≠ v := fun h => his (h ▸ hvs)
        simp [hne]
    have hPreToConn : ∀ (cells : List (Finset (Fin S.n))),
        IsPreconnected {w : Fin S.n → ℝ | ∃ s ∈ cells, w ∈ zhSimplexCarrier S.n s} →
        ∀ u v : Fin S.n, (∃ s ∈ cells, u ∈ s) → (∃ s ∈ cells, v ∈ s) →
          Relation.ReflTransGen (fun a b => ∃ s ∈ cells, a ∈ s ∧ b ∈ s) u v := by
      intro cells hPreX u v ⟨su, hsu, hus⟩ ⟨sv, hsv, hvs⟩
      let X : Set (Fin S.n → ℝ) := {w : Fin S.n → ℝ | ∃ s ∈ cells, w ∈ zhSimplexCarrier S.n s}
      let Adj : Fin S.n → Fin S.n → Prop := fun a b => ∃ s ∈ cells, a ∈ s ∧ b ∈ s
      by_contra hNot
      let C : Finset (Fin S.n) :=
        @Finset.filter (Fin S.n) (fun x => Relation.ReflTransGen Adj u x)
          (Classical.decPred _) Finset.univ
      have hMemC : ∀ x : Fin S.n, x ∈ C ↔ Relation.ReflTransGen Adj u x := by
        intro x
        simp [C]
      have huC : u ∈ C := (hMemC u).mpr Relation.ReflTransGen.refl
      have hvC : v ∉ C := fun hv => hNot ((hMemC v).mp hv)
      let f_C : (Fin S.n → ℝ) → ℝ := fun w => ∑ i ∈ C, w i
      have hCont_fC : Continuous f_C :=
        continuous_finsetSum C fun i _ => continuous_apply i
      let U₁ : Set (Fin S.n → ℝ) := {w | (1 / 2 : ℝ) < f_C w}
      let U₂ : Set (Fin S.n → ℝ) := {w | f_C w < (1 / 2 : ℝ)}
      have hOpen1 : IsOpen U₁ := isOpen_lt continuous_const hCont_fC
      have hOpen2 : IsOpen U₂ := isOpen_lt hCont_fC continuous_const
      have hDisj : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        change (1 / 2 : ℝ) < f_C w at hw1
        change f_C w < (1 / 2 : ℝ) at hw2
        linarith
      have hSub : X ⊆ U₁ ∪ U₂ := by
        rintro w ⟨s, hs_mem, hw_nn, hw_sum, hw_supp⟩
        by_cases hMeet : ∃ a ∈ s, a ∈ C
        · left
          rcases hMeet with ⟨a, has, haC⟩
          have hs_sub : s ⊆ C := by
            intro b hbs
            exact (hMemC b).mpr
              (Relation.ReflTransGen.tail ((hMemC a).mp haC) ⟨s, hs_mem, has, hbs⟩)
          have hf_eq1 : f_C w = 1 := by
            dsimp only [f_C]
            rw [Finset.sum_subset (Finset.subset_univ C)
              (fun i _ hiC => hw_supp i (fun his => hiC (hs_sub his)))]
            exact hw_sum
          change (1 / 2 : ℝ) < f_C w
          linarith
        · right
          have hf_eq0 : f_C w = 0 := by
            dsimp only [f_C]
            exact Finset.sum_eq_zero fun i hiC => hw_supp i (fun his => hMeet ⟨i, his, hiC⟩)
          change f_C w < (1 / 2 : ℝ)
          linarith
      have hu_X : Pi.single u (1 : ℝ) ∈ X := ⟨su, hsu, hSingleSimp u su hus⟩
      have hv_X : Pi.single v (1 : ℝ) ∈ X := ⟨sv, hsv, hSingleSimp v sv hvs⟩
      have hu_U1 : Pi.single u (1 : ℝ) ∈ U₁ := by
        change (1 / 2 : ℝ) < ∑ i ∈ C, (Pi.single u (1 : ℝ) : Fin S.n → ℝ) i
        have hsum1 : (∑ i ∈ C, (Pi.single u (1 : ℝ) : Fin S.n → ℝ) i) = 1 := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro b _ hbu; simp [hbu]
          · intro hu_n; exact absurd huC hu_n
        linarith
      have hX_sub_U1 : X ⊆ U₁ :=
        hPreX.subset_left_of_subset_union hOpen1 hOpen2 hDisj hSub ⟨Pi.single u 1, hu_X, hu_U1⟩
      have hv_in_U1 : (1 / 2 : ℝ) < ∑ i ∈ C, (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i :=
        hX_sub_U1 hv_X
      have hv_sum0 : (∑ i ∈ C, (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i) = 0 := by
        refine Finset.sum_eq_zero fun i hiC => ?_
        have hne : i ≠ v := fun h => hvC (h ▸ hiC)
        simp [hne]
      linarith
    have hPrimal : ∀ u v : Fin S.n,
        Relation.ReflTransGen (fun x y => ∃ e ∈ S.edgeSet, x ∈ e ∧ y ∈ e) u v := by
      intro u v
      have hPreL : IsPreconnected {w : Fin S.n → ℝ | ∃ s ∈ L_all, w ∈ zhSimplexCarrier S.n s} := by
        have hEq : {w : Fin S.n → ℝ | ∃ s ∈ L_all, w ∈ zhSimplexCarrier S.n s} = S.carrier := by
          ext w
          simp [PBTCCombSurf2.carrier, L_all]
        rwa [hEq]
      obtain ⟨fu, hfu, huf⟩ := hVertCov u
      obtain ⟨fv, hfv, hvf⟩ := hVertCov v
      have hTriPath := hPreToConn L_all hPreL u v
        ⟨pbtcTriFinset fu, List.mem_map_of_mem hfu, huf⟩
        ⟨pbtcTriFinset fv, List.mem_map_of_mem hfv, hvf⟩
      clear hfu huf hfv hvf fu fv
      induction hTriPath with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hStep ih =>
        rename_i a b _
        rcases hStep with ⟨s, hs, ha_s, hb_s⟩
        by_cases hab : a = b
        · subst hab; exact ih
        · have hs_F : s ∈ F_set := List.mem_toFinset.mpr hs
          let e : Finset (Fin S.n) := {a, b}
          have he_sub : e ⊆ s :=
            Finset.insert_subset_iff.mpr ⟨ha_s, Finset.singleton_subset_iff.mpr hb_s⟩
          have he_mem : e ∈ S.edgeSet :=
            (hEdgeIff e).mpr ⟨Finset.card_pair hab, s, hs_F, he_sub⟩
          exact Relation.ReflTransGen.tail ih ⟨e, he_mem, by simp [e], by simp [e]⟩
    let DualAdj : Finset (Fin S.n) → Finset (Fin S.n) → Prop :=
      fun x y => x ∈ F_set ∧ y ∈ F_set ∧ ∃ e ∈ S.edgeSet, e ⊆ x ∧ e ⊆ y
    have hStarDual : ∀ (v : Fin S.n), ∀ d₁ ∈ F_set, v ∈ d₁ → ∀ d₂ ∈ F_set, v ∈ d₂ →
        Relation.ReflTransGen DualAdj d₁ d₂ := by
      intro v
      let lkCells : List (Finset (Fin S.n)) :=
        (S.tris.filter (fun f => decide (v ∈ pbtcTriFinset f))).map (fun f => pbtcTriFinset f \ {v})
      have hPreLk : IsPreconnected {w : Fin S.n → ℝ | ∃ s ∈ lkCells, w ∈ zhSimplexCarrier S.n s} := by
        have hEq : {w : Fin S.n → ℝ | ∃ s ∈ lkCells, w ∈ zhSimplexCarrier S.n s} =
            {w : Fin S.n → ℝ |
              ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {v})} := by
          ext w
          simp only [lkCells, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨_, ⟨f, ⟨hf, hvf⟩, rfl⟩, hw⟩
            exact ⟨f, hf, hvf, hw⟩
          · rintro ⟨f, hf, hvf, hw⟩
            exact ⟨pbtcTriFinset f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩, hw⟩
        rw [hEq]
        exact hLkPre v
      have hSingleLk : ∀ {a : Fin S.n} {d₁ d₂ : Finset (Fin S.n)},
          d₁ ∈ F_set → v ∈ d₁ → a ∈ d₁ \ {v} →
          d₂ ∈ F_set → v ∈ d₂ → a ∈ d₂ \ {v} →
          Relation.ReflTransGen DualAdj d₁ d₂ := by
        intro a d₁ d₂ hd₁ hv₁ ha₁ hd₂ hv₂ ha₂
        rcases Finset.mem_sdiff.mp ha₁ with ⟨ha_d₁, ha_nv⟩
        have hva : v ≠ a := fun h => ha_nv (Finset.mem_singleton.mpr h.symm)
        have ha_d₂ : a ∈ d₂ := (Finset.mem_sdiff.mp ha₂).1
        let e : Finset (Fin S.n) := {v, a}
        have he_d₁ : e ⊆ d₁ :=
          Finset.insert_subset_iff.mpr ⟨hv₁, Finset.singleton_subset_iff.mpr ha_d₁⟩
        have he_d₂ : e ⊆ d₂ :=
          Finset.insert_subset_iff.mpr ⟨hv₂, Finset.singleton_subset_iff.mpr ha_d₂⟩
        have he_mem : e ∈ S.edgeSet :=
          (hEdgeIff e).mpr ⟨Finset.card_pair hva, d₁, hd₁, he_d₁⟩
        exact Relation.ReflTransGen.single ⟨hd₁, hd₂, e, he_mem, he_d₁, he_d₂⟩
      have hLkLift : ∀ (a b : Fin S.n),
          Relation.ReflTransGen (fun x y => ∃ s ∈ lkCells, x ∈ s ∧ y ∈ s) a b →
          ∀ d₁ ∈ F_set, v ∈ d₁ → a ∈ d₁ \ {v} →
          ∀ d₂ ∈ F_set, v ∈ d₂ → b ∈ d₂ \ {v} →
          Relation.ReflTransGen DualAdj d₁ d₂ := by
        intro a b hAB
        induction hAB with
        | refl =>
          intro d₁ hd₁ hv₁ ha₁ d₂ hd₂ hv₂ ha₂
          exact hSingleLk hd₁ hv₁ ha₁ hd₂ hv₂ ha₂
        | tail _ hStep ih =>
          intro d₁ hd₁ hv₁ ha₁ d₂ hd₂ hv₂ hc₂
          rcases hStep with ⟨s, hs, hb_s, hc_s⟩
          rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hvf_dec⟩
          have hvf : v ∈ pbtcTriFinset f := of_decide_eq_true hvf_dec
          have hdf : pbtcTriFinset f ∈ F_set :=
            List.mem_toFinset.mpr (List.mem_map_of_mem hf_mem)
          exact Relation.ReflTransGen.trans
            (ih d₁ hd₁ hv₁ ha₁ (pbtcTriFinset f) hdf hvf hb_s)
            (hSingleLk hdf hvf hc_s hd₂ hv₂ hc₂)
      intro d₁ hd₁ hv₁ d₂ hd₂ hv₂
      have hne₁ : (d₁ \ {v}).Nonempty := by
        rw [Finset.sdiff_singleton_eq_erase]
        exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₁, hF_card3 d₁ hd₁]; omega)
      have hne₂ : (d₂ \ {v}).Nonempty := by
        rw [Finset.sdiff_singleton_eq_erase]
        exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₂, hF_card3 d₂ hd₂]; omega)
      obtain ⟨a₁, ha₁⟩ := hne₁
      obtain ⟨a₂, ha₂⟩ := hne₂
      rcases List.mem_map.mp (List.mem_toFinset.mp hd₁) with ⟨f₁, hf₁, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hd₂) with ⟨f₂, hf₂, rfl⟩
      have hs₁_lk : pbtcTriFinset f₁ \ {v} ∈ lkCells :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₁, decide_eq_true hv₁⟩)
      have hs₂_lk : pbtcTriFinset f₂ \ {v} ∈ lkCells :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₂, decide_eq_true hv₂⟩)
      have hAB := hPreToConn lkCells hPreLk a₁ a₂
        ⟨pbtcTriFinset f₁ \ {v}, hs₁_lk, ha₁⟩
        ⟨pbtcTriFinset f₂ \ {v}, hs₂_lk, ha₂⟩
      exact hLkLift a₁ a₂ hAB (pbtcTriFinset f₁) hd₁ hv₁ ha₁ (pbtcTriFinset f₂) hd₂ hv₂ ha₂
    have hDual : ∀ c₁ ∈ F_set, ∀ c₂ ∈ F_set, Relation.ReflTransGen DualAdj c₁ c₂ := by
      have hPrimalLift : ∀ (u v : Fin S.n),
          Relation.ReflTransGen (fun x y => ∃ e ∈ S.edgeSet, x ∈ e ∧ y ∈ e) u v →
          ∀ d₁ ∈ F_set, u ∈ d₁ → ∀ d₂ ∈ F_set, v ∈ d₂ →
          Relation.ReflTransGen DualAdj d₁ d₂ := by
        intro u v hUV
        induction hUV with
        | refl =>
          intro d₁ hd₁ hu₁ d₂ hd₂ hu₂
          exact hStarDual u d₁ hd₁ hu₁ d₂ hd₂ hu₂
        | tail _ hStep ih =>
          intro d₁ hd₁ hu₁ d₂ hd₂ hw₂
          rcases hStep with ⟨e, he_mem, hx_e, hw_e⟩
          obtain ⟨_, d_mid, hd_mid, he_sub⟩ := (hEdgeIff e).mp he_mem
          exact Relation.ReflTransGen.trans
            (ih d₁ hd₁ hu₁ d_mid hd_mid (he_sub hx_e))
            (hStarDual _ d_mid hd_mid (he_sub hw_e) d₂ hd₂ hw₂)
      intro c₁ hc₁ c₂ hc₂
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [hF_card3 c₁ hc₁]; omega)
      obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [hF_card3 c₂ hc₂]; omega)
      exact hPrimalLift u₁ u₂ (hPrimal u₁ u₂) c₁ hc₁ hu₁ c₂ hc₂ hu₂
    exact ⟨hN3, hF_ne, hF_card, hF_card3, hEdgeIff, hEdgeMult2, hPrimal, hDual⟩

  have hS2_S3 : ∀ (N : ℕ) (E_set F_set : Finset (Finset (Fin N))),
      3 ≤ N →
      F_set.Nonempty →
      (∀ c ∈ F_set, c.card = 3) →
      (∀ e : Finset (Fin N), e ∈ E_set ↔ (e.card = 2 ∧ ∃ c ∈ F_set, e ⊆ c)) →
      (∀ e ∈ E_set, (F_set.filter (fun c => e ⊆ c)).card = 2) →
      (∀ u v : Fin N, Relation.ReflTransGen (fun x y => ∃ e ∈ E_set, x ∈ e ∧ y ∈ e) u v) →
      (∀ c₁ ∈ F_set, ∀ c₂ ∈ F_set,
        Relation.ReflTransGen
          (fun x y => x ∈ F_set ∧ y ∈ F_set ∧ ∃ e ∈ E_set, e ⊆ x ∧ e ⊆ y) c₁ c₂) →
      ((N : ℤ) - (E_set.card : ℤ) + (F_set.card : ℤ) ≤ 2) ∧
      ((N : ℤ) - (E_set.card : ℤ) + (F_set.card : ℤ) < 2 →
        ∃ (ε : Fin N → Fin N → ZMod 2) (cyc : List (Fin N)),
          (∀ u : Fin N, ε u u = 0) ∧
          (∀ u v : Fin N, ε u v = ε v u) ∧
          (∀ c ∈ F_set, ∀ u ∈ c, ∀ v ∈ c, ∀ w ∈ c, ε u v + ε v w + ε w u = 0) ∧
          cyc ≠ [] ∧
          (∀ k : Fin cyc.length,
            ({cyc[k.val]'k.isLt,
              cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin N)) ∈ E_set) ∧
          (∑ k : Fin cyc.length,
            ε (cyc[k.val]'k.isLt)
              (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = 1) := by
    intro N E_set F_set hN3 hF_ne hCard3 hEdgeIff hEdgeMult2 hPrimal hDual
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let v₀ : Fin N := ⟨0, by omega⟩
    obtain ⟨c₀, hc₀⟩ := hF_ne
    have hEdgeSumZero : ∀ (e : ↥E_set) (val : ZMod 2),
        (∑ c : ↥F_set, if e.1 ⊆ c.1 then val else 0) = 0 := by
      intro e val
      let S_sub : Finset ↥F_set := Finset.univ.filter (fun c : ↥F_set => e.1 ⊆ c.1)
      have hImg : S_sub.image Subtype.val = F_set.filter (fun c => e.1 ⊆ c) := by
        ext d
        simp only [S_sub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨c, hc, hed, hEq⟩ => hEq ▸ ⟨hc, hed⟩, fun ⟨hd, hed⟩ => ⟨d, hd, hed, rfl⟩⟩
      have hCard2 : S_sub.card = 2 := by
        rw [← Finset.card_image_of_injective S_sub Subtype.val_injective, hImg]
        exact hEdgeMult2 e.1 e.2
      rw [← Finset.sum_filter]
      change (∑ _c ∈ S_sub, val) = 0
      rw [Finset.sum_const, hCard2, two_nsmul]
      exact hZ2_self val
    have hEulerLe2 : (N : ℤ) - (E_set.card : ℤ) + (F_set.card : ℤ) ≤ 2 := by
      let d2 : (↥F_set → ZMod 2) →ₗ[ZMod 2] (↥E_set → ZMod 2) := {
        toFun := fun ψ e => ∑ c : ↥F_set, if e.1 ⊆ c.1 then ψ c else 0
        map_add' := fun ψ₁ ψ₂ => by
          ext e
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> simp
        map_smul' := fun r ψ => by
          ext e
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> simp
      }
      let d1 : (↥E_set → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) := {
        toFun := fun z v => ∑ e : ↥E_set, if v ∈ e.1 then z e else 0
        map_add' := fun z₁ z₂ => by
          ext v
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
        map_smul' := fun r z => by
          ext v
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
      }
      have hRange_le_ker : LinearMap.range d2 ≤ LinearMap.ker d1 := by
        rintro _ ⟨ψ, rfl⟩
        rw [LinearMap.mem_ker]
        ext v
        change (∑ e : ↥E_set, if v ∈ e.1 then (∑ c : ↥F_set, if e.1 ⊆ c.1 then ψ c else 0) else 0) = 0
        have hIte : ∀ e : ↥E_set,
            (if v ∈ e.1 then ∑ c : ↥F_set, (if e.1 ⊆ c.1 then ψ c else 0) else 0) =
              ∑ c : ↥F_set, if v ∈ e.1 ∧ e.1 ⊆ c.1 then ψ c else 0 := by
          intro e
          by_cases hve : v ∈ e.1 <;> simp [hve]
        simp_rw [hIte]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hvc : v ∈ c.1
        · have hCardEr : (c.1.erase v).card = 2 := by
            rw [Finset.card_erase_of_mem hvc, hCard3 c.1 c.2]
          obtain ⟨x, y, hxy, hErase⟩ := Finset.card_eq_two.mp hCardEr
          have hx_er : x ∈ c.1.erase v := by rw [hErase]; simp
          have hy_er : y ∈ c.1.erase v := by rw [hErase]; simp
          rcases Finset.mem_erase.mp hx_er with ⟨hxv, hxc⟩
          rcases Finset.mem_erase.mp hy_er with ⟨hyv, hyc⟩
          let e₁ : Finset (Fin N) := {v, x}
          let e₂ : Finset (Fin N) := {v, y}
          have he₁_mem : e₁ ∈ E_set := (hEdgeIff e₁).mpr ⟨Finset.card_pair hxv.symm, c.1, c.2,
            Finset.insert_subset_iff.mpr ⟨hvc, Finset.singleton_subset_iff.mpr hxc⟩⟩
          have he₂_mem : e₂ ∈ E_set := (hEdgeIff e₂).mpr ⟨Finset.card_pair hyv.symm, c.1, c.2,
            Finset.insert_subset_iff.mpr ⟨hvc, Finset.singleton_subset_iff.mpr hyc⟩⟩
          let ce₁ : ↥E_set := ⟨e₁, he₁_mem⟩
          let ce₂ : ↥E_set := ⟨e₂, he₂_mem⟩
          have hce_ne : ce₁ ≠ ce₂ := by
            intro hEq
            have hVal : e₁ = e₂ := congrArg Subtype.val hEq
            have hx_in : x ∈ e₂ := hVal ▸ (by simp [e₁])
            rcases Finset.mem_insert.mp hx_in with rfl | hxy'
            · exact hxv rfl
            · exact hxy (Finset.mem_singleton.mp hxy')
          have hFiltEq : Finset.univ.filter (fun e : ↥E_set => v ∈ e.1 ∧ e.1 ⊆ c.1) = {ce₁, ce₂} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hve, hec⟩
              have he2 : e.1.card = 2 := ((hEdgeIff e.1).mp e.2).1
              have hEr1 : (e.1.erase v).card = 1 := by
                rw [Finset.card_erase_of_mem hve, he2]
              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hEr1
              have hw_er : w ∈ e.1.erase v := by rw [hw]; simp
              have hw_c : w ∈ c.1.erase v := Finset.erase_subset_erase v hec hw_er
              rw [hErase] at hw_c
              have he_pair : e.1 = {v, w} := by
                rw [← Finset.insert_erase hve, hw]
              rcases Finset.mem_insert.mp hw_c with rfl | hwy
              · left; exact Subtype.ext he_pair
              · right; rw [Finset.mem_singleton.mp hwy] at he_pair; exact Subtype.ext he_pair
            · rintro (rfl | rfl)
              · exact ⟨by simp [ce₁, e₁],
                  Finset.insert_subset_iff.mpr ⟨hvc, Finset.singleton_subset_iff.mpr hxc⟩⟩
              · exact ⟨by simp [ce₂, e₂],
                  Finset.insert_subset_iff.mpr ⟨hvc, Finset.singleton_subset_iff.mpr hyc⟩⟩
          rw [← Finset.sum_filter, hFiltEq, Finset.sum_pair hce_ne]
          exact hZ2_self (ψ c)
        · refine Finset.sum_eq_zero fun e _ => ?_
          have hn : ¬ (v ∈ e.1 ∧ e.1 ⊆ c.1) := fun ⟨h1, h2⟩ => hvc (h2 h1)
          simp [hn]
      let oneF : ↥F_set → ZMod 2 := fun _ => 1
      have honeF_ker : oneF ∈ LinearMap.ker d2 := by
        rw [LinearMap.mem_ker]
        ext e
        exact hEdgeSumZero e 1
      let v_oneF : ↥(LinearMap.ker d2) := ⟨oneF, honeF_ker⟩
      have hv_oneF_ne : v_oneF ≠ 0 := by
        intro h0
        have h10 : oneF ⟨c₀, hc₀⟩ = 0 := congrFun (congrArg Subtype.val h0) ⟨c₀, hc₀⟩
        exact one_ne_zero h10
      have hKer_d2_dim : Module.finrank (ZMod 2) (LinearMap.ker d2) = 1 := by
        refine (finrank_eq_one_iff_of_nonzero' v_oneF hv_oneF_ne).mpr ?_
        rintro ⟨ψ, hψ_ker⟩
        rw [LinearMap.mem_ker] at hψ_ker
        refine ⟨ψ ⟨c₀, hc₀⟩, ?_⟩
        apply Subtype.ext
        ext ⟨c, hc⟩
        change ψ ⟨c₀, hc₀⟩ * 1 = ψ ⟨c, hc⟩
        rw [mul_one]
        have hStepEq : ∀ {x y : Finset (Fin N)} (hx : x ∈ F_set) (hy : y ∈ F_set),
            (∃ e ∈ E_set, e ⊆ x ∧ e ⊆ y) → ψ ⟨x, hx⟩ = ψ ⟨y, hy⟩ := by
          intro x y hx hy ⟨e, he, hex, hey⟩
          by_cases hxy : x = y
          · subst hxy; rfl
          · let cx : ↥F_set := ⟨x, hx⟩
            let cy : ↥F_set := ⟨y, hy⟩
            have hcx_cy : cx ≠ cy := fun h => hxy (congrArg Subtype.val h)
            have hPairEq : F_set.filter (fun d => e ⊆ d) = {x, y} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
                · exact Finset.mem_filter.mpr ⟨hx, hex⟩
                · exact Finset.mem_filter.mpr ⟨hy, hey⟩
              · rw [hEdgeMult2 e he, Finset.card_pair hxy]
            have hSubFilt : Finset.univ.filter (fun d : ↥F_set => e ⊆ d.1) = {cx, cy} := by
              ext d
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · intro hed
                have hd_in : d.1 ∈ ({x, y} : Finset (Finset (Fin N))) := by
                  rw [← hPairEq]; exact Finset.mem_filter.mpr ⟨d.2, hed⟩
                rcases Finset.mem_insert.mp hd_in with hdx | hdy
                · exact Or.inl (Subtype.ext hdx)
                · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hdy))
              · rintro (rfl | rfl)
                · exact hex
                · exact hey
            have hSum0 : (∑ d : ↥F_set, if e ⊆ d.1 then ψ d else 0) = 0 :=
              congrFun hψ_ker ⟨e, he⟩
            rw [← Finset.sum_filter, hSubFilt, Finset.sum_pair hcx_cy] at hSum0
            exact hZ2_eq _ _ hSum0
        have hDualPath := hDual c₀ hc₀ c hc
        have hLift : ∀ a b : Finset (Fin N),
            Relation.ReflTransGen
              (fun x y => x ∈ F_set ∧ y ∈ F_set ∧ ∃ e ∈ E_set, e ⊆ x ∧ e ⊆ y) a b →
            ∀ (ha : a ∈ F_set) (hb : b ∈ F_set), ψ ⟨a, ha⟩ = ψ ⟨b, hb⟩ := by
          intro a b hAB
          induction hAB with
          | refl => intro ha _; rfl
          | tail _ hSt ih =>
            intro ha hc'
            rcases hSt with ⟨hb_F, _, e, he, heb, hec⟩
            exact (ih ha hb_F).trans (hStepEq hb_F hc' ⟨e, he, heb, hec⟩)
        exact hLift c₀ c hDualPath hc₀ hc
      have hDim_d2 : Module.finrank (ZMod 2) (LinearMap.range d2) + 1 = F_set.card := by
        have hRN := LinearMap.finrank_range_add_finrank_ker d2
        rw [hKer_d2_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
        exact hRN
      let e_V : Fin N → (Fin N → ZMod 2) := fun u w => if w = u then 1 else 0
      let sigV : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := {
        toFun := fun x => ∑ v : Fin N, x v
        map_add' := fun x y => by simp [Finset.sum_add_distrib]
        map_smul' := fun r x => by simp [Finset.mul_sum]
      }
      have hSigV_ne : sigV ≠ 0 := by
        intro h0
        have h1 : sigV (e_V v₀) = 0 := by rw [h0]; rfl
        change (∑ v : Fin N, if v = v₀ then (1 : ZMod 2) else 0) = 0 at h1
        simp at h1
      have hDim_sigV : Module.finrank (ZMod 2) (LinearMap.ker sigV) + 1 = N := by
        have hK := Module.Dual.finrank_ker_add_one_of_ne_zero hSigV_ne
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hK
        exact hK
      have hDiff_range : ∀ v : Fin N, e_V v₀ + e_V v ∈ LinearMap.range d1 := by
        intro v
        induction (hPrimal v₀ v) with
        | refl =>
          have h0 : e_V v₀ + e_V v₀ = 0 := by ext w; exact hZ2_self _
          rw [h0]; exact Submodule.zero_mem _
        | tail _ hSt ih =>
          rename_i a b _
          by_cases hab : a = b
          · subst hab; exact ih
          · rcases hSt with ⟨e, he, hae, hbe⟩
            have he_eq : e = {a, b} := by
              refine (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset_iff.mpr ⟨hae, Finset.singleton_subset_iff.mpr hbe⟩) ?_).symm
              rw [((hEdgeIff e).mp he).1, Finset.card_pair hab]
            let δ_e : ↥E_set → ZMod 2 := fun e' => if e' = ⟨e, he⟩ then 1 else 0
            have hd1_δ : d1 δ_e = e_V a + e_V b := by
              ext w
              change (∑ e' : ↥E_set, if w ∈ e'.1 then (if e' = ⟨e, he⟩ then (1 : ZMod 2) else 0) else 0) =
                (if w = a then 1 else 0) + (if w = b then 1 else 0)
              have hSum : (∑ e' : ↥E_set,
                  if w ∈ e'.1 then (if e' = ⟨e, he⟩ then (1 : ZMod 2) else 0) else 0) =
                  if w ∈ e then 1 else 0 := by
                rw [Finset.sum_eq_single ⟨e, he⟩]
                · simp
                · intro e' _ hne; simp [hne]
                · intro hn; exact absurd (Finset.mem_univ _) hn
              rw [hSum, he_eq]
              by_cases hwa : w = a
              · subst hwa; simp [hab]
              · by_cases hwb : w = b
                · subst hwb; simp [hwa]
                · simp [hwa, hwb]
            have hMem_ab : e_V a + e_V b ∈ LinearMap.range d1 := ⟨δ_e, hd1_δ⟩
            have hAdd := Submodule.add_mem _ ih hMem_ab
            have hTel : (e_V v₀ + e_V a) + (e_V a + e_V b) = e_V v₀ + e_V b := by
              ext w
              exact hZ2_cancel (e_V v₀ w) (e_V a w) (e_V b w)
            rwa [hTel] at hAdd
      have hKerSig_le_range : LinearMap.ker sigV ≤ LinearMap.range d1 := by
        intro x hx
        rw [LinearMap.mem_ker] at hx
        change (∑ v : Fin N, x v) = 0 at hx
        have hMemSum : (∑ v : Fin N, x v • (e_V v₀ + e_V v)) ∈ LinearMap.range d1 :=
          Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ (x v) (hDiff_range v)
        have hEqX : (∑ v : Fin N, x v • (e_V v₀ + e_V v)) = x := by
          ext w
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
          rw [Finset.sum_add_distrib]
          have hFirst : (∑ v : Fin N, x v * e_V v₀ w) = 0 := by
            rw [← Finset.sum_mul, hx, zero_mul]
          have hSecond : (∑ v : Fin N, x v * e_V v w) = x w := by
            dsimp only [e_V]
            simp [mul_ite]
          rw [hFirst, hSecond, zero_add]
        rwa [hEqX] at hMemSum
      have hMono1 : Module.finrank (ZMod 2) (LinearMap.ker sigV) ≤
          Module.finrank (ZMod 2) (LinearMap.range d1) :=
        Submodule.finrank_mono hKerSig_le_range
      have hMono2 : Module.finrank (ZMod 2) (LinearMap.range d2) ≤
          Module.finrank (ZMod 2) (LinearMap.ker d1) :=
        Submodule.finrank_mono hRange_le_ker
      have hDim_d1 : Module.finrank (ZMod 2) (LinearMap.range d1) +
          Module.finrank (ZMod 2) (LinearMap.ker d1) = E_set.card := by
        have hRN := LinearMap.finrank_range_add_finrank_ker d1
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
        exact hRN
      omega
    refine ⟨hEulerLe2, fun hEulerLt => ?_⟩
    let d0 : (Fin N → ZMod 2) →ₗ[ZMod 2] (↥E_set → ZMod 2) := {
      toFun := fun φ e => ∑ v ∈ e.1, φ v
      map_add' := fun φ₁ φ₂ => by ext e; simp [Finset.sum_add_distrib]
      map_smul' := fun r φ => by ext e; simp [Finset.mul_sum]
    }
    let d1_coh : (↥E_set → ZMod 2) →ₗ[ZMod 2] (↥F_set → ZMod 2) := {
      toFun := fun ω c => ∑ e : ↥E_set, if e.1 ⊆ c.1 then ω e else 0
      map_add' := fun ω₁ ω₂ => by
        ext c
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun r ω => by
        ext c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
    }
    let oneV : Fin N → ZMod 2 := fun _ => 1
    have honeV_ker : oneV ∈ LinearMap.ker d0 := by
      rw [LinearMap.mem_ker]
      ext e
      change (∑ _v ∈ e.1, (1 : ZMod 2)) = 0
      rw [Finset.sum_const, ((hEdgeIff e.1).mp e.2).1, two_nsmul]
      exact hZ2_self 1
    let v_oneV : ↥(LinearMap.ker d0) := ⟨oneV, honeV_ker⟩
    have hv_oneV_ne : v_oneV ≠ 0 := by
      intro h0
      exact one_ne_zero (congrFun (congrArg Subtype.val h0) v₀)
    have hKer_d0_dim : Module.finrank (ZMod 2) (LinearMap.ker d0) = 1 := by
      refine (finrank_eq_one_iff_of_nonzero' v_oneV hv_oneV_ne).mpr ?_
      rintro ⟨φ, hφ_ker⟩
      rw [LinearMap.mem_ker] at hφ_ker
      refine ⟨φ v₀, ?_⟩
      apply Subtype.ext
      ext v
      change φ v₀ * 1 = φ v
      rw [mul_one]
      induction (hPrimal v₀ v) with
      | refl => rfl
      | tail _ hSt ih =>
        rename_i a b _
        by_cases hab : a = b
        · subst hab; exact ih
        · rcases hSt with ⟨e, he, hae, hbe⟩
          have he_eq : e = {a, b} := by
            refine (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hae, Finset.singleton_subset_iff.mpr hbe⟩) ?_).symm
            rw [((hEdgeIff e).mp he).1, Finset.card_pair hab]
          have hSum0 : (∑ u ∈ e, φ u) = 0 := congrFun hφ_ker ⟨e, he⟩
          rw [he_eq, Finset.sum_pair hab] at hSum0
          exact ih.trans (hZ2_eq _ _ hSum0)
    have hDim_d0 : Module.finrank (ZMod 2) (LinearMap.range d0) + 1 = N := by
      have hRN := LinearMap.finrank_range_add_finrank_ker d0
      rw [hKer_d0_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hRN
      exact hRN
    let sigF : (↥F_set → ZMod 2) →ₗ[ZMod 2] ZMod 2 := {
      toFun := fun ψ => ∑ c : ↥F_set, ψ c
      map_add' := fun ψ₁ ψ₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun r ψ => by simp [Finset.mul_sum]
    }
    have hSigF_ne : sigF ≠ 0 := by
      intro h0
      let δ_c0 : ↥F_set → ZMod 2 := fun c => if c = ⟨c₀, hc₀⟩ then 1 else 0
      have h1 : sigF δ_c0 = 0 := by rw [h0]; rfl
      change (∑ c : ↥F_set, if c = ⟨c₀, hc₀⟩ then (1 : ZMod 2) else 0) = 0 at h1
      simp at h1
    have hDim_sigF : Module.finrank (ZMod 2) (LinearMap.ker sigF) + 1 = F_set.card := by
      have hK := Module.Dual.finrank_ker_add_one_of_ne_zero hSigF_ne
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hK
      exact hK
    have hRange_d1coh_le : LinearMap.range d1_coh ≤ LinearMap.ker sigF := by
      rintro _ ⟨ω, rfl⟩
      rw [LinearMap.mem_ker]
      change (∑ c : ↥F_set, ∑ e : ↥E_set, if e.1 ⊆ c.1 then ω e else 0) = 0
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun e _ => hEdgeSumZero e (ω e)
    have hMono_coh : Module.finrank (ZMod 2) (LinearMap.range d1_coh) ≤
        Module.finrank (ZMod 2) (LinearMap.ker sigF) :=
      Submodule.finrank_mono hRange_d1coh_le
    have hDim_d1coh : Module.finrank (ZMod 2) (LinearMap.range d1_coh) +
        Module.finrank (ZMod 2) (LinearMap.ker d1_coh) = E_set.card := by
      have hRN := LinearMap.finrank_range_add_finrank_ker d1_coh
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
      exact hRN
    have hF_pos : 1 ≤ F_set.card := Finset.card_pos.mpr ⟨c₀, hc₀⟩
    have hLtDim : Module.finrank (ZMod 2) (LinearMap.range d0) <
        Module.finrank (ZMod 2) (LinearMap.ker d1_coh) := by
      omega
    have hNotSub : ¬ (LinearMap.ker d1_coh ≤ LinearMap.range d0) := by
      intro hle
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨ω, hω_ker, hω_not_range⟩ : ∃ ω : ↥E_set → ZMod 2,
        ω ∈ LinearMap.ker d1_coh ∧ ω ∉ LinearMap.range d0 := by
      by_contra hAll
      exact hNotSub fun ω hω => by_contra fun hn => hAll ⟨ω, hω, hn⟩
    rw [LinearMap.mem_ker] at hω_ker
    let evalPair : Finset (Fin N) → ZMod 2 :=
      fun s => if hs : s ∈ E_set then ω ⟨s, hs⟩ else 0
    let ε : Fin N → Fin N → ZMod 2 := fun u v => evalPair {u, v}
    have hDiag : ∀ u : Fin N, ε u u = 0 := by
      intro u
      dsimp only [ε, evalPair]
      have hnot : ({u, u} : Finset (Fin N)) ∉ E_set := by
        intro hm
        have hc2 := ((hEdgeIff {u, u}).mp hm).1
        simp at hc2
      exact dite_eq_right_iff.mpr fun h => absurd h hnot
    have hSymm : ∀ u v : Fin N, ε u v = ε v u :=
      fun u v => congrArg evalPair (Finset.pair_comm u v)
    have hTri : ∀ c ∈ F_set, ∀ u ∈ c, ∀ v ∈ c, ∀ w ∈ c, ε u v + ε v w + ε w u = 0 := by
      intro c hc u huc v hvc w hwc
      by_cases huv : u = v
      · subst huv; rw [hDiag u, zero_add, hSymm u w]; exact hZ2_self _
      · by_cases hvw : v = w
        · subst hvw; rw [hDiag v, add_zero, hSymm v u]; exact hZ2_self _
        · by_cases hwu : w = u
          · subst hwu; rw [hDiag w, add_zero, hSymm w v]; exact hZ2_self _
          · have hCard_uvw : ({u, v, w} : Finset (Fin N)).card = 3 :=
              Finset.card_eq_three.mpr ⟨u, v, w, huv, Ne.symm hwu, hvw, rfl⟩
            have hc_eq : c = {u, v, w} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · exact Finset.insert_subset_iff.mpr
                  ⟨huc, Finset.insert_subset_iff.mpr ⟨hvc, Finset.singleton_subset_iff.mpr hwc⟩⟩
              · rw [hCard3 c hc, hCard_uvw]
            let e₁ : Finset (Fin N) := {u, v}
            let e₂ : Finset (Fin N) := {v, w}
            let e₃ : Finset (Fin N) := {w, u}
            have he₁ : e₁ ∈ E_set := (hEdgeIff e₁).mpr ⟨Finset.card_pair huv, c, hc,
              Finset.insert_subset_iff.mpr ⟨huc, Finset.singleton_subset_iff.mpr hvc⟩⟩
            have he₂ : e₂ ∈ E_set := (hEdgeIff e₂).mpr ⟨Finset.card_pair hvw, c, hc,
              Finset.insert_subset_iff.mpr ⟨hvc, Finset.singleton_subset_iff.mpr hwc⟩⟩
            have he₃ : e₃ ∈ E_set := (hEdgeIff e₃).mpr ⟨Finset.card_pair hwu, c, hc,
              Finset.insert_subset_iff.mpr ⟨hwc, Finset.singleton_subset_iff.mpr huc⟩⟩
            let ce₁ : ↥E_set := ⟨e₁, he₁⟩
            let ce₂ : ↥E_set := ⟨e₂, he₂⟩
            let ce₃ : ↥E_set := ⟨e₃, he₃⟩
            have hne12 : ce₁ ≠ ce₂ := by
              intro h
              have hVal : e₁ = e₂ := congrArg Subtype.val h
              have hu_in : u ∈ e₂ := by rw [← hVal]; simp [e₁]
              rcases Finset.mem_insert.mp hu_in with rfl | huw
              · exact huv rfl
              · exact hwu (Finset.mem_singleton.mp huw).symm
            have hne13 : ce₁ ≠ ce₃ := by
              intro h
              have hVal : e₁ = e₃ := congrArg Subtype.val h
              have hv_in : v ∈ e₃ := by rw [← hVal]; simp [e₁]
              rcases Finset.mem_insert.mp hv_in with rfl | hvu
              · exact hvw rfl
              · exact huv (Finset.mem_singleton.mp hvu).symm
            have hne23 : ce₂ ≠ ce₃ := by
              intro h
              have hVal : e₂ = e₃ := congrArg Subtype.val h
              have hv_in : v ∈ e₃ := by rw [← hVal]; simp [e₂]
              rcases Finset.mem_insert.mp hv_in with rfl | hvu
              · exact hvw rfl
              · exact huv (Finset.mem_singleton.mp hvu).symm
            have hFilt3 : Finset.univ.filter (fun e : ↥E_set => e.1 ⊆ c) = {ce₁, ce₂, ce₃} := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · intro hec
                have he2 : e.1.card = 2 := ((hEdgeIff e.1).mp e.2).1
                rw [hc_eq] at hec
                by_cases hw_e : w ∈ e.1
                · by_cases hu_e : u ∈ e.1
                  · by_cases hv_e : v ∈ e.1
                    · exfalso
                      have hle3 : ({u, v, w} : Finset (Fin N)).card ≤ e.1.card :=
                        Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hu_e,
                          Finset.insert_subset_iff.mpr ⟨hv_e, Finset.singleton_subset_iff.mpr hw_e⟩⟩)
                      omega
                    · right; right
                      apply Subtype.ext
                      change e.1 = e₃
                      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_)
                        (by rw [Finset.card_pair hwu, he2])
                      rcases Finset.mem_insert.mp (hec hz) with rfl | hzv
                      · simp [e₃]
                      · rcases Finset.mem_insert.mp hzv with rfl | hzw
                        · exact absurd hz hv_e
                        · rw [Finset.mem_singleton.mp hzw]; simp [e₃]
                  · right; left
                    apply Subtype.ext
                    change e.1 = e₂
                    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_)
                      (by rw [Finset.card_pair hvw, he2])
                    rcases Finset.mem_insert.mp (hec hz) with rfl | hzv
                    · exact absurd hz hu_e
                    · exact hzv
                · left
                  apply Subtype.ext
                  change e.1 = e₁
                  refine Finset.eq_of_subset_of_card_le (fun z hz => ?_)
                    (by rw [Finset.card_pair huv, he2])
                  rcases Finset.mem_insert.mp (hec hz) with rfl | hzv
                  · simp [e₁]
                  · rcases Finset.mem_insert.mp hzv with rfl | hzw
                    · simp [e₁]
                    · exact absurd (Finset.mem_singleton.mp hzw ▸ hz) hw_e
              · rintro (rfl | rfl | rfl)
                · exact Finset.insert_subset_iff.mpr ⟨huc, Finset.singleton_subset_iff.mpr hvc⟩
                · exact Finset.insert_subset_iff.mpr ⟨hvc, Finset.singleton_subset_iff.mpr hwc⟩
                · exact Finset.insert_subset_iff.mpr ⟨hwc, Finset.singleton_subset_iff.mpr huc⟩
            have hSum0 : (∑ e : ↥E_set, if e.1 ⊆ c then ω e else 0) = 0 :=
              congrFun hω_ker ⟨c, hc⟩
            have hni1 : ce₁ ∉ ({ce₂, ce₃} : Finset ↥E_set) := by simp [hne12, hne13]
            rw [← Finset.sum_filter, hFilt3, Finset.sum_insert hni1, Finset.sum_pair hne23,
              ← add_assoc] at hSum0
            have hv1 : ω ce₁ = ε u v :=
              (dite_eq_left_iff.mpr fun hn => absurd he₁ hn).symm
            have hv2 : ω ce₂ = ε v w :=
              (dite_eq_left_iff.mpr fun hn => absurd he₂ hn).symm
            have hv3 : ω ce₃ = ε w u :=
              (dite_eq_left_iff.mpr fun hn => absurd he₃ hn).symm
            rwa [← hv1, ← hv2, ← hv3]
    let IsEdgeChain : List (Fin N) → Fin N → Fin N → Prop :=
      fun p => List.rec (motive := fun _ => Fin N → Fin N → Prop)
        (fun u v => u = v)
        (fun x _ ih u v => ({u, x} : Finset (Fin N)) ∈ E_set ∧ ih x v)
        p
    let chainHol : List (Fin N) → Fin N → ZMod 2 :=
      fun p => List.rec (motive := fun _ => Fin N → ZMod 2)
        (fun _ => 0)
        (fun x _ ih u => ε u x + ih x)
        p
    have hChainApp : ∀ (p₁ p₂ : List (Fin N)) (u v w : Fin N),
        IsEdgeChain p₁ u v → IsEdgeChain p₂ v w →
        IsEdgeChain (p₁ ++ p₂) u w ∧ chainHol (p₁ ++ p₂) u = chainHol p₁ u + chainHol p₂ v := by
      intro p₁ p₂ u v w
      induction p₁ generalizing u with
      | nil =>
        intro h1 h2
        change u = v at h1
        subst h1
        exact ⟨h2, (zero_add _).symm⟩
      | cons x xs ih =>
        intro h1 h2
        rcases h1 with ⟨hux, hxs⟩
        obtain ⟨hApp, hHol⟩ := ih x hxs h2
        refine ⟨⟨hux, hApp⟩, ?_⟩
        change ε u x + chainHol (xs ++ p₂) x = (ε u x + chainHol xs x) + chainHol p₂ v
        rw [hHol, add_assoc]
    have hChainRev : ∀ (p : List (Fin N)) (u v : Fin N),
        IsEdgeChain p u v → ∃ q : List (Fin N), IsEdgeChain q v u ∧ chainHol q v = chainHol p u := by
      intro p
      induction p with
      | nil =>
        intro u v h
        change u = v at h
        subst h
        exact ⟨[], rfl, rfl⟩
      | cons x xs ih =>
        intro u v ⟨hux, hxs⟩
        obtain ⟨q, hq_ch, hq_hol⟩ := ih x v hxs
        have hxu : IsEdgeChain [u] x u := ⟨Finset.pair_comm u x ▸ hux, rfl⟩
        obtain ⟨hApp, hHol⟩ := hChainApp q [u] v x u hq_ch hxu
        refine ⟨q ++ [u], hApp, ?_⟩
        rw [hHol, hq_hol]
        change chainHol xs x + (ε x u + 0) = ε u x + chainHol xs x
        rw [add_zero, hSymm x u, add_comm]
    have hReach : ∀ v : Fin N, ∃ p : List (Fin N), IsEdgeChain p v₀ v := by
      intro v
      induction (hPrimal v₀ v) with
      | refl => exact ⟨[], rfl⟩
      | tail _ hSt ih =>
        rename_i a b _
        obtain ⟨p, hp⟩ := ih
        by_cases hab : a = b
        · subst hab; exact ⟨p, hp⟩
        · rcases hSt with ⟨e, he, hae, hbe⟩
          have he_eq : e = {a, b} := by
            refine (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hae, Finset.singleton_subset_iff.mpr hbe⟩) ?_).symm
            rw [((hEdgeIff e).mp he).1, Finset.card_pair hab]
          have hab_mem : ({a, b} : Finset (Fin N)) ∈ E_set := he_eq ▸ he
          exact ⟨p ++ [b], (hChainApp p [b] v₀ a b hp ⟨hab_mem, rfl⟩).1⟩
    obtain ⟨cyc, hCyc_ch, hCyc_hol1⟩ :
        ∃ cyc : List (Fin N), IsEdgeChain cyc v₀ v₀ ∧ chainHol cyc v₀ = 1 := by
      by_contra hNo
      have hAll0 : ∀ c : List (Fin N), IsEdgeChain c v₀ v₀ → chainHol c v₀ = 0 := by
        intro c hc
        by_contra hne0
        exact hNo ⟨c, hc, hZ2_ne0 _ hne0⟩
      choose p_of hp_of using hReach
      let φ : Fin N → ZMod 2 := fun v => chainHol (p_of v) v₀
      apply hω_not_range
      refine ⟨φ, ?_⟩
      ext ⟨e, he⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp ((hEdgeIff e).mp he).1
      obtain ⟨q_y, hqy_ch, hqy_hol⟩ := hChainRev (p_of y) v₀ y (hp_of y)
      obtain ⟨h1_ch, h1_hol⟩ := hChainApp (p_of x) [y] v₀ x y (hp_of x) ⟨he, rfl⟩
      obtain ⟨h2_ch, h2_hol⟩ := hChainApp (p_of x ++ [y]) q_y v₀ y v₀ h1_ch hqy_ch
      have hLoop0 : chainHol ((p_of x ++ [y]) ++ q_y) v₀ = 0 := hAll0 _ h2_ch
      rw [h2_hol, h1_hol, hqy_hol] at hLoop0
      change (φ x + (ε x y + 0)) + φ y = 0 at hLoop0
      rw [add_zero] at hLoop0
      have hEq_xy : φ x + φ y = ε x y := hZ2_solve (φ x) (ε x y) (φ y) hLoop0
      change (∑ v ∈ ({x, y} : Finset (Fin N)), φ v) = ω ⟨{x, y}, he⟩
      rw [Finset.sum_pair hxy, hEq_xy]
      dsimp [ε, evalPair]
      simp [he]
    have hCyc_ne : cyc ≠ [] := by
      rintro rfl
      exact zero_ne_one hCyc_hol1
    have hChainIdx : ∀ (l : List (Fin N)) (hl : 0 < l.length) (u v : Fin N),
        IsEdgeChain l u v →
        l[l.length - 1]'(by omega) = v ∧
        ({u, l[0]'hl} : Finset (Fin N)) ∈ E_set ∧
        (∀ i : ℕ, (hi : i + 1 < l.length) →
          ({l[i]'(by omega), l[i + 1]'hi} : Finset (Fin N)) ∈ E_set) ∧
        chainHol l u = ε u (l[0]'hl) +
          ∑ i : Fin (l.length - 1), ε (l[i.val]'(by omega)) (l[i.val + 1]'(by omega)) := by
      intro l
      induction l with
      | nil => intro hl; simp at hl
      | cons x xs ih =>
        cases xs with
        | nil =>
          intro _ u v ⟨hux, hxv⟩
          change x = v at hxv
          refine ⟨hxv, hux, fun _ hi => by simp at hi, ?_⟩
          simp [chainHol]
        | cons y ys =>
          intro _ u v ⟨hux, hrest⟩
          have hlen_pos : 0 < (y :: ys).length := by simp
          obtain ⟨hLast, hxy, hAdj, hHol⟩ := ih hlen_pos x v hrest
          refine ⟨?_, hux, ?_, ?_⟩
          · simpa using hLast
          · intro i hi
            cases i with
            | zero => simpa using hxy
            | succ j => exact hAdj j (by simpa using hi)
          · change ε u x + chainHol (y :: ys) x =
              ε u x + ∑ i : Fin (ys.length + 1),
                ε ((x :: y :: ys)[i.val]'(by have := i.isLt; simp))
                  ((x :: y :: ys)[i.val + 1]'(by have := i.isLt; simp; omega))
            rw [hHol, Fin.sum_univ_succ]
            simp
    have hL_pos : 0 < cyc.length := List.length_pos_of_ne_nil hCyc_ne
    obtain ⟨hLast_v0, hWrap_edge, hStep_edge, hHol_split⟩ := hChainIdx cyc hL_pos v₀ v₀ hCyc_ch
    refine ⟨ε, cyc, hDiag, hSymm, hTri, hCyc_ne, ?_, ?_⟩
    · intro k
      by_cases hk : k.val + 1 < cyc.length
      · have hmod : (k.val + 1) % cyc.length = k.val + 1 := Nat.mod_eq_of_lt hk
        simp only [hmod]
        exact hStep_edge k.val hk
      · have hk_eq : k.val = cyc.length - 1 := by omega
        have hk1 : k.val + 1 = cyc.length := by omega
        have hmod : (k.val + 1) % cyc.length = 0 := by rw [hk1, Nat.mod_self]
        have h1 : cyc[k.val]'k.isLt = v₀ := by
          rw [← hLast_v0]; congr 1
        have h2 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ hL_pos) = cyc[0]'hL_pos := by
          congr 1
        rw [h1, h2]
        exact hWrap_edge
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cyc.length ≠ 0)
      let f_cyc : Fin cyc.length → ZMod 2 := fun k =>
        ε (cyc[k.val]'k.isLt) (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ hL_pos))
      change (∑ k : Fin cyc.length, f_cyc k) = 1
      have hCastSum : (∑ k : Fin cyc.length, f_cyc k) =
          (∑ i : Fin m, f_cyc ⟨i.val, by omega⟩) + f_cyc ⟨m, by omega⟩ := by
        let g : Fin (m + 1) → ZMod 2 := fun j => f_cyc ⟨j.val, by omega⟩
        have hEqG : (∑ k : Fin cyc.length, f_cyc k) = ∑ j : Fin (m + 1), g j := by
          refine Finset.sum_bij (fun k _ => ⟨k.val, by omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
            (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hEqG, Fin.sum_univ_castSucc]
        rfl
      rw [hCastSum]
      have hLastTerm : f_cyc ⟨m, by omega⟩ = ε v₀ (cyc[0]'hL_pos) := by
        dsimp only [f_cyc]
        have hm_eq : m = cyc.length - 1 := by omega
        have hm1 : (m + 1) % cyc.length = 0 := by
          have hEq : m + 1 = cyc.length := by omega
          rw [hEq, Nat.mod_self]
        have h1 : cyc[m]'(by omega) = v₀ := by rw [← hLast_v0]; congr 1
        have h2 : cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ hL_pos) = cyc[0]'hL_pos := by congr 1
        rw [h1, h2]
      have hInitTerms : (∑ i : Fin m, f_cyc ⟨i.val, by omega⟩) =
          ∑ i : Fin (cyc.length - 1), ε (cyc[i.val]'(by omega)) (cyc[i.val + 1]'(by omega)) := by
        refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => ?_)
        dsimp only [f_cyc]
        have hmod : (i.val + 1) % cyc.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
      rw [hLastTerm, hInitTerms, add_comm, ← hHol_split]
      exact hCyc_hol1

  have hS4 : ∀ (S : PBTCCombSurf2) (ε : Fin S.n → Fin S.n → ZMod 2) (cyc : List (Fin S.n)),
      3 ≤ S.n →
      (∀ u : Fin S.n, ε u u = 0) →
      (∀ u v : Fin S.n, ε u v = ε v u) →
      (∀ f ∈ S.tris, ∀ u ∈ pbtcTriFinset f, ∀ v ∈ pbtcTriFinset f, ∀ w ∈ pbtcTriFinset f,
        ε u v + ε v w + ε w u = 0) →
      cyc ≠ [] →
      (∀ k : Fin cyc.length, ∃ f ∈ S.tris,
        cyc[k.val]'k.isLt ∈ pbtcTriFinset f ∧
        cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ pbtcTriFinset f) →
      (∑ k : Fin cyc.length,
        ε (cyc[k.val]'k.isLt)
          (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = 1 →
      ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) ∧
      polyCycleLoop cyc 0 = polyCycleLoop cyc 1 ∧
      Set.MapsTo (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) S.carrier ∧
      ¬ IsZHNullhomotopicLoopIn S.carrier (polyCycleLoop cyc) := by
    intro S ε cyc hN3 hDiag hSymm hTri hCyc_ne hCyc_edges hCyc_hol
    let L : ℕ := cyc.length
    have hL_pos : 0 < L := List.length_pos_of_ne_nil hCyc_ne
    have hL_ne : cyc.length ≠ 0 := by omega
    have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hL_ne_r : (L : ℝ) ≠ 0 := ne_of_gt hL_real
    have hIdxEq : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < cyc.length) (h₂ : k₂ < cyc.length),
        k₁ = k₂ → cyc[k₁]'h₁ = cyc[k₂]'h₂ := by
      rintro k₁ _ h₁ _ rfl; rfl
    let segMap (r : ℕ) (hr : r < L) (t : ℝ) : Fin S.n → ℝ :=
      let α : ℝ := (L : ℝ) * t - (r : ℝ)
      fun j : Fin S.n =>
        (if j = cyc[r]'hr then 1 - α else 0) +
        (if j = cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos) then α else 0)
    have hSegEq : ∀ (r : ℕ) (hr : r < L),
        ∀ t ∈ Set.Icc ((r : ℝ) / (L : ℝ)) (((r : ℝ) + 1) / (L : ℝ)),
        polyCycleLoop cyc t = segMap r hr t := by
      intro r hr t ⟨ht_lo, ht_hi⟩
      have hLt_lo : (r : ℝ) ≤ (L : ℝ) * t := by
        have := (div_le_iff₀ hL_real).mp ht_lo; linarith
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hr1_le_L : (r : ℝ) + 1 ≤ (L : ℝ) := by
        exact_mod_cast (show r + 1 ≤ L by omega)
      have ht0 : 0 ≤ t := le_trans (div_nonneg hr_nn (le_of_lt hL_real)) ht_lo
      rcases lt_or_eq_of_le ht_hi with ht_lt | rfl
      · have hLt_lt : (L : ℝ) * t < (r : ℝ) + 1 := by
          have := (lt_div_iff₀ hL_real).mp ht_lt; linarith
        have ht_lt1 : t < 1 := by
          have : (L : ℝ) * t < (L : ℝ) * 1 := by linarith
          exact (mul_lt_mul_iff_right₀ hL_real).mp this
        have hfl_t : Int.floor t = 0 := by
          rw [Int.floor_eq_iff]; norm_num; exact ⟨ht0, ht_lt1⟩
        let s : ℝ := (cyc.length : ℝ) * (t - (Int.floor t : ℝ))
        have hs_eq : s = (L : ℝ) * t := by
          dsimp only [s, L]; rw [hfl_t]; simp
        have hfl_s : Int.floor s = (r : ℤ) := by
          rw [hs_eq, Int.floor_eq_iff]; push_cast; exact ⟨hLt_lo, hLt_lt⟩
        have hk_eq : min (cyc.length - 1) (Int.floor s).toNat = r := by
          rw [hfl_s, Int.toNat_natCast]
          exact Nat.min_eq_right (by omega)
        ext j
        simp only [polyCycleLoop, hL_ne, ↓reduceDIte]
        change (if j = cyc[min (cyc.length - 1) (Int.floor s).toNat]'_ then
            1 - (s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ)) else 0) +
          (if j = cyc[(min (cyc.length - 1) (Int.floor s).toNat + 1) % cyc.length]'_ then
            s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ) else 0) =
          segMap r hr t j
        have h1 := hIdxEq (min (cyc.length - 1) (Int.floor s).toNat) r
          (by omega) hr hk_eq
        have h2 := hIdxEq ((min (cyc.length - 1) (Int.floor s).toNat + 1) % cyc.length)
          ((r + 1) % L) (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos) (by rw [hk_eq])
        have hα_eq : s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ) =
            (L : ℝ) * t - (r : ℝ) := by rw [hk_eq, hs_eq]
        rw [h1, h2, hα_eq]
      · by_cases hr1 : r + 1 < L
        · have hr1_lt_L : (r : ℝ) + 1 < (L : ℝ) := by exact_mod_cast hr1
          have ht_lt1 : ((r : ℝ) + 1) / (L : ℝ) < 1 := (div_lt_one hL_real).mpr hr1_lt_L
          have hfl_t : Int.floor (((r : ℝ) + 1) / (L : ℝ)) = 0 := by
            rw [Int.floor_eq_iff]; norm_num; exact ⟨ht0, ht_lt1⟩
          let s : ℝ := (cyc.length : ℝ) *
            (((r : ℝ) + 1) / (L : ℝ) - (Int.floor (((r : ℝ) + 1) / (L : ℝ)) : ℝ))
          have hs_eq : s = ((r + 1 : ℕ) : ℝ) := by
            dsimp only [s, L]
            rw [hfl_t, Int.cast_zero, sub_zero, mul_div_cancel₀ _ hL_ne_r, Nat.cast_add, Nat.cast_one]
          have hk_eq : min (cyc.length - 1) (Int.floor s).toNat = r + 1 := by
            rw [hs_eq, Int.floor_natCast, Int.toNat_natCast]
            exact Nat.min_eq_right (by omega)
          ext j
          simp only [polyCycleLoop, hL_ne, ↓reduceDIte]
          change (if j = cyc[min (cyc.length - 1) (Int.floor s).toNat]'_ then
              1 - (s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ)) else 0) +
            (if j = cyc[(min (cyc.length - 1) (Int.floor s).toNat + 1) % cyc.length]'_ then
              s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ) else 0) =
            segMap r hr (((r : ℝ) + 1) / (L : ℝ)) j
          have h1 := hIdxEq (min (cyc.length - 1) (Int.floor s).toNat) (r + 1)
            (by omega) hr1 hk_eq
          have hα0 : s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ) = 0 := by
            rw [hk_eq, hs_eq, sub_self]
          have hmod : (r + 1) % L = r + 1 := Nat.mod_eq_of_lt hr1
          have h3 := hIdxEq ((r + 1) % L) (r + 1) (Nat.mod_lt _ hL_pos) hr1 hmod
          dsimp only [segMap]
          have hα1 : (L : ℝ) * (((r : ℝ) + 1) / (L : ℝ)) - (r : ℝ) = 1 := by
            rw [mul_div_cancel₀ _ hL_ne_r]; ring
          rw [h1, hα0, sub_zero, ite_self, add_zero, h3, hα1, sub_self, ite_self, zero_add]
        · have hr1_eq : r + 1 = L := by omega
          have hr1_r : (r : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hr1_eq
          have ht_eq1 : ((r : ℝ) + 1) / (L : ℝ) = 1 := by rw [hr1_r, div_self hL_ne_r]
          rw [ht_eq1]
          ext j
          let s : ℝ := (cyc.length : ℝ) * (1 - (Int.floor (1 : ℝ) : ℝ))
          have hs_eq0 : s = 0 := by dsimp [s]; norm_num
          have hk_eq0 : min (cyc.length - 1) (Int.floor s).toNat = 0 := by
            rw [hs_eq0]; simp
          simp only [polyCycleLoop, hL_ne, ↓reduceDIte]
          change (if j = cyc[min (cyc.length - 1) (Int.floor s).toNat]'_ then
              1 - (s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ)) else 0) +
            (if j = cyc[(min (cyc.length - 1) (Int.floor s).toNat + 1) % cyc.length]'_ then
              s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ) else 0) =
            segMap r hr 1 j
          have h1 := hIdxEq (min (cyc.length - 1) (Int.floor s).toNat) 0 (by omega) hL_pos hk_eq0
          have hα0 : s - ((min (cyc.length - 1) (Int.floor s).toNat : ℕ) : ℝ) = 0 := by
            rw [hk_eq0, hs_eq0]; simp
          dsimp only [segMap]
          have hα1 : (L : ℝ) * 1 - (r : ℝ) = 1 := by linarith
          have hmod0 : (r + 1) % L = 0 := by rw [hr1_eq, Nat.mod_self]
          have h3 := hIdxEq ((r + 1) % L) 0 (Nat.mod_lt _ hL_pos) hL_pos hmod0
          rw [h1, hα0, sub_zero, ite_self, add_zero, h3, hα1, sub_self, ite_self, zero_add]
    have hCont_seg : ∀ (r : ℕ) (hr : r < L), Continuous (segMap r hr) := by
      intro r hr
      refine continuous_pi fun j => Continuous.add ?_ ?_
      · by_cases h1 : j = cyc[r]'hr
        · simp only [h1, ↓reduceIte]
          exact continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)
        · simp only [h1, ↓reduceIte]; exact continuous_const
      · by_cases h2 : j = cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos)
        · simp only [h2, ↓reduceIte]
          exact (continuous_const.mul continuous_id).sub continuous_const
        · simp only [h2, ↓reduceIte]; exact continuous_const
    have hCont_loop : ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) := by
      have hInd : ∀ m : ℕ, 1 ≤ m → m ≤ L →
          ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) ((m : ℝ) / (L : ℝ))) := by
        intro m hm1 hmL
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) / (L : ℝ) := by simp
            have h1 : (((0 : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ) = (((0 : ℕ) : ℝ) + 1) / (L : ℝ) := by norm_num
            rw [h0, h1]
            exact (hCont_seg 0 hL_pos).continuousOn.congr (fun t ht => hSegEq 0 hL_pos t ht)
          · have hk1 : 1 ≤ k := by omega
            have hk_lt : k < L := by omega
            have hPrev := ih hk1 (by omega)
            have hPiece : ContinuousOn (polyCycleLoop cyc)
                (Set.Icc ((k : ℝ) / (L : ℝ)) (((k : ℝ) + 1) / (L : ℝ))) :=
              (hCont_seg k hk_lt).continuousOn.congr (fun t ht => hSegEq k hk_lt t ht)
            have hUnion : Set.Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) / (L : ℝ)) =
                Set.Icc (0 : ℝ) ((k : ℝ) / (L : ℝ)) ∪
                Set.Icc ((k : ℝ) / (L : ℝ)) (((k : ℝ) + 1) / (L : ℝ)) := by
              ext t
              simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
              have hk_nn : 0 ≤ (k : ℝ) / (L : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hL_real)
              have hk_step : (k : ℝ) / (L : ℝ) ≤ ((k : ℝ) + 1) / (L : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_real)
              constructor
              · rintro ⟨h0, hhi⟩
                rcases le_total t ((k : ℝ) / (L : ℝ)) with hle | hge
                · exact Or.inl ⟨h0, hle⟩
                · exact Or.inr ⟨hge, hhi⟩
              · rintro (⟨h0, hle⟩ | ⟨hge, hhi⟩)
                · exact ⟨h0, le_trans hle hk_step⟩
                · exact ⟨le_trans hk_nn hge, hhi⟩
            rw [hUnion]
            exact hPrev.union_of_isClosed hPiece isClosed_Icc isClosed_Icc
      have hL1 := hInd L hL_pos le_rfl
      rwa [div_self hL_ne_r] at hL1
    have hPer_loop : polyCycleLoop cyc 0 = polyCycleLoop cyc 1 := by
      have h0_mem : (0 : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) / (L : ℝ)) ((((0 : ℕ) : ℝ) + 1) / (L : ℝ)) := by
        simp
      have h1_mem : (1 : ℝ) ∈ Set.Icc (((L - 1 : ℕ) : ℝ) / (L : ℝ))
          ((((L - 1 : ℕ) : ℝ) + 1) / (L : ℝ)) := by
        have hcast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast (show (L - 1) + 1 = L by omega)
        rw [hcast, div_self hL_ne_r]
        refine ⟨(div_le_one hL_real).mpr (by linarith), le_rfl⟩
      rw [hSegEq 0 hL_pos 0 h0_mem, hSegEq (L - 1) (by omega) 1 h1_mem]
      ext j
      dsimp only [segMap]
      have hcast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast (show (L - 1) + 1 = L by omega)
      have hα0 : (L : ℝ) * 0 - ((0 : ℕ) : ℝ) = 0 := by norm_num
      have hα1 : (L : ℝ) * 1 - ((L - 1 : ℕ) : ℝ) = 1 := by linarith
      have hmod0 : (L - 1 + 1) % L = 0 := by
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      have h3 := hIdxEq ((L - 1 + 1) % L) 0 (Nat.mod_lt _ hL_pos) hL_pos hmod0
      rw [hα0, hα1, h3]
      simp
    have hMaps_loop : Set.MapsTo (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) S.carrier := by
      rintro t ⟨ht0, ht1⟩
      let s : ℝ := (L : ℝ) * t
      have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hL_real) ht0
      have hsL : s ≤ (L : ℝ) := by
        calc s = (L : ℝ) * t := rfl
          _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left ht1 (le_of_lt hL_real)
          _ = (L : ℝ) := mul_one _
      let r : ℕ := min (L - 1) (Int.floor s).toNat
      have hr_lt : r < L := by omega
      have hfl_nn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
      have htoNat_r : ((Int.floor s).toNat : ℝ) = (Int.floor s : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have ht_in_seg : t ∈ Set.Icc ((r : ℝ) / (L : ℝ)) (((r : ℝ) + 1) / (L : ℝ)) := by
        refine ⟨(div_le_iff₀ hL_real).mpr ?_, (le_div_iff₀ hL_real).mpr ?_⟩
        · have hle_fl : (r : ℝ) ≤ ((Int.floor s).toNat : ℝ) := by
            exact_mod_cast Nat.min_le_right (L - 1) (Int.floor s).toNat
          linarith [Int.floor_le s]
        · by_cases hlt : (Int.floor s).toNat ≤ L - 1
          · have hr_eq : r = (Int.floor s).toNat := Nat.min_eq_right hlt
            rw [hr_eq, htoNat_r]
            have hs_lt : s < (Int.floor s : ℝ) + 1 := Int.lt_floor_add_one s
            dsimp only [s] at hs_lt
            linarith
          · have hr_eq : r = L - 1 := Nat.min_eq_left (by omega)
            have hcast : (r : ℝ) + 1 = (L : ℝ) := by
              rw [hr_eq]; exact_mod_cast (show (L - 1) + 1 = L by omega)
            dsimp only [s] at hsL
            linarith
      rw [hSegEq r hr_lt t ht_in_seg]
      obtain ⟨f, hf_mem, hu_f, hv_f⟩ := hCyc_edges ⟨r, hr_lt⟩
      refine ⟨f, hf_mem, ?_, ?_, ?_⟩
      · intro j
        dsimp only [segMap]
        have hα0 : 0 ≤ (L : ℝ) * t - (r : ℝ) := by
          have := (div_le_iff₀ hL_real).mp ht_in_seg.1; linarith
        have hα1 : (L : ℝ) * t - (r : ℝ) ≤ 1 := by
          have := (le_div_iff₀ hL_real).mp ht_in_seg.2; linarith
        have h1 : 0 ≤ (if j = cyc[r]'hr_lt then 1 - ((L : ℝ) * t - (r : ℝ)) else 0) := by
          split_ifs <;> linarith
        have h2 : 0 ≤ (if j = cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos) then
            (L : ℝ) * t - (r : ℝ) else 0) := by
          split_ifs <;> linarith
        linarith
      · dsimp only [segMap]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · intro j hj_nf
        dsimp only [segMap]
        have hne1 : j ≠ cyc[r]'hr_lt := fun h => hj_nf (h ▸ hu_f)
        have hne2 : j ≠ cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos) := fun h => hj_nf (h ▸ hv_f)
        simp [hne1, hne2]
    refine ⟨hCont_loop, hPer_loop, hMaps_loop, ?_⟩
    rintro ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndH⟩
    have hTelZ2 : ∀ (n : ℕ) (g : ℕ → ZMod 2),
        (∑ i ∈ Finset.range n, (g i + g (i + 1))) = g 0 + g n := by
      intro n g
      induction n with
      | zero => simp [hZ2_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact hZ2_cancel (g 0) (g m) (g (m + 1))
    have hSn_pos : (0 : ℝ) < (S.n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSn_ne : (S.n : ℝ) ≠ 0 := ne_of_gt hSn_pos
    have hHeavyEx : ∀ w ∈ S.carrier, ∃ i : Fin S.n, 1 / (S.n : ℝ) ≤ w i := by
      rintro w ⟨f, _, _, hw_sum, _⟩
      by_contra hAllLt
      have hLt : ∀ i : Fin S.n, w i < 1 / (S.n : ℝ) := by
        intro i; exact not_le.mp (fun hge => hAllLt ⟨i, hge⟩)
      have hUnivNe : (Finset.univ : Finset (Fin S.n)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hSumLt : ∑ i : Fin S.n, w i < ∑ _i : Fin S.n, (1 / (S.n : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hUnivNe (fun i _ => hLt i)
      rw [hw_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hSn_ne] at hSumLt
      linarith
    let pickHeavy (w : Fin S.n → ℝ) : Fin S.n :=
      if h : ∃ i : Fin S.n, 1 / (S.n : ℝ) ≤ w i then Classical.choose h else ⟨0, by omega⟩
    have hPick_ge : ∀ w ∈ S.carrier, 1 / (S.n : ℝ) ≤ w (pickHeavy w) := by
      intro w hw
      have hex := hHeavyEx w hw
      dsimp only [pickHeavy]
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCompQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
    have hUC := hCompQ.uniformContinuousOn_of_continuous hContH
    obtain ⟨η, hη_pos, hUC_η⟩ :=
      Metric.uniformContinuousOn_iff.mp hUC (1 / (2 * (S.n : ℝ))) (by positivity)
    let K : ℕ := Nat.ceil (1 / η) + 1
    have hK_pos : 0 < K := by omega
    have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hStepK : 1 / (K : ℝ) < η := by
      rw [div_lt_iff₀ hK_real, ← div_lt_iff₀' hη_pos]
      have hceil : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil (1 / η)
      have hK_cast : (K : ℝ) = (Nat.ceil (1 / η) : ℝ) + 1 := by dsimp [K]; push_cast; rfl
      linarith
    let M : ℕ := L * K
    have hM_pos : 0 < M := Nat.mul_pos hL_pos hK_pos
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hStepM : 1 / (M : ℝ) < η := by
      have hKM : (K : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left K hL_pos
      exact lt_of_le_of_lt (one_div_le_one_div_of_le hK_real hKM) hStepK
    let gridQ (a b : ℕ) : ℝ × ℝ := ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ))
    have hGrid_mem : ∀ a b : ℕ, a ≤ M → b ≤ M → gridQ a b ∈ Q := by
      intro a b ha hb
      have ha_r : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha
      have hb_r : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hb
      exact ⟨⟨div_nonneg (Nat.cast_nonneg a) (le_of_lt hM_real), (div_le_one hM_real).mpr ha_r⟩,
             ⟨div_nonneg (Nat.cast_nonneg b) (le_of_lt hM_real), (div_le_one hM_real).mpr hb_r⟩⟩
    let v_star : Fin S.n := pickHeavy p₀
    let V (a b : ℕ) : Fin S.n :=
      if a = M then v_star
      else if b = M then pickHeavy (H (gridQ a 0))
      else pickHeavy (H (gridQ a b))
    have hV_per : ∀ a : ℕ, V a M = V a 0 := by
      intro a
      by_cases ha : a = M
      · simp [V, ha]
      · have hM_ne0 : (0 : ℕ) ≠ M := by omega
        simp [V, ha, hM_ne0]
    have hV_top : ∀ b : ℕ, V M b = v_star := fun b => by simp [V]
    have hV_heavy : ∀ a b : ℕ, a ≤ M → b ≤ M →
        1 / (S.n : ℝ) ≤ H (gridQ a b) (V a b) := by
      intro a b ha hb
      by_cases haM : a = M
      · subst haM
        have hb_Icc : (b : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (hGrid_mem M b le_rfl hb).2
        have hH_end : H (gridQ M b) = p₀ := by
          dsimp only [gridQ]
          rw [div_self (ne_of_gt hM_real)]
          exact (hEndH _ hb_Icc).2
        rw [hH_end, hV_top b]
        exact hPick_ge p₀ hp₀
      · by_cases hbM : b = M
        · subst hbM
          have ha_Icc : (a : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (hGrid_mem a M ha le_rfl).1
          have h0_Icc : ((0 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (hGrid_mem a 0 ha (by omega)).2
          have hH_per : H (gridQ a M) = H (gridQ a 0) := by
            dsimp only [gridQ]
            rw [div_self (ne_of_gt hM_real), Nat.cast_zero, zero_div]
            exact (hPerH _ ha_Icc).symm
          dsimp only [V]
          simp only [haM, ↓reduceIte]
          rw [hH_per]
          exact hPick_ge _ (hMapsH _ ha_Icc _ h0_Icc)
        · dsimp only [V]
          simp only [haM, hbM, ↓reduceIte]
          have hmem := hGrid_mem a b ha hb
          exact hPick_ge _ (hMapsH _ hmem.1 _ hmem.2)
    have hSquareId : ∀ a b : ℕ, a < M → b < M →
        ε (V a b) (V a (b + 1)) + ε (V (a + 1) b) (V (a + 1) (b + 1)) =
        ε (V a b) (V (a + 1) b) + ε (V a (b + 1)) (V (a + 1) (b + 1)) := by
      intro a b ha hb
      have hq00 := hGrid_mem a b (by omega) (by omega)
      obtain ⟨f, hf_mem, _, _, hw_supp⟩ := hMapsH _ hq00.1 _ hq00.2
      have hCornerIn : ∀ da db : ℕ, da ≤ 1 → db ≤ 1 → V (a + da) (b + db) ∈ pbtcTriFinset f := by
        intro da db hda hdb
        have hq' := hGrid_mem (a + da) (b + db) (by omega) (by omega)
        have hda_r : (da : ℝ) ≤ 1 := by exact_mod_cast hda
        have hdb_r : (db : ℝ) ≤ 1 := by exact_mod_cast hdb
        have hDist : dist (gridQ a b) (gridQ (a + da) (b + db)) < η := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only [gridQ]
          have hd1 : |(a : ℝ) / (M : ℝ) - ((a + da : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
            rw [Nat.cast_add, show (a : ℝ) / (M : ℝ) - ((a : ℝ) + (da : ℝ)) / (M : ℝ) =
              -((da : ℝ) / (M : ℝ)) by ring, abs_neg,
              abs_of_nonneg (div_nonneg (Nat.cast_nonneg da) (le_of_lt hM_real))]
            exact div_le_div_of_nonneg_right hda_r (le_of_lt hM_real)
          have hd2 : |(b : ℝ) / (M : ℝ) - ((b + db : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
            rw [Nat.cast_add, show (b : ℝ) / (M : ℝ) - ((b : ℝ) + (db : ℝ)) / (M : ℝ) =
              -((db : ℝ) / (M : ℝ)) by ring, abs_neg,
              abs_of_nonneg (div_nonneg (Nat.cast_nonneg db) (le_of_lt hM_real))]
            exact div_le_div_of_nonneg_right hdb_r (le_of_lt hM_real)
          exact lt_of_le_of_lt (max_le hd1 hd2) hStepM
        have hClose : dist (H (gridQ a b)) (H (gridQ (a + da) (b + db))) < 1 / (2 * (S.n : ℝ)) :=
          hUC_η (gridQ a b) hq00 (gridQ (a + da) (b + db)) hq' hDist
        let v_c := V (a + da) (b + db)
        have hCoordClose : |H (gridQ a b) v_c - H (gridQ (a + da) (b + db)) v_c| <
            1 / (2 * (S.n : ℝ)) := by
          rw [← Real.dist_eq]
          exact lt_of_le_of_lt (dist_le_pi_dist _ _ v_c) hClose
        have hHeavy_c := hV_heavy (a + da) (b + db) (by omega) (by omega)
        have hHalfPos : 0 < 1 / (2 * (S.n : ℝ)) := by positivity
        have hDiff_lo := (abs_lt.mp hCoordClose).1
        have hPos_00 : 0 < H (gridQ a b) v_c := by
          have : 1 / (S.n : ℝ) - 1 / (2 * (S.n : ℝ)) = 1 / (2 * (S.n : ℝ)) := by
            field_simp [hSn_ne]; ring
          linarith
        by_contra hnf
        have h0 := hw_supp v_c hnf
        linarith
      have hc00 : V a b ∈ pbtcTriFinset f := by simpa using hCornerIn 0 0 (by omega) (by omega)
      have hc10 : V (a + 1) b ∈ pbtcTriFinset f := by simpa using hCornerIn 1 0 (by omega) (by omega)
      have hc01 : V a (b + 1) ∈ pbtcTriFinset f := by simpa using hCornerIn 0 1 (by omega) (by omega)
      have hc11 : V (a + 1) (b + 1) ∈ pbtcTriFinset f := hCornerIn 1 1 le_rfl le_rfl
      have hT1 := hTri f hf_mem (V a b) hc00 (V a (b + 1)) hc01 (V (a + 1) (b + 1)) hc11
      have hT2 := hTri f hf_mem (V a b) hc00 (V (a + 1) (b + 1)) hc11 (V (a + 1) b) hc10
      rw [hSymm (V (a + 1) (b + 1)) (V a b)] at hT1
      rw [hSymm (V (a + 1) (b + 1)) (V (a + 1) b), hSymm (V (a + 1) b) (V a b)] at hT2
      exact hZ2_sq _ _ _ _ _ hT1 hT2
    let rowSum (a : ℕ) : ZMod 2 := ∑ b ∈ Finset.range M, ε (V a b) (V a (b + 1))
    have hRowStep : ∀ a : ℕ, a < M → rowSum a = rowSum (a + 1) := by
      intro a ha
      apply hZ2_eq
      dsimp only [rowSum]
      rw [← Finset.sum_add_distrib]
      have hCon : (∑ b ∈ Finset.range M,
          (ε (V a b) (V a (b + 1)) + ε (V (a + 1) b) (V (a + 1) (b + 1)))) =
          ∑ b ∈ Finset.range M,
            (ε (V a b) (V (a + 1) b) + ε (V a (b + 1)) (V (a + 1) (b + 1))) :=
        Finset.sum_congr rfl fun b hb => hSquareId a b ha (Finset.mem_range.mp hb)
      rw [hCon, hTelZ2 M (fun b => ε (V a b) (V (a + 1) b)), hV_per a, hV_per (a + 1)]
      exact hZ2_self _
    have hRowAll : ∀ a : ℕ, a ≤ M → rowSum 0 = rowSum a := by
      intro a ha
      induction a with
      | zero => rfl
      | succ k ih => exact (ih (by omega)).trans (hRowStep k (by omega))
    have hRow0_zero : rowSum 0 = 0 := by
      rw [hRowAll M le_rfl]
      dsimp only [rowSum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hV_top b, hV_top (b + 1), hDiag v_star]
    have hBlockSum : ∀ k : Fin L,
        (∑ r ∈ Finset.range K, ε (V 0 (k.val * K + r)) (V 0 (k.val * K + (r + 1)))) =
        ε (cyc[k.val]'k.isLt) (cyc[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
      intro k
      let u : Fin S.n := cyc[k.val]'k.isLt
      let v : Fin S.n := cyc[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)
      have hBotSeg : ∀ r : ℕ, r ≤ K →
          H (gridQ 0 (k.val * K + r)) = segMap k.val k.isLt (((k.val * K + r : ℕ) : ℝ) / (M : ℝ)) ∧
          0 < H (gridQ 0 (k.val * K + r)) (V 0 (k.val * K + r)) := by
        intro r hr
        have hb_le : k.val * K + r ≤ M := by
          calc k.val * K + r ≤ k.val * K + K := Nat.add_le_add_left hr _
            _ = (k.val + 1) * K := by ring
            _ ≤ L * K := Nat.mul_le_mul_right K (by omega)
        let t_b : ℝ := ((k.val * K + r : ℕ) : ℝ) / (M : ℝ)
        have ht_Icc : t_b ∈ Set.Icc (0 : ℝ) 1 := (hGrid_mem 0 (k.val * K + r) (by omega) hb_le).2
        have hH0 : H (gridQ 0 (k.val * K + r)) = polyCycleLoop cyc t_b := by
          dsimp only [gridQ, t_b]
          rw [Nat.cast_zero, zero_div]
          exact (hEndH t_b ht_Icc).1
        have ht_seg : t_b ∈ Set.Icc ((k.val : ℝ) / (L : ℝ)) (((k.val : ℝ) + 1) / (L : ℝ)) := by
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hr_le : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hr
          have hM_eq : (M : ℝ) = (L : ℝ) * (K : ℝ) := by dsimp [M]; push_cast; rfl
          have hb_cast : ((k.val * K + r : ℕ) : ℝ) = (k.val : ℝ) * (K : ℝ) + (r : ℝ) := by
            push_cast; rfl
          refine ⟨(div_le_div_iff₀ hL_real hM_real).mpr ?_, (div_le_div_iff₀ hM_real hL_real).mpr ?_⟩
          · rw [hM_eq, hb_cast]; nlinarith
          · rw [hM_eq, hb_cast]; nlinarith
        rw [hH0, hSegEq k.val k.isLt t_b ht_seg]
        refine ⟨rfl, ?_⟩
        have hge := hV_heavy 0 (k.val * K + r) (by omega) hb_le
        rw [hH0, hSegEq k.val k.isLt t_b ht_seg] at hge
        exact lt_of_lt_of_le (by positivity) hge
      have hInPair : ∀ r : ℕ, r ≤ K → V 0 (k.val * K + r) = u ∨ V 0 (k.val * K + r) = v := by
        intro r hr
        obtain ⟨hEq, hPos⟩ := hBotSeg r hr
        rw [hEq] at hPos
        dsimp only [segMap] at hPos
        by_contra hNeither
        have hnu : V 0 (k.val * K + r) ≠ u := fun h => hNeither (Or.inl h)
        have hnv : V 0 (k.val * K + r) ≠ v := fun h => hNeither (Or.inr h)
        dsimp only [u, v] at hnu hnv
        simp only [hnu, hnv, ↓reduceIte, add_zero] at hPos
        linarith
      have hStartU : V 0 (k.val * K + 0) = u := by
        obtain ⟨hEq, hPos⟩ := hBotSeg 0 (by omega)
        rw [hEq] at hPos
        dsimp only [segMap] at hPos
        have hα0 : (L : ℝ) * (((k.val * K + 0 : ℕ) : ℝ) / (M : ℝ)) - (k.val : ℝ) = 0 := by
          have hM_eq : (M : ℝ) = (L : ℝ) * (K : ℝ) := by dsimp [M]; push_cast; rfl
          rw [Nat.add_zero, Nat.cast_mul, hM_eq]
          field_simp [hL_ne_r, ne_of_gt hK_real]
          ring
        rw [hα0, sub_zero] at hPos
        by_contra hnu
        dsimp only [u] at hnu
        simp only [hnu, ↓reduceIte, zero_add, ite_self] at hPos
        linarith
      have hEndV : V 0 (k.val * K + K) = v := by
        obtain ⟨hEq, hPos⟩ := hBotSeg K le_rfl
        rw [hEq] at hPos
        dsimp only [segMap] at hPos
        have hα1 : (L : ℝ) * (((k.val * K + K : ℕ) : ℝ) / (M : ℝ)) - (k.val : ℝ) = 1 := by
          have hM_eq : (M : ℝ) = (L : ℝ) * (K : ℝ) := by dsimp [M]; push_cast; rfl
          rw [Nat.cast_add, Nat.cast_mul, hM_eq]
          field_simp [hL_ne_r, ne_of_gt hK_real]
          ring
        rw [hα1, sub_self] at hPos
        by_contra hnv
        dsimp only [v] at hnv
        simp only [hnv, ↓reduceIte, ite_self, add_zero] at hPos
        linarith
      let ψ : Fin S.n → ZMod 2 := fun x => if x = v then ε u v else 0
      have hPot : ∀ x y : Fin S.n, (x = u ∨ x = v) → (y = u ∨ y = v) → ε x y = ψ x + ψ y := by
        intro x y hx hy
        by_cases huv : u = v
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [ψ, huv, hDiag, hZ2_self]
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · simp [ψ, huv, hDiag]
          · simp [ψ, huv]
          · simp [ψ, huv, hSymm v u]
          · simp [ψ, hDiag, hZ2_self]
      have hRew : (∑ r ∈ Finset.range K, ε (V 0 (k.val * K + r)) (V 0 (k.val * K + (r + 1)))) =
          ∑ r ∈ Finset.range K, (ψ (V 0 (k.val * K + r)) + ψ (V 0 (k.val * K + (r + 1)))) :=
        Finset.sum_congr rfl fun r hr =>
          hPot _ _ (hInPair r (by have := Finset.mem_range.mp hr; omega))
                   (hInPair (r + 1) (by have := Finset.mem_range.mp hr; omega))
      rw [hRew, hTelZ2 K (fun r => ψ (V 0 (k.val * K + r))), hStartU, hEndV,
        ← hPot u v (Or.inl rfl) (Or.inr rfl)]
    have hRangeMul : ∀ (m : ℕ) (g : ℕ → ZMod 2),
        (∑ b ∈ Finset.range (m * K), g b) =
        ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range K, g (k * K + r) := by
      intro m g
      induction m with
      | zero => simp
      | succ d ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih,
          Finset.sum_range_succ (fun k => ∑ r ∈ Finset.range K, g (k * K + r)) d]
    have hRow0_one : rowSum 0 = 1 := by
      dsimp only [rowSum, M]
      rw [hRangeMul L (fun b => ε (V 0 b) (V 0 (b + 1))), ← Fin.sum_univ_eq_sum_range]
      have hCon : (∑ k : Fin L, ∑ r ∈ Finset.range K,
          ε (V 0 (k.val * K + r)) (V 0 (k.val * K + r + 1))) =
          ∑ k : Fin L, ε (cyc[k.val]'k.isLt) (cyc[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simpa only [Nat.add_assoc] using hBlockSum k
      rw [hCon]
      exact hCyc_hol
    rw [hRow0_zero] at hRow0_one
    exact zero_ne_one hRow0_one

  refine ⟨?_, ?_⟩
  · intro S hClosed hPre
    let F_set : Finset (Finset (Fin S.n)) := (S.tris.map pbtcTriFinset).toFinset
    obtain ⟨hN3, hF_ne, hF_card, hCard3, hEdgeIff, hEdgeMult2, hPrimal, hDual⟩ :=
      hS1 S hClosed hPre
    have hLe := (hS2_S3 S.n S.edgeSet F_set hN3 hF_ne hCard3 hEdgeIff hEdgeMult2 hPrimal hDual).1
    dsimp only [pecsSurfEuler]
    rw [← hF_card]
    exact hLe
  · intro S hClosed hPre hEulerLt
    let F_set : Finset (Finset (Fin S.n)) := (S.tris.map pbtcTriFinset).toFinset
    obtain ⟨hN3, hF_ne, hF_card, hCard3, hEdgeIff, hEdgeMult2, hPrimal, hDual⟩ :=
      hS1 S hClosed hPre
    have hLt' : (S.n : ℤ) - (S.edgeSet.card : ℤ) + (F_set.card : ℤ) < 2 := by
      dsimp only [pecsSurfEuler] at hEulerLt
      rwa [hF_card]
    obtain ⟨ε, cyc, hDiag, hSymm, hTri, hCyc_ne, hCyc_edges, hCyc_hol⟩ :=
      (hS2_S3 S.n S.edgeSet F_set hN3 hF_ne hCard3 hEdgeIff hEdgeMult2 hPrimal hDual).2 hLt'
    have hTriS : ∀ f ∈ S.tris, ∀ u ∈ pbtcTriFinset f, ∀ v ∈ pbtcTriFinset f, ∀ w ∈ pbtcTriFinset f,
        ε u v + ε v w + ε w u = 0 := by
      intro f hf
      exact hTri (pbtcTriFinset f) (List.mem_toFinset.mpr (List.mem_map_of_mem hf))
    have hStepS : ∀ k : Fin cyc.length, ∃ f ∈ S.tris,
        cyc[k.val]'k.isLt ∈ pbtcTriFinset f ∧
        cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ pbtcTriFinset f := by
      intro k
      obtain ⟨_, c, hc, hsub⟩ := (hEdgeIff _).mp (hCyc_edges k)
      rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨f, hf, rfl⟩
      exact ⟨f, hf, hsub (by simp), hsub (by simp)⟩
    exact ⟨polyCycleLoop cyc, hS4 S ε cyc hN3 hDiag hSymm hTriS hCyc_ne hStepS hCyc_hol⟩

