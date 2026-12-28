import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07
import Submission.ConwayDiagram.SharedPL.Part35
import Submission.ConwayDiagram.SharedPL.Part36
import Submission.ConwayDiagram.OneHandle.Part07
import Submission.ConwayDiagram.OneHandle.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem arr_first_derived_core_surf_full_and_chi (planes_core : List (R3 × ℝ)) (R_box : ℝ)
    (W_core F_core : Set R3) (Φ_step : R3 → R3) (ℓ₂ : ℝ)
    (K_core : List AnnTri3)
    (chambers_W chambers_out : Finset (ArrSign planes_core.length))
    (hGrid : HasCubeGridPlanes planes_core R_box 1)
    (hPoset : ArrPosetDiamondAndCarrierSpec planes_core R_box 1)
    (hEuler : ArrPolytopeAndCentralEulerSpec planes_core R_box)
    (hSplit : ArrManifoldChamberSplitSpec W_core planes_core R_box chambers_W chambers_out)
    (hOri_Kc : IsOrientedTriSurf2 K_core)
    (hNe_Kc : K_core ≠ [])
    (hF_eq : F_core = annSurfCarrier K_core)
    (hF_sub : F_core ⊆ W_core)
    (hF_bdry : ∀ z ∈ F_core, z ∈ W_core \ interior W_core ↔ |Φ_step z 0| = ℓ₂)
    (hKc_bdry_le : ∀ z ∈ annBdryCarrier K_core, |Φ_step z 0| = ℓ₂)
    (hKc_bdry_ge : ∀ z ∈ F_core, |Φ_step z 0| = ℓ₂ → z ∈ annBdryCarrier K_core)
    (hRk2_int : ∀ τ₂ ∈ arrRealizable planes_core R_box,
      arrRank planes_core τ₂ = 2 → arrClosedFace planes_core R_box τ₂ ⊆ F_core →
      |Φ_step (arrBary planes_core R_box τ₂) 0| < ℓ₂)
    (hTriPlanes : ∀ Δ ∈ K_core,
      let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      let e₁ := -crossR3 n (Δ.2.1 - Δ.1)
      let e₂ := -crossR3 n (Δ.2.2 - Δ.2.1)
      let e₃ := -crossR3 n (Δ.1 - Δ.2.2)
      (n, inner ℝ n Δ.1) ∈ planes_core ∧
      (e₁, inner ℝ e₁ Δ.1) ∈ planes_core ∧
      (e₂, inner ℝ e₂ Δ.2.1) ∈ planes_core ∧
      (e₃, inner ℝ e₃ Δ.2.2) ∈ planes_core) :
    let K₀ := arrBuildCombMan3 planes_core R_box chambers_W
    let V_S₀ : Finset (Fin K₀.n) :=
      Finset.univ.filter (fun v => @decide (K₀.pos v ∈ F_core) (Classical.propDecidable _))
    ∃ S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n),
      (∀ s ∈ combManSimps K₀,
        (∃ f_b ∈ K₀.oldBdry, s ⊆ f_b) ↔ ∀ v ∈ s, K₀.pos v ∈ W_core \ interior W_core) ∧
      (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) ∧
      (∀ v ∈ V_S₀, K₀.pos v ∈ W_core \ interior W_core ↔ |Φ_step (K₀.pos v) 0| = ℓ₂) ∧
      (∀ u w : Fin K₀.n,
        arrSignLe (arrVertOf planes_core R_box chambers_W u)
                  (arrVertOf planes_core R_box chambers_W w) →
        w ∈ V_S₀ → u ∈ V_S₀) ∧
      (∀ s ∈ combManSimps K₀, s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core) ∧
      IsOrientedTriSurf2 (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) ∧
      annSurfCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) = F_core ∧
      annBdryCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) =
        annBdryCarrier K_core ∧
      annNegTwoChi (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) =
        annNegTwoChi K_core ∧
      (∀ τ ∈ S₀, (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀) ∧
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) :=
by
  intro K₀ V_S₀
  have hBdryEq : K₀.geomMap '' K₀.bdryCarrier = W_core \ interior W_core :=
    (graded_poset_combman3_links_and_bdry simplicial_2complex_f2_euler_le_one
      W_core planes_core R_box 1 chambers_W chambers_out hGrid hPoset hEuler hSplit).2.1
  have hTriBasisAndCoplanar :
      (∀ (a b c : R3), ¬ Collinear ℝ ({a, b, c} : Set R3) →
        let n := crossR3 (b - a) (c - a)
        let e₁ := -crossR3 n (b - a)
        let e₂ := -crossR3 n (c - b)
        let e₃ := -crossR3 n (a - c)
        0 < inner ℝ n n ∧ n ≠ 0 ∧ e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 ∧
        inner ℝ n e₁ = 0 ∧ inner ℝ n e₂ = 0 ∧ inner ℝ n e₃ = 0 ∧
        e₁ + e₂ + e₃ = 0 ∧
        (∀ y : R3,
          let α := -inner ℝ e₃ (y - a) / inner ℝ n n
          let β := -inner ℝ e₁ (y - a) / inner ℝ n n
          let γ := inner ℝ n (y - a) / inner ℝ n n
          y - a = α • (b - a) + β • (c - a) + γ • n ∧
          (y ∈ annTriSet (a, b, c) ↔
            inner ℝ n y = inner ℝ n a ∧
            inner ℝ e₁ y ≤ inner ℝ e₁ a ∧
            inner ℝ e₂ y ≤ inner ℝ e₂ b ∧
            inner ℝ e₃ y ≤ inner ℝ e₃ c)) ∧
        (∀ y ∈ annTriSet (a, b, c),
          (y ∈ segment ℝ a b ↔ inner ℝ e₁ y = inner ℝ e₁ a) ∧
          (y ∈ segment ℝ b c ↔ inner ℝ e₂ y = inner ℝ e₂ b) ∧
          (y ∈ segment ℝ c a ↔ inner ℝ e₃ y = inner ℝ e₃ c))) ∧
      (∀ (A B Q₁ Q₂ N : R3),
        inner ℝ N (B - A) = 0 → inner ℝ N (Q₁ - A) = 0 → inner ℝ N (Q₂ - A) = 0 →
        inner ℝ N (crossR3 (B - A) (Q₁ - A)) ≠ 0 →
        inner ℝ N (crossR3 (B - A) (Q₂ - A)) ≠ 0 →
        annTriSet (A, B, Q₁) ∩ annTriSet (A, B, Q₂) ⊆ segment ℝ A B →
        inner ℝ N (crossR3 (B - A) (Q₁ - A)) *
          inner ℝ N (crossR3 (B - A) (Q₂ - A)) < 0) := by
    clear V_S₀ hBdryEq K₀ hGrid hPoset hEuler hSplit hOri_Kc hNe_Kc hF_eq hF_sub
      hF_bdry hKc_bdry_le hKc_bdry_ge hRk2_int hTriPlanes
    have hInner : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      intro x y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    have hSelfNonneg : ∀ x : R3, 0 ≤ inner ℝ x x := by
      intro x; rw [hInner]; nlinarith
    have hSelfPos : ∀ x : R3, x ≠ 0 → 0 < inner ℝ x x := by
      intro x hx
      rcases lt_or_eq_of_le (hSelfNonneg x) with hpos | hzero
      · exact hpos
      · exfalso
        apply hx
        rw [hInner] at hzero
        have h0 : x 0 = 0 := by nlinarith
        have h1 : x 1 = 0 := by nlinarith
        have h2 : x 2 = 0 := by nlinarith
        ext i; fin_cases i
        · exact h0
        · exact h1
        · exact h2
    have hCombMem : ∀ (x₀ x₁ x₂ : R3) (w₀ w₁ w₂ : ℝ),
        0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₀ • x₀ + w₁ • x₁ + w₂ • x₂ ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) := by
      intro x₀ x₁ x₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
      let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
      let z : Fin 3 → R3 := ![x₀, x₁, x₂]
      have hmem := (convex_convexHull ℝ ({x₀, x₁, x₂} : Set R3)).sum_mem
        (t := Finset.univ) (w := w) (z := z)
        (fun i _ => by fin_cases i <;> assumption)
        (by rw [Fin.sum_univ_three]; exact hsum)
        (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [z]))
      rw [Fin.sum_univ_three] at hmem
      exact hmem
    constructor
    · intro a b c hNonCol
      dsimp only
      set u := b - a
      set v := c - a
      set n := crossR3 u v
      set e₁ := -crossR3 n (b - a)
      set e₂ := -crossR3 n (c - b)
      set e₃ := -crossR3 n (a - c)
      have hLagrange : ∀ x y : R3,
          inner ℝ (crossR3 x y) (crossR3 x y) + (inner ℝ x y) ^ 2 =
            inner ℝ x x * inner ℝ y y := by
        intro x y
        simp only [crossR3, BraidClosure.mkR3, hInner]
        norm_num
        ring
      have hn_pos : 0 < inner ℝ n n := by
        rcases lt_or_eq_of_le (hSelfNonneg n) with hpos | hzero
        · exact hpos
        · exfalso
          apply hNonCol
          by_cases hu0 : u = 0
          · have hba : b = a := sub_eq_zero.mp hu0
            rw [hba, show ({a, a, c} : Set R3) = {a, c} by ext; simp [or_assoc]]
            exact collinear_pair ℝ a c
          · have hu_pos : 0 < inner ℝ u u := hSelfPos u hu0
            let w := inner ℝ u u • v - inner ℝ u v • u
            have hw_sq : inner ℝ w w = 0 := by
              have hL := hLagrange u v
              have hnn : inner ℝ n n = 0 := hzero.symm
              have hexp : inner ℝ w w =
                  inner ℝ u u * (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) := by
                change inner ℝ (inner ℝ u u • v - inner ℝ u v • u)
                  (inner ℝ u u • v - inner ℝ u v • u) = _
                simp only [hInner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              have hdiff0 : inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2 = 0 := by linarith
              rw [hexp, hdiff0, mul_zero]
            have hw0 : w = 0 := by
              by_contra hne
              linarith [hSelfPos w hne]
            let t := inner ℝ u v / inner ℝ u u
            have hv_eq : c - a = t • u := by
              have h1 : inner ℝ u u • v = inner ℝ u v • u := sub_eq_zero.mp hw0
              have h2 := congrArg ((inner ℝ u u)⁻¹ • ·) h1
              rw [inv_smul_smul₀ (ne_of_gt hu_pos), smul_smul] at h2
              simpa only [t, div_eq_inv_mul, mul_comm (inner ℝ u u)⁻¹, v] using h2
            rw [collinear_iff_of_mem (Set.mem_insert a _)]
            refine ⟨u, ?_⟩
            rintro p (hp | hp | hp)
            · rw [hp]; exact ⟨0, by simp⟩
            · rw [hp]; exact ⟨1, by simp [u]⟩
            · rw [hp]; refine ⟨t, ?_⟩
              rw [vadd_eq_add, ← hv_eq, sub_add_cancel]
      have hn_ne : n ≠ 0 := fun h => by rw [h, inner_zero_left] at hn_pos; linarith
      have hn_ne_val : inner ℝ n n ≠ 0 := ne_of_gt hn_pos
      have hba_ne : b - a ≠ 0 := by
        intro h; apply hNonCol
        rw [sub_eq_zero.mp h, show ({a, a, c} : Set R3) = {a, c} by ext; simp]
        exact collinear_pair ℝ a c
      have hcb_ne : c - b ≠ 0 := by
        intro h; apply hNonCol
        rw [sub_eq_zero.mp h, show ({a, b, b} : Set R3) = {a, b} by ext; simp [or_assoc]]
        exact collinear_pair ℝ a b
      have hac_ne : a - c ≠ 0 := by
        intro h; apply hNonCol
        rw [sub_eq_zero.mp h, show ({c, b, c} : Set R3) = {c, b} by ext; simp [or_comm, or_left_comm]]
        exact collinear_pair ℝ c b
      have hne1 : inner ℝ n e₁ = 0 := by
        dsimp [e₁, n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply]; norm_num; ring
      have hne2 : inner ℝ n e₂ = 0 := by
        dsimp [e₂, n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply, PiLp.sub_apply]; norm_num; ring
      have hne3 : inner ℝ n e₃ = 0 := by
        dsimp [e₃, n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply, PiLp.sub_apply]; norm_num; ring
      have he_sum : e₁ + e₂ + e₃ = 0 := by
        ext i; fin_cases i <;>
          (dsimp [e₁, e₂, e₃, crossR3, BraidClosure.mkR3]; norm_num; ring)
      have he1_ne : e₁ ≠ 0 := by
        intro h0
        have hsq : inner ℝ e₁ e₁ = inner ℝ n n * inner ℝ (b - a) (b - a) := by
          have hnu : inner ℝ n (b - a) = 0 := by
            dsimp [n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner]; norm_num; ring
          have hL := hLagrange n (b - a)
          have hneg : inner ℝ e₁ e₁ = inner ℝ (crossR3 n (b - a)) (crossR3 n (b - a)) := by
            dsimp [e₁]; rw [inner_neg_left, inner_neg_right, neg_neg]
          nlinarith
        rw [h0, inner_zero_left] at hsq
        nlinarith [hSelfPos (b - a) hba_ne]
      have he2_ne : e₂ ≠ 0 := by
        intro h0
        have hsq : inner ℝ e₂ e₂ = inner ℝ n n * inner ℝ (c - b) (c - b) := by
          have hncb : inner ℝ n (c - b) = 0 := by
            dsimp [n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.sub_apply]; norm_num; ring
          have hL := hLagrange n (c - b)
          have hneg : inner ℝ e₂ e₂ = inner ℝ (crossR3 n (c - b)) (crossR3 n (c - b)) := by
            dsimp [e₂]; rw [inner_neg_left, inner_neg_right, neg_neg]
          nlinarith
        rw [h0, inner_zero_left] at hsq
        nlinarith [hSelfPos (c - b) hcb_ne]
      have he3_ne : e₃ ≠ 0 := by
        intro h0
        have hsq : inner ℝ e₃ e₃ = inner ℝ n n * inner ℝ (a - c) (a - c) := by
          have hnac : inner ℝ n (a - c) = 0 := by
            dsimp [n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.sub_apply]; norm_num; ring
          have hL := hLagrange n (a - c)
          have hneg : inner ℝ e₃ e₃ = inner ℝ (crossR3 n (a - c)) (crossR3 n (a - c)) := by
            dsimp [e₃]; rw [inner_neg_left, inner_neg_right, neg_neg]
          nlinarith
        rw [h0, inner_zero_left] at hsq
        nlinarith [hSelfPos (a - c) hac_ne]
      have hDualRaw : ∀ w : R3,
          inner ℝ n n • w =
            (-inner ℝ e₃ w) • u + (-inner ℝ e₁ w) • v + (inner ℝ n w) • n := by
        intro w
        ext i; fin_cases i <;>
          (dsimp [e₁, e₃, n, u, v, crossR3, BraidClosure.mkR3];
           simp only [hInner, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul];
           norm_num; ring)
      have hDual : ∀ y : R3,
          let α := -inner ℝ e₃ (y - a) / inner ℝ n n
          let β := -inner ℝ e₁ (y - a) / inner ℝ n n
          let γ := inner ℝ n (y - a) / inner ℝ n n
          y - a = α • (b - a) + β • (c - a) + γ • n := by
        intro y α β γ
        have hraw := congrArg ((inner ℝ n n)⁻¹ • ·) (hDualRaw (y - a))
        rw [inv_smul_smul₀ hn_ne_val, smul_add, smul_add, smul_smul, smul_smul, smul_smul] at hraw
        dsimp [α, β, γ]
        simpa only [div_eq_mul_inv, mul_comm (inner ℝ n n)⁻¹, u, v] using hraw
      have he1_ab : inner ℝ e₁ b = inner ℝ e₁ a := by
        have h : inner ℝ e₁ (b - a) = 0 := by
          dsimp [e₁, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply, PiLp.sub_apply]; norm_num; ring
        rw [inner_sub_right] at h; linarith
      have he2_cb : inner ℝ e₂ c = inner ℝ e₂ b := by
        have h : inner ℝ e₂ (c - b) = 0 := by
          dsimp [e₂, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply, PiLp.sub_apply]; norm_num; ring
        rw [inner_sub_right] at h; linarith
      have he3_ac : inner ℝ e₃ a = inner ℝ e₃ c := by
        have h : inner ℝ e₃ (a - c) = 0 := by
          dsimp [e₃, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply, PiLp.sub_apply]; norm_num; ring
        rw [inner_sub_right] at h; linarith
      have hn_ba : inner ℝ n b = inner ℝ n a := by
        have h : inner ℝ n (b - a) = 0 := by
          dsimp [n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.sub_apply]; norm_num; ring
        rw [inner_sub_right] at h; linarith
      have hn_ca : inner ℝ n c = inner ℝ n a := by
        have h : inner ℝ n (c - a) = 0 := by
          dsimp [n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.sub_apply]; norm_num; ring
        rw [inner_sub_right] at h; linarith
      have he1_c : inner ℝ e₁ (c - a) = -inner ℝ n n := by
        dsimp [e₁, n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply, PiLp.sub_apply]; norm_num; ring
      have he2_a : inner ℝ e₂ (a - b) = -inner ℝ n n := by
        dsimp [e₂, n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply, PiLp.sub_apply]; norm_num; ring
      have he3_b : inner ℝ e₃ (b - c) = -inner ℝ n n := by
        dsimp [e₃, n, u, v, crossR3, BraidClosure.mkR3]; simp only [hInner, PiLp.neg_apply, PiLp.sub_apply]; norm_num; ring
      have he2_id : ∀ y : R3,
          inner ℝ e₂ y - inner ℝ e₂ b =
            -inner ℝ e₃ (y - a) - inner ℝ e₁ (y - a) - inner ℝ n n := by
        intro y
        have hsum0 : inner ℝ (e₁ + e₂ + e₃) (y - a) = 0 := by rw [he_sum, inner_zero_left]
        rw [inner_add_left, inner_add_left] at hsum0
        have hab : inner ℝ e₂ (a - b) = inner ℝ e₂ a - inner ℝ e₂ b := inner_sub_right _ _ _
        have hya : inner ℝ e₂ (y - a) = inner ℝ e₂ y - inner ℝ e₂ a := inner_sub_right _ _ _
        linarith
      let HSet : Set R3 := {y : R3 |
        inner ℝ n y = inner ℝ n a ∧
        inner ℝ e₁ y ≤ inner ℝ e₁ a ∧
        inner ℝ e₂ y ≤ inner ℝ e₂ b ∧
        inner ℝ e₃ y ≤ inner ℝ e₃ c}
      have hConvH : Convex ℝ HSet := by
        intro x hx z hz s t hs ht hst
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [inner_add_right, inner_smul_right, inner_smul_right, hx.1, hz.1]
          calc s * inner ℝ n a + t * inner ℝ n a = (s + t) * inner ℝ n a := by ring
            _ = inner ℝ n a := by rw [hst, one_mul]
        · rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc s * inner ℝ e₁ x + t * inner ℝ e₁ z
              ≤ s * inner ℝ e₁ a + t * inner ℝ e₁ a :=
                add_le_add (mul_le_mul_of_nonneg_left hx.2.1 hs) (mul_le_mul_of_nonneg_left hz.2.1 ht)
            _ = (s + t) * inner ℝ e₁ a := by ring
            _ = inner ℝ e₁ a := by rw [hst, one_mul]
        · rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc s * inner ℝ e₂ x + t * inner ℝ e₂ z
              ≤ s * inner ℝ e₂ b + t * inner ℝ e₂ b :=
                add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 hs) (mul_le_mul_of_nonneg_left hz.2.2.1 ht)
            _ = (s + t) * inner ℝ e₂ b := by ring
            _ = inner ℝ e₂ b := by rw [hst, one_mul]
        · rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc s * inner ℝ e₃ x + t * inner ℝ e₃ z
              ≤ s * inner ℝ e₃ c + t * inner ℝ e₃ c :=
                add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 hs) (mul_le_mul_of_nonneg_left hz.2.2.2 ht)
            _ = (s + t) * inner ℝ e₃ c := by ring
            _ = inner ℝ e₃ c := by rw [hst, one_mul]
      have hSubH : annTriSet (a, b, c) ⊆ HSet := by
        dsimp [annTriSet]
        refine convexHull_min ?_ hConvH
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with hy | hy | hy
        · rw [hy]
          have hdiff : inner ℝ e₂ a - inner ℝ e₂ b = -inner ℝ n n := by
            rw [← inner_sub_right (𝕜 := ℝ) e₂ a b]; exact he2_a
          exact ⟨rfl, le_rfl, by linarith, by linarith [he3_ac]⟩
        · rw [hy]
          have hdiff : inner ℝ e₃ b - inner ℝ e₃ c = -inner ℝ n n := by
            rw [← inner_sub_right (𝕜 := ℝ) e₃ b c]; exact he3_b
          exact ⟨hn_ba, by linarith [he1_ab], le_rfl, by linarith⟩
        · rw [hy]
          have hdiff : inner ℝ e₁ c - inner ℝ e₁ a = -inner ℝ n n := by
            rw [← inner_sub_right (𝕜 := ℝ) e₁ c a]; exact he1_c
          exact ⟨hn_ca, by linarith, by linarith [he2_cb], le_rfl⟩
      have hIffTri : ∀ y : R3, y ∈ annTriSet (a, b, c) ↔ y ∈ HSet := by
        intro y
        constructor
        · exact fun hy => hSubH hy
        · rintro ⟨hny, he1y, he2y, he3y⟩
          let α := -inner ℝ e₃ (y - a) / inner ℝ n n
          let β := -inner ℝ e₁ (y - a) / inner ℝ n n
          let γ := inner ℝ n (y - a) / inner ℝ n n
          have hy_eq : y - a = α • (b - a) + β • (c - a) + γ • n := hDual y
          have hγ0 : γ = 0 := by
            dsimp [γ]; rw [inner_sub_right, hny, sub_self, zero_div]
          have hα0 : 0 ≤ α := by
            dsimp [α]; apply div_nonneg _ (le_of_lt hn_pos)
            rw [inner_sub_right, he3_ac]; linarith
          have hβ0 : 0 ≤ β := by
            dsimp [β]; apply div_nonneg _ (le_of_lt hn_pos)
            rw [inner_sub_right]; linarith
          have hαβ1 : 0 ≤ 1 - α - β := by
            have hnum : -inner ℝ e₃ (y - a) - inner ℝ e₁ (y - a) ≤ inner ℝ n n := by
              linarith [he2_id y]
            have hq : α + β ≤ 1 := by
              dsimp [α, β]
              rw [← add_div]
              exact (div_le_one hn_pos).mpr (by linarith)
            linarith
          have hy_comb : y = (1 - α - β) • a + α • b + β • c := by
            have h1 : y = a + (y - a) := (add_sub_cancel a y).symm
            rw [h1, hy_eq, hγ0, zero_smul, add_zero]
            module
          rw [hy_comb]
          exact hCombMem a b c (1 - α - β) α β hαβ1 hα0 hβ0 (by ring)
      refine ⟨hn_pos, hn_ne, he1_ne, he2_ne, he3_ne, hne1, hne2, hne3, he_sum,
        fun y => ⟨hDual y, hIffTri y⟩, ?_⟩
      intro y hy_tri
      obtain ⟨hny, he1y, he2y, he3y⟩ := (hIffTri y).mp hy_tri
      let α := -inner ℝ e₃ (y - a) / inner ℝ n n
      let β := -inner ℝ e₁ (y - a) / inner ℝ n n
      let γ := inner ℝ n (y - a) / inner ℝ n n
      have hy_eq2 : y - a = α • (b - a) + β • (c - a) + γ • n := hDual y
      have hy_comb : y = (1 - α - β) • a + α • b + β • c := by
        have hγ0 : γ = 0 := by
          dsimp [γ]; rw [inner_sub_right, hny, sub_self, zero_div]
        have h1 : y = a + (y - a) := (add_sub_cancel a y).symm
        rw [h1, hy_eq2, hγ0, zero_smul, add_zero]
        module
      have hα0 : 0 ≤ α := div_nonneg (by rw [inner_sub_right, he3_ac]; linarith) (le_of_lt hn_pos)
      have hβ0 : 0 ≤ β := div_nonneg (by rw [inner_sub_right]; linarith) (le_of_lt hn_pos)
      have hαβ_le : α + β ≤ 1 := by
        dsimp [α, β]; rw [← add_div]
        exact (div_le_one hn_pos).mpr (by linarith [he2_id y])
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hy_seg
          rw [segment_eq_image] at hy_seg
          rcases hy_seg with ⟨t, _, rfl⟩
          dsimp only
          rw [inner_add_right, inner_smul_right, inner_smul_right, he1_ab]; ring
        · intro heq1
          have hβ_zero : β = 0 := by
            dsimp [β]; rw [inner_sub_right, heq1, sub_self, neg_zero, zero_div]
          rw [segment_eq_image]
          refine ⟨α, ⟨hα0, by linarith⟩, ?_⟩
          dsimp only; rw [hy_comb, hβ_zero]; module
      · constructor
        · intro hy_seg
          rw [segment_eq_image] at hy_seg
          rcases hy_seg with ⟨t, _, rfl⟩
          dsimp only
          rw [inner_add_right, inner_smul_right, inner_smul_right, he2_cb]; ring
        · intro heq2
          have hsum1 : α + β = 1 := by
            have hnum : -inner ℝ e₃ (y - a) - inner ℝ e₁ (y - a) = inner ℝ n n := by
              linarith [he2_id y]
            dsimp [α, β]; rw [← add_div]
            have h2 : -inner ℝ e₃ (y - a) + -inner ℝ e₁ (y - a) = inner ℝ n n := by linarith
            rw [h2, div_self hn_ne_val]
          rw [segment_eq_image]
          refine ⟨β, ⟨hβ0, by linarith⟩, ?_⟩
          dsimp only
          have hα_eq : α = 1 - β := by linarith
          rw [hy_comb, hα_eq]; module
      · constructor
        · intro hy_seg
          rw [segment_eq_image] at hy_seg
          rcases hy_seg with ⟨t, _, rfl⟩
          dsimp only
          rw [inner_add_right, inner_smul_right, inner_smul_right, he3_ac]; ring
        · intro heq3
          have hα_zero : α = 0 := by
            dsimp [α]; rw [inner_sub_right, heq3, ← he3_ac, sub_self, neg_zero, zero_div]
          rw [segment_eq_image]
          refine ⟨1 - β, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp only; rw [hy_comb, hα_zero]; module
    · intro A B Q₁ Q₂ N hNB hNQ1 hNQ2 hD1_ne hD2_ne hSubSeg
      set d := B - A
      set w := crossR3 d N
      have hd_ne : d ≠ 0 := by
        intro hd0
        apply hD1_ne
        change inner ℝ N (crossR3 d (Q₁ - A)) = 0
        rw [hd0]
        have h0 : crossR3 0 (Q₁ - A) = 0 := by
          ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
        rw [h0, inner_zero_right]
      have hN_ne : N ≠ 0 := by
        intro hN0
        apply hD1_ne
        rw [hN0, inner_zero_left]
      have hd_pos : 0 < inner ℝ d d := hSelfPos d hd_ne
      have hN_pos : 0 < inner ℝ N N := hSelfPos N hN_ne
      have hw_sq : inner ℝ w w = inner ℝ d d * inner ℝ N N := by
        have hL : inner ℝ (crossR3 d N) (crossR3 d N) + (inner ℝ d N) ^ 2 =
            inner ℝ d d * inner ℝ N N := by
          simp only [crossR3, BraidClosure.mkR3, hInner]; norm_num; ring
        have hdN : inner ℝ d N = 0 := by rw [real_inner_comm]; exact hNB
        dsimp [w]; nlinarith
      have hw_pos : 0 < inner ℝ w w := by rw [hw_sq]; exact mul_pos hd_pos hN_pos
      have hd_ne_val : inner ℝ d d ≠ 0 := ne_of_gt hd_pos
      have hw_ne_val : inner ℝ w w ≠ 0 := ne_of_gt hw_pos
      have hdw_orth : inner ℝ d w = 0 := by
        dsimp [w, crossR3, BraidClosure.mkR3]; simp only [hInner]; norm_num; ring
      have hdN : inner ℝ d N = 0 := by rw [real_inner_comm]; exact hNB
      have hDecomp : ∀ v : R3, inner ℝ N v = 0 →
          v = (inner ℝ d v / inner ℝ d d) • d + (inner ℝ w v / inner ℝ w w) • w := by
        intro v hNv
        have hPoly : (inner ℝ d d * inner ℝ N N - (inner ℝ d N) ^ 2) • v =
            (inner ℝ N N * inner ℝ d v - inner ℝ d N * inner ℝ N v) • d +
            (inner ℝ d d * inner ℝ N v - inner ℝ d N * inner ℝ d v) • N +
            (inner ℝ w v) • w := by
          ext i; fin_cases i <;>
            (dsimp [w, crossR3, BraidClosure.mkR3];
             simp only [hInner, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul];
             norm_num; ring)
        rw [hdN, hNv] at hPoly
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
          zero_mul, sub_self, zero_smul, add_zero] at hPoly
        rw [← hw_sq] at hPoly
        have h1 := congrArg ((inner ℝ w w)⁻¹ • ·) hPoly
        rw [inv_smul_smul₀ hw_ne_val, smul_add, smul_smul, smul_smul] at h1
        have hcoeff : (inner ℝ w w)⁻¹ * (inner ℝ N N * inner ℝ d v) =
            inner ℝ d v / inner ℝ d d := by
          rw [hw_sq]; field_simp [hd_ne_val, ne_of_gt hN_pos]
        rw [hcoeff, ← div_eq_inv_mul] at h1
        exact h1
      let c₁ := inner ℝ d (Q₁ - A) / inner ℝ d d
      let s₁ := inner ℝ w (Q₁ - A) / inner ℝ w w
      let c₂ := inner ℝ d (Q₂ - A) / inner ℝ d d
      let s₂ := inner ℝ w (Q₂ - A) / inner ℝ w w
      have hQ1_eq : Q₁ - A = c₁ • d + s₁ • w := hDecomp (Q₁ - A) hNQ1
      have hQ2_eq : Q₂ - A = c₂ • d + s₂ • w := hDecomp (Q₂ - A) hNQ2
      have hCrossFormula : ∀ (c s : ℝ),
          inner ℝ N (crossR3 d (c • d + s • w)) = -s * inner ℝ w w := by
        intro c s
        have hPoly : inner ℝ N (crossR3 d (c • d + s • w)) =
            -s * (inner ℝ d d * inner ℝ N N - (inner ℝ d N) ^ 2) := by
          dsimp [w, crossR3, BraidClosure.mkR3]
          simp only [hInner, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          norm_num; ring
        rw [hPoly, hdN, zero_pow (by decide), sub_zero, ← hw_sq]
      have hD1_eq : inner ℝ N (crossR3 d (Q₁ - A)) = -s₁ * inner ℝ w w := by
        rw [hQ1_eq]; exact hCrossFormula c₁ s₁
      have hD2_eq : inner ℝ N (crossR3 d (Q₂ - A)) = -s₂ * inner ℝ w w := by
        rw [hQ2_eq]; exact hCrossFormula c₂ s₂
      have hs1_ne : s₁ ≠ 0 := by
        intro h0; apply hD1_ne; change inner ℝ N (crossR3 d (Q₁ - A)) = 0
        rw [hD1_eq, h0]; ring
      have hs2_ne : s₂ ≠ 0 := by
        intro h0; apply hD2_ne; change inner ℝ N (crossR3 d (Q₂ - A)) = 0
        rw [hD2_eq, h0]; ring
      by_contra hNotNeg
      push_neg at hNotNeg
      have hs_prod_pos : 0 < s₁ * s₂ := by
        have hprod : inner ℝ N (crossR3 d (Q₁ - A)) * inner ℝ N (crossR3 d (Q₂ - A)) =
            (s₁ * s₂) * (inner ℝ w w) ^ 2 := by
          rw [hD1_eq, hD2_eq]; ring
        have hne0 : inner ℝ N (crossR3 d (Q₁ - A)) * inner ℝ N (crossR3 d (Q₂ - A)) ≠ 0 :=
          mul_ne_zero hD1_ne hD2_ne
        have hpos_prod : 0 < inner ℝ N (crossR3 d (Q₁ - A)) * inner ℝ N (crossR3 d (Q₂ - A)) :=
          lt_of_le_of_ne hNotNeg hne0.symm
        rw [hprod] at hpos_prod
        exact pos_of_mul_pos_left hpos_prod (sq_nonneg _)
      let σ : ℝ := if 0 < s₁ then 1 else -1
      have hσ_s1 : σ * s₁ = |s₁| := by
        dsimp [σ]
        split_ifs with h1
        · rw [one_mul, abs_of_pos h1]
        · have hneg : s₁ < 0 := lt_of_le_of_ne (le_of_not_gt h1) hs1_ne
          rw [neg_one_mul, abs_of_neg hneg]
      have hσ_s2 : σ * s₂ = |s₂| := by
        dsimp [σ]
        split_ifs with h1
        · have h2 : 0 < s₂ := by nlinarith
          rw [one_mul, abs_of_pos h2]
        · have hneg1 : s₁ < 0 := lt_of_le_of_ne (le_of_not_gt h1) hs1_ne
          have hneg2 : s₂ < 0 := by nlinarith
          rw [neg_one_mul, abs_of_neg hneg2]
      have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
      have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
      let ε₁ := |s₁| / (4 * (|c₁| + 1))
      let ε₂ := |s₂| / (4 * (|c₂| + 1))
      let ε := min ε₁ ε₂
      have hε1_pos : 0 < ε₁ := div_pos (abs_pos.mpr hs1_ne) (by positivity)
      have hε2_pos : 0 < ε₂ := div_pos (abs_pos.mpr hs2_ne) (by positivity)
      have hε_pos : 0 < ε := lt_min hε1_pos hε2_pos
      let z := A + (1 / 2 : ℝ) • d + (ε * σ) • w
      have hInTri : ∀ (Q : R3) (c s : ℝ),
          Q - A = c • d + s • w → s ≠ 0 → σ * s = |s| →
          ε ≤ |s| / (4 * (|c| + 1)) →
          z ∈ annTriSet (A, B, Q) := by
        intro Q c s hQ_eq hs_ne hσs hε_le
        let t := (ε * σ) / s
        have habs_s_ne : |s| ≠ 0 := abs_ne_zero.mpr hs_ne
        have ht_eq : t = ε / |s| := by
          dsimp [t]
          rw [div_eq_div_iff hs_ne habs_s_ne, ← hσs]
          linear_combination ε * s * hσ_sq
        have habs_s_pos : 0 < |s| := abs_pos.mpr hs_ne
        have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos hε_pos habs_s_pos
        have ht_bound : t * (4 * (|c| + 1)) ≤ 1 := by
          rw [ht_eq, div_mul_eq_mul_div, div_le_one habs_s_pos]
          exact (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|c| + 1))).mp hε_le
        have ht_le_quarter : t ≤ 1 / 4 := by
          have h0 : 0 ≤ t * |c| := mul_nonneg (le_of_lt ht_pos) (abs_nonneg c)
          linarith
        have htc_abs : |t * c| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos ht_pos]
          nlinarith [abs_nonneg c]
        rcases abs_le.mp htc_abs with ⟨htc_lo, htc_hi⟩
        let u_b := (1 / 2 : ℝ) - t * c
        let u_a := 1 - u_b - t
        have hub_nn : 0 ≤ u_b := by dsimp [u_b]; linarith
        have hua_nn : 0 ≤ u_a := by dsimp [u_a, u_b]; linarith
        have hz_comb : z = u_a • A + u_b • B + t • Q := by
          have hB : B = A + d := by dsimp [d]; abel
          have hQ : Q = A + c • d + s • w := by
            calc Q = A + (Q - A) := (add_sub_cancel A Q).symm
              _ = A + c • d + s • w := by rw [hQ_eq, add_assoc]
          have hts : t * s = ε * σ := div_mul_cancel₀ (ε * σ) hs_ne
          dsimp only [z, u_a, u_b]
          rw [hB, hQ]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination -(w i) * hts
        rw [hz_comb]
        exact hCombMem A B Q u_a u_b t hua_nn hub_nn (le_of_lt ht_pos) (by dsimp [u_a]; ring)
      have hz1 : z ∈ annTriSet (A, B, Q₁) :=
        hInTri Q₁ c₁ s₁ hQ1_eq hs1_ne hσ_s1 (min_le_left _ _)
      have hz2 : z ∈ annTriSet (A, B, Q₂) :=
        hInTri Q₂ c₂ s₂ hQ2_eq hs2_ne hσ_s2 (min_le_right _ _)
      have hz_seg : z ∈ segment ℝ A B := hSubSeg ⟨hz1, hz2⟩
      rw [segment_eq_image] at hz_seg
      rcases hz_seg with ⟨r, _, hzr⟩
      dsimp only at hzr
      have hwd_orth : inner ℝ w d = 0 := by rw [real_inner_comm]; exact hdw_orth
      have hdiff1 : z - A = (1 / 2 : ℝ) • d + (ε * σ) • w := by
        dsimp [z]; abel
      have hdiff2 : z - A = r • d := by
        rw [← hzr]; dsimp [d]; module
      have hw_zero : inner ℝ w (z - A) = 0 := by
        rw [hdiff2, inner_smul_right, hwd_orth, mul_zero]
      have hw_nonzero : inner ℝ w (z - A) = (ε * σ) * inner ℝ w w := by
        rw [hdiff1, inner_add_right, inner_smul_right, inner_smul_right, hwd_orth]
        ring
      rw [hw_zero] at hw_nonzero
      exact mul_ne_zero (mul_ne_zero (ne_of_gt hε_pos) hσ_ne) hw_ne_val hw_nonzero.symm
  obtain ⟨hTriBasis, hCoplanarSign⟩ := hTriBasisAndCoplanar
  have hFanCrit : ∀ (arrows : List (R3 × R3)) (v : R3),
      arrows ≠ [] →
      (∀ e ∈ arrows, e.1 ≠ e.2 ∧ v ≠ e.1 ∧ v ≠ e.2) →
      (arrows.map Prod.fst).Nodup →
      (arrows.map Prod.snd).Nodup →
      (∀ e ∈ arrows, (e.2, e.1) ∉ arrows) →
      (∀ u₁ ∈ arrows.map Prod.fst ++ arrows.map Prod.snd,
       ∀ u₂ ∈ arrows.map Prod.fst ++ arrows.map Prod.snd,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ arrows ∨ (y, x) ∈ arrows) u₁ u₂) →
      IsValidVertexFan arrows v := by
    clear V_S₀ hBdryEq K₀ hTriBasis hCoplanarSign hGrid hPoset hEuler hSplit
      hOri_Kc hNe_Kc hF_eq hF_sub hF_bdry hKc_bdry_le hKc_bdry_ge hRk2_int hTriPlanes
    intro arrows v hne hVerts hNodup1 hNodup2 hNo2 hConn
    classical
    have hNodup_arr : arrows.Nodup := List.Nodup.of_map Prod.fst hNodup1
    have hOutUniq : ∀ x y₁ y₂, (x, y₁) ∈ arrows → (x, y₂) ∈ arrows → y₁ = y₂ := by
      intro x y₁ y₂ h1 h2
      obtain ⟨i, hi, heq1⟩ := List.getElem_of_mem h1
      obtain ⟨j, hj, heq2⟩ := List.getElem_of_mem h2
      have hfst : (arrows.map Prod.fst)[i]'(by simpa) = (arrows.map Prod.fst)[j]'(by simpa) := by
        simp [heq1, heq2]
      have hij : i = j := (List.Nodup.getElem_inj_iff hNodup1).mp hfst
      subst hij
      rw [heq1] at heq2
      exact Prod.mk.inj heq2 |>.2
    have hInUniq : ∀ x₁ x₂ y, (x₁, y) ∈ arrows → (x₂, y) ∈ arrows → x₁ = x₂ := by
      intro x₁ x₂ y h1 h2
      obtain ⟨i, hi, heq1⟩ := List.getElem_of_mem h1
      obtain ⟨j, hj, heq2⟩ := List.getElem_of_mem h2
      have hsnd : (arrows.map Prod.snd)[i]'(by simpa) = (arrows.map Prod.snd)[j]'(by simpa) := by
        simp [heq1, heq2]
      have hij : i = j := (List.Nodup.getElem_inj_iff hNodup2).mp hsnd
      subst hij
      rw [heq1] at heq2
      exact Prod.mk.inj heq2 |>.1
    let V_list := arrows.map Prod.fst ++ arrows.map Prod.snd
    have hNotV : ∀ u ∈ V_list, v ≠ u := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩; exact (hVerts e he).2.1
      · rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩; exact (hVerts e he).2.2
    have hArrInV : ∀ e ∈ arrows, e.1 ∈ V_list ∧ e.2 ∈ V_list :=
      fun e he => ⟨List.mem_append_left _ (List.mem_map_of_mem he),
                   List.mem_append_right _ (List.mem_map_of_mem he)⟩
    by_cases hHasStart : ∃ u₀ ∈ V_list, u₀ ∉ arrows.map Prod.snd
    · obtain ⟨u₀, hu₀_V, hu₀_noIn⟩ := hHasStart
      have hu₀_fst : u₀ ∈ arrows.map Prod.fst := by
        rcases List.mem_append.mp hu₀_V with h1 | h2
        · exact h1
        · exact False.elim (hu₀_noIn h2)
      let buildPath : ℕ → R3 → List R3 :=
        fun k => Nat.rec (fun x => [x])
          (fun _ recFn x =>
            if h : ∃ y, (x, y) ∈ arrows then x :: recFn (Classical.choose h) else [x]) k
      have hBP_pos : ∀ k x, 0 < (buildPath k x).length := by
        intro k x; cases k with
        | zero => simp [buildPath]
        | succ k => dsimp [buildPath]; split_ifs <;> simp
      have hBP_head : ∀ k x, (buildPath k x)[0]'(hBP_pos k x) = x := by
        intro k x; cases k with
        | zero => simp [buildPath]
        | succ k => dsimp [buildPath]; split_ifs <;> simp
      have hBP_mem : ∀ k x u, u ∈ buildPath k x → u = x ∨ u ∈ arrows.map Prod.snd := by
        intro k
        induction k with
        | zero => intro x u hu; left; simpa [buildPath] using hu
        | succ k ih =>
          intro x u hu
          dsimp [buildPath] at hu
          split_ifs at hu with h
          · rcases List.mem_cons.mp hu with rfl | htail
            · exact Or.inl rfl
            · rcases ih _ u htail with rfl | hsnd
              · exact Or.inr (List.mem_map.mpr ⟨(x, Classical.choose h), Classical.choose_spec h, rfl⟩)
              · exact Or.inr hsnd
          · left; simpa using hu
      have hBP_adj : ∀ k x i (hi : i + 1 < (buildPath k x).length),
          ((buildPath k x)[i]'(Nat.lt_of_succ_lt hi), (buildPath k x)[i + 1]'hi) ∈ arrows := by
        intro k
        induction k with
        | zero => intro x i hi; simp [buildPath] at hi
        | succ k ih =>
          intro x i hi
          dsimp [buildPath] at hi ⊢
          split_ifs at hi ⊢ with h
          · cases i with
            | zero =>
              simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
              rw [hBP_head k (Classical.choose h)]
              exact Classical.choose_spec h
            | succ i' =>
              simp only [List.getElem_cons_succ]
              exact ih (Classical.choose h) i' (by simpa using hi)
          · simp at hi
      have hBP_end : ∀ k x,
          ((buildPath k x).length ≤ k ∧
            ∀ y, ((buildPath k x)[(buildPath k x).length - 1]'(by have := hBP_pos k x; omega), y) ∉ arrows) ∨
          (buildPath k x).length = k + 1 := by
        intro k
        induction k with
        | zero => intro x; right; simp [buildPath]
        | succ k ih =>
          intro x
          dsimp [buildPath]
          split_ifs with h
          · rcases ih (Classical.choose h) with ⟨hlen, hend⟩ | hlen_eq
            · left
              refine ⟨by simp; omega, ?_⟩
              intro y hy
              let rest := buildPath k (Classical.choose h)
              have hpos : 0 < rest.length := hBP_pos k (Classical.choose h)
              change ((x :: rest)[(x :: rest).length - 1]'(by simp), y) ∈ arrows at hy
              have hConsLast : ∀ (a : R3) (L : List R3) (hL : 0 < L.length),
                  (a :: L)[(a :: L).length - 1]'(by simp) = L[L.length - 1]'(by omega) := by
                intro a L hL
                cases L with
                | nil => simp at hL
                | cons _ _ => simp
              have hget : (x :: rest)[(x :: rest).length - 1]'(by simp) =
                  rest[rest.length - 1]'(by omega) := hConsLast x rest hpos
              rw [hget] at hy
              exact hend y hy
            · right
              change (x :: buildPath k (Classical.choose h)).length = k + 2
              rw [List.length_cons, hlen_eq]
          · left; refine ⟨by simp, ?_⟩; intro y hy; exact h ⟨y, by simpa using hy⟩
      let us := buildPath (arrows.length + 1) u₀
      have hus_pos : 0 < us.length := hBP_pos (arrows.length + 1) u₀
      have hus_head : us[0]'hus_pos = u₀ := hBP_head (arrows.length + 1) u₀
      have hus_adj : ∀ i (hi : i + 1 < us.length), (us[i]'(Nat.lt_of_succ_lt hi), us[i + 1]'hi) ∈ arrows :=
        hBP_adj (arrows.length + 1) u₀
      have hRepStep : ∀ i j (hij : i < j) (hj : j < us.length),
          us[i]'(Nat.lt_trans hij hj) = us[j]'hj → u₀ ∈ arrows.map Prod.snd := by
        intro i
        induction i with
        | zero =>
          intro j hij hj heq
          have hpred : (us[j - 1]'(by omega), us[j]'hj) ∈ arrows := by
            have hj1 : (j - 1) + 1 = j := Nat.sub_add_cancel hij
            simpa [hj1] using hus_adj (j - 1) (by omega)
          rw [← heq, hus_head] at hpred
          exact List.mem_map.mpr ⟨(_, u₀), hpred, rfl⟩
        | succ i ih =>
          intro j hij hj heq
          have hj_pos : 1 ≤ j := by omega
          have h1 : (us[i]'(by omega), us[i + 1]'(by omega)) ∈ arrows := hus_adj i (by omega)
          have h2 : (us[j - 1]'(by omega), us[j]'hj) ∈ arrows := by
            have hj1 : (j - 1) + 1 = j := Nat.sub_add_cancel hj_pos
            simpa [hj1] using hus_adj (j - 1) (by omega)
          rw [← heq] at h2
          have hprev_eq : us[i]'(by omega) = us[j - 1]'(by omega) := hInUniq _ _ _ h1 h2
          exact ih (j - 1) (by omega) (by omega) hprev_eq
      have hus_nodup : us.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        dsimp only at heq
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact False.elim (hu₀_noIn (hRepStep i j hij hj heq))
        · rfl
        · exact False.elim (hu₀_noIn (hRepStep j i hji hi heq.symm))
      let pathEdges := (List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by omega), us[i.val + 1]'(by omega))
      have hpe_sub : ∀ e ∈ pathEdges, e ∈ arrows := by
        intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        exact hus_adj i.val (by omega)
      have hpe_nodup : pathEdges.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        dsimp only at heq
        have hlen_pe : pathEdges.length = us.length - 1 := by simp [pathEdges]
        have hfst_eq : us[i]'(by omega) = us[j]'(by omega) := by
          have h1 : pathEdges[i]'hi = (us[i]'(by omega), us[i + 1]'(by omega)) := by simp [pathEdges]
          have h2 : pathEdges[j]'hj = (us[j]'(by omega), us[j + 1]'(by omega)) := by simp [pathEdges]
          rw [h1, h2] at heq
          exact Prod.mk.inj heq |>.1
        have hij : i = j := Fin.val_eq_of_eq
          ((List.nodup_iff_injective_getElem.mp hus_nodup) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hfst_eq)
        exact Fin.ext hij
      have hus_end : ∀ y, (us[us.length - 1]'(by omega), y) ∉ arrows := by
        rcases hBP_end (arrows.length + 1) u₀ with ⟨_, hend⟩ | hlen_eq
        · exact hend
        · exfalso
          have hcard_le : pathEdges.toFinset.card ≤ arrows.toFinset.card :=
            Finset.card_le_card (fun e he => List.mem_toFinset.mpr (hpe_sub e (List.mem_toFinset.mp he)))
          rw [List.toFinset_card_of_nodup hpe_nodup, List.toFinset_card_of_nodup hNodup_arr] at hcard_le
          have hpe_len : pathEdges.length = us.length - 1 := by simp [pathEdges]
          change (buildPath (arrows.length + 1) u₀).length = arrows.length + 2 at hlen_eq
          change pathEdges.length = (buildPath (arrows.length + 1) u₀).length - 1 at hpe_len
          omega
      have hus_ge2 : 2 ≤ us.length := by
        rcases List.mem_map.mp hu₀_fst with ⟨⟨a, b⟩, hab, rfl⟩
        by_contra hlt2
        have hlen1 : us.length = 1 := by omega
        have hlast : us[us.length - 1]'(by omega) = a := by simp [hlen1, hus_head]
        exact hus_end b (by rwa [hlast])
      have hus_closed : ∀ x y, x ∈ us → ((x, y) ∈ arrows ∨ (y, x) ∈ arrows) → y ∈ us := by
        intro x y hx hstep
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rcases hstep with hfwd | hbwd
        · have hi_lt : i + 1 < us.length := by
            by_contra hge
            have heq_last : i = us.length - 1 := by omega
            subst heq_last
            exact hus_end y hfwd
          have hadj := hus_adj i hi_lt
          have hy_eq : y = us[i + 1]'hi_lt := hOutUniq _ _ _ hfwd hadj
          rw [hy_eq]
          exact List.getElem_mem hi_lt
        · have hi_pos : 0 < i := by
            by_contra h0
            have hi0 : i = 0 := by omega
            subst hi0
            rw [hus_head] at hbwd
            exact hu₀_noIn (List.mem_map.mpr ⟨(y, u₀), hbwd, rfl⟩)
          have hadj : (us[i - 1]'(by omega), us[i]'hi) ∈ arrows := by
            have hi1 : (i - 1) + 1 = i := Nat.sub_add_cancel hi_pos
            simpa [hi1] using hus_adj (i - 1) (by omega)
          have hy_eq : y = us[i - 1]'(by omega) := hInUniq _ _ _ hbwd hadj
          rw [hy_eq]
          exact List.getElem_mem (by omega)
      have hRT : ∀ u,
          Relation.ReflTransGen (fun x y => (x, y) ∈ arrows ∨ (y, x) ∈ arrows) u₀ u →
          u ∈ us := by
        have hu₀_in : u₀ ∈ us := by rw [← hus_head]; exact List.getElem_mem hus_pos
        intro u hrt
        induction hrt with
        | refl => exact hu₀_in
        | tail _ hstep ih => exact hus_closed _ _ ih hstep
      have hAllInUs : ∀ u ∈ V_list, u ∈ us := fun u hu => hRT u (hConn u₀ hu₀_V u hu)
      have harr_sub : ∀ e ∈ arrows, e ∈ pathEdges := by
        intro ⟨x, y⟩ he
        have hx_us : x ∈ us := hAllInUs x (hArrInV (x, y) he).1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_us
        have hi_lt : i + 1 < us.length := by
          by_contra hge
          have heq_last : i = us.length - 1 := by omega
          subst heq_last
          exact hus_end y he
        have hy_eq : y = us[i + 1]'hi_lt := hOutUniq _ _ _ he (hus_adj i hi_lt)
        subst hy_eq
        exact List.mem_map.mpr ⟨⟨i, by omega⟩, List.mem_finRange _, rfl⟩
      have hus_not_v : v ∉ us := by
        intro hv_us
        rcases hBP_mem (arrows.length + 1) u₀ v hv_us with hveq | hvsnd
        · exact hNotV u₀ hu₀_V hveq
        · exact hNotV v (List.mem_append_right _ hvsnd) rfl
      refine ⟨us, hus_nodup, hus_not_v, Or.inr ⟨hus_ge2, ?_⟩⟩
      exact (List.perm_ext_iff_of_nodup hNodup_arr hpe_nodup).mpr
        (fun e => ⟨fun h => harr_sub e h, fun h => hpe_sub e h⟩)
    · push_neg at hHasStart
      have hAllSnd : ∀ u ∈ V_list, u ∈ arrows.map Prod.snd := hHasStart
      have hFstEqSnd : (arrows.map Prod.fst).toFinset = (arrows.map Prod.snd).toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          exact List.mem_toFinset.mpr
            (hAllSnd u (List.mem_append_left _ (List.mem_toFinset.mp hu)))
        · rw [List.toFinset_card_of_nodup hNodup1, List.toFinset_card_of_nodup hNodup2,
              List.length_map, List.length_map]
      have hAllFst : ∀ u ∈ V_list, u ∈ arrows.map Prod.fst := by
        intro u hu
        have hsnd := List.mem_toFinset.mpr (hAllSnd u hu)
        rw [← hFstEqSnd] at hsnd
        exact List.mem_toFinset.mp hsnd
      let step (x : R3) : R3 :=
        if h : ∃ y, (x, y) ∈ arrows then Classical.choose h else x
      have hStepArr : ∀ x ∈ V_list, (x, step x) ∈ arrows ∧ step x ∈ V_list := by
        intro x hx
        rcases List.mem_map.mp (hAllFst x hx) with ⟨⟨a, b⟩, hab, rfl⟩
        have hex : ∃ y, (a, y) ∈ arrows := ⟨b, hab⟩
        have hspec : (a, step a) ∈ arrows := by
          dsimp [step]; rw [dif_pos hex]; exact Classical.choose_spec hex
        exact ⟨hspec, (hArrInV _ hspec).2⟩
      have hStepInj : ∀ x₁ ∈ V_list, ∀ x₂ ∈ V_list, step x₁ = step x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (hStepArr x₁ hx₁).1
        have h2 := (hStepArr x₂ hx₂).1
        rw [heq] at h1
        exact hInUniq _ _ _ h1 h2
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil arrows hne
      let u₀ := e₀.1
      have hu₀_V : u₀ ∈ V_list := (hArrInV e₀ he₀).1
      let orb (k : ℕ) : R3 := (step^[k]) u₀
      have horb_succ : ∀ k, orb (k + 1) = step (orb k) :=
        fun k => Function.iterate_succ_apply' step k u₀
      have horb_V : ∀ k, orb k ∈ V_list := by
        intro k; induction k with
        | zero => exact hu₀_V
        | succ k ih =>
          rw [horb_succ k]
          exact (hStepArr (orb k) ih).2
      have horb_cancel : ∀ m k₁ k₂, orb (m + k₁) = orb (m + k₂) → orb k₁ = orb k₂ := by
        intro m
        induction m with
        | zero => intro k₁ k₂ h; simpa using h
        | succ m ih =>
          intro k₁ k₂ h
          have h1 : step (orb (m + k₁)) = step (orb (m + k₂)) := by
            simpa only [Nat.succ_add, horb_succ] using h
          exact ih k₁ k₂ (hStepInj _ (horb_V _) _ (horb_V _) h1)
      have hExRet : ∃ m : ℕ, 0 < m ∧ orb m = u₀ := by
        let S_V : Finset R3 := V_list.toFinset
        let f_fin : Fin (S_V.card + 1) → ↥S_V :=
          fun r => ⟨orb r.val, List.mem_toFinset.mpr (horb_V r.val)⟩
        have hcard_lt : Fintype.card ↥S_V < Fintype.card (Fin (S_V.card + 1)) := by
          rw [Fintype.card_coe, Fintype.card_fin]
          omega
        obtain ⟨r₁, r₂, hne_r, heq_r⟩ := Fintype.exists_ne_map_eq_of_card_lt f_fin hcard_lt
        let k₁ := r₁.val
        let k₂ := r₂.val
        have hval_eq : orb k₁ = orb k₂ := congrArg Subtype.val heq_r
        rcases lt_trichotomy k₁ k₂ with hlt | heq_v | hgt
        · refine ⟨k₂ - k₁, by omega, ?_⟩
          have hsum : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_of_le (le_of_lt hlt)
          have h0 : orb (k₁ + (k₂ - k₁)) = orb (k₁ + 0) := by
            rw [hsum, Nat.add_zero]; exact hval_eq.symm
          exact horb_cancel k₁ (k₂ - k₁) 0 h0
        · exact False.elim (hne_r (Fin.ext heq_v))
        · refine ⟨k₁ - k₂, by omega, ?_⟩
          have hsum : k₂ + (k₁ - k₂) = k₁ := Nat.add_sub_of_le (le_of_lt hgt)
          have h0 : orb (k₂ + (k₁ - k₂)) = orb (k₂ + 0) := by
            rw [hsum, Nat.add_zero]; exact hval_eq
          exact horb_cancel k₂ (k₁ - k₂) 0 h0
      let L := Nat.find hExRet
      have hL_spec : 0 < L ∧ orb L = u₀ := Nat.find_spec hExRet
      obtain ⟨hL_pos, hL_ret⟩ := hL_spec
      have hL_min : ∀ m, m < L → ¬ (0 < m ∧ orb m = u₀) := fun m hm => Nat.find_min hExRet hm
      have hL_ge3 : 3 ≤ L := by
        by_contra hlt3
        have hcases : L = 1 ∨ L = 2 := by omega
        rcases hcases with h1 | h2
        · rw [h1, show orb 1 = step u₀ from horb_succ 0] at hL_ret
          have harr0 := (hStepArr u₀ hu₀_V).1
          rw [hL_ret] at harr0
          exact (hVerts (u₀, u₀) harr0).1 rfl
        · rw [h2, horb_succ 1, horb_succ 0] at hL_ret
          change step (step u₀) = u₀ at hL_ret
          have harr0 := (hStepArr u₀ hu₀_V).1
          have harr1 := (hStepArr (step u₀) (hStepArr u₀ hu₀_V).2).1
          rw [hL_ret] at harr1
          exact hNo2 (u₀, step u₀) harr0 harr1
      let us := (List.finRange L).map (fun r => orb r.val)
      have hus_len : us.length = L := by simp [us]
      have hus_get : ∀ i (hi : i < us.length), us[i]'hi = orb i := by
        intro i hi; simp [us]
      have hus_nodup : us.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        dsimp only at heq
        rw [hus_get i hi, hus_get j hj] at heq
        rw [hus_len] at hi hj
        rcases lt_trichotomy i j with hij | rfl | hji
        · exfalso
          have hsum : i + (j - i) = j := Nat.add_sub_of_le (le_of_lt hij)
          have h0 : orb (i + (j - i)) = orb (i + 0) := by rw [hsum, Nat.add_zero]; exact heq.symm
          exact hL_min (j - i) (by omega) ⟨by omega, horb_cancel i (j - i) 0 h0⟩
        · rfl
        · exfalso
          have hsum : j + (i - j) = i := Nat.add_sub_of_le (le_of_lt hji)
          have h0 : orb (j + (i - j)) = orb (j + 0) := by rw [hsum, Nat.add_zero]; exact heq
          exact hL_min (i - j) (by omega) ⟨by omega, horb_cancel j (i - j) 0 h0⟩
      have hus_cyc_adj : ∀ i : Fin us.length,
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ arrows := by
        intro ⟨idx, hidx⟩
        dsimp only
        have hiL : idx < L := by simpa [hus_len] using hidx
        rw [hus_get idx hidx, hus_get _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))]
        rw [hus_len]
        by_cases hlast : idx + 1 = L
        · rw [hlast, Nat.mod_self]
          change (orb idx, u₀) ∈ arrows
          rw [← hL_ret, ← hlast, horb_succ]
          exact (hStepArr (orb idx) (horb_V idx)).1
        · have hlt : idx + 1 < L := by omega
          rw [Nat.mod_eq_of_lt hlt, horb_succ]
          exact (hStepArr (orb idx) (horb_V idx)).1
      let cycEdges := (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      have hce_sub : ∀ e ∈ cycEdges, e ∈ arrows := by
        intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        exact hus_cyc_adj i
      have hce_nodup : cycEdges.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        dsimp only at heq
        have h1 : cycEdges[i]'hi = (us[i]'(by simpa [cycEdges] using hi),
            us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega))) := by simp [cycEdges]
        have h2 : cycEdges[j]'hj = (us[j]'(by simpa [cycEdges] using hj),
            us[(j + 1) % us.length]'(Nat.mod_lt _ (by omega))) := by simp [cycEdges]
        rw [h1, h2] at heq
        have hfst := Prod.mk.inj heq |>.1
        have hij := Fin.val_eq_of_eq
          ((List.nodup_iff_injective_getElem.mp hus_nodup)
            (a₁ := ⟨i, by simpa [cycEdges] using hi⟩)
            (a₂ := ⟨j, by simpa [cycEdges] using hj⟩) hfst)
        exact Fin.ext hij
      have hus_closed : ∀ x y, x ∈ us → ((x, y) ∈ arrows ∨ (y, x) ∈ arrows) → y ∈ us := by
        intro x y hx hstep
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rcases hstep with hfwd | hbwd
        · have hadj := hus_cyc_adj ⟨i, hi⟩
          have hy_eq : y = us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega)) :=
            hOutUniq _ _ _ hfwd hadj
          rw [hy_eq]
          exact List.getElem_mem _
        · let prev := if i = 0 then us.length - 1 else i - 1
          have hprev_lt : prev < us.length := by dsimp [prev]; split_ifs <;> omega
          have hprev_succ : (prev + 1) % us.length = i := by
            dsimp [prev]
            split_ifs with hi0
            · subst hi0
              rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
          have hadj := hus_cyc_adj ⟨prev, hprev_lt⟩
          dsimp only at hadj
          have hget_eq : us[(prev + 1) % us.length]'(Nat.mod_lt _ (by omega)) = us[i]'hi := by
            congr 1
          rw [hget_eq] at hadj
          have hy_eq : y = us[prev]'hprev_lt := hInUniq _ _ _ hbwd hadj
          rw [hy_eq]
          exact List.getElem_mem hprev_lt
      have hRT : ∀ u,
          Relation.ReflTransGen (fun x y => (x, y) ∈ arrows ∨ (y, x) ∈ arrows) u₀ u →
          u ∈ us := by
        have hu₀_in : u₀ ∈ us := by
          have h0 : 0 < us.length := by omega
          have hg := hus_get 0 h0
          change us[0]'h0 = u₀ at hg
          rw [← hg]; exact List.getElem_mem h0
        intro u hrt
        induction hrt with
        | refl => exact hu₀_in
        | tail _ hstep ih => exact hus_closed _ _ ih hstep
      have hAllInUs : ∀ u ∈ V_list, u ∈ us := fun u hu => hRT u (hConn u₀ hu₀_V u hu)
      have harr_sub : ∀ e ∈ arrows, e ∈ cycEdges := by
        intro ⟨x, y⟩ he
        have hx_us : x ∈ us := hAllInUs x (hArrInV (x, y) he).1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_us
        have hy_eq : y = us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega)) :=
          hOutUniq _ _ _ he (hus_cyc_adj ⟨i, hi⟩)
        subst hy_eq
        exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
      have hus_not_v : v ∉ us := by
        intro hv_us
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hv_us
        rw [hus_get i hi] at heq
        exact hNotV (orb i) (horb_V i) heq.symm
      refine ⟨us, hus_nodup, hus_not_v, Or.inl ⟨by omega, ?_⟩⟩
      exact (List.perm_ext_iff_of_nodup hNodup_arr hce_nodup).mpr
        (fun e => ⟨fun h => harr_sub e h, fun h => hce_sub e h⟩)
  have hSurfStrata :
      let undirEdges := (annBdryEdges K_core) ++
        (annDirEdges K_core).filter (fun e =>
          @decide ((e.2, e.1) ∈ annDirEdges K_core ∧ lexLeR3 e.1 e.2)
            (Classical.propDecidable _))
      let triOpen (Δ : AnnTri3) : Set R3 :=
        annTriSet Δ \ (segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1)
      undirEdges.Nodup ∧
      annNegTwoChi K_core =
        -2 * (((annSurfVerts K_core).length : ℤ) - (undirEdges.length : ℤ) + (K_core.length : ℤ)) ∧
      (∀ Δ₁ ∈ K_core, ∀ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ →
        ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) ≠ {Δ₂.1, Δ₂.2.1, Δ₂.2.2} ∧
        annTriSet Δ₁ ∩ annTriSet Δ₂ ⊆
          segment ℝ Δ₁.1 Δ₁.2.1 ∪ segment ℝ Δ₁.2.1 Δ₁.2.2 ∪ segment ℝ Δ₁.2.2 Δ₁.1 ∧
        Disjoint (triOpen Δ₁) (triOpen Δ₂)) ∧
      (∀ z ∈ annSurfCarrier K_core,
        (z ∈ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∃! e : R3 × R3, e ∈ undirEdges ∧ z ∈ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K_core, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K_core ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∃! Δ : AnnTri3, Δ ∈ K_core ∧ z ∈ triOpen Δ))) ∧
      (∀ e ∈ annDirEdges K_core,
        (e ∈ annBdryEdges K_core →
          ∃ Δ ∈ K_core,
            e ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] ∧
            (∀ Δ' ∈ K_core, (annTriSet Δ' ∩ openSegment ℝ e.1 e.2).Nonempty → Δ' = Δ)) ∧
        (e ∉ annBdryEdges K_core →
          (e.2, e.1) ∈ annDirEdges K_core ∧
          ∃ Δ₁ ∈ K_core, ∃ Δ₂ ∈ K_core, Δ₁ ≠ Δ₂ ∧
            e ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] ∧
            (e.2, e.1) ∈ [(Δ₂.1, Δ₂.2.1), (Δ₂.2.1, Δ₂.2.2), (Δ₂.2.2, Δ₂.1)] ∧
            (∀ Δ₃ ∈ K_core, (annTriSet Δ₃ ∩ openSegment ℝ e.1 e.2).Nonempty →
              Δ₃ = Δ₁ ∨ Δ₃ = Δ₂) ∧
            (∀ p₀ ∈ segment ℝ e.1 e.2, ∀ p₁ ∈ segment ℝ e.1 e.2, p₀ ≠ p₁ →
              ∀ q₁ ∈ annTriSet Δ₁ \ segment ℝ e.1 e.2,
              ∀ q₂ ∈ annTriSet Δ₂ \ segment ℝ e.1 e.2,
                inner ℝ (crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1))
                  (crossR3 (p₁ - p₀) (q₁ - p₀)) *
                inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1))
                  (crossR3 (p₁ - p₀) (q₂ - p₀)) < 0))) := by
    clear V_S₀ hBdryEq K₀ hCoplanarSign hFanCrit hGrid hPoset hEuler hSplit
      hNe_Kc hF_eq hF_sub hF_bdry hKc_bdry_le hKc_bdry_ge hRk2_int hTriPlanes
    set K := K_core
    have hOri : IsOrientedTriSurf2 K := hOri_Kc
    clear hOri_Kc
    classical
    rcases hOri with ⟨hNodup_K, hNodup_dir, hNonCol_K, hInter_K, hFan_K⟩
    intro undirEdges triOpen
    let intHalf := (annDirEdges K).filter (fun e =>
      @decide ((e.2, e.1) ∈ annDirEdges K ∧ lexLeR3 e.1 e.2) (Classical.propDecidable _))
    have hInner : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      intro x y; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
    have hTriDist : ∀ a b c : R3, ¬ Collinear ℝ ({a, b, c} : Set R3) →
        a ≠ b ∧ b ≠ c ∧ c ≠ a := by
      intro a b c hnc
      refine ⟨?_, ?_, ?_⟩
      · intro h; subst h; apply hnc
        rw [show ({a, a, c} : Set R3) = {a, c} by ext; simp]
        exact collinear_pair ℝ a c
      · intro h; subst h; apply hnc
        rw [show ({a, b, b} : Set R3) = {a, b} by ext; simp]
        exact collinear_pair ℝ a b
      · intro h; subst h; apply hnc
        rw [show ({c, b, c} : Set R3) = {c, b} by ext; simp [or_comm]]
        exact collinear_pair ℝ c b
    have hLexTotal : ∀ p q : R3, lexLeR3 p q ∨ lexLeR3 q p := by
      intro p q; dsimp [lexLeR3]
      rcases lt_trichotomy (p 0) (q 0) with h0 | h0 | h0
      · exact Or.inl (Or.inl h0)
      · rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
        · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
        · rcases le_total (p 2) (q 2) with h2 | h2
          · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩)
          · exact Or.inr (Or.inr ⟨h0.symm, Or.inr ⟨h1.symm, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨h0.symm, Or.inl h1⟩)
      · exact Or.inr (Or.inl h0)
    have hLexAnti : ∀ p q : R3, lexLeR3 p q → lexLeR3 q p → p = q := by
      intro p q hpq hqp
      dsimp [lexLeR3] at hpq hqp
      have h0 : p 0 = q 0 := by rcases hpq with h | ⟨h, _⟩ <;> rcases hqp with h' | ⟨h', _⟩ <;> linarith
      have h1 : p 1 = q 1 := by
        rcases hpq with h | ⟨_, h1p⟩
        · linarith
        · rcases hqp with h' | ⟨_, h1q⟩
          · linarith
          · rcases h1p with h | ⟨h, _⟩ <;> rcases h1q with h' | ⟨h', _⟩ <;> linarith
      have h2 : p 2 = q 2 := by
        rcases hpq with h | ⟨_, h | ⟨_, h2p⟩⟩
        · linarith
        · linarith
        · rcases hqp with h' | ⟨_, h' | ⟨_, h2q⟩⟩ <;> linarith
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hDirNe : ∀ e ∈ annDirEdges K, e.1 ≠ e.2 := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
      obtain ⟨hab, hbc, hca⟩ := hTriDist t.1 t.2.1 t.2.2 (hNonCol_K t ht)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with rfl | rfl | rfl
      · exact hab
      · exact hbc
      · exact hca
    have hNodup_bdry : (annBdryEdges K).Nodup :=
      hNodup_dir.filter _
    have hNodup_int : intHalf.Nodup :=
      hNodup_dir.filter _
    have hBdry_iff : ∀ e, e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
      intro e; simp [annBdryEdges, @decide_eq_true_eq]
    have hInt_iff : ∀ e, e ∈ intHalf ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∈ annDirEdges K ∧ lexLeR3 e.1 e.2 := by
      intro e; simp [intHalf, @decide_eq_true_eq]
    have hMemSurfVerts : ∀ v : R3,
        v ∈ annSurfVerts K ↔ ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
      intro v
      dsimp [annSurfVerts]
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
      simp
    have hNodup_undir : undirEdges.Nodup := by
      change (annBdryEdges K ++ intHalf).Nodup
      refine List.nodup_append.mpr ⟨hNodup_bdry, hNodup_int, ?_⟩
      intro e₁ he_b e₂ he_i heq
      subst heq
      exact ((hBdry_iff e₁).mp he_b).2 ((hInt_iff e₁).mp he_i).2.1
    have hDirLen : (annDirEdges K).length = 3 * K.length := by
      dsimp [annDirEdges]
      induction K with
      | nil => simp
      | cons t ts ih => simp [List.flatMap_cons]; omega
    have hChiEq : annNegTwoChi K =
        -2 * (((annSurfVerts K).length : ℤ) - (undirEdges.length : ℤ) + (K.length : ℤ)) := by
      let D := (annDirEdges K).toFinset
      let B := (annBdryEdges K).toFinset
      let I_lo := intHalf.toFinset
      let I_hi := D.filter (fun e => (e.2, e.1) ∈ annDirEdges K ∧ ¬ lexLeR3 e.1 e.2)
      have hD_card : D.card = 3 * K.length := by
        rw [List.toFinset_card_of_nodup hNodup_dir, hDirLen]
      have hB_card : B.card = (annBdryEdges K).length :=
        List.toFinset_card_of_nodup hNodup_bdry
      have hIlo_card : I_lo.card = intHalf.length :=
        List.toFinset_card_of_nodup hNodup_int
      have hSwapBij : I_lo.card = I_hi.card := by
        refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
        · intro ⟨a, b⟩ he
          obtain ⟨hab_in, hba_in, hlex⟩ := (hInt_iff (a, b)).mp (List.mem_toFinset.mp he)
          have hne : a ≠ b := hDirNe (a, b) hab_in
          refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hba_in, hab_in, ?_⟩
          intro hlex_rev
          exact hne (hLexAnti a b hlex hlex_rev)
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.2 heq.1
        · intro ⟨a, b⟩ he
          rcases Finset.mem_filter.mp he with ⟨hab_D, hba_in, hnlex⟩
          have hab_in : (a, b) ∈ annDirEdges K := List.mem_toFinset.mp hab_D
          have hlex_ba : lexLeR3 b a := (hLexTotal a b).resolve_left hnlex
          refine ⟨(b, a), List.mem_toFinset.mpr ((hInt_iff (b, a)).mpr ⟨hba_in, hab_in, hlex_ba⟩), rfl⟩
      have hPartD : D = (B ∪ I_lo) ∪ I_hi := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_filter, D, B, I_lo, I_hi,
          hBdry_iff, hInt_iff]
        by_cases hab : (a, b) ∈ annDirEdges K
        · by_cases hba : (b, a) ∈ annDirEdges K
          · by_cases hlex : lexLeR3 a b <;> simp [hab, hba, hlex]
          · simp [hab, hba]
        · simp [hab]
      have hDisj_BI : Disjoint B I_lo := by
        rw [Finset.disjoint_left]
        intro e hb hi
        exact ((hBdry_iff e).mp (List.mem_toFinset.mp hb)).2 ((hInt_iff e).mp (List.mem_toFinset.mp hi)).2.1
      have hDisj_hi : Disjoint (B ∪ I_lo) I_hi := by
        rw [Finset.disjoint_left]
        intro e hbi hhi
        rcases Finset.mem_filter.mp hhi with ⟨_, hba, hnlex⟩
        rcases Finset.mem_union.mp hbi with hb | hilo
        · exact ((hBdry_iff e).mp (List.mem_toFinset.mp hb)).2 hba
        · exact hnlex ((hInt_iff e).mp (List.mem_toFinset.mp hilo)).2.2
      have hCardSum : D.card = B.card + I_lo.card + I_hi.card := by
        rw [hPartD, Finset.card_union_of_disjoint hDisj_hi, Finset.card_union_of_disjoint hDisj_BI]
      have hUndirLen : undirEdges.length = (annBdryEdges K).length + intHalf.length :=
        List.length_append
      dsimp [annNegTwoChi]
      omega
    have hDirUniqTri : ∀ t₁ ∈ K, ∀ t₂ ∈ K, ∀ e : R3 × R3,
        e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
        e ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] → t₁ = t₂ := by
      have hGen : ∀ (L : List AnnTri3), (annDirEdges L).Nodup →
          ∀ t₁ ∈ L, ∀ t₂ ∈ L, ∀ e : R3 × R3,
            e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
            e ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] → t₁ = t₂ := by
        intro L hnd
        induction L with
        | nil => intro _ ht₁; simp at ht₁
        | cons hd tl ih =>
          dsimp [annDirEdges] at hnd
          rw [List.flatMap_cons, List.nodup_append] at hnd
          rcases hnd with ⟨_, hnd_tl, hdisj⟩
          intro t₁ ht₁ t₂ ht₂ e he₁ he₂
          rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
            rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
          · rfl
          · exact False.elim (hdisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, ht₂_tl, he₂⟩) rfl)
          · exact False.elim (hdisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, ht₁_tl, he₁⟩) rfl)
          · exact ih hnd_tl t₁ ht₁_tl t₂ ht₂_tl e he₁ he₂
      exact hGen K hNodup_dir
    have hArrowMem : ∀ t ∈ K,
        (t.2.1, t.2.2) ∈ annLinkArrows K t.1 ∧
        (t.2.2, t.1) ∈ annLinkArrows K t.2.1 ∧
        (t.1, t.2.1) ∈ annLinkArrows K t.2.2 := by
      intro t ht
      obtain ⟨hab, hbc, hca⟩ := hTriDist t.1 t.2.1 t.2.2 (hNonCol_K t ht)
      refine ⟨List.mem_filterMap.mpr ⟨t, ht, by simp⟩,
              List.mem_filterMap.mpr ⟨t, ht, by simp [hab.symm]⟩,
              List.mem_filterMap.mpr ⟨t, ht, by simp [hca, hbc.symm]⟩⟩
    have hNo2CycleFan : ∀ (arrows : List (R3 × R3)) (v b c : R3),
        IsValidVertexFan arrows v → (b, c) ∈ arrows → (c, b) ∈ arrows → False := by
      intro arrows v b c ⟨us, hus_nd, _, hfan⟩ hbc hcb
      rcases hfan with ⟨hlen3, hperm⟩ | ⟨hlen2, hperm⟩
      · have hbc' := hperm.subset hbc
        have hcb' := hperm.subset hcb
        rcases List.mem_map.mp hbc' with ⟨i, _, hi_eq⟩
        rcases List.mem_map.mp hcb' with ⟨j, _, hj_eq⟩
        have hib : us[i.val]'i.isLt = b := Prod.mk.inj hi_eq |>.1
        have hic : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = c := Prod.mk.inj hi_eq |>.2
        have hjc : us[j.val]'j.isLt = c := Prod.mk.inj hj_eq |>.1
        have hjb : us[(j.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = b := Prod.mk.inj hj_eq |>.2
        have hj_eq_i1 : j.val = (i.val + 1) % us.length := Fin.val_eq_of_eq
          ((List.nodup_iff_injective_getElem.mp hus_nd)
            (a₁ := j) (a₂ := ⟨(i.val + 1) % us.length, Nat.mod_lt _ (by omega)⟩) (hjc.trans hic.symm))
        have hi_eq_j1 : i.val = (j.val + 1) % us.length := Fin.val_eq_of_eq
          ((List.nodup_iff_injective_getElem.mp hus_nd)
            (a₁ := i) (a₂ := ⟨(j.val + 1) % us.length, Nat.mod_lt _ (by omega)⟩) (hib.trans hjb.symm))
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        by_cases hi_last : i.val + 1 = us.length
        · have hj0 : j.val = 0 := by rw [hj_eq_i1, hi_last, Nat.mod_self]
          rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hi_eq_j1
          omega
        · have hj_s : j.val = i.val + 1 := by rw [hj_eq_i1, Nat.mod_eq_of_lt (by omega)]
          by_cases hj_last : j.val + 1 = us.length
          · rw [hj_last, Nat.mod_self] at hi_eq_j1
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hi_eq_j1
            omega
      · have hbc' := hperm.subset hbc
        have hcb' := hperm.subset hcb
        rcases List.mem_map.mp hbc' with ⟨i, _, hi_eq⟩
        rcases List.mem_map.mp hcb' with ⟨j, _, hj_eq⟩
        have hib : us[i.val]'(by omega) = b := Prod.mk.inj hi_eq |>.1
        have hic : us[i.val + 1]'(by omega) = c := Prod.mk.inj hi_eq |>.2
        have hjc : us[j.val]'(by omega) = c := Prod.mk.inj hj_eq |>.1
        have hjb : us[j.val + 1]'(by omega) = b := Prod.mk.inj hj_eq |>.2
        have hj_eq_i1 : j.val = i.val + 1 := Fin.val_eq_of_eq
          ((List.nodup_iff_injective_getElem.mp hus_nd)
            (a₁ := ⟨j.val, by omega⟩) (a₂ := ⟨i.val + 1, by omega⟩) (hjc.trans hic.symm))
        have hi_eq_j1 : i.val = j.val + 1 := Fin.val_eq_of_eq
          ((List.nodup_iff_injective_getElem.mp hus_nd)
            (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val + 1, by omega⟩) (hib.trans hjb.symm))
        omega
    have hNoSameVerts : ∀ Δ₁ ∈ K, ∀ Δ₂ ∈ K, Δ₁ ≠ Δ₂ →
        ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) ≠ {Δ₂.1, Δ₂.2.1, Δ₂.2.2} := by
      intro Δ₁ hΔ₁ Δ₂ hΔ₂ hne hEqSet
      obtain ⟨hab₁, hbc₁, hca₁⟩ := hTriDist Δ₁.1 Δ₁.2.1 Δ₁.2.2 (hNonCol_K Δ₁ hΔ₁)
      obtain ⟨hab₂, hbc₂, hca₂⟩ := hTriDist Δ₂.1 Δ₂.2.1 Δ₂.2.2 (hNonCol_K Δ₂ hΔ₂)
      have hMem2 : ∀ x ∈ ({Δ₂.1, Δ₂.2.1, Δ₂.2.2} : Set R3), x = Δ₁.1 ∨ x = Δ₁.2.1 ∨ x = Δ₁.2.2 := by
        intro x hx; rw [← hEqSet] at hx; simpa using hx
      have h1 := hMem2 Δ₂.1 (by simp)
      have h2 := hMem2 Δ₂.2.1 (by simp)
      have h3 := hMem2 Δ₂.2.2 (by simp)
      have ha1_V : Δ₁.1 ∈ annSurfVerts K :=
        (hMemSurfVerts Δ₁.1).mpr ⟨Δ₁, hΔ₁, Or.inl rfl⟩
      have hfan1 := hFan_K Δ₁.1 ha1_V
      have harr1 := (hArrowMem Δ₁ hΔ₁).1
      have harr2_all := hArrowMem Δ₂ hΔ₂
      rcases Δ₁ with ⟨a₁, b₁, c₁⟩
      rcases Δ₂ with ⟨a₂, b₂, c₂⟩
      dsimp only at hab₁ hbc₁ hca₁ hab₂ hbc₂ hca₂ h1 h2 h3 harr1 harr2_all hne
      rcases h1 with ha2 | ha2 | ha2 <;>
        rcases h2 with hb2 | hb2 | hb2 <;>
        rcases h3 with hc2 | hc2 | hc2
      all_goals
        rw [ha2] at hab₂ hca₂ harr2_all hΔ₂ hne
        rw [hb2] at hab₂ hbc₂ harr2_all hΔ₂ hne
        rw [hc2] at hbc₂ hca₂ harr2_all hΔ₂ hne
      all_goals (try exact hab₂ rfl)
      all_goals (try exact hbc₂ rfl)
      all_goals (try exact hca₂ rfl)
      · exact hne rfl
      · exact hNo2CycleFan _ a₁ b₁ c₁ hfan1 harr1 (by simpa using harr2_all.1)
      · exact hNo2CycleFan _ a₁ b₁ c₁ hfan1 harr1 (by simpa using harr2_all.2.1)
      · exact hne (hDirUniqTri (a₁, b₁, c₁) hΔ₁ (b₁, c₁, a₁) hΔ₂ (b₁, c₁) (by simp) (by simp))
      · exact hne (hDirUniqTri (a₁, b₁, c₁) hΔ₁ (c₁, a₁, b₁) hΔ₂ (c₁, a₁) (by simp) (by simp))
      · exact hNo2CycleFan _ a₁ b₁ c₁ hfan1 harr1 (by simpa using harr2_all.2.2)
    have hHullSubSeg : ∀ (s : Set R3) (p q : R3), s ⊆ {p, q} → convexHull ℝ s ⊆ segment ℝ p q := by
      intro s p q hs
      refine convexHull_min (hs.trans ?_) (convex_segment p q)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · rw [hx]; exact left_mem_segment ℝ p q
      · rw [hx]; exact right_mem_segment ℝ p q
    have hSegSubHull : ∀ (s : Set R3) (p q : R3), p ∈ s → q ∈ s → segment ℝ p q ⊆ convexHull ℝ s := by
      intro s p q hp hq z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact (convex_convexHull ℝ s)
        (subset_convexHull ℝ s hp) (subset_convexHull ℝ s hq) (by linarith) ht0 (by ring)
    have hThreeSetEq : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : R3),
        a₁ ≠ b₁ → b₁ ≠ c₁ → c₁ ≠ a₁ →
        ({a₁, b₁, c₁} : Set R3) ⊆ {a₂, b₂, c₂} →
        ({a₁, b₁, c₁} : Set R3) = {a₂, b₂, c₂} := by
      intro a₁ b₁ c₁ a₂ b₂ c₂ hab hbc hca hsub
      let F₁ : Finset R3 := {a₁, b₁, c₁}
      let F₂ : Finset R3 := {a₂, b₂, c₂}
      have hF_sub : F₁ ⊆ F₂ := by
        intro x hx
        have hx' : x ∈ ({a₁, b₁, c₁} : Set R3) := by simpa [F₁] using hx
        have hy := hsub hx'
        simpa [F₂] using hy
      have hc1 : F₁.card = 3 := by
        have ha_not : a₁ ∉ ({b₁, c₁} : Finset R3) := by simp [hab, hca.symm]
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc]
      have hc2 : F₂.card ≤ 3 := by
        calc F₂.card ≤ ({b₂, c₂} : Finset R3).card + 1 := Finset.card_insert_le a₂ _
          _ ≤ ({c₂} : Finset R3).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le b₂ _) 1
          _ = 3 := by simp
      have hF_eq : F₁ = F₂ := Finset.eq_of_subset_of_card_le hF_sub (by omega)
      ext x
      have hiff := Finset.ext_iff.mp hF_eq x
      simpa [F₁, F₂] using hiff
    have hPairProps : ∀ Δ₁ ∈ K, ∀ Δ₂ ∈ K, Δ₁ ≠ Δ₂ →
        ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) ≠ {Δ₂.1, Δ₂.2.1, Δ₂.2.2} ∧
        annTriSet Δ₁ ∩ annTriSet Δ₂ ⊆
          segment ℝ Δ₁.1 Δ₁.2.1 ∪ segment ℝ Δ₁.2.1 Δ₁.2.2 ∪ segment ℝ Δ₁.2.2 Δ₁.1 ∧
        Disjoint (triOpen Δ₁) (triOpen Δ₂) := by
      intro Δ₁ hΔ₁ Δ₂ hΔ₂ hne
      have hneV := hNoSameVerts Δ₁ hΔ₁ Δ₂ hΔ₂ hne
      have hSubBdry : annTriSet Δ₁ ∩ annTriSet Δ₂ ⊆
          segment ℝ Δ₁.1 Δ₁.2.1 ∪ segment ℝ Δ₁.2.1 Δ₁.2.2 ∪ segment ℝ Δ₁.2.2 Δ₁.1 := by
        rw [hInter_K Δ₁ hΔ₁ Δ₂ hΔ₂]
        let S := ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) ∩ {Δ₂.1, Δ₂.2.1, Δ₂.2.2}
        have hNotAll : ¬ (Δ₁.1 ∈ S ∧ Δ₁.2.1 ∈ S ∧ Δ₁.2.2 ∈ S) := by
          rintro ⟨h1, h2, h3⟩
          obtain ⟨hab₁, hbc₁, hca₁⟩ := hTriDist Δ₁.1 Δ₁.2.1 Δ₁.2.2 (hNonCol_K Δ₁ hΔ₁)
          apply hneV
          refine hThreeSetEq Δ₁.1 Δ₁.2.1 Δ₁.2.2 Δ₂.1 Δ₂.2.1 Δ₂.2.2 hab₁ hbc₁ hca₁ ?_
          rintro x (rfl | rfl | rfl)
          · exact h1.2
          · exact h2.2
          · exact h3.2
        by_cases hc : Δ₁.2.2 ∈ S
        · by_cases hb : Δ₁.2.1 ∈ S
          · have ha : Δ₁.1 ∉ S := fun ha => hNotAll ⟨ha, hb, hc⟩
            have hS : S ⊆ {Δ₁.2.1, Δ₁.2.2} := by
              intro x hx; have hx1 := hx.1
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
              rcases hx1 with rfl | h | h
              · exact False.elim (ha hx)
              · exact Or.inl h
              · exact Or.inr h
            exact fun z hz => Or.inl (Or.inr (hHullSubSeg S _ _ hS hz))
          · have hS : S ⊆ {Δ₁.2.2, Δ₁.1} := by
              intro x hx; have hx1 := hx.1
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
              rcases hx1 with h | rfl | h
              · exact Or.inr h
              · exact False.elim (hb hx)
              · exact Or.inl h
            exact fun z hz => Or.inr (hHullSubSeg S _ _ hS hz)
        · have hS : S ⊆ {Δ₁.1, Δ₁.2.1} := by
            intro x hx; have hx1 := hx.1
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
            rcases hx1 with h | h | rfl
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hc hx)
          exact fun z hz => Or.inl (Or.inl (hHullSubSeg S _ _ hS hz))
      refine ⟨hneV, hSubBdry, ?_⟩
      rw [Set.disjoint_left]
      intro z hz1 hz2
      exact hz1.2 (hSubBdry ⟨hz1.1, hz2.1⟩)
    have hSegSplit : ∀ p q : R3, p ≠ q →
        p ∉ openSegment ℝ p q ∧ q ∉ openSegment ℝ p q ∧
        ∀ z ∈ segment ℝ p q, z = p ∨ z = q ∨ z ∈ openSegment ℝ p q := by
      intro p q hpq
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨a, b, ha, hb, hab, heq⟩
        have hsub : b • (q - p) = (a • p + b • q) - (a + b) • p := by module
        rw [heq, hab, one_smul, sub_self] at hsub
        exact hpq (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt hb))).symm
      · rintro ⟨a, b, ha, hb, hab, heq⟩
        have hsub : a • (p - q) = (a • p + b • q) - (a + b) • q := by module
        rw [heq, hab, one_smul, sub_self] at hsub
        exact hpq (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt ha)))
      · intro z hz
        rw [segment_eq_image] at hz
        rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only
        rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
        · left; simp
        · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
          · right; left; simp
          · right; right; exact ⟨1 - t, t, by linarith, ht0_pos, by ring, rfl⟩
    have hOpenSegSymm : ∀ p q : R3, openSegment ℝ p q = openSegment ℝ q p :=
      openSegment_symm ℝ
    have hTriSideInter : ∀ a b c : R3, ¬ Collinear ℝ ({a, b, c} : Set R3) →
        segment ℝ a b ∩ segment ℝ b c ⊆ {b} ∧
        segment ℝ b c ∩ segment ℝ c a ⊆ {c} ∧
        segment ℝ c a ∩ segment ℝ a b ⊆ {a} ∧
        ∀ z ∈ annTriSet (a, b, c),
          ∀ p q : R3, (p, q) ∈ [(a, b), (b, c), (c, a)] →
          ∀ S : Set R3, S ⊆ ({a, b, c} : Set R3) →
          z ∈ openSegment ℝ p q → z ∈ convexHull ℝ S → p ∈ S ∧ q ∈ S := by
      intro a b c hnc
      obtain ⟨hn_pos, _, _, _, _, _, _, _, _, hDualIff, hSegIff⟩ := hTriBasis a b c hnc
      obtain ⟨hab, hbc, hca⟩ := hTriDist a b c hnc
      have ha_tri : a ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hb_tri : b ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hc_tri : c ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hseg_ab : segment ℝ a b ⊆ annTriSet (a, b, c) :=
        hSegSubHull _ a b (by simp) (by simp)
      have hseg_bc : segment ℝ b c ⊆ annTriSet (a, b, c) :=
        hSegSubHull _ b c (by simp) (by simp)
      have hseg_ca : segment ℝ c a ⊆ annTriSet (a, b, c) :=
        hSegSubHull _ c a (by simp) (by simp)
      have h1 : segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
        rintro y ⟨hy_ab, hy_bc⟩
        have hy_tri := hseg_ab hy_ab
        have he1 := (hSegIff y hy_tri).1.mp hy_ab
        rw [segment_eq_image] at hy_bc
        rcases hy_bc with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only at he1 hy_ab ⊢
        by_cases ht_zero : t = 0
        · subst ht_zero; simp
        · exfalso
          have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
          rcases lt_or_eq_of_le ht1 with ht_lt1 | rfl
          · have hc_e1 : inner ℝ (-crossR3 (crossR3 (b - a) (c - a)) (b - a)) c =
                inner ℝ (-crossR3 (crossR3 (b - a) (c - a)) (b - a)) a := by
              have hb_e1 := (hSegIff b hb_tri).1.mp (right_mem_segment ℝ a b)
              rw [inner_add_right, inner_smul_right, inner_smul_right, hb_e1] at he1
              have hlin : (1 - t) * inner ℝ (-crossR3 (crossR3 (b - a) (c - a)) (b - a)) a +
                  t * inner ℝ (-crossR3 (crossR3 (b - a) (c - a)) (b - a)) c =
                  inner ℝ (-crossR3 (crossR3 (b - a) (c - a)) (b - a)) a := he1
              have hmul : t * (inner ℝ (-crossR3 (crossR3 (b - a) (c - a)) (b - a)) c -
                  inner ℝ (-crossR3 (crossR3 (b - a) (c - a)) (b - a)) a) = 0 := by linarith
              linarith [(mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht_pos)]
            have hc_ab : c ∈ segment ℝ a b := (hSegIff c hc_tri).1.mpr hc_e1
            rw [segment_eq_image] at hc_ab
            rcases hc_ab with ⟨s, _, hcs⟩
            apply hnc
            rw [collinear_iff_of_mem (Set.mem_insert a _)]
            refine ⟨b - a, ?_⟩
            rintro p (hp | hp | hp)
            · rw [hp]; exact ⟨0, by simp⟩
            · rw [hp]; exact ⟨1, by simp⟩
            · rw [hp]; refine ⟨s, ?_⟩; dsimp only at hcs; rw [← hcs, vadd_eq_add]; module
          · simp only [sub_self, zero_smul, one_smul, zero_add] at hy_ab
            rw [segment_eq_image] at hy_ab
            rcases hy_ab with ⟨s, _, hcs⟩
            apply hnc
            rw [collinear_iff_of_mem (Set.mem_insert a _)]
            refine ⟨b - a, ?_⟩
            rintro p (hp | hp | hp)
            · rw [hp]; exact ⟨0, by simp⟩
            · rw [hp]; exact ⟨1, by simp⟩
            · rw [hp]; refine ⟨s, ?_⟩; dsimp only at hcs; rw [← hcs, vadd_eq_add]; module
      have hSubNoVert : ∀ (u₀ u₁ u₂ : R3), ¬ Collinear ℝ ({u₀, u₁, u₂} : Set R3) →
          ∀ S : Set R3, S ⊆ {u₀, u₁, u₂} →
          ∀ z ∈ openSegment ℝ u₀ u₁, z ∈ convexHull ℝ S → u₀ ∈ S ∧ u₁ ∈ S := by
        intro u₀ u₁ u₂ hnc' S hS z hz_open hz_hull
        constructor
        · by_contra hu0_not
          have hS_sub : S ⊆ {u₁, u₂} := by
            intro x hx; rcases hS hx with rfl | h | h
            · exact False.elim (hu0_not hx)
            · exact Or.inl h
            · exact Or.inr h
          have hz_12 : z ∈ segment ℝ u₁ u₂ := hHullSubSeg S u₁ u₂ hS_sub hz_hull
          rcases hz_open with ⟨α, β, hα, hβ, hαβ, rfl⟩
          rw [segment_eq_image] at hz_12
          rcases hz_12 with ⟨t, _, hzt⟩
          dsimp only at hzt
          apply hnc'
          rw [collinear_iff_of_mem (Set.mem_insert_of_mem u₀ (Set.mem_insert u₁ _))]
          refine ⟨u₂ - u₁, ?_⟩
          rintro p (hp | hp | hp)
          · rw [hp]; refine ⟨t / α, ?_⟩
            have hα_ne : α ≠ 0 := ne_of_gt hα
            have hrel : α • u₀ = (1 - t - β) • u₁ + t • u₂ := by
              calc α • u₀ = ((1 - t) • u₁ + t • u₂) - β • u₁ := by rw [hzt]; abel
                _ = (1 - t - β) • u₁ + t • u₂ := by module
            have hrel2 := congrArg (α⁻¹ • ·) hrel
            rw [inv_smul_smul₀ hα_ne, smul_add, smul_smul, smul_smul] at hrel2
            have h1tb : α⁻¹ * (1 - t - β) = 1 - t / α := by
              rw [div_eq_mul_inv]; field_simp [hα_ne]; linarith
            have h2ta : α⁻¹ * t = t / α := by ring
            rw [h1tb, h2ta] at hrel2
            rw [vadd_eq_add, hrel2]; module
          · rw [hp]; exact ⟨0, by simp⟩
          · rw [hp]; exact ⟨1, by simp⟩
        · by_contra hu1_not
          have hS_sub : S ⊆ {u₀, u₂} := by
            intro x hx; rcases hS hx with h | rfl | h
            · exact Or.inl h
            · exact False.elim (hu1_not hx)
            · exact Or.inr h
          have hz_02 : z ∈ segment ℝ u₀ u₂ := hHullSubSeg S u₀ u₂ hS_sub hz_hull
          rcases hz_open with ⟨α, β, hα, hβ, hαβ, rfl⟩
          rw [segment_eq_image] at hz_02
          rcases hz_02 with ⟨t, _, hzt⟩
          dsimp only at hzt
          apply hnc'
          rw [collinear_iff_of_mem (Set.mem_insert u₀ _)]
          refine ⟨u₂ - u₀, ?_⟩
          rintro p (hp | hp | hp)
          · rw [hp]; exact ⟨0, by simp⟩
          · rw [hp]; refine ⟨t / β, ?_⟩
            have hβ_ne : β ≠ 0 := ne_of_gt hβ
            have hrel : β • u₁ = (1 - t - α) • u₀ + t • u₂ := by
              calc β • u₁ = ((1 - t) • u₀ + t • u₂) - α • u₀ := by rw [hzt]; abel
                _ = (1 - t - α) • u₀ + t • u₂ := by module
            have hrel2 := congrArg (β⁻¹ • ·) hrel
            rw [inv_smul_smul₀ hβ_ne, smul_add, smul_smul, smul_smul] at hrel2
            have h1ta : β⁻¹ * (1 - t - α) = 1 - t / β := by
              rw [div_eq_mul_inv]; field_simp [hβ_ne]; linarith
            have h2tb : β⁻¹ * t = t / β := by ring
            rw [h1ta, h2tb] at hrel2
            rw [vadd_eq_add, hrel2]; module
          · rw [hp]; exact ⟨1, by simp⟩
      have hnc_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by
        intro hc; apply hnc; convert hc using 1; ext; simp [or_comm, or_left_comm]
      have hnc_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by
        intro hc; apply hnc; convert hc using 1; ext; simp [or_comm, or_left_comm]
      have h2 : segment ℝ b c ∩ segment ℝ c a ⊆ {c} := by
        rintro y ⟨hy_bc, hy_ca⟩
        rcases (hSegSplit b c hbc).2.2 y hy_bc with hy | hy | hy_open
        · exfalso
          rw [hy] at hy_ca
          rw [segment_eq_image] at hy_ca
          rcases hy_ca with ⟨t, _, hbt⟩
          apply hnc; rw [collinear_iff_of_mem (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))]
          refine ⟨a - c, ?_⟩
          rintro p (hp | hp | hp)
          · rw [hp]; exact ⟨1, by simp⟩
          · rw [hp]; refine ⟨t, ?_⟩; dsimp only at hbt; rw [← hbt, vadd_eq_add]; module
          · rw [hp]; exact ⟨0, by simp⟩
        · exact Set.mem_singleton_iff.mpr hy
        · exfalso
          have hmem := hSubNoVert b c a hnc_bca {c, a}
            (by intro x hx; simp at hx ⊢; tauto) y hy_open (hSegSubHull _ c a (by simp) (by simp) hy_ca)
          simp [hbc, hab.symm] at hmem
      have h3 : segment ℝ c a ∩ segment ℝ a b ⊆ {a} := by
        rintro y ⟨hy_ca, hy_ab⟩
        rcases (hSegSplit c a hca).2.2 y hy_ca with hy | hy | hy_open
        · exfalso
          rw [hy] at hy_ab
          rw [segment_eq_image] at hy_ab
          rcases hy_ab with ⟨t, _, hct⟩
          apply hnc; rw [collinear_iff_of_mem (Set.mem_insert a _)]
          refine ⟨b - a, ?_⟩
          rintro p (hp | hp | hp)
          · rw [hp]; exact ⟨0, by simp⟩
          · rw [hp]; exact ⟨1, by simp⟩
          · rw [hp]; refine ⟨t, ?_⟩; dsimp only at hct; rw [← hct, vadd_eq_add]; module
        · exact Set.mem_singleton_iff.mpr hy
        · exfalso
          have hmem := hSubNoVert c a b hnc_cab {a, b}
            (by intro x hx; simp at hx ⊢; tauto) y hy_open (hSegSubHull _ a b (by simp) (by simp) hy_ab)
          simp [hca, hbc.symm] at hmem
      refine ⟨h1, h2, h3, ?_⟩
      intro z _ p q hpq S hS hz_open hz_hull
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with h | h | h
      · obtain ⟨hp, hq⟩ := Prod.mk.inj h; rw [hp, hq] at hz_open ⊢
        exact hSubNoVert a b c hnc S hS z hz_open hz_hull
      · obtain ⟨hp, hq⟩ := Prod.mk.inj h; rw [hp, hq] at hz_open ⊢
        exact hSubNoVert b c a hnc_bca S
          (by intro x hx; have := hS hx; simp at this ⊢; tauto) z hz_open hz_hull
      · obtain ⟨hp, hq⟩ := Prod.mk.inj h; rw [hp, hq] at hz_open ⊢
        exact hSubNoVert c a b hnc_cab S
          (by intro x hx; have := hS hx; simp at this ⊢; tauto) z hz_open hz_hull
    have hVertInTri : ∀ z ∈ annSurfVerts K, ∀ Δ ∈ K,
        z ∈ annTriSet Δ → z ∈ ({Δ.1, Δ.2.1, Δ.2.2} : Set R3) := by
      intro z hzV Δ hΔ hz_Δ
      rcases (hMemSurfVerts z).mp hzV with ⟨Δ₀, hΔ₀, hz_0⟩
      have hz_Δ0 : z ∈ annTriSet Δ₀ := subset_convexHull ℝ _ (by simpa using hz_0)
      have hz_inter : z ∈ annTriSet Δ₀ ∩ annTriSet Δ := ⟨hz_Δ0, hz_Δ⟩
      rw [hInter_K Δ₀ hΔ₀ Δ hΔ] at hz_inter
      by_contra hz_not
      have hSub2 : (({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) ∩ {Δ.1, Δ.2.1, Δ.2.2}) ⊆
          ({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) \ {z} := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        intro hxz; rw [Set.mem_singleton_iff] at hxz; subst hxz; exact hz_not hx.2
      have hnc0 := hNonCol_K Δ₀ hΔ₀
      rcases hz_0 with rfl | rfl | rfl
      · have hsub_bc : ({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) \ {Δ₀.1} ⊆ {Δ₀.2.1, Δ₀.2.2} := by
          intro x hx; rcases hx.1 with rfl | h | h
          · exact False.elim (hx.2 rfl)
          · exact Or.inl h
          · exact Or.inr h
        have hz_seg : Δ₀.1 ∈ segment ℝ Δ₀.2.1 Δ₀.2.2 :=
          hHullSubSeg _ _ _ (hSub2.trans hsub_bc) hz_inter
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨t, _, ht⟩
        apply hnc0; rw [collinear_iff_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert Δ₀.2.1 _))]
        refine ⟨Δ₀.2.2 - Δ₀.2.1, ?_⟩
        rintro p (hp | hp | hp)
        · rw [hp]; refine ⟨t, ?_⟩; dsimp only at ht; rw [← ht, vadd_eq_add]; module
        · rw [hp]; exact ⟨0, by simp⟩
        · rw [hp]; exact ⟨1, by simp⟩
      · have hsub_ca : ({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) \ {Δ₀.2.1} ⊆ {Δ₀.1, Δ₀.2.2} := by
          intro x hx; rcases hx.1 with h | rfl | h
          · exact Or.inl h
          · exact False.elim (hx.2 rfl)
          · exact Or.inr h
        have hz_seg : Δ₀.2.1 ∈ segment ℝ Δ₀.1 Δ₀.2.2 :=
          hHullSubSeg _ _ _ (hSub2.trans hsub_ca) hz_inter
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨t, _, ht⟩
        apply hnc0; rw [collinear_iff_of_mem (Set.mem_insert Δ₀.1 _)]
        refine ⟨Δ₀.2.2 - Δ₀.1, ?_⟩
        rintro p (hp | hp | hp)
        · rw [hp]; exact ⟨0, by simp⟩
        · rw [hp]; refine ⟨t, ?_⟩; dsimp only at ht; rw [← ht, vadd_eq_add]; module
        · rw [hp]; exact ⟨1, by simp⟩
      · have hsub_ab : ({Δ₀.1, Δ₀.2.1, Δ₀.2.2} : Set R3) \ {Δ₀.2.2} ⊆ {Δ₀.1, Δ₀.2.1} := by
          intro x hx; rcases hx.1 with h | h | rfl
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (hx.2 rfl)
        have hz_seg : Δ₀.2.2 ∈ segment ℝ Δ₀.1 Δ₀.2.1 :=
          hHullSubSeg _ _ _ (hSub2.trans hsub_ab) hz_inter
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨t, _, ht⟩
        apply hnc0; rw [collinear_iff_of_mem (Set.mem_insert Δ₀.1 _)]
        refine ⟨Δ₀.2.1 - Δ₀.1, ?_⟩
        rintro p (hp | hp | hp)
        · rw [hp]; exact ⟨0, by simp⟩
        · rw [hp]; exact ⟨1, by simp⟩
        · rw [hp]; refine ⟨t, ?_⟩; dsimp only at ht; rw [← ht, vadd_eq_add]; module
    have hEdgeSideMatch : ∀ (Δ Δ' : AnnTri3), Δ ∈ K → Δ' ∈ K →
        ∀ e : R3 × R3, e ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
        (annTriSet Δ' ∩ openSegment ℝ e.1 e.2).Nonempty →
        e ∈ [(Δ'.1, Δ'.2.1), (Δ'.2.1, Δ'.2.2), (Δ'.2.2, Δ'.1)] ∨
        (e.2, e.1) ∈ [(Δ'.1, Δ'.2.1), (Δ'.2.1, Δ'.2.2), (Δ'.2.2, Δ'.1)] := by
      intro Δ Δ' hΔ hΔ' e he ⟨z, hz_Δ', hz_open⟩
      have hz_Δ : z ∈ annTriSet Δ := by
        have hsub := openSegment_subset_segment ℝ e.1 e.2 hz_open
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hSegSubHull _ Δ.1 Δ.2.1 (by simp) (by simp) hsub
        · exact hSegSubHull _ Δ.2.1 Δ.2.2 (by simp) (by simp) hsub
        · exact hSegSubHull _ Δ.2.2 Δ.1 (by simp) (by simp) hsub
      have hz_hull : z ∈ convexHull ℝ (({Δ.1, Δ.2.1, Δ.2.2} : Set R3) ∩ {Δ'.1, Δ'.2.1, Δ'.2.2}) := by
        rw [← hInter_K Δ hΔ Δ' hΔ']
        exact ⟨hz_Δ, hz_Δ'⟩
      obtain ⟨he1_in, he2_in⟩ := (hTriSideInter Δ.1 Δ.2.1 Δ.2.2 (hNonCol_K Δ hΔ)).2.2.2
        z hz_Δ e.1 e.2 he _ Set.inter_subset_left hz_open hz_hull
      have he_ne : e.1 ≠ e.2 := hDirNe e (List.mem_flatMap.mpr ⟨Δ, hΔ, he⟩)
      have h1' := he1_in.2; have h2' := he2_in.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1' h2'
      rcases e with ⟨p, q⟩
      dsimp only at he_ne h1' h2' ⊢
      rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
      all_goals (try exact False.elim (he_ne rfl))
      all_goals simp
    have hEdgeChar : ∀ e ∈ annDirEdges K,
        (e ∈ annBdryEdges K →
          ∃ Δ ∈ K,
            e ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] ∧
            (∀ Δ' ∈ K, (annTriSet Δ' ∩ openSegment ℝ e.1 e.2).Nonempty → Δ' = Δ)) ∧
        (e ∉ annBdryEdges K →
          (e.2, e.1) ∈ annDirEdges K ∧
          ∃ Δ₁ ∈ K, ∃ Δ₂ ∈ K, Δ₁ ≠ Δ₂ ∧
            e ∈ [(Δ₁.1, Δ₁.2.1), (Δ₁.2.1, Δ₁.2.2), (Δ₁.2.2, Δ₁.1)] ∧
            (e.2, e.1) ∈ [(Δ₂.1, Δ₂.2.1), (Δ₂.2.1, Δ₂.2.2), (Δ₂.2.2, Δ₂.1)] ∧
            (∀ Δ₃ ∈ K, (annTriSet Δ₃ ∩ openSegment ℝ e.1 e.2).Nonempty →
              Δ₃ = Δ₁ ∨ Δ₃ = Δ₂) ∧
            (∀ p₀ ∈ segment ℝ e.1 e.2, ∀ p₁ ∈ segment ℝ e.1 e.2, p₀ ≠ p₁ →
              ∀ q₁ ∈ annTriSet Δ₁ \ segment ℝ e.1 e.2,
              ∀ q₂ ∈ annTriSet Δ₂ \ segment ℝ e.1 e.2,
                inner ℝ (crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1))
                  (crossR3 (p₁ - p₀) (q₁ - p₀)) *
                inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1))
                  (crossR3 (p₁ - p₀) (q₂ - p₀)) < 0)) := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨Δ₁, hΔ₁, he₁⟩
      constructor
      · intro he_bdry
        have hno_rev : (e.2, e.1) ∉ annDirEdges K := ((hBdry_iff e).mp he_bdry).2
        refine ⟨Δ₁, hΔ₁, he₁, ?_⟩
        intro Δ' hΔ' hne_inter
        rcases hEdgeSideMatch Δ₁ Δ' hΔ₁ hΔ' e he₁ hne_inter with hsame | hrev
        · exact hDirUniqTri Δ' hΔ' Δ₁ hΔ₁ e hsame he₁
        · exact False.elim (hno_rev (List.mem_flatMap.mpr ⟨Δ', hΔ', hrev⟩))
      · intro he_not_bdry
        have hrev_in : (e.2, e.1) ∈ annDirEdges K := by
          by_contra hnr
          exact he_not_bdry ((hBdry_iff e).mpr ⟨he, hnr⟩)
        rcases List.mem_flatMap.mp hrev_in with ⟨Δ₂, hΔ₂, he₂⟩
        have hne12 : Δ₁ ≠ Δ₂ := by
          intro hEq; subst hEq
          have he_ne := hDirNe e he
          obtain ⟨hab, hbc, hca⟩ := hTriDist Δ₁.1 Δ₁.2.1 Δ₁.2.2 (hNonCol_K Δ₁ hΔ₁)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
          rcases e with ⟨p, q⟩
          dsimp only at he_ne he₂
          rcases he₁ with h1 | h1 | h1 <;> rcases he₂ with h2 | h2 | h2
          all_goals simp only [Prod.mk.injEq] at h1 h2
          all_goals (try exact he_ne (h1.1.trans h2.1.symm))
          all_goals (try exact hab (h1.2.symm.trans h2.1))
          all_goals (try exact hbc (h1.2.symm.trans h2.1))
          all_goals (try exact hca (h1.2.symm.trans h2.1))
          all_goals (try exact hab (h2.2.symm.trans h1.1))
          all_goals (try exact hbc (h2.2.symm.trans h1.1))
          all_goals (try exact hca (h2.2.symm.trans h1.1))
        refine ⟨hrev_in, Δ₁, hΔ₁, Δ₂, hΔ₂, hne12, he₁, he₂, ?_, ?_⟩
        · intro Δ₃ hΔ₃ hne_inter
          rcases hEdgeSideMatch Δ₁ Δ₃ hΔ₁ hΔ₃ e he₁ hne_inter with hsame | hrev
          · exact Or.inl (hDirUniqTri Δ₃ hΔ₃ Δ₁ hΔ₁ e hsame he₁)
          · exact Or.inr (hDirUniqTri Δ₃ hΔ₃ Δ₂ hΔ₂ (e.2, e.1) hrev he₂)
        · intro p₀ hp₀ p₁ hp₁ hp01 q₁ hq₁ q₂ hq₂
          rcases e with ⟨P, Q⟩
          dsimp only at hp₀ hp₁ hq₁ hq₂ he₁ he₂
          rw [segment_eq_image] at hp₀ hp₁
          rcases hp₀ with ⟨t₀, _, rfl⟩
          rcases hp₁ with ⟨t₁, _, rfl⟩
          dsimp only at hp01 ⊢
          let lam := t₁ - t₀
          have hp_diff : ((1 - t₁) • P + t₁ • Q) - ((1 - t₀) • P + t₀ • Q) = lam • (Q - P) := by
            dsimp [lam]; module
          have hlam_ne : lam ≠ 0 := by
            intro h0; apply hp01
            have ht : t₁ = t₀ := sub_eq_zero.mp h0
            rw [ht]
          have hOneSide : ∀ (Δ : AnnTri3) (A B : R3),
              Δ ∈ K → (A, B) ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)] →
              ∀ q ∈ annTriSet Δ \ segment ℝ A B,
              ∃ (N : R3) (β : ℝ),
                N = crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) ∧
                0 < inner ℝ N N ∧ 0 < β ∧
                ∀ (c : ℝ) (x₀ : R3), x₀ ∈ segment ℝ A B →
                  inner ℝ N (crossR3 (c • (B - A)) (q - x₀)) = c * β * inner ℝ N N := by
            intro Δ A B hΔ hab_side q hq
            have hncΔ := hNonCol_K Δ hΔ
            have hShift : ∃ R : R3,
                ¬ Collinear ℝ ({A, B, R} : Set R3) ∧
                annTriSet Δ = annTriSet (A, B, R) ∧
                crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) = crossR3 (B - A) (R - A) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hab_side
              rcases hab_side with h | h | h
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨Δ.2.2, hncΔ, rfl, rfl⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                refine ⟨Δ.1, ?_, ?_, ?_⟩
                · intro hc; apply hncΔ; convert hc using 1; ext; simp [or_comm, or_left_comm]
                · dsimp [annTriSet]; congr 1; ext; simp [or_comm, or_left_comm]
                · ext i; fin_cases i <;> (dsimp [crossR3, BraidClosure.mkR3]; norm_num; ring)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                refine ⟨Δ.2.1, ?_, ?_, ?_⟩
                · intro hc; apply hncΔ; convert hc using 1; ext; simp [or_comm, or_left_comm]
                · dsimp [annTriSet]; congr 1; ext; simp [or_comm, or_left_comm]
                · ext i; fin_cases i <;> (dsimp [crossR3, BraidClosure.mkR3]; norm_num; ring)
            obtain ⟨R, hncR, hTriEq, hNormEq⟩ := hShift
            obtain ⟨hn_pos, _, _, _, _, _, _, _, _, hDualIff, hSegIff⟩ := hTriBasis A B R hncR
            let N := crossR3 (B - A) (R - A)
            let e1_R := -crossR3 N (B - A)
            let e3_R := -crossR3 N (A - R)
            let α := -inner ℝ e3_R (q - A) / inner ℝ N N
            let β := -inner ℝ e1_R (q - A) / inner ℝ N N
            let γ := inner ℝ N (q - A) / inner ℝ N N
            have hq_abr : q ∈ annTriSet (A, B, R) := hTriEq ▸ hq.1
            have hq_dual : q - A = α • (B - A) + β • (R - A) + γ • N := (hDualIff q).1
            obtain ⟨hNq, he1q, _, _⟩ := (hDualIff q).2.mp hq_abr
            have hγ0 : γ = 0 := by
              dsimp [γ]; rw [inner_sub_right (𝕜 := ℝ), hNq, sub_self, zero_div]
            have hβ_nn : 0 ≤ β := by
              dsimp [β]; apply div_nonneg _ (le_of_lt hn_pos)
              have hdiff := inner_sub_right (𝕜 := ℝ) e1_R q A
              linarith
            have hβ_ne : β ≠ 0 := by
              intro hβ0
              apply hq.2
              apply (hSegIff q hq_abr).1.mpr
              dsimp [β] at hβ0
              have hnum : -inner ℝ e1_R (q - A) = 0 :=
                (div_eq_zero_iff.mp hβ0).resolve_right (ne_of_gt hn_pos)
              linarith [inner_sub_right (𝕜 := ℝ) e1_R q A]
            have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn hβ_ne.symm
            refine ⟨crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1), β, rfl, hNormEq ▸ hn_pos, hβ_pos, ?_⟩
            intro c x₀ hx₀
            rw [segment_eq_image] at hx₀
            rcases hx₀ with ⟨s, _, rfl⟩
            dsimp only
            have hqx : q - ((1 - s) • A + s • B) = (α - s) • (B - A) + β • (R - A) := by
              have hqx1 : q - ((1 - s) • A + s • B) = (q - A) - s • (B - A) := by module
              rw [hqx1, hq_dual, hγ0, zero_smul, add_zero]
              module
            rw [hNormEq, hqx]
            dsimp [N, crossR3, BraidClosure.mkR3]
            simp only [hInner]
            norm_num; ring
          have hp₀_seg : (1 - t₀) • P + t₀ • Q ∈ segment ℝ P Q := by
            rw [segment_eq_image]; exact ⟨t₀, ‹_›, rfl⟩
          have hp₀_seg_rev : (1 - t₀) • P + t₀ • Q ∈ segment ℝ Q P := by
            rwa [segment_symm]
          have hq₂_rev : q₂ ∈ annTriSet Δ₂ \ segment ℝ Q P := by
            rwa [segment_symm]
          obtain ⟨N₁, β₁, rfl, hN1_pos, hβ1_pos, hForm1⟩ := hOneSide Δ₁ P Q hΔ₁ he₁ q₁ hq₁
          obtain ⟨N₂, β₂, rfl, hN2_pos, hβ2_pos, hForm2⟩ := hOneSide Δ₂ Q P hΔ₂ he₂ q₂ hq₂_rev
          rw [hp_diff]
          have hval1 := hForm1 lam ((1 - t₀) • P + t₀ • Q) hp₀_seg
          have hneg_lam : lam • (Q - P) = (-lam) • (P - Q) := by module
          have hval2 : inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1))
              (crossR3 (lam • (Q - P)) (q₂ - ((1 - t₀) • P + t₀ • Q))) =
              (-lam) * β₂ * inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1))
                (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)) := by
            rw [hneg_lam]
            exact hForm2 (-lam) ((1 - t₀) • P + t₀ • Q) hp₀_seg_rev
          rw [hval1, hval2]
          have hlam_sq : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam_ne
          have hprod_pos : 0 < lam ^ 2 * β₁ * β₂ *
              inner ℝ (crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1))
                (crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)) *
              inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1))
                (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)) := by positivity
          linarith
    have hUndirInDir : ∀ e ∈ undirEdges, e ∈ annDirEdges K := by
      intro e he
      rcases List.mem_append.mp he with hb | hi
      · exact ((hBdry_iff e).mp hb).1
      · exact ((hInt_iff e).mp hi).1
    have hEdgeToUndir : ∀ e ∈ annDirEdges K,
        (e ∈ undirEdges ∧ (e.2, e.1) ∉ undirEdges) ∨
        ((e.2, e.1) ∈ undirEdges ∧ e ∉ undirEdges) := by
      intro e he
      have hne := hDirNe e he
      by_cases hb : e ∈ annBdryEdges K
      · left
        refine ⟨List.mem_append_left _ hb, ?_⟩
        intro hrev_u
        exact ((hBdry_iff e).mp hb).2 (hUndirInDir (e.2, e.1) hrev_u)
      · have hrev_dir : (e.2, e.1) ∈ annDirEdges K := (hEdgeChar e he).2 hb |>.1
        have hrev_nb : (e.2, e.1) ∉ annBdryEdges K := by
          intro hrb; exact ((hBdry_iff (e.2, e.1)).mp hrb).2 he
        by_cases hlex : lexLeR3 e.1 e.2
        · left
          refine ⟨List.mem_append_right _ ((hInt_iff e).mpr ⟨he, hrev_dir, hlex⟩), ?_⟩
          intro hrev_u
          rcases List.mem_append.mp hrev_u with hrb | hri
          · exact hrev_nb hrb
          · exact hne (hLexAnti e.1 e.2 hlex ((hInt_iff (e.2, e.1)).mp hri).2.2)
        · right
          have hlex_rev : lexLeR3 e.2 e.1 := (hLexTotal e.1 e.2).resolve_left hlex
          refine ⟨List.mem_append_right _ ((hInt_iff (e.2, e.1)).mpr ⟨hrev_dir, he, hlex_rev⟩), ?_⟩
          intro hu
          rcases List.mem_append.mp hu with hb' | hi'
          · exact hb hb'
          · exact hlex ((hInt_iff e).mp hi').2.2
    have hVertNoOpenSeg : ∀ z ∈ annSurfVerts K, ∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2 := by
      intro z hzV e he hz_open
      have he_dir := hUndirInDir e he
      have he_ne := hDirNe e he_dir
      rcases List.mem_flatMap.mp he_dir with ⟨Δ, hΔ, he_side⟩
      have hz_seg := openSegment_subset_segment ℝ e.1 e.2 hz_open
      have hz_Δ : z ∈ annTriSet Δ := by
        have hsub := he_side
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
        rcases hsub with rfl | rfl | rfl
        · exact hSegSubHull _ Δ.1 Δ.2.1 (by simp) (by simp) hz_seg
        · exact hSegSubHull _ Δ.2.1 Δ.2.2 (by simp) (by simp) hz_seg
        · exact hSegSubHull _ Δ.2.2 Δ.1 (by simp) (by simp) hz_seg
      have hz_VΔ := hVertInTri z hzV Δ hΔ hz_Δ
      have hSubZ : ({z} : Set R3) ⊆ {Δ.1, Δ.2.1, Δ.2.2} :=
        fun x hx => Set.mem_singleton_iff.mp hx ▸ hz_VΔ
      obtain ⟨he1_z, he2_z⟩ := (hTriSideInter Δ.1 Δ.2.1 Δ.2.2 (hNonCol_K Δ hΔ)).2.2.2
        z hz_Δ e.1 e.2 he_side {z} hSubZ hz_open (subset_convexHull ℝ {z} (Set.mem_singleton z))
      exact he_ne ((Set.mem_singleton_iff.mp he1_z).trans (Set.mem_singleton_iff.mp he2_z).symm)
    have hVertNoTriOpen : ∀ z ∈ annSurfVerts K, ∀ Δ ∈ K, z ∉ triOpen Δ := by
      intro z hzV Δ hΔ ⟨hz_Δ, hz_nb⟩
      rcases hVertInTri z hzV Δ hΔ hz_Δ with rfl | rfl | rfl
      · exact hz_nb (Or.inl (Or.inl (left_mem_segment ℝ _ _)))
      · exact hz_nb (Or.inl (Or.inr (left_mem_segment ℝ _ _)))
      · exact hz_nb (Or.inr (left_mem_segment ℝ _ _))
    have hOpenSegNoTriOpen : ∀ e ∈ undirEdges, ∀ z ∈ openSegment ℝ e.1 e.2, ∀ Δ ∈ K, z ∉ triOpen Δ := by
      intro e he z hz_open Δ hΔ ⟨hz_Δ, hz_nb⟩
      have he_dir := hUndirInDir e he
      rcases List.mem_flatMap.mp he_dir with ⟨Δ₀, hΔ₀, he_side₀⟩
      rcases hEdgeSideMatch Δ₀ Δ hΔ₀ hΔ e he_side₀ ⟨z, hz_Δ, hz_open⟩ with hsame | hrev
      · have hz_seg := openSegment_subset_segment ℝ e.1 e.2 hz_open
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsame
        rcases hsame with rfl | rfl | rfl
        · exact hz_nb (Or.inl (Or.inl hz_seg))
        · exact hz_nb (Or.inl (Or.inr hz_seg))
        · exact hz_nb (Or.inr hz_seg)
      · have hz_seg : z ∈ segment ℝ e.2 e.1 :=
          segment_symm ℝ e.1 e.2 ▸ openSegment_subset_segment ℝ e.1 e.2 hz_open
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrev
        rcases hrev with h | h | h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact hz_nb (Or.inl (Or.inl (h1 ▸ h2 ▸ hz_seg)))
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact hz_nb (Or.inl (Or.inr (h1 ▸ h2 ▸ hz_seg)))
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact hz_nb (Or.inr (h1 ▸ h2 ▸ hz_seg))
    have hOpenSegUniq : ∀ e₁ ∈ undirEdges, ∀ e₂ ∈ undirEdges, ∀ z : R3,
        z ∈ openSegment ℝ e₁.1 e₁.2 → z ∈ openSegment ℝ e₂.1 e₂.2 → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ z hz1 hz2
      have hd1 := hUndirInDir e₁ he₁
      have hd2 := hUndirInDir e₂ he₂
      rcases List.mem_flatMap.mp hd1 with ⟨Δ₁, hΔ₁, hs1⟩
      rcases List.mem_flatMap.mp hd2 with ⟨Δ₂, hΔ₂, hs2⟩
      have hz_Δ₂ : z ∈ annTriSet Δ₂ := by
        have hsub := openSegment_subset_segment ℝ e₂.1 e₂.2 hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
        rcases hs2 with rfl | rfl | rfl
        · exact hSegSubHull _ Δ₂.1 Δ₂.2.1 (by simp) (by simp) hsub
        · exact hSegSubHull _ Δ₂.2.1 Δ₂.2.2 (by simp) (by simp) hsub
        · exact hSegSubHull _ Δ₂.2.2 Δ₂.1 (by simp) (by simp) hsub
      have hSameTriSide : ∀ (Δ : AnnTri3), Δ ∈ K →
          ∀ f₁ ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)],
          ∀ f₂ ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)],
          z ∈ openSegment ℝ f₁.1 f₁.2 → z ∈ openSegment ℝ f₂.1 f₂.2 → f₁ = f₂ := by
        intro Δ hΔ f₁ hf₁ f₂ hf₂ hzf1 hzf2
        obtain ⟨hab, hbc, hca⟩ := hTriDist Δ.1 Δ.2.1 Δ.2.2 (hNonCol_K Δ hΔ)
        obtain ⟨h12, h23, h31, _⟩ := hTriSideInter Δ.1 Δ.2.1 Δ.2.2 (hNonCol_K Δ hΔ)
        have hs_f1 := openSegment_subset_segment ℝ f₁.1 f₁.2 hzf1
        have hs_f2 := openSegment_subset_segment ℝ f₂.1 f₂.2 hzf2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf₁ hf₂
        rcases hf₁ with rfl | rfl | rfl <;> rcases hf₂ with rfl | rfl | rfl
        · rfl
        · exact False.elim ((hSegSplit _ _ hab).2.1 (Set.mem_singleton_iff.mp (h12 ⟨hs_f1, hs_f2⟩) ▸ hzf1))
        · exact False.elim ((hSegSplit _ _ hab).1 (Set.mem_singleton_iff.mp (h31 ⟨hs_f2, hs_f1⟩) ▸ hzf1))
        · exact False.elim ((hSegSplit _ _ hab).2.1 (Set.mem_singleton_iff.mp (h12 ⟨hs_f2, hs_f1⟩) ▸ hzf2))
        · rfl
        · exact False.elim ((hSegSplit _ _ hbc).2.1 (Set.mem_singleton_iff.mp (h23 ⟨hs_f1, hs_f2⟩) ▸ hzf1))
        · exact False.elim ((hSegSplit _ _ hab).1 (Set.mem_singleton_iff.mp (h31 ⟨hs_f1, hs_f2⟩) ▸ hzf2))
        · exact False.elim ((hSegSplit _ _ hbc).2.1 (Set.mem_singleton_iff.mp (h23 ⟨hs_f2, hs_f1⟩) ▸ hzf2))
        · rfl
      rcases hEdgeSideMatch Δ₁ Δ₂ hΔ₁ hΔ₂ e₁ hs1 ⟨z, hz_Δ₂, hz1⟩ with hsame | hrev
      · exact hSameTriSide Δ₂ hΔ₂ e₁ hsame e₂ hs2 hz1 hz2
      · have hz1_rev : z ∈ openSegment ℝ e₁.2 e₁.1 := hOpenSegSymm e₁.1 e₁.2 ▸ hz1
        have hrev_eq : (e₁.2, e₁.1) = e₂ := hSameTriSide Δ₂ hΔ₂ (e₁.2, e₁.1) hrev e₂ hs2 hz1_rev hz2
        exfalso
        rcases hEdgeToUndir e₁ hd1 with ⟨_, hnot⟩ | ⟨_, hnot⟩
        · exact hnot (hrev_eq.symm ▸ he₂)
        · exact hnot he₁
    have hStrata : ∀ z ∈ annSurfCarrier K,
        (z ∈ annSurfVerts K ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K ∧
          (∃! e : R3 × R3, e ∈ undirEdges ∧ z ∈ openSegment ℝ e.1 e.2) ∧
          (∀ Δ ∈ K, z ∉ triOpen Δ)) ∨
        (z ∉ annSurfVerts K ∧
          (∀ e ∈ undirEdges, z ∉ openSegment ℝ e.1 e.2) ∧
          (∃! Δ : AnnTri3, Δ ∈ K ∧ z ∈ triOpen Δ)) := by
      intro z ⟨Δ, hΔ, hz_Δ⟩
      by_cases hzV : z ∈ annSurfVerts K
      · exact Or.inl ⟨hzV, hVertNoOpenSeg z hzV, hVertNoTriOpen z hzV⟩
      · by_cases hzBdry : z ∈ segment ℝ Δ.1 Δ.2.1 ∪ segment ℝ Δ.2.1 Δ.2.2 ∪ segment ℝ Δ.2.2 Δ.1
        · right; left
          obtain ⟨hab, hbc, hca⟩ := hTriDist Δ.1 Δ.2.1 Δ.2.2 (hNonCol_K Δ hΔ)
          have hVΔ_in : Δ.1 ∈ annSurfVerts K ∧ Δ.2.1 ∈ annSurfVerts K ∧ Δ.2.2 ∈ annSurfVerts K :=
            ⟨(hMemSurfVerts Δ.1).mpr ⟨Δ, hΔ, Or.inl rfl⟩,
             (hMemSurfVerts Δ.2.1).mpr ⟨Δ, hΔ, Or.inr (Or.inl rfl)⟩,
             (hMemSurfVerts Δ.2.2).mpr ⟨Δ, hΔ, Or.inr (Or.inr rfl)⟩⟩
          have hSideOpen : ∃ d ∈ [(Δ.1, Δ.2.1), (Δ.2.1, Δ.2.2), (Δ.2.2, Δ.1)],
              z ∈ openSegment ℝ d.1 d.2 := by
            rcases hzBdry with (h12 | h23) | h31
            · rcases (hSegSplit _ _ hab).2.2 z h12 with rfl | rfl | ho
              · exact False.elim (hzV hVΔ_in.1)
              · exact False.elim (hzV hVΔ_in.2.1)
              · exact ⟨(Δ.1, Δ.2.1), by simp, ho⟩
            · rcases (hSegSplit _ _ hbc).2.2 z h23 with rfl | rfl | ho
              · exact False.elim (hzV hVΔ_in.2.1)
              · exact False.elim (hzV hVΔ_in.2.2)
              · exact ⟨(Δ.2.1, Δ.2.2), by simp, ho⟩
            · rcases (hSegSplit _ _ hca).2.2 z h31 with rfl | rfl | ho
              · exact False.elim (hzV hVΔ_in.2.2)
              · exact False.elim (hzV hVΔ_in.1)
              · exact ⟨(Δ.2.2, Δ.1), by simp, ho⟩
          obtain ⟨d, hd_side, hzd_open⟩ := hSideOpen
          have hd_dir : d ∈ annDirEdges K := List.mem_flatMap.mpr ⟨Δ, hΔ, hd_side⟩
          have hExUndir : ∃ e ∈ undirEdges, z ∈ openSegment ℝ e.1 e.2 := by
            rcases hEdgeToUndir d hd_dir with ⟨hu, _⟩ | ⟨hru, _⟩
            · exact ⟨d, hu, hzd_open⟩
            · exact ⟨(d.2, d.1), hru, hOpenSegSymm d.1 d.2 ▸ hzd_open⟩
          obtain ⟨e₀, he₀_u, hze₀⟩ := hExUndir
          refine ⟨hzV, ⟨e₀, ⟨he₀_u, hze₀⟩, fun e' ⟨he'_u, hze'⟩ =>
            hOpenSegUniq e' he'_u e₀ he₀_u z hze' hze₀⟩,
            hOpenSegNoTriOpen e₀ he₀_u z hze₀⟩
        · right; right
          have hz_openΔ : z ∈ triOpen Δ := ⟨hz_Δ, hzBdry⟩
          refine ⟨hzV, fun e he hze => hOpenSegNoTriOpen e he z hze Δ hΔ hz_openΔ,
            ⟨Δ, ⟨hΔ, hz_openΔ⟩, ?_⟩⟩
          intro Δ' ⟨hΔ', hz_openΔ'⟩
          by_contra hne
          exact Set.disjoint_left.mp (hPairProps Δ' hΔ' Δ hΔ hne).2.2 hz_openΔ' hz_openΔ
    exact ⟨hNodup_undir, hChiEq, hPairProps, hStrata, hEdgeChar⟩
  have hW_in_open : W_core ⊆ openCube3 R_box := by
    intro z hz
    rw [hSplit.2.2.2.1] at hz
    rcases Set.mem_iUnion₂.mp hz with ⟨τ, hτ, hz_face⟩
    exact hSplit.2.2.2.2.2.1 τ hτ hz_face
  have hInBox_Kc : ∀ Δ ∈ K_core, annTriSet Δ ⊆ openCube3 R_box := by
    intro Δ hΔ z hz
    apply hW_in_open
    apply hF_sub
    rw [hF_eq]
    exact ⟨Δ, hΔ, hz⟩
  have hTriSubdiv := fun (Δ : AnnTri3) (hΔ : Δ ∈ K_core) =>
    flat_triangle_arr_subdiv_sweep_euler_and_local_links planes_core R_box Δ
      hGrid hPoset hEuler (hOri_Kc.2.2.1 Δ hΔ) (hInBox_Kc Δ hΔ)
      (hTriBasis Δ.1 Δ.2.1 Δ.2.2 (hOri_Kc.2.2.1 Δ hΔ)) (hTriPlanes Δ hΔ)
  have hFaceF : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ F_core →
      arrClosedFace planes_core R_box σ ⊆ F_core := by
    intro σ hσ hbF
    rw [hF_eq] at hbF ⊢
    rcases hbF with ⟨Δ, hΔ, hbΔ⟩
    have hSubΔ : arrClosedFace planes_core R_box σ ⊆ annTriSet Δ :=
      ((hTriSubdiv Δ hΔ).1 σ hσ hbΔ).1
    exact fun z hz => ⟨Δ, hΔ, hSubΔ hz⟩
  have hPosetAndBdry :
      (∀ s ∈ combManSimps K₀,
        (∃ f_b ∈ K₀.oldBdry, s ⊆ f_b) ↔ ∀ v ∈ s, K₀.pos v ∈ W_core \ interior W_core) ∧
      (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) ∧
      (∀ v ∈ V_S₀, K₀.pos v ∈ W_core \ interior W_core ↔ |Φ_step (K₀.pos v) 0| = ℓ₂) ∧
      (∀ u w : Fin K₀.n,
        arrSignLe (arrVertOf planes_core R_box chambers_W u)
                  (arrVertOf planes_core R_box chambers_W w) →
        w ∈ V_S₀ → u ∈ V_S₀) ∧
      (∀ s ∈ combManSimps K₀, s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core) ∧
      (∀ σ ∈ arrRealizable planes_core R_box,
        arrBary planes_core R_box σ ∈ F_core →
        σ ∈ arrActiveVerts planes_core R_box chambers_W) := by
    clear hTriBasis hCoplanarSign hFanCrit hSurfStrata hTriSubdiv hGrid hEuler
      hOri_Kc hNe_Kc hF_eq hKc_bdry_le hKc_bdry_ge hRk2_int hTriPlanes hW_in_open hInBox_Kc
    let Φ := arrVertOf planes_core R_box chambers_W
    rcases hSplit with ⟨hChW_ne, _hDisj_ch, hUnion_ch, hW_eq, hCompl_eq, hChW_in_box, _, _⟩
    rcases hPoset with ⟨hLe_refl, hLe_trans, _hLe_anti, _hPtSign, hMemFace_iff, hSubFace_iff,
      hFaceProps, _, _, hBaryProps, _, _, _, _, _, _, _, _, _, _, hCombBundle⟩
    have hChW_rk3 : ∀ τ ∈ chambers_W,
        τ ∈ arrRealizable planes_core R_box ∧ arrRank planes_core τ = 3 := by
      intro τ hτ
      have hmem : τ ∈ chambers_W ∪ chambers_out := Finset.mem_union_left _ hτ
      rw [hUnion_ch] at hmem
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem
    have hChOut_rk3 : ∀ τ ∈ chambers_out,
        τ ∈ arrRealizable planes_core R_box ∧ arrRank planes_core τ = 3 := by
      intro τ hτ
      have hmem : τ ∈ chambers_W ∪ chambers_out := Finset.mem_union_right _ hτ
      rw [hUnion_ch] at hmem
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem
    obtain ⟨hAct_iff, _hInj_Φ, _hImg_Φ, hPos_v, _hTets_ne, _hTets_nodup, _hVert_tet,
        _hDet_pos, hInj_gm, hImg_gm, _hNewBdry, hOldBdry_iff, hTetFlags, _hFace2Tri⟩ :=
      hCombBundle chambers_W hChW_ne hChW_rk3
    have hW_in_open' : W_core ⊆ openCube3 R_box := by
      intro z hz
      rw [hW_eq] at hz
      rcases Set.mem_iUnion₂.mp hz with ⟨τ, hτ, hz_face⟩
      exact hChW_in_box τ hτ hz_face
    have hOpen_sub_closed : openCube3 R_box ⊆ closedCube3 R_box :=
      fun _ hx i => le_of_lt (hx i)
    have hBary_in_face : ∀ σ ∈ arrRealizable planes_core R_box,
        arrBary planes_core R_box σ ∈ arrClosedFace planes_core R_box σ := by
      intro σ hσ
      have hrel := (hBaryProps σ hσ).2.2.1
      rw [(hBaryProps σ hσ).2.2.2]
      exact subset_closure hrel
    have hVertReal : ∀ v : Fin K₀.n, Φ v ∈ arrRealizable planes_core R_box :=
      fun v => ((hAct_iff (Φ v)).mp (hPos_v v).1).1
    have hSingleMem : ∀ (v : Fin K₀.n) (f : Finset (Fin K₀.n)), v ∈ f →
        Pi.single v (1 : ℝ) ∈ simplexCarrier K₀.n f ∧
        K₀.geomMap (Pi.single v (1 : ℝ)) = K₀.pos v := by
      intro v f hv
      refine ⟨⟨fun i => ?_, by simp, fun i hi => ?_⟩, ?_⟩
      · by_cases h : i = v <;> simp [h]
      · have hne : i ≠ v := fun h => hi (h ▸ hv)
        simp [hne]
      · simp [CombMan3.geomMap, Pi.single_apply]
    have hMaxChain : ∀ s ∈ combManSimps K₀,
        s.Nonempty ∧ (∃ t ∈ K₀.tets, s ⊆ tetFinset t) ∧
        ∃ u_max ∈ s, ∀ v ∈ s, arrSignLe (Φ v) (Φ u_max) := by
      intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨t, ht_fin, hs_er⟩
      have ht : t ∈ K₀.tets := List.mem_toFinset.mp ht_fin
      have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs_er).1
      have hs_sub : s ⊆ tetFinset t := Finset.mem_powerset.mp (Finset.mem_erase.mp hs_er).2
      obtain ⟨_, F, hF_mem, hImg_t⟩ :=
        (hTetFlags (tetFinset t)).mp (List.mem_map_of_mem ht)
      have hIsF : IsArrFlag4 planes_core R_box chambers_W F :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_mem).2
      obtain ⟨_, _, _, _, hrk0, hrk1, hrk2, hrk3, hle01, hle12, hle23⟩ := hIsF
      have hChainLe : ∀ {a b : ArrSign planes_core.length},
          a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_core.length)) →
          b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_core.length)) →
          arrRank planes_core a ≤ arrRank planes_core b → arrSignLe a b := by
        intro a b ha hb hrk
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have h02 : arrSignLe F.1 F.2.2.1 := hLe_trans _ _ _ hle01 hle12
        have h03 : arrSignLe F.1 F.2.2.2 := hLe_trans _ _ _ h02 hle23
        have h13 : arrSignLe F.2.1 F.2.2.2 := hLe_trans _ _ _ hle12 hle23
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact hLe_refl _
        · exact hle01
        · exact h02
        · exact h03
        · omega
        · exact hLe_refl _
        · exact hle12
        · exact h13
        · omega
        · omega
        · exact hLe_refl _
        · exact hle23
        · omega
        · omega
        · omega
        · exact hLe_refl _
      obtain ⟨u_max, hu_max_in, hu_max_ge⟩ :=
        Finset.exists_max_image s (fun v => arrRank planes_core (Φ v)) hs_ne
      refine ⟨hs_ne, ⟨t, ht, hs_sub⟩, u_max, hu_max_in, ?_⟩
      intro v hv
      have hv_img : Φ v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_core.length)) := by
        rw [← hImg_t]
        exact Finset.mem_image_of_mem Φ (hs_sub hv)
      have hum_img : Φ u_max ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_core.length)) := by
        rw [← hImg_t]
        exact Finset.mem_image_of_mem Φ (hs_sub hu_max_in)
      exact hChainLe hv_img hum_img (hu_max_ge v hv)
    have hC2 : ∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core := by
      intro v
      simp only [V_S₀, Finset.mem_filter, Finset.mem_univ, true_and, @decide_eq_true_eq]
    have hC3 : ∀ v ∈ V_S₀, K₀.pos v ∈ W_core \ interior W_core ↔ |Φ_step (K₀.pos v) 0| = ℓ₂ :=
      fun v hv => hF_bdry (K₀.pos v) ((hC2 v).mp hv)
    have hC4 : ∀ u w : Fin K₀.n, arrSignLe (Φ u) (Φ w) → w ∈ V_S₀ → u ∈ V_S₀ := by
      intro u w hle hw
      rw [hC2] at hw ⊢
      rw [(hPos_v w).2] at hw
      have hSub_w : arrClosedFace planes_core R_box (Φ w) ⊆ F_core :=
        hFaceF (Φ w) (hVertReal w) hw
      have hSub_uw : arrClosedFace planes_core R_box (Φ u) ⊆ arrClosedFace planes_core R_box (Φ w) :=
        (hSubFace_iff (Φ u) (hVertReal u) (Φ w) (hVertReal w)).mpr hle
      rw [(hPos_v u).2]
      exact hSub_w (hSub_uw (hBary_in_face (Φ u) (hVertReal u)))
    have hC5 : ∀ s ∈ combManSimps K₀,
        s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core := by
      intro s hs
      constructor
      · intro hs_sub
        obtain ⟨_, _, u_max, hu_max_in, hu_max_ge⟩ := hMaxChain s hs
        have hu_max_F : arrBary planes_core R_box (Φ u_max) ∈ F_core := by
          rw [← (hPos_v u_max).2]
          exact (hC2 u_max).mp (hs_sub hu_max_in)
        have hFace_um_F : arrClosedFace planes_core R_box (Φ u_max) ⊆ F_core :=
          hFaceF (Φ u_max) (hVertReal u_max) hu_max_F
        have hConv_um : Convex ℝ (arrClosedFace planes_core R_box (Φ u_max)) :=
          (hFaceProps (Φ u_max) (hVertReal u_max)).2.2.1
        rintro _ ⟨w, hw, rfl⟩
        have hSumEq : K₀.geomMap w = ∑ i ∈ s, w i • K₀.pos i := by
          dsimp [CombMan3.geomMap]
          exact (Finset.sum_subset (Finset.subset_univ s)
            (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])).symm
        have hSum1 : ∑ i ∈ s, w i = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hw.2.2 i hi)]
          exact hw.2.1
        rw [hSumEq]
        apply hFace_um_F
        refine hConv_um.sum_mem (fun i _ => hw.1 i) hSum1 ?_
        intro v hv
        have hSub_vu : arrClosedFace planes_core R_box (Φ v) ⊆
            arrClosedFace planes_core R_box (Φ u_max) :=
          (hSubFace_iff (Φ v) (hVertReal v) (Φ u_max) (hVertReal u_max)).mpr (hu_max_ge v hv)
        rw [(hPos_v v).2]
        exact hSub_vu (hBary_in_face (Φ v) (hVertReal v))
      · intro hImg_sub v hv
        rw [hC2]
        obtain ⟨hMem, hEq⟩ := hSingleMem v s hv
        rw [← hEq]
        exact hImg_sub ⟨Pi.single v (1 : ℝ), hMem, rfl⟩
    have hC1 : ∀ s ∈ combManSimps K₀,
        (∃ f_b ∈ K₀.oldBdry, s ⊆ f_b) ↔ ∀ v ∈ s, K₀.pos v ∈ W_core \ interior W_core := by
      intro s hs
      constructor
      · rintro ⟨f_b, hfb_old, hs_fb⟩ v hv
        have hfb_bdry : K₀.isBdryFace f_b := (hOldBdry_iff f_b).mp hfb_old
        obtain ⟨hMem, hEq⟩ := hSingleMem v f_b (hs_fb hv)
        have hInBdry : K₀.geomMap (Pi.single v (1 : ℝ)) ∈ K₀.geomMap '' K₀.bdryCarrier :=
          ⟨Pi.single v (1 : ℝ), ⟨f_b, hfb_bdry, hMem⟩, rfl⟩
        rw [hEq, hBdryEq] at hInBdry
        exact hInBdry
      · intro hv_bdry
        obtain ⟨hs_ne, ⟨t, ht, hs_sub_t⟩, u_max, hu_max_in, hu_max_ge⟩ := hMaxChain s hs
        have hum_bdry : K₀.pos u_max ∈ W_core \ interior W_core := hv_bdry u_max hu_max_in
        have hum_compl : K₀.pos u_max ∈ closedCube3 R_box \ interior W_core :=
          ⟨hOpen_sub_closed (hW_in_open' hum_bdry.1), hum_bdry.2⟩
        rw [hCompl_eq] at hum_compl
        rcases Set.mem_iUnion₂.mp hum_compl with ⟨τ_out, hτ_out, hum_in_out⟩
        have hτ_out_real : τ_out ∈ arrRealizable planes_core R_box := (hChOut_rk3 τ_out hτ_out).1
        have hum_rel : arrBary planes_core R_box (Φ u_max) ∈ arrRelInt planes_core R_box (Φ u_max) :=
          (hBaryProps (Φ u_max) (hVertReal u_max)).2.2.1
        rw [(hPos_v u_max).2] at hum_in_out
        have hle_out : arrSignLe (Φ u_max) τ_out := by
          have hle_pt := (hMemFace_iff τ_out hτ_out_real _ hum_rel.1).mp hum_in_out
          rwa [hum_rel.2] at hle_pt
        let b_s := simpBarycenter K₀.n s
        have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
        have hbs_simp : b_s ∈ simplexCarrier K₀.n s := by
          refine ⟨fun i => ?_, ?_, fun i hi => by simp [b_s, simpBarycenter, hi]⟩
          · dsimp [b_s, simpBarycenter]
            split_ifs
            · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
            · exact le_rfl
          · dsimp [b_s, simpBarycenter]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
        have hbs_car : b_s ∈ K₀.carrier :=
          ⟨t, ht, hbs_simp.1, hbs_simp.2.1, fun i hi => hbs_simp.2.2 i (fun his => hi (hs_sub_t his))⟩
        have hgm_W : K₀.geomMap b_s ∈ W_core := by
          rw [hW_eq, ← hImg_gm]
          exact ⟨b_s, hbs_car, rfl⟩
        have hgm_out : K₀.geomMap b_s ∈ arrClosedFace planes_core R_box τ_out := by
          have hConv_out : Convex ℝ (arrClosedFace planes_core R_box τ_out) :=
            (hFaceProps τ_out hτ_out_real).2.2.1
          have hSumEq : K₀.geomMap b_s = ∑ i ∈ s, b_s i • K₀.pos i := by
            dsimp [CombMan3.geomMap]
            exact (Finset.sum_subset (Finset.subset_univ s)
              (fun i _ hi => by rw [hbs_simp.2.2 i hi, zero_smul])).symm
          have hSum1 : ∑ i ∈ s, b_s i = 1 := by
            rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hbs_simp.2.2 i hi)]
            exact hbs_simp.2.1
          rw [hSumEq]
          refine hConv_out.sum_mem (fun i _ => hbs_simp.1 i) hSum1 ?_
          intro v hv
          have hle_v_out : arrSignLe (Φ v) τ_out :=
            hLe_trans _ _ _ (hu_max_ge v hv) hle_out
          have hSub_vo : arrClosedFace planes_core R_box (Φ v) ⊆
              arrClosedFace planes_core R_box τ_out :=
            (hSubFace_iff (Φ v) (hVertReal v) τ_out hτ_out_real).mpr hle_v_out
          rw [(hPos_v v).2]
          exact hSub_vo (hBary_in_face (Φ v) (hVertReal v))
        have hgm_compl : K₀.geomMap b_s ∈ closedCube3 R_box \ interior W_core := by
          rw [hCompl_eq]
          exact Set.mem_biUnion hτ_out hgm_out
        have hgm_bdry : K₀.geomMap b_s ∈ K₀.geomMap '' K₀.bdryCarrier := by
          rw [hBdryEq]
          exact ⟨hgm_W, hgm_compl.2⟩
        rcases hgm_bdry with ⟨w, ⟨f_b, hfb_bdry, hw_fb⟩, hgm_eq⟩
        have hLenPos : 0 < (K₀.tets.filter (fun t' => decide (f_b ⊆ tetFinset t'))).length := by
          rw [hfb_bdry.2]
          exact Nat.zero_lt_one
        obtain ⟨t_b, ht_b_filt⟩ := List.length_pos_iff_exists_mem.mp hLenPos
        have ht_b_mem : t_b ∈ K₀.tets := (List.mem_filter.mp ht_b_filt).1
        have hfb_sub_tb : f_b ⊆ tetFinset t_b :=
          of_decide_eq_true (List.mem_filter.mp ht_b_filt).2
        have hw_car : w ∈ K₀.carrier :=
          ⟨t_b, ht_b_mem, hw_fb.1, hw_fb.2.1, fun i hi => hw_fb.2.2 i (fun hif => hi (hfb_sub_tb hif))⟩
        have hw_eq_bs : w = b_s := hInj_gm hw_car hbs_car hgm_eq
        refine ⟨f_b, (hOldBdry_iff f_b).mpr hfb_bdry, ?_⟩
        intro v hv
        by_contra hnv
        have hw0 : w v = 0 := hw_fb.2.2 v hnv
        rw [hw_eq_bs] at hw0
        dsimp [b_s, simpBarycenter] at hw0
        rw [if_pos hv] at hw0
        exact one_div_ne_zero (ne_of_gt hcard_pos) hw0
    have hSubAct : ∀ σ ∈ arrRealizable planes_core R_box,
        arrBary planes_core R_box σ ∈ F_core →
        σ ∈ arrActiveVerts planes_core R_box chambers_W := by
      intro σ hσ hbF
      have hbW : arrBary planes_core R_box σ ∈ W_core := hF_sub hbF
      rw [hW_eq] at hbW
      rcases Set.mem_iUnion₂.mp hbW with ⟨τ₃, hτ₃, hb_face⟩
      have hτ₃_real : τ₃ ∈ arrRealizable planes_core R_box := (hChW_rk3 τ₃ hτ₃).1
      have hrel := (hBaryProps σ hσ).2.2.1
      have hle : arrSignLe σ τ₃ := by
        have h1 := (hMemFace_iff τ₃ hτ₃_real _ hrel.1).mp hb_face
        rwa [hrel.2] at h1
      exact (hAct_iff σ).mpr ⟨hσ, τ₃, hτ₃, hle⟩
    exact ⟨hC1, hC2, hC3, hC4, hC5, hSubAct⟩
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hSubAct⟩ := hPosetAndBdry
  have hChW_rk3 : ∀ τ ∈ chambers_W,
      τ ∈ arrRealizable planes_core R_box ∧ arrRank planes_core τ = 3 := by
    intro τ hτ
    have hmem : τ ∈ chambers_W ∪ chambers_out := Finset.mem_union_left _ hτ
    rw [hSplit.2.2.1] at hmem
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem
  have hSubAct_Kc : ∀ σ ∈ arrRealizable planes_core R_box,
      arrBary planes_core R_box σ ∈ annSurfCarrier K_core →
      σ ∈ arrActiveVerts planes_core R_box chambers_W := by
    intro σ hσ hb
    exact hSubAct σ hσ (hF_eq ▸ hb)
  have hTriNorm : ∀ Δ ∈ K_core,
      let n := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      n ≠ 0 ∧ ∀ y ∈ annTriSet Δ, inner ℝ n y = inner ℝ n Δ.1 := by
    intro Δ hΔ
    obtain ⟨_, hn_ne, _, _, _, _, _, _, _, hDualIff, _⟩ :=
      hTriBasis Δ.1 Δ.2.1 Δ.2.2 (hOri_Kc.2.2.1 Δ hΔ)
    exact ⟨hn_ne, fun y hy => ((hDualIff y).2.mp hy).1⟩
  obtain ⟨S₀, hOri_S₀, hCar_S₀, hBdry_S₀, hChi_S₀, hS₀_simps, hSimp3_S₀⟩ :=
    flag_surf_orientation_carriers_and_chi_assembly planes_core R_box K_core chambers_W
      hSplit.1 hChW_rk3 hGrid hPoset hEuler hOri_Kc hNe_Kc hInBox_Kc
      hSubAct_Kc hTriNorm hSurfStrata hCoplanarSign hFanCrit hTriSubdiv
  let V_S₀' : Finset (Fin K₀.n) :=
    Finset.univ.filter (fun v =>
      @decide (K₀.pos v ∈ annSurfCarrier K_core) (Classical.propDecidable _))
  have hVS_eq : V_S₀' = V_S₀ := by
    ext v
    simp only [V_S₀', V_S₀, Finset.mem_filter, Finset.mem_univ, true_and,
      @decide_eq_true_eq, hF_eq]
  change (∀ τ ∈ S₀, (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀') at hS₀_simps
  change (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
    (f ⊆ V_S₀' ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) at hSimp3_S₀
  rw [hVS_eq] at hS₀_simps hSimp3_S₀
  rw [← hF_eq] at hCar_S₀
  exact ⟨S₀, hC1, hC2, hC3, hC4, hC5, hOri_S₀, hCar_S₀, hBdry_S₀, hChi_S₀, hS₀_simps, hSimp3_S₀⟩


theorem proper_surf_fullness_and_collar_centroid_fans (W_core F_core : Set R3)
    (h_tilde Φ_step : R3 → R3)
    (p : ℝ × ℝ) (r₀ ℓ_buf ℓ_a ℓ₂ : ℝ)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
    (hr₀_pos : 0 < r₀)
    (hℓbuf_pos : 0 < ℓ_buf) (hℓbuf_lt_a : ℓ_buf < ℓ_a) (hℓa_lt_2 : ℓ_a < ℓ₂)
    (hLoc : IsLocalCombMan3 W_core K₀)
    (hInj : Set.InjOn K₀.geomMap K₀.carrier)
    (hImg : K₀.geomMap '' K₀.carrier = W_core)
    (hBdry : K₀.geomMap '' K₀.bdryCarrier = W_core \ interior W_core)
    (hVS0_mem : ∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core)
    (hVS0_bdry : ∀ v ∈ V_S₀, K₀.pos v ∈ W_core \ interior W_core ↔ |Φ_step (K₀.pos v) 0| = ℓ₂)
    (hVS0_full : ∀ s ∈ combManSimps K₀,
      s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core)
    (hOri_S0 : IsOrientedTriSurf2 (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))))
    (hCar_S0 : annSurfCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) = F_core)
    (hS0_simps : ∀ τ ∈ S₀,
      (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀)
    (hW_le2 : ∀ z ∈ W_core, |Φ_step z 0| ≤ ℓ₂)
    (hS0_bdry : ∀ z ∈ annBdryCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))), |Φ_step z 0| = ℓ₂)
    (hCol_sub :
      let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
      (∀ z ∈ W_core, ℓ_buf ≤ |Φ_step z 0| →
        h_tilde (Φ_step z) = z ∧ (z ∈ F_core ↔ ρ_step z = r₀)) ∧
      (∀ t ∈ K₀.tets,
        let T : Tet3 := (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)
        polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet (tetCell T))) ∧
        ((∀ y ∈ polyCellSet (tetCell T), |Φ_step y 0| ≤ ℓ_buf) ∨
         (∀ y ∈ polyCellSet (tetCell T), ℓ_buf ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ ℓ_a) ∨
         (∀ y ∈ polyCellSet (tetCell T), ℓ_a ≤ Φ_step y 0) ∨
         (∀ y ∈ polyCellSet (tetCell T), -ℓ_a ≤ Φ_step y 0 ∧ Φ_step y 0 ≤ -ℓ_buf) ∨
         (∀ y ∈ polyCellSet (tetCell T), Φ_step y 0 ≤ -ℓ_a)))) :
    Function.Injective K₀.pos ∧
    (∀ s ∈ combManSimps K₀,
      (s ⊆ V_S₀ ↔ K₀.geomMap (simpBarycenter K₀.n s) ∈ F_core) ∧
      (s ⊆ V_S₀ → ∃ τ ∈ S₀, s ⊆ dTriFinset τ)) ∧
    (∀ v ∈ V_S₀, ∃ τ ∈ S₀, v ∈ dTriFinset τ) ∧
    (∀ u ∈ V_S₀, ∀ v ∈ V_S₀, u ≠ v → K₀.isSimplexOf ({u, v} : Finset (Fin K₀.n)) →
      ∃ τ ∈ S₀, ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ) ∧
    (∀ t ∈ K₀.tets, ¬ (tetFinset t ⊆ V_S₀)) ∧
    (∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂) ∧
    (∀ τ ∈ S₀, ¬ K₀.isBdryFace (dTriFinset τ)) ∧
    (∀ τ ∈ S₀, (∃ v₀ ∈ dTriFinset τ, ℓ_buf < |Φ_step (K₀.pos v₀) 0|) →
      let z_cen := (1 / 3 : ℝ) • K₀.pos τ.1 + (1 / 3 : ℝ) • K₀.pos τ.2.1 + (1 / 3 : ℝ) • K₀.pos τ.2.2
      ℓ_buf < |Φ_step z_cen 0| ∧ |Φ_step z_cen 0| < ℓ₂) ∧
    (∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, ∀ c₁ c₂ : Fin K₀.n,
      u ≠ v → c₁ ≠ c₂ → dTriFinset τ₁ = {u, v, c₁} → dTriFinset τ₂ = {u, v, c₂} →
      ¬ (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ ({u, v} : Finset (Fin K₀.n)) ⊆ f) ∧
      ((zhEvenCycle3 u v c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 v u c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true) ∨
       (zhEvenCycle3 v u c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 u v c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true)) ∧
      (∀ τ₃ ∈ S₀, ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ₃ → τ₃ = τ₁ ∨ τ₃ = τ₂)) ∧
    (∀ v ∈ V_S₀,
      ∃ zs : List (Fin K₀.n),
        zs.Nodup ∧ v ∉ zs ∧ (∀ z ∈ zs, z ∈ V_S₀) ∧ 2 ≤ zs.length ∧
        (∀ k : ℕ, ∀ hk : k + 1 < zs.length,
          ∃ τ ∈ S₀, zhEvenCycle3 v (zs[k]'(by omega)) (zs[k + 1]'hk) τ.1 τ.2.1 τ.2.2 = true) ∧
        (∀ τ ∈ S₀, v ∈ dTriFinset τ →
          (∃ k : ℕ, ∃ hk : k + 1 < zs.length,
            zhEvenCycle3 v (zs[k]'(by omega)) (zs[k + 1]'hk) τ.1 τ.2.1 τ.2.2 = true) ∨
          (∃ h3 : 3 ≤ zs.length,
            zhEvenCycle3 v (zs[zs.length - 1]'(by omega)) (zs[0]'(by omega)) τ.1 τ.2.1 τ.2.2 = true)) ∧
        (|Φ_step (K₀.pos v) 0| < ℓ₂ →
          3 ≤ zs.length ∧
          ∀ k : Fin zs.length,
            ∃ τ ∈ S₀,
              zhEvenCycle3 v (zs[k.val]'k.isLt)
                (zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
                τ.1 τ.2.1 τ.2.2 = true)) :=
by
  let _ := hVS0_mem
  
  
  
  have hSimpIff : ∀ s : Finset (Fin K₀.n), s ∈ combManSimps K₀ ↔ K₀.isSimplexOf s := by
    intro s
    simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
      Finset.mem_powerset, CombMan3.isSimplexOf]
    constructor
    · rintro ⟨t, ht, hne, hsub⟩
      exact ⟨Finset.nonempty_iff_ne_empty.mpr hne, t, ht, hsub⟩
    · rintro ⟨hne, t, ht, hsub⟩
      exact ⟨t, ht, Finset.nonempty_iff_ne_empty.mp hne, hsub⟩

  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin K₀.n)}, s₁ ⊆ s₂ →
      simplexCarrier K₀.n s₁ ⊆ simplexCarrier K₀.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩

  have hSimpSubCar : ∀ {s : Finset (Fin K₀.n)}, K₀.isSimplexOf s →
      simplexCarrier K₀.n s ⊆ K₀.carrier := by
    rintro s ⟨_, t, ht, hsub⟩ w hw
    exact ⟨t, ht, hSimpMono hsub hw⟩

  have hSingleSimp : ∀ v : Fin K₀.n, Pi.single v (1 : ℝ) ∈ simplexCarrier K₀.n {v} := by
    intro v
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single v
        (fun b _ hb => Pi.single_eq_of_ne hb _)
        (fun hv => False.elim (hv (Finset.mem_univ v)))]
      rw [Pi.single_eq_same]
    · exact Pi.single_eq_of_ne (Finset.notMem_singleton.mp hi) _

  have hGeomSingle : ∀ v : Fin K₀.n, K₀.geomMap (Pi.single v (1 : ℝ)) = K₀.pos v := by
    intro v
    dsimp only [CombMan3.geomMap]
    rw [Finset.sum_eq_single v
      (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun hv => False.elim (hv (Finset.mem_univ v)))]
    rw [Pi.single_eq_same, one_smul]

  have hSingleInCar : ∀ v : Fin K₀.n, Pi.single v (1 : ℝ) ∈ K₀.carrier := by
    intro v
    obtain ⟨t, ht, hvt⟩ := hLoc.2.2.1 v
    exact ⟨t, ht, hSimpMono (Finset.singleton_subset_iff.mpr hvt) (hSingleSimp v)⟩

  have hPosInW : ∀ v : Fin K₀.n, K₀.pos v ∈ W_core := by
    intro v
    rw [← hImg, ← hGeomSingle v]
    exact ⟨Pi.single v (1 : ℝ), hSingleInCar v, rfl⟩

  have hPosInj : Function.Injective K₀.pos := by
    intro u v huv
    have hgm : K₀.geomMap (Pi.single u (1 : ℝ)) = K₀.geomMap (Pi.single v (1 : ℝ)) := by
      rw [hGeomSingle u, hGeomSingle v, huv]
    have heq := hInj (hSingleInCar u) (hSingleInCar v) hgm
    have hval := congrFun heq u
    rw [Pi.single_eq_same] at hval
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hval
    norm_num at hval

  have hGeomCombo : ∀ (a b : ℝ) (w₁ w₂ : Fin K₀.n → ℝ),
      K₀.geomMap (a • w₁ + b • w₂) = a • K₀.geomMap w₁ + b • K₀.geomMap w₂ := by
    intro a b w₁ w₂
    dsimp only [CombMan3.geomMap]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]

  have hSimpImgConv : ∀ s : Finset (Fin K₀.n),
      Convex ℝ (K₀.geomMap '' simplexCarrier K₀.n s) := by
    intro s x hx y hy a b ha hb hab
    rcases hx with ⟨w₁, hw₁, rfl⟩
    rcases hy with ⟨w₂, hw₂, rfl⟩
    refine ⟨a • w₁ + b • w₂, ⟨fun i => ?_, ?_, fun i hi => ?_⟩, hGeomCombo a b w₁ w₂⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi,
        mul_zero, add_zero]

  have hTriSubSimp : ∀ τ : Fin K₀.n × Fin K₀.n × Fin K₀.n,
      annTriSet (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) ⊆
        K₀.geomMap '' simplexCarrier K₀.n (dTriFinset τ) := by
    intro τ
    refine convexHull_min ?_ (hSimpImgConv (dTriFinset τ))
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨Pi.single τ.1 (1 : ℝ),
        hSimpMono (Finset.singleton_subset_iff.mpr (by simp [dTriFinset])) (hSingleSimp τ.1),
        hGeomSingle τ.1⟩
    · exact ⟨Pi.single τ.2.1 (1 : ℝ),
        hSimpMono (Finset.singleton_subset_iff.mpr (by simp [dTriFinset])) (hSingleSimp τ.2.1),
        hGeomSingle τ.2.1⟩
    · exact ⟨Pi.single τ.2.2 (1 : ℝ),
        hSimpMono (Finset.singleton_subset_iff.mpr (by simp [dTriFinset])) (hSingleSimp τ.2.2),
        hGeomSingle τ.2.2⟩

  have hBaryInSimp : ∀ {s : Finset (Fin K₀.n)}, s.Nonempty →
      simpBarycenter K₀.n s ∈ simplexCarrier K₀.n s := by
    intro s hs
    have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · dsimp only [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hpos)
      · exact le_rfl
    · dsimp only [simpBarycenter]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hpos)]
    · dsimp only [simpBarycenter]
      split_ifs
      rfl

  have hC2 : ∀ s ∈ combManSimps K₀,
      (s ⊆ V_S₀ ↔ K₀.geomMap (simpBarycenter K₀.n s) ∈ F_core) ∧
      (s ⊆ V_S₀ → ∃ τ ∈ S₀, s ⊆ dTriFinset τ) := by
    intro s hs
    have hIsSimp : K₀.isSimplexOf s := (hSimpIff s).mp hs
    have hb_simp : simpBarycenter K₀.n s ∈ simplexCarrier K₀.n s := hBaryInSimp hIsSimp.1
    have hb_car : simpBarycenter K₀.n s ∈ K₀.carrier := hSimpSubCar hIsSimp hb_simp
    have hFwd : s ⊆ V_S₀ → K₀.geomMap (simpBarycenter K₀.n s) ∈ F_core := by
      intro hsub
      exact (hVS0_full s hs).mp hsub ⟨simpBarycenter K₀.n s, hb_simp, rfl⟩
    have hFromF : K₀.geomMap (simpBarycenter K₀.n s) ∈ F_core →
        ∃ τ ∈ S₀, s ⊆ dTriFinset τ := by
      intro hmemF
      rw [← hCar_S0] at hmemF
      rcases hmemF with ⟨Δ, hΔ_mem, hb_in_Δ⟩
      rcases List.mem_map.mp hΔ_mem with ⟨τ, hτ, rfl⟩
      obtain ⟨w_τ, hw_τ_simp, hw_τ_eq⟩ := hTriSubSimp τ hb_in_Δ
      have hw_τ_car : w_τ ∈ K₀.carrier := hSimpSubCar (hS0_simps τ hτ).2.1 hw_τ_simp
      have hw_eq : w_τ = simpBarycenter K₀.n s := hInj hw_τ_car hb_car hw_τ_eq
      have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hIsSimp.1.card_pos
      refine ⟨τ, hτ, fun x hx => ?_⟩
      by_contra hx_not
      have hz0 : w_τ x = 0 := hw_τ_simp.2.2 x hx_not
      rw [hw_eq] at hz0
      dsimp only [simpBarycenter] at hz0
      split_ifs at hz0
      linarith [div_pos zero_lt_one hcard_pos]
    refine ⟨⟨hFwd, fun hmemF => ?_⟩, fun hsub => hFromF (hFwd hsub)⟩
    obtain ⟨τ, hτ, hsub_τ⟩ := hFromF hmemF
    exact hsub_τ.trans (hS0_simps τ hτ).2.2

  have hC3 : ∀ v ∈ V_S₀, ∃ τ ∈ S₀, v ∈ dTriFinset τ := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := hLoc.2.2.1 v
    have hs_mem : ({v} : Finset (Fin K₀.n)) ∈ combManSimps K₀ :=
      (hSimpIff {v}).mpr ⟨Finset.singleton_nonempty v, t, ht, Finset.singleton_subset_iff.mpr hvt⟩
    obtain ⟨τ, hτ, hsub⟩ := (hC2 {v} hs_mem).2 (Finset.singleton_subset_iff.mpr hv)
    exact ⟨τ, hτ, hsub (Finset.mem_singleton_self v)⟩

  have hC4 : ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, u ≠ v → K₀.isSimplexOf ({u, v} : Finset (Fin K₀.n)) →
      ∃ τ ∈ S₀, ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ := by
    intro u hu v hv _ hIs
    have hsub : ({u, v} : Finset (Fin K₀.n)) ⊆ V_S₀ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (hC2 {u, v} ((hSimpIff {u, v}).mpr hIs)).2 hsub

  have hC5 : ∀ t ∈ K₀.tets, ¬ (tetFinset t ⊆ V_S₀) := by
    intro t ht hsub
    have hdet := hLoc.2.2.2.1 t ht
    have h12 : t.1 ≠ t.2.1 := by intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h13 : t.1 ≠ t.2.2.1 := by intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h14 : t.1 ≠ t.2.2.2 := by intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    have hcard4 : (tetFinset t).card = 4 := by
      dsimp only [tetFinset]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_insert_of_notMem (by simp [h34]),
          Finset.card_singleton]
    have hmem : tetFinset t ∈ combManSimps K₀ :=
      (hSimpIff (tetFinset t)).mpr
        ⟨Finset.card_pos.mp (by omega), t, ht, Finset.Subset.rfl⟩
    obtain ⟨τ, hτ, hsub_τ⟩ := (hC2 (tetFinset t) hmem).2 hsub
    have hle : (tetFinset t).card ≤ (dTriFinset τ).card := Finset.card_le_card hsub_τ
    have hc3 := (hS0_simps τ hτ).1
    omega

  
  
  
  let S₀' : List AnnTri3 := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
  let triEdges : Fin K₀.n × Fin K₀.n × Fin K₀.n → List (R3 × R3) :=
    fun τ => [(K₀.pos τ.1, K₀.pos τ.2.1), (K₀.pos τ.2.1, K₀.pos τ.2.2), (K₀.pos τ.2.2, K₀.pos τ.1)]

  have hS0_nodup : S₀.Nodup := List.Nodup.of_map _ hOri_S0.1

  have hDirEdges_eq : annDirEdges S₀' = S₀.flatMap triEdges := by
    dsimp only [annDirEdges, S₀', triEdges]
    rw [List.flatMap_map]

  have hDirEdgeUniq : ∀ {τ₁ τ₂} {e : R3 × R3},
      τ₁ ∈ S₀ → τ₂ ∈ S₀ → e ∈ triEdges τ₁ → e ∈ triEdges τ₂ → τ₁ = τ₂ := by
    have hFlatNodup : (S₀.flatMap triEdges).Nodup := by
      rw [← hDirEdges_eq]; exact hOri_S0.2.1
    have hGen : ∀ (L : List (Fin K₀.n × Fin K₀.n × Fin K₀.n)),
        L.Nodup → (L.flatMap triEdges).Nodup →
        ∀ {τ₁ τ₂} {e : R3 × R3}, τ₁ ∈ L → τ₂ ∈ L → e ∈ triEdges τ₁ → e ∈ triEdges τ₂ →
          τ₁ = τ₂ := by
      intro L
      induction L with
      | nil =>
        intro _ _ _ _ _ h1
        cases h1
      | cons hd tl ih =>
        intro hL hFL τ₁ τ₂ e h1 h2 he1 he2
        rw [List.flatMap_cons, List.nodup_append'] at hFL
        rcases List.mem_cons.mp h1 with rfl | h1_tl <;>
          rcases List.mem_cons.mp h2 with rfl | h2_tl
        · rfl
        · exfalso
          exact hFL.2.2 he1 (List.mem_flatMap.mpr ⟨τ₂, h2_tl, he2⟩)
        · exfalso
          exact hFL.2.2 he2 (List.mem_flatMap.mpr ⟨τ₁, h1_tl, he1⟩)
        · exact ih (List.nodup_cons.mp hL).2 hFL.2.1 h1_tl h2_tl he1 he2
    intro τ₁ τ₂ e
    exact hGen S₀ hS0_nodup hFlatNodup

  have hCard3Dist : ∀ {a b c : Fin K₀.n},
      ({a, b, c} : Finset (Fin K₀.n)).card = 3 → a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    intro a b c hc
    refine ⟨?_, ?_, ?_⟩
    · intro hab; subst hab
      have hle : ({a, c} : Finset (Fin K₀.n)).card ≤ 2 := by
        simpa using Finset.card_insert_le a ({c} : Finset (Fin K₀.n))
      have heq : ({a, a, c} : Finset (Fin K₀.n)) = {a, c} := by ext x; simp
      rw [heq] at hc; omega
    · intro hbc; subst hbc
      have hle : ({a, b} : Finset (Fin K₀.n)).card ≤ 2 := by
        simpa using Finset.card_insert_le a ({b} : Finset (Fin K₀.n))
      have heq : ({a, b, b} : Finset (Fin K₀.n)) = {a, b} := by ext x; simp
      rw [heq] at hc; omega
    · intro hac; subst hac
      have hle : ({b, a} : Finset (Fin K₀.n)).card ≤ 2 := by
        simpa using Finset.card_insert_le b ({a} : Finset (Fin K₀.n))
      have heq : ({a, b, a} : Finset (Fin K₀.n)) = {b, a} := by ext x; simp
      rw [heq] at hc; omega

  have hEvenToEdge : ∀ {x y z : Fin K₀.n} {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n},
      zhEvenCycle3 x y z τ.1 τ.2.1 τ.2.2 = true →
      (K₀.pos x, K₀.pos y) ∈ triEdges τ := by
    intro x y z τ hev
    unfold zhEvenCycle3 at hev
    rcases of_decide_eq_true hev with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp [triEdges, h1, h2]
    · simp [triEdges, h1, h2, h3]
    · simp [triEdges, h1, h2, h3]

  have hDichot3 : ∀ {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n} {x y z : Fin K₀.n},
      τ ∈ S₀ → dTriFinset τ = {x, y, z} →
      zhEvenCycle3 x y z τ.1 τ.2.1 τ.2.2 = true ∨
      zhEvenCycle3 y x z τ.1 τ.2.1 τ.2.2 = true := by
    intro τ x y z hτ hset
    obtain ⟨hd12, hd23, hd13⟩ := hCard3Dist (hS0_simps τ hτ).1
    have h1 : τ.1 ∈ ({x, y, z} : Finset (Fin K₀.n)) := by
      rw [← hset]; simp [dTriFinset]
    have h2 : τ.2.1 ∈ ({x, y, z} : Finset (Fin K₀.n)) := by
      rw [← hset]; simp [dTriFinset]
    have h3 : τ.2.2 ∈ ({x, y, z} : Finset (Fin K₀.n)) := by
      rw [← hset]; simp [dTriFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;>
      rcases h3 with h3 | h3 | h3
    all_goals
      try (exfalso; exact hd12 (h1.trans h2.symm))
      try (exfalso; exact hd23 (h2.trans h3.symm))
      try (exfalso; exact hd13 (h1.trans h3.symm))
    · left; unfold zhEvenCycle3; rw [h1, h2, h3]; simp
    · right; unfold zhEvenCycle3; rw [h1, h2, h3]; simp
    · right; unfold zhEvenCycle3; rw [h1, h2, h3]; simp
    · left; unfold zhEvenCycle3; rw [h1, h2, h3]; simp
    · left; unfold zhEvenCycle3; rw [h1, h2, h3]; simp
    · right; unfold zhEvenCycle3; rw [h1, h2, h3]; simp

  have hDecEq : ∀ P : Prop, @decide P (Classical.propDecidable P) = true ↔ P := by
    intro P; rw [@decide_eq_true_eq P (Classical.propDecidable P)]

  have hLinkArrowIff : ∀ (x y z : Fin K₀.n),
      (K₀.pos y, K₀.pos z) ∈ annLinkArrows S₀' (K₀.pos x) ↔
        ∃ τ ∈ S₀, zhEvenCycle3 x y z τ.1 τ.2.1 τ.2.2 = true := by
    intro x y z
    dsimp only [annLinkArrows, S₀']
    rw [List.filterMap_map]
    simp only [List.mem_filterMap, Function.comp_apply, hDecEq]
    constructor
    · rintro ⟨τ, hτ, hopt⟩
      refine ⟨τ, hτ, ?_⟩
      unfold zhEvenCycle3
      rw [decide_eq_true_eq]
      split_ifs at hopt with c1 c2 c3
      · injection hopt with hp
        obtain ⟨hy, hz⟩ := Prod.mk.inj hp
        exact Or.inl ⟨(hPosInj c1).symm, hPosInj hy, hPosInj hz⟩
      · injection hopt with hp
        obtain ⟨hy, hz⟩ := Prod.mk.inj hp
        exact Or.inr (Or.inr ⟨hPosInj hz, (hPosInj c2).symm, hPosInj hy⟩)
      · injection hopt with hp
        obtain ⟨hy, hz⟩ := Prod.mk.inj hp
        exact Or.inr (Or.inl ⟨hPosInj hy, hPosInj hz, (hPosInj c3).symm⟩)
    · rintro ⟨τ, hτ, hev⟩
      obtain ⟨hd12, hd23, hd13⟩ := hCard3Dist (hS0_simps τ hτ).1
      refine ⟨τ, hτ, ?_⟩
      unfold zhEvenCycle3 at hev
      rcases of_decide_eq_true hev with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · split_ifs with c1 c2 c3
        · rw [h2, h3]
        · exact False.elim (c1 (congrArg K₀.pos h1.symm))
        · exact False.elim (c1 (congrArg K₀.pos h1.symm))
        · exact False.elim (c1 (congrArg K₀.pos h1.symm))
      · split_ifs with c1 c2 c3
        · exact False.elim (hd13 (by rw [← hPosInj c1, ← h3]))
        · exact False.elim (hd23 (by rw [← hPosInj c2, ← h3]))
        · rw [h1, h2]
        · exact False.elim (c3 (congrArg K₀.pos h3.symm))
      · split_ifs with c1 c2 c3
        · exact False.elim (hd12 (by rw [← hPosInj c1, ← h2]))
        · rw [h3, h1]
        · exact False.elim (c2 (congrArg K₀.pos h2.symm))
        · exact False.elim (c2 (congrArg K₀.pos h2.symm))

  have hLinkArrowVerts : ∀ (x : Fin K₀.n) (e : R3 × R3),
      e ∈ annLinkArrows S₀' (K₀.pos x) →
      ∃ y ∈ V_S₀, ∃ z ∈ V_S₀, e = (K₀.pos y, K₀.pos z) := by
    intro x e he
    dsimp only [annLinkArrows, S₀'] at he
    rw [List.filterMap_map] at he
    rcases List.mem_filterMap.mp he with ⟨τ, hτ, hopt⟩
    dsimp only [Function.comp_apply] at hopt
    have hsub := (hS0_simps τ hτ).2.2
    have h1_in : τ.1 ∈ V_S₀ := hsub (by simp [dTriFinset])
    have h2_in : τ.2.1 ∈ V_S₀ := hsub (by simp [dTriFinset])
    have h3_in : τ.2.2 ∈ V_S₀ := hsub (by simp [dTriFinset])
    split_ifs at hopt
    · injection hopt with hp; exact ⟨τ.2.1, h2_in, τ.2.2, h3_in, hp.symm⟩
    · injection hopt with hp; exact ⟨τ.2.2, h3_in, τ.1, h1_in, hp.symm⟩
    · injection hopt with hp; exact ⟨τ.1, h1_in, τ.2.1, h2_in, hp.symm⟩

  have hMemSurfVerts : ∀ {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n} {x : Fin K₀.n},
      τ ∈ S₀ → x ∈ dTriFinset τ → K₀.pos x ∈ annSurfVerts S₀' := by
    intro τ x hτ hx
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    refine ⟨(K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2), List.mem_map.mpr ⟨τ, hτ, rfl⟩, ?_⟩
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp

  have hC6 : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hset_eq
    have hd2 : dTriFinset τ₂ = {τ₁.1, τ₁.2.1, τ₁.2.2} := hset_eq.symm
    rcases hDichot3 hτ₂ hd2 with hev | hodd
    · exact hDirEdgeUniq hτ₁ hτ₂ (by simp [triEdges]) (hEvenToEdge hev)
    · exfalso
      have hev1 : zhEvenCycle3 τ₁.1 τ₁.2.1 τ₁.2.2 τ₁.1 τ₁.2.1 τ₁.2.2 = true := by
        unfold zhEvenCycle3; simp
      have hev2 : zhEvenCycle3 τ₁.1 τ₁.2.2 τ₁.2.1 τ₂.1 τ₂.2.1 τ₂.2.2 = true := by
        unfold zhEvenCycle3 at hodd ⊢
        rcases of_decide_eq_true hodd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact decide_eq_true (Or.inr (Or.inr ⟨h1, h2, h3⟩))
        · exact decide_eq_true (Or.inl ⟨h1, h2, h3⟩)
        · exact decide_eq_true (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      have ha1 : (K₀.pos τ₁.2.1, K₀.pos τ₁.2.2) ∈ annLinkArrows S₀' (K₀.pos τ₁.1) :=
        (hLinkArrowIff τ₁.1 τ₁.2.1 τ₁.2.2).mpr ⟨τ₁, hτ₁, hev1⟩
      have ha2 : (K₀.pos τ₁.2.2, K₀.pos τ₁.2.1) ∈ annLinkArrows S₀' (K₀.pos τ₁.1) :=
        (hLinkArrowIff τ₁.1 τ₁.2.2 τ₁.2.1).mpr ⟨τ₂, hτ₂, hev2⟩
      have hv_surf : K₀.pos τ₁.1 ∈ annSurfVerts S₀' :=
        hMemSurfVerts hτ₁ (by simp [dTriFinset])
      obtain ⟨us, hus_nodup, _, hfan⟩ := hOri_S0.2.2.2.2 (K₀.pos τ₁.1) hv_surf
      rcases hfan with ⟨h3, hperm⟩ | ⟨_, hperm⟩
      · rw [hperm.mem_iff, List.mem_map] at ha1 ha2
        rcases ha1 with ⟨i, _, hi⟩
        rcases ha2 with ⟨j, _, hj⟩
        obtain ⟨hi1, hi2⟩ := Prod.mk.inj hi
        obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj
        have hji : j.val = (i.val + 1) % us.length :=
          (hus_nodup.getElem_inj_iff).mp (hj1.trans hi2.symm)
        have hij : i.val = (j.val + 1) % us.length :=
          (hus_nodup.getElem_inj_iff).mp (hi1.trans hj2.symm)
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        by_cases hci : i.val + 1 < us.length <;> by_cases hcj : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hci] at hji
          rw [Nat.mod_eq_of_lt hcj] at hij
          omega
        · rw [Nat.mod_eq_of_lt hci] at hji
          have hj_end : j.val + 1 = us.length := by omega
          rw [hj_end, Nat.mod_self] at hij
          omega
        · have hi_end : i.val + 1 = us.length := by omega
          rw [hi_end, Nat.mod_self] at hji
          rw [Nat.mod_eq_of_lt hcj] at hij
          omega
        · have hi_end : i.val + 1 = us.length := by omega
          rw [hi_end, Nat.mod_self] at hji
          omega
      · rw [hperm.mem_iff, List.mem_map] at ha1 ha2
        rcases ha1 with ⟨i, _, hi⟩
        rcases ha2 with ⟨j, _, hj⟩
        obtain ⟨hi1, hi2⟩ := Prod.mk.inj hi
        obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj
        have hji : j.val = i.val + 1 :=
          (hus_nodup.getElem_inj_iff).mp (hj1.trans hi2.symm)
        have hij : i.val = j.val + 1 :=
          (hus_nodup.getElem_inj_iff).mp (hi1.trans hj2.symm)
        omega

  have hC9_comb : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, ∀ c₁ c₂ : Fin K₀.n,
      u ≠ v → c₁ ≠ c₂ → dTriFinset τ₁ = {u, v, c₁} → dTriFinset τ₂ = {u, v, c₂} →
      ((zhEvenCycle3 u v c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 v u c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true) ∨
       (zhEvenCycle3 v u c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 u v c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true)) ∧
      (∀ τ₃ ∈ S₀, ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ₃ → τ₃ = τ₁ ∨ τ₃ = τ₂) := by
    intro τ₁ hτ₁ τ₂ hτ₂ u _ v _ c₁ c₂ huv hc12 hd1 hd2
    have hc1_dist : u ≠ v ∧ v ≠ c₁ ∧ u ≠ c₁ := by
      have hc := (hS0_simps τ₁ hτ₁).1
      rw [hd1] at hc
      exact hCard3Dist hc
    have hτ_ne : τ₁ ≠ τ₂ := by
      intro heq
      have hmem : c₁ ∈ dTriFinset τ₂ := by
        rw [← heq, hd1]; simp
      rw [hd2] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hc1_dist.2.2 rfl
      · exact hc1_dist.2.1 rfl
      · exact hc12 rfl
    have hPar :
        (zhEvenCycle3 u v c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 v u c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true) ∨
        (zhEvenCycle3 v u c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 u v c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true) := by
      rcases hDichot3 hτ₁ hd1 with h1p | h1n <;> rcases hDichot3 hτ₂ hd2 with h2p | h2n
      · exfalso; exact hτ_ne (hDirEdgeUniq hτ₁ hτ₂ (hEvenToEdge h1p) (hEvenToEdge h2p))
      · exact Or.inl ⟨h1p, h2n⟩
      · exact Or.inr ⟨h1n, h2p⟩
      · exfalso; exact hτ_ne (hDirEdgeUniq hτ₁ hτ₂ (hEvenToEdge h1n) (hEvenToEdge h2n))
    refine ⟨hPar, fun τ₃ hτ₃ hsub₃ => ?_⟩
    have hc_uv : ({u, v} : Finset (Fin K₀.n)).card = 2 := Finset.card_pair huv
    have hc_sd : (dTriFinset τ₃ \ {u, v}).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hsub₃
      rw [hc_uv, (hS0_simps τ₃ hτ₃).1] at hadd
      omega
    obtain ⟨c₃, hc₃_eq⟩ := Finset.card_eq_one.mp hc_sd
    have hd3 : dTriFinset τ₃ = {u, v, c₃} := by
      ext x
      constructor
      · intro hx
        by_cases hx_uv : x ∈ ({u, v} : Finset (Fin K₀.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_uv ⊢
          rcases hx_uv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hx_sd : x ∈ dTriFinset τ₃ \ {u, v} := Finset.mem_sdiff.mpr ⟨hx, hx_uv⟩
          rw [hc₃_eq, Finset.mem_singleton] at hx_sd
          simp [hx_sd]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | hx_c3
        · exact hsub₃ (by simp)
        · exact hsub₃ (by simp)
        · rw [hx_c3]
          have hc3_in : c₃ ∈ dTriFinset τ₃ \ {u, v} := by rw [hc₃_eq]; simp
          exact (Finset.mem_sdiff.mp hc3_in).1
    rcases hDichot3 hτ₃ hd3 with h3p | h3n
    · rcases hPar with ⟨h1p, _⟩ | ⟨_, h2p⟩
      · exact Or.inl (hDirEdgeUniq hτ₃ hτ₁ (hEvenToEdge h3p) (hEvenToEdge h1p))
      · exact Or.inr (hDirEdgeUniq hτ₃ hτ₂ (hEvenToEdge h3p) (hEvenToEdge h2p))
    · rcases hPar with ⟨_, h2n⟩ | ⟨h1n, _⟩
      · exact Or.inr (hDirEdgeUniq hτ₃ hτ₂ (hEvenToEdge h3n) (hEvenToEdge h2n))
      · exact Or.inl (hDirEdgeUniq hτ₃ hτ₁ (hEvenToEdge h3n) (hEvenToEdge h1n))

  have hC10 : ∀ v ∈ V_S₀,
      ∃ zs : List (Fin K₀.n),
        zs.Nodup ∧ v ∉ zs ∧ (∀ z ∈ zs, z ∈ V_S₀) ∧ 2 ≤ zs.length ∧
        (∀ k : ℕ, ∀ hk : k + 1 < zs.length,
          ∃ τ ∈ S₀, zhEvenCycle3 v (zs[k]'(by omega)) (zs[k + 1]'hk) τ.1 τ.2.1 τ.2.2 = true) ∧
        (∀ τ ∈ S₀, v ∈ dTriFinset τ →
          (∃ k : ℕ, ∃ hk : k + 1 < zs.length,
            zhEvenCycle3 v (zs[k]'(by omega)) (zs[k + 1]'hk) τ.1 τ.2.1 τ.2.2 = true) ∨
          (∃ h3 : 3 ≤ zs.length,
            zhEvenCycle3 v (zs[zs.length - 1]'(by omega)) (zs[0]'(by omega)) τ.1 τ.2.1 τ.2.2 = true)) ∧
        (|Φ_step (K₀.pos v) 0| < ℓ₂ →
          3 ≤ zs.length ∧
          ∀ k : Fin zs.length,
            ∃ τ ∈ S₀,
              zhEvenCycle3 v (zs[k.val]'k.isLt)
                (zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
                τ.1 τ.2.1 τ.2.2 = true) := by
    intro v hv
    obtain ⟨τ_v, hτ_v, hv_in_τv⟩ := hC3 v hv
    have hv_surf : K₀.pos v ∈ annSurfVerts S₀' := hMemSurfVerts hτ_v hv_in_τv
    obtain ⟨us, hus_nodup, hv_not_us, hfan⟩ := hOri_S0.2.2.2.2 (K₀.pos v) hv_surf
    have hus_ge2 : 2 ≤ us.length := by
      rcases hfan with ⟨h3, _⟩ | ⟨h2, _⟩ <;> omega
    have hus_in_VS0 : ∀ q ∈ us, ∃ z ∈ V_S₀, K₀.pos z = q := by
      intro q hq
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      rcases hfan with ⟨_, hperm⟩ | ⟨h2, hperm⟩
      · have hmem_arr :
            (us[m]'hm, us[(m + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
              annLinkArrows S₀' (K₀.pos v) := by
          rw [hperm.mem_iff, List.mem_map]
          exact ⟨⟨m, hm⟩, List.mem_finRange _, rfl⟩
        obtain ⟨y, hy, _, _, heq⟩ := hLinkArrowVerts v _ hmem_arr
        exact ⟨y, hy, (Prod.mk.inj heq).1.symm⟩
      · by_cases hm1 : m < us.length - 1
        · have hmem_arr :
              (us[m]'hm, us[m + 1]'(by omega)) ∈ annLinkArrows S₀' (K₀.pos v) := by
            rw [hperm.mem_iff, List.mem_map]
            exact ⟨⟨m, hm1⟩, List.mem_finRange _, rfl⟩
          obtain ⟨y, hy, _, _, heq⟩ := hLinkArrowVerts v _ hmem_arr
          exact ⟨y, hy, (Prod.mk.inj heq).1.symm⟩
        · have hm_last : m = us.length - 1 := by omega
          have hidx : us.length - 2 + 1 = us.length - 1 := by omega
          have hmem_arr :
              (us[us.length - 2]'(by omega), us[us.length - 1]'(by omega)) ∈
                annLinkArrows S₀' (K₀.pos v) := by
            rw [hperm.mem_iff, List.mem_map]
            exact ⟨⟨us.length - 2, by omega⟩, List.mem_finRange _, by simp [hidx]⟩
          obtain ⟨_, _, z, hz, heq⟩ := hLinkArrowVerts v _ hmem_arr
          subst hm_last
          exact ⟨z, hz, (Prod.mk.inj heq).2.symm⟩
    let pullVert : R3 → Fin K₀.n := fun q =>
      @dite _ (∃ z ∈ V_S₀, K₀.pos z = q) (Classical.propDecidable _)
        (fun h => Classical.choose h) (fun _ => v)
    let zs : List (Fin K₀.n) := us.map pullVert
    have hpull_spec : ∀ q ∈ us, pullVert q ∈ V_S₀ ∧ K₀.pos (pullVert q) = q := by
      intro q hq
      have hex := hus_in_VS0 q hq
      dsimp only [pullVert]
      split_ifs
      exact Classical.choose_spec hex
    have hzs_len : zs.length = us.length := List.length_map _
    have hzs_pos : ∀ (k : ℕ) (hk : k < zs.length),
        K₀.pos (zs[k]'hk) = us[k]'(by omega) := by
      intro k hk
      dsimp only [zs]
      rw [List.getElem_map]
      exact (hpull_spec _ (List.getElem_mem _)).2
    have hzs_map_pos : zs.map K₀.pos = us := by
      refine List.ext_getElem (by simp [hzs_len]) (fun k hk1 hk2 => ?_)
      rw [List.getElem_map]
      exact hzs_pos k (by simpa using hk1)
    have hzs_nodup : zs.Nodup := by
      rw [← hzs_map_pos] at hus_nodup
      exact List.Nodup.of_map K₀.pos hus_nodup
    have hv_not_zs : v ∉ zs := by
      intro hv_in
      apply hv_not_us
      rw [← hzs_map_pos]
      exact List.mem_map_of_mem hv_in
    have hzs_in_VS0 : ∀ z ∈ zs, z ∈ V_S₀ := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
      exact (hpull_spec q hq).1
    have hzs_consec : ∀ k : ℕ, ∀ hk : k + 1 < zs.length,
        ∃ τ ∈ S₀, zhEvenCycle3 v (zs[k]'(by omega)) (zs[k + 1]'hk) τ.1 τ.2.1 τ.2.2 = true := by
      intro k hk
      rw [← hLinkArrowIff, hzs_pos k (by omega), hzs_pos (k + 1) hk]
      rcases hfan with ⟨_, hperm⟩ | ⟨_, hperm⟩
      · rw [hperm.mem_iff, List.mem_map]
        refine ⟨⟨k, by omega⟩, List.mem_finRange _, ?_⟩
        have hmod : (k + 1) % us.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        simp [hmod]
      · rw [hperm.mem_iff, List.mem_map]
        exact ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩
    have hzs_cover : ∀ τ ∈ S₀, v ∈ dTriFinset τ →
        (∃ k : ℕ, ∃ hk : k + 1 < zs.length,
          zhEvenCycle3 v (zs[k]'(by omega)) (zs[k + 1]'hk) τ.1 τ.2.1 τ.2.2 = true) ∨
        (∃ h3 : 3 ≤ zs.length,
          zhEvenCycle3 v (zs[zs.length - 1]'(by omega)) (zs[0]'(by omega)) τ.1 τ.2.1 τ.2.2 = true) := by
      intro τ hτ hv_in
      have hex_ab : ∃ a b : Fin K₀.n, zhEvenCycle3 v a b τ.1 τ.2.1 τ.2.2 = true := by
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl | rfl
        · exact ⟨τ.2.1, τ.2.2, by unfold zhEvenCycle3; simp⟩
        · exact ⟨τ.2.2, τ.1, by unfold zhEvenCycle3; simp⟩
        · exact ⟨τ.1, τ.2.1, by unfold zhEvenCycle3; simp⟩
      obtain ⟨a, b, hev_ab⟩ := hex_ab
      have harr : (K₀.pos a, K₀.pos b) ∈ annLinkArrows S₀' (K₀.pos v) :=
        (hLinkArrowIff v a b).mpr ⟨τ, hτ, hev_ab⟩
      rcases hfan with ⟨h3_us, hperm⟩ | ⟨_, hperm⟩
      · rw [hperm.mem_iff, List.mem_map] at harr
        rcases harr with ⟨i, _, hi_eq⟩
        obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hi_eq
        by_cases hi1 : i.val + 1 < zs.length
        · left
          refine ⟨i.val, hi1, ?_⟩
          have ha : zs[i.val]'(by omega) = a := by
            apply hPosInj; rw [hzs_pos i.val (by omega), ha_eq]
          have hmod : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hb : zs[i.val + 1]'hi1 = b := by
            apply hPosInj
            rw [hzs_pos (i.val + 1) hi1, ← hb_eq]
            simp [hmod]
          rw [ha, hb]; exact hev_ab
        · right
          have h3_zs : 3 ≤ zs.length := by omega
          refine ⟨h3_zs, ?_⟩
          have hi_last : i.val = zs.length - 1 := by
            have := i.isLt; omega
          have ha : zs[zs.length - 1]'(by omega) = a := by
            apply hPosInj
            rw [hzs_pos (zs.length - 1) (by omega), ← ha_eq]
            simp [hi_last]
          have hmod0 : (i.val + 1) % us.length = 0 := by
            have : i.val + 1 = us.length := by have := i.isLt; omega
            rw [this, Nat.mod_self]
          have hb : zs[0]'(by omega) = b := by
            apply hPosInj
            rw [hzs_pos 0 (by omega), ← hb_eq]
            simp [hmod0]
          rw [ha, hb]; exact hev_ab
      · rw [hperm.mem_iff, List.mem_map] at harr
        rcases harr with ⟨i, _, hi_eq⟩
        obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hi_eq
        have hi1 : i.val + 1 < zs.length := by have := i.isLt; omega
        left
        refine ⟨i.val, hi1, ?_⟩
        have ha : zs[i.val]'(by omega) = a := by
          apply hPosInj; rw [hzs_pos i.val (by omega), ha_eq]
        have hb : zs[i.val + 1]'hi1 = b := by
          apply hPosInj; rw [hzs_pos (i.val + 1) hi1, hb_eq]
        rw [ha, hb]; exact hev_ab
    have hzs_int : |Φ_step (K₀.pos v) 0| < ℓ₂ →
        3 ≤ zs.length ∧
        ∀ k : Fin zs.length,
          ∃ τ ∈ S₀,
            zhEvenCycle3 v (zs[k.val]'k.isLt)
              (zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
              τ.1 τ.2.1 τ.2.2 = true := by
      intro hlt2
      have hv_not_bdry : K₀.pos v ∉ annBdryCarrier S₀' := by
        intro hmem
        linarith [hS0_bdry (K₀.pos v) hmem]
      rcases hfan with ⟨h3_us, hperm⟩ | ⟨h2_us, hperm⟩
      · refine ⟨by omega, fun k => ?_⟩
        rw [← hLinkArrowIff, hzs_pos k.val k.isLt,
            hzs_pos ((k.val + 1) % zs.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
        rw [hperm.mem_iff, List.mem_map]
        refine ⟨⟨k.val, by omega⟩, List.mem_finRange _, ?_⟩
        simp [hzs_len]
      · exfalso
        obtain ⟨τ₀, hτ₀, hev₀⟩ := hzs_consec 0 (by omega)
        have he_fwd : (K₀.pos v, us[0]'(by omega)) ∈ annDirEdges S₀' := by
          rw [hDirEdges_eq]
          refine List.mem_flatMap.mpr ⟨τ₀, hτ₀, ?_⟩
          rw [← hzs_pos 0 (by omega)]
          exact hEvenToEdge hev₀
        have he_rev : (us[0]'(by omega), K₀.pos v) ∉ annDirEdges S₀' := by
          rw [hDirEdges_eq, List.mem_flatMap]
          rintro ⟨τ', hτ', hmem_e⟩
          have hex_w : ∃ w : Fin K₀.n,
              zhEvenCycle3 v w (zs[0]'(by omega)) τ'.1 τ'.2.1 τ'.2.2 = true := by
            rw [← hzs_pos 0 (by omega)] at hmem_e
            simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at hmem_e
            rcases hmem_e with hp | hp | hp
            · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
              exact ⟨τ'.2.2, by
                unfold zhEvenCycle3
                rw [hPosInj h1, hPosInj h2]; simp⟩
            · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
              exact ⟨τ'.1, by
                unfold zhEvenCycle3
                rw [hPosInj h1, hPosInj h2]; simp⟩
            · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
              exact ⟨τ'.2.1, by
                unfold zhEvenCycle3
                rw [hPosInj h1, hPosInj h2]; simp⟩
          obtain ⟨w, hev_w⟩ := hex_w
          have harr_w : (K₀.pos w, us[0]'(by omega)) ∈ annLinkArrows S₀' (K₀.pos v) := by
            rw [← hzs_pos 0 (by omega)]
            exact (hLinkArrowIff v w (zs[0]'(by omega))).mpr ⟨τ', hτ', hev_w⟩
          rw [hperm.mem_iff, List.mem_map] at harr_w
          rcases harr_w with ⟨i, _, hi_eq⟩
          have h0_eq : us[i.val + 1]'(by have := i.isLt; omega) = us[0]'(by omega) :=
            (Prod.mk.inj hi_eq).2
          have hi0 : i.val + 1 = 0 := (hus_nodup.getElem_inj_iff).mp h0_eq
          omega
        have he_bdry : (K₀.pos v, us[0]'(by omega)) ∈ annBdryEdges S₀' := by
          unfold annBdryEdges
          exact List.mem_filter.mpr ⟨he_fwd, (hDecEq _).mpr he_rev⟩
        exact hv_not_bdry ⟨(K₀.pos v, us[0]'(by omega)), he_bdry,
          left_mem_segment ℝ (K₀.pos v) (us[0]'(by omega))⟩
    exact ⟨zs, hzs_nodup, hv_not_zs, hzs_in_VS0, by omega, hzs_consec, hzs_cover, hzs_int⟩

  
  
  
  let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)

  have hAffDecomp : ∀ (B : R3 →ᵃ[ℝ] R3) (y : R3), B y = B.linear y + B 0 := by
    intro B y
    have hvsub := AffineMap.linear_apply_vsub B y 0
    change B.linear (y - 0) = B y - B 0 at hvsub
    rw [sub_zero] at hvsub
    exact eq_add_of_sub_eq hvsub.symm

  have hAff2 : ∀ (B : R3 →ᵃ[ℝ] R3) (a₁ a₂ : ℝ) (P₁ P₂ : R3),
      a₁ + a₂ = 1 → B (a₁ • P₁ + a₂ • P₂) = a₁ • B P₁ + a₂ • B P₂ := by
    intro B a₁ a₂ P₁ P₂ hsum
    rw [hAffDecomp B _, hAffDecomp B P₁, hAffDecomp B P₂, map_add, map_smul, map_smul]
    have hB0 : B 0 = a₁ • B 0 + a₂ • B 0 := by rw [← add_smul, hsum, one_smul]
    conv_lhs => rhs; rw [hB0]
    module

  have hAff3 : ∀ (B : R3 →ᵃ[ℝ] R3) (a₁ a₂ a₃ : ℝ) (P₁ P₂ P₃ : R3),
      a₁ + a₂ + a₃ = 1 →
      B (a₁ • P₁ + a₂ • P₂ + a₃ • P₃) = a₁ • B P₁ + a₂ • B P₂ + a₃ • B P₃ := by
    intro B a₁ a₂ a₃ P₁ P₂ P₃ hsum
    rw [hAffDecomp B _, hAffDecomp B P₁, hAffDecomp B P₂, hAffDecomp B P₃,
        map_add, map_add, map_smul, map_smul, map_smul]
    have hB0 : B 0 = a₁ • B 0 + a₂ • B 0 + a₃ • B 0 := by
      rw [← add_smul, ← add_smul, hsum, one_smul]
    conv_lhs => rhs; rw [hB0]
    module

  have hCombo3InHull : ∀ {P₁ P₂ P₃ : R3} {a₁ a₂ a₃ : ℝ},
      0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      a₁ • P₁ + a₂ • P₂ + a₃ • P₃ ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) := by
    intro P₁ P₂ P₃ a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum
    have hP1 : P₁ ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    have hP2 : P₂ ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    have hP3 : P₃ ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    by_cases h12 : a₁ + a₂ = 0
    · have hz1 : a₁ = 0 := by linarith
      have hz2 : a₂ = 0 := by linarith
      have hz3 : a₃ = 1 := by linarith
      rw [hz1, hz2, hz3, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      exact hP3
    · have h12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (add_nonneg ha₁ ha₂) (Ne.symm h12)
      let q : R3 := (a₁ / (a₁ + a₂)) • P₁ + (a₂ / (a₁ + a₂)) • P₂
      have hq_in : q ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) :=
        (convex_convexHull ℝ _ ) hP1 hP2
          (div_nonneg ha₁ (le_of_lt h12_pos))
          (div_nonneg ha₂ (le_of_lt h12_pos))
          (by rw [← add_div, div_self (ne_of_gt h12_pos)])
      have hcomb : (a₁ + a₂) • q + a₃ • P₃ ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) :=
        (convex_convexHull ℝ _) hq_in hP3 (add_nonneg ha₁ ha₂) ha₃ hsum
      have heq : (a₁ + a₂) • q + a₃ • P₃ = a₁ • P₁ + a₂ • P₂ + a₃ • P₃ := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ (ne_of_gt h12_pos),
            mul_div_cancel₀ _ (ne_of_gt h12_pos)]
      rwa [heq] at hcomb

  have hTriSubWF : ∀ τ ∈ S₀,
      let Δ : AnnTri3 := (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2)
      annTriSet Δ ⊆ W_core ∧ annTriSet Δ ⊆ F_core ∧
      ∃ t ∈ K₀.tets,
        annTriSet Δ ⊆
          polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) := by
    intro τ hτ Δ
    have hSubW : annTriSet Δ ⊆ W_core := by
      rw [← hImg]
      exact (hTriSubSimp τ).trans
        (Set.image_mono (hSimpSubCar (hS0_simps τ hτ).2.1))
    have hSubF : annTriSet Δ ⊆ F_core := by
      rw [← hCar_S0]
      intro y hy
      exact ⟨Δ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, hy⟩
    obtain ⟨_, t, ht, hsub_t⟩ := (hS0_simps τ hτ).2.1
    refine ⟨hSubW, hSubF, t, ht, ?_⟩
    rw [(hCol_sub.2 t ht).1]
    refine convexHull_mono ?_
    intro z hz
    simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hin : ∀ v ∈ dTriFinset τ,
        K₀.pos v ∈ ({K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2} : Set R3) := by
      intro v hv
      have hvt := hsub_t hv
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl | rfl <;> simp
    rcases hz with rfl | rfl | rfl
    · exact hin τ.1 (by simp [dTriFinset])
    · exact hin τ.2.1 (by simp [dTriFinset])
    · exact hin τ.2.2 (by simp [dTriFinset])

  have hBdryVertEq2 : ∀ {f : Finset (Fin K₀.n)} {v : Fin K₀.n},
      K₀.isBdryFace f → v ∈ f → v ∈ V_S₀ → |Φ_step (K₀.pos v) 0| = ℓ₂ := by
    intro f v hf hvf hv
    have hw_bdry : Pi.single v (1 : ℝ) ∈ K₀.bdryCarrier :=
      ⟨f, hf, hSimpMono (Finset.singleton_subset_iff.mpr hvf) (hSingleSimp v)⟩
    have hpos_bdry : K₀.pos v ∈ W_core \ interior W_core := by
      rw [← hBdry, ← hGeomSingle v]
      exact ⟨Pi.single v (1 : ℝ), hw_bdry, rfl⟩
    exact (hVS0_bdry v hv).mp hpos_bdry

  have hMaxAxisChoice : ∀ (X : R3),
      max (|X 1 - p.1|) (|X 2 - p.2|) = r₀ →
      ∃ (k j : Fin 3) (p_k p_j : ℝ),
        |X k - p_k| = r₀ ∧
        (∀ z : R3,
          |Φ_step z k - p_k| ≤ ρ_step z ∧
          |Φ_step z j - p_j| ≤ ρ_step z ∧
          max (|Φ_step z k - p_k|) (|Φ_step z j - p_j|) = ρ_step z) ∧
        (∀ i : Fin 3, i = 0 ∨ i = k ∨ i = j) := by
    intro X hmax
    rcases max_choice (|X 1 - p.1|) (|X 2 - p.2|) with h1 | h2
    · refine ⟨1, 2, p.1, p.2, h1.symm.trans hmax, fun z => ⟨le_max_left _ _, le_max_right _ _, rfl⟩, ?_⟩
      intro i; fin_cases i <;> simp
    · refine ⟨2, 1, p.2, p.1, h2.symm.trans hmax,
        fun z => ⟨le_max_right _ _, le_max_left _ _, max_comm _ _⟩, ?_⟩
      intro i; fin_cases i <;> simp

  have hNoFlatSlice : ∀ τ ∈ S₀, ∀ c : ℝ, ℓ_buf ≤ |c| →
      ¬ (Φ_step (K₀.pos τ.1) 0 = c ∧ Φ_step (K₀.pos τ.2.1) 0 = c ∧
         Φ_step (K₀.pos τ.2.2) 0 = c) := by
    intro τ hτ c hc ⟨hc1, hc2, hc3⟩
    let P₁ := K₀.pos τ.1
    let P₂ := K₀.pos τ.2.1
    let P₃ := K₀.pos τ.2.2
    let Δ : AnnTri3 := (P₁, P₂, P₃)
    obtain ⟨hSubW, hSubF, t, ht, hSubT⟩ := hTriSubWF τ hτ
    obtain ⟨B, hEqB⟩ := (hCol_sub.2 t ht).2.1
    have hOnΔ : ∀ y ∈ annTriSet Δ,
        Φ_step y 0 = c ∧ h_tilde (Φ_step y) = y ∧ ρ_step y = r₀ := by
      have hConvC : Convex ℝ {y : R3 | B y 0 = c} := by
        intro x hx y hy a b _ _ hab
        change B (a • x + b • y) 0 = c
        rw [hAff2 B a b x y hab]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hx' : B x 0 = c := hx
        have hy' : B y 0 = c := hy
        rw [hx', hy', ← add_mul, hab, one_mul]
      have hSubC : annTriSet Δ ⊆ {y : R3 | B y 0 = c} := by
        refine convexHull_min ?_ hConvC
        intro z hz
        simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · change B P₁ 0 = c; rw [← hEqB (hSubT (subset_convexHull ℝ _ (by simp [P₁])))]; exact hc1
        · change B P₂ 0 = c; rw [← hEqB (hSubT (subset_convexHull ℝ _ (by simp [P₂])))]; exact hc2
        · change B P₃ 0 = c; rw [← hEqB (hSubT (subset_convexHull ℝ _ (by simp [P₃])))]; exact hc3
      intro y hy
      have hy0 : Φ_step y 0 = c := by
        rw [hEqB (hSubT hy)]; exact hSubC hy
      have hcol := hCol_sub.1 y (hSubW hy) (by rw [hy0]; exact hc)
      exact ⟨hy0, hcol.1, hcol.2.mp (hSubF hy)⟩
    let z_cen : R3 := (1 / 3 : ℝ) • P₁ + (1 / 3 : ℝ) • P₂ + (1 / 3 : ℝ) • P₃
    have hcen_in : z_cen ∈ annTriSet Δ :=
      hCombo3InHull (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hP1_in : P₁ ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp [Δ])
    have hP2_in : P₂ ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp [Δ])
    have hP3_in : P₃ ∈ annTriSet Δ := subset_convexHull ℝ _ (by simp [Δ])
    have hΦ_cen : Φ_step z_cen =
        (1 / 3 : ℝ) • Φ_step P₁ + (1 / 3 : ℝ) • Φ_step P₂ + (1 / 3 : ℝ) • Φ_step P₃ := by
      rw [hEqB (hSubT hcen_in), hEqB (hSubT hP1_in), hEqB (hSubT hP2_in), hEqB (hSubT hP3_in)]
      exact hAff3 B (1 / 3) (1 / 3) (1 / 3) P₁ P₂ P₃ (by norm_num)
    obtain ⟨k, j, p_k, _, hXcen_k, hRho_kj, hFin3⟩ :=
      hMaxAxisChoice (Φ_step z_cen) (hOnΔ z_cen hcen_in).2.2
    let σ_k : ℝ := if 0 ≤ Φ_step z_cen k - p_k then 1 else -1
    have hσ_cases : σ_k = 1 ∨ σ_k = -1 := by
      dsimp only [σ_k]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hσ_sq : σ_k * σ_k = 1 := by
      rcases hσ_cases with h | h <;> rw [h] <;> norm_num
    have hσ_cen : σ_k * (Φ_step z_cen k - p_k) = r₀ := by
      dsimp only [σ_k]
      split_ifs with hnn
      · linarith [abs_of_nonneg hnn]
      · linarith [abs_of_neg (not_le.mp hnn)]
    have hBound_k : ∀ y ∈ annTriSet Δ, σ_k * (Φ_step y k - p_k) ≤ r₀ := by
      intro y hy
      have hle : |Φ_step y k - p_k| ≤ r₀ := by
        rw [← (hOnΔ y hy).2.2]; exact (hRho_kj y).1
      rcases hσ_cases with h | h <;> rw [h]
      · linarith [le_abs_self (Φ_step y k - p_k)]
      · linarith [neg_le_abs (Φ_step y k - p_k)]
    have hb1 := hBound_k P₁ hP1_in
    have hb2 := hBound_k P₂ hP2_in
    have hb3 := hBound_k P₃ hP3_in
    have hcen_k_avg : σ_k * (Φ_step z_cen k - p_k) =
        (1 / 3 : ℝ) * (σ_k * (Φ_step P₁ k - p_k)) +
        (1 / 3 : ℝ) * (σ_k * (Φ_step P₂ k - p_k)) +
        (1 / 3 : ℝ) * (σ_k * (Φ_step P₃ k - p_k)) := by
      have hcen_k_coord : Φ_step z_cen k =
          (1 / 3 : ℝ) * Φ_step P₁ k + (1 / 3 : ℝ) * Φ_step P₂ k + (1 / 3 : ℝ) * Φ_step P₃ k := by
        rw [hΦ_cen]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hcen_k_coord]; ring
    have hEq_k : ∀ Q ∈ ({P₁, P₂, P₃} : Set R3), Φ_step Q k = p_k + σ_k * r₀ := by
      have h1k : σ_k * (Φ_step P₁ k - p_k) = r₀ := by linarith
      have h2k : σ_k * (Φ_step P₂ k - p_k) = r₀ := by linarith
      have h3k : σ_k * (Φ_step P₃ k - p_k) = r₀ := by linarith
      have hsolve : ∀ x : ℝ, σ_k * (x - p_k) = r₀ → x = p_k + σ_k * r₀ := by
        intro x hx
        calc x = p_k + (σ_k * σ_k) * (x - p_k) := by rw [hσ_sq]; ring
          _ = p_k + σ_k * (σ_k * (x - p_k)) := by ring
          _ = p_k + σ_k * r₀ := by rw [hx]
      intro Q hQ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact hsolve _ h1k
      · exact hsolve _ h2k
      · exact hsolve _ h3k
    have hSortedContra : ∀ Q₁ Q₂ Q₃ : R3,
        Q₁ ∈ ({P₁, P₂, P₃} : Set R3) →
        Q₂ ∈ ({P₁, P₂, P₃} : Set R3) →
        Q₃ ∈ ({P₁, P₂, P₃} : Set R3) →
        ({Q₁, Q₂, Q₃} : Set R3) = {P₁, P₂, P₃} →
        Φ_step Q₁ j ≤ Φ_step Q₂ j → Φ_step Q₂ j ≤ Φ_step Q₃ j → False := by
      intro Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ hSetEq hle12 hle23
      have hQ₁_in : Q₁ ∈ annTriSet Δ := subset_convexHull ℝ _ hQ₁
      have hQ₂_in : Q₂ ∈ annTriSet Δ := subset_convexHull ℝ _ hQ₂
      have hQ₃_in : Q₃ ∈ annTriSet Δ := subset_convexHull ℝ _ hQ₃
      let α : ℝ :=
        if Φ_step Q₃ j = Φ_step Q₁ j then 0
        else (Φ_step Q₂ j - Φ_step Q₁ j) / (Φ_step Q₃ j - Φ_step Q₁ j)
      have hα0 : 0 ≤ α := by
        dsimp only [α]
        split_ifs with heq
        · exact le_rfl
        · exact div_nonneg (by linarith) (by linarith)
      have hα1 : α ≤ 1 := by
        dsimp only [α]
        split_ifs with heq
        · norm_num
        · have hpos : 0 < Φ_step Q₃ j - Φ_step Q₁ j :=
            lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr heq).symm
          exact (div_le_one hpos).mpr (by linarith)
      let y₂ : R3 := (1 - α) • Q₁ + α • Q₃
      have hy₂_in : y₂ ∈ annTriSet Δ :=
        (convex_convexHull ℝ _) hQ₁_in hQ₃_in (by linarith) hα0 (by ring)
      have hΦ_y₂ : Φ_step y₂ = (1 - α) • Φ_step Q₁ + α • Φ_step Q₃ := by
        rw [hEqB (hSubT hy₂_in), hEqB (hSubT hQ₁_in), hEqB (hSubT hQ₃_in)]
        exact hAff2 B (1 - α) α Q₁ Q₃ (by ring)
      have hΦ_eq : Φ_step y₂ = Φ_step Q₂ := by
        ext i
        rw [hΦ_y₂]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases hFin3 i with hi | hi | hi <;> rw [hi]
        · rw [(hOnΔ Q₁ hQ₁_in).1, (hOnΔ Q₃ hQ₃_in).1, (hOnΔ Q₂ hQ₂_in).1]; ring
        · rw [hEq_k Q₁ hQ₁, hEq_k Q₃ hQ₃, hEq_k Q₂ hQ₂]; ring
        · dsimp only [α]
          split_ifs with heq
          · linarith
          · have hne : Φ_step Q₃ j - Φ_step Q₁ j ≠ 0 := sub_ne_zero.mpr heq
            calc (1 - (Φ_step Q₂ j - Φ_step Q₁ j) / (Φ_step Q₃ j - Φ_step Q₁ j)) * Φ_step Q₁ j +
                  (Φ_step Q₂ j - Φ_step Q₁ j) / (Φ_step Q₃ j - Φ_step Q₁ j) * Φ_step Q₃ j
                = Φ_step Q₁ j + ((Φ_step Q₂ j - Φ_step Q₁ j) / (Φ_step Q₃ j - Φ_step Q₁ j)) *
                    (Φ_step Q₃ j - Φ_step Q₁ j) := by ring
              _ = Φ_step Q₂ j := by rw [div_mul_cancel₀ _ hne]; ring
      have hy₂_eq_Q₂ : Q₂ = y₂ := by
        calc Q₂ = h_tilde (Φ_step Q₂) := ((hOnΔ Q₂ hQ₂_in).2.1).symm
          _ = h_tilde (Φ_step y₂) := by rw [hΦ_eq]
          _ = y₂ := (hOnΔ y₂ hy₂_in).2.1
      have hCol : Collinear ℝ ({Q₁, Q₂, Q₃} : Set R3) := by
        rw [collinear_iff_of_mem (Set.mem_insert Q₁ _)]
        refine ⟨Q₃ - Q₁, fun x hx => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · refine ⟨α, ?_⟩
          rw [vadd_eq_add, hy₂_eq_Q₂]
          dsimp only [y₂]
          module
        · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
      rw [hSetEq] at hCol
      exact hOri_S0.2.2.1 Δ (List.mem_map.mpr ⟨τ, hτ, rfl⟩) hCol
    have hm1 : P₁ ∈ ({P₁, P₂, P₃} : Set R3) := by simp
    have hm2 : P₂ ∈ ({P₁, P₂, P₃} : Set R3) := by simp
    have hm3 : P₃ ∈ ({P₁, P₂, P₃} : Set R3) := by simp
    rcases le_total (Φ_step P₁ j) (Φ_step P₂ j) with h12 | h21
    · rcases le_total (Φ_step P₂ j) (Φ_step P₃ j) with h23 | h32
      · exact hSortedContra P₁ P₂ P₃ hm1 hm2 hm3 rfl h12 h23
      · rcases le_total (Φ_step P₁ j) (Φ_step P₃ j) with h13 | h31
        · exact hSortedContra P₁ P₃ P₂ hm1 hm3 hm2 (by ext; simp; tauto) h13 h32
        · exact hSortedContra P₃ P₁ P₂ hm3 hm1 hm2 (by ext; simp; tauto) h31 h12
    · rcases le_total (Φ_step P₁ j) (Φ_step P₃ j) with h13 | h31
      · exact hSortedContra P₂ P₁ P₃ hm2 hm1 hm3 (by ext; simp; tauto) h21 h13
      · rcases le_total (Φ_step P₂ j) (Φ_step P₃ j) with h23 | h32
        · exact hSortedContra P₂ P₃ P₁ hm2 hm3 hm1 (by ext; simp; tauto) h23 h31
        · exact hSortedContra P₃ P₂ P₁ hm3 hm2 hm1 (by ext; simp; tauto) h32 h21

  have hC7 : ∀ τ ∈ S₀, ¬ K₀.isBdryFace (dTriFinset τ) := by
    intro τ hτ hbdry
    have hsub := (hS0_simps τ hτ).2.2
    have ha1 := hBdryVertEq2 hbdry (by simp [dTriFinset] : τ.1 ∈ dTriFinset τ)
      (hsub (by simp [dTriFinset]))
    have ha2 := hBdryVertEq2 hbdry (by simp [dTriFinset] : τ.2.1 ∈ dTriFinset τ)
      (hsub (by simp [dTriFinset]))
    have ha3 := hBdryVertEq2 hbdry (by simp [dTriFinset] : τ.2.2 ∈ dTriFinset τ)
      (hsub (by simp [dTriFinset]))
    obtain ⟨_, _, t, ht, hSubT⟩ := hTriSubWF τ hτ
    have hP1 : K₀.pos τ.1 ∈ polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) :=
      hSubT (subset_convexHull ℝ _ (by simp))
    have hP2 : K₀.pos τ.2.1 ∈ polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) :=
      hSubT (subset_convexHull ℝ _ (by simp))
    have hP3 : K₀.pos τ.2.2 ∈ polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) :=
      hSubT (subset_convexHull ℝ _ (by simp))
    rcases (hCol_sub.2 t ht).2.2 with hS1 | hS2 | hS3 | hS4 | hS5
    · linarith [hS1 _ hP1]
    · have h := hS2 _ hP1
      have : |Φ_step (K₀.pos τ.1) 0| ≤ ℓ_a := abs_le.mpr ⟨by linarith, h.2⟩
      linarith
    · have hc1 : Φ_step (K₀.pos τ.1) 0 = ℓ₂ := by
        have hpos : 0 ≤ Φ_step (K₀.pos τ.1) 0 := by linarith [hS3 _ hP1]
        linarith [abs_of_nonneg hpos]
      have hc2 : Φ_step (K₀.pos τ.2.1) 0 = ℓ₂ := by
        have hpos : 0 ≤ Φ_step (K₀.pos τ.2.1) 0 := by linarith [hS3 _ hP2]
        linarith [abs_of_nonneg hpos]
      have hc3 : Φ_step (K₀.pos τ.2.2) 0 = ℓ₂ := by
        have hpos : 0 ≤ Φ_step (K₀.pos τ.2.2) 0 := by linarith [hS3 _ hP3]
        linarith [abs_of_nonneg hpos]
      exact hNoFlatSlice τ hτ ℓ₂ (by rw [abs_of_pos (by linarith)]; linarith) ⟨hc1, hc2, hc3⟩
    · have h := hS4 _ hP1
      have : |Φ_step (K₀.pos τ.1) 0| ≤ ℓ_a := abs_le.mpr ⟨h.1, by linarith⟩
      linarith
    · have hc1 : Φ_step (K₀.pos τ.1) 0 = -ℓ₂ := by
        have hneg : Φ_step (K₀.pos τ.1) 0 < 0 := by linarith [hS5 _ hP1]
        linarith [abs_of_neg hneg]
      have hc2 : Φ_step (K₀.pos τ.2.1) 0 = -ℓ₂ := by
        have hneg : Φ_step (K₀.pos τ.2.1) 0 < 0 := by linarith [hS5 _ hP2]
        linarith [abs_of_neg hneg]
      have hc3 : Φ_step (K₀.pos τ.2.2) 0 = -ℓ₂ := by
        have hneg : Φ_step (K₀.pos τ.2.2) 0 < 0 := by linarith [hS5 _ hP3]
        linarith [abs_of_neg hneg]
      exact hNoFlatSlice τ hτ (-ℓ₂)
        (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) ⟨hc1, hc2, hc3⟩

  have hC8 : ∀ τ ∈ S₀, (∃ v₀ ∈ dTriFinset τ, ℓ_buf < |Φ_step (K₀.pos v₀) 0|) →
      let z_cen := (1 / 3 : ℝ) • K₀.pos τ.1 + (1 / 3 : ℝ) • K₀.pos τ.2.1 + (1 / 3 : ℝ) • K₀.pos τ.2.2
      ℓ_buf < |Φ_step z_cen 0| ∧ |Φ_step z_cen 0| < ℓ₂ := by
    intro τ hτ ⟨v₀, hv₀_in, hv₀_gt⟩ z_cen
    obtain ⟨hSubW, _, t, ht, hSubT⟩ := hTriSubWF τ hτ
    obtain ⟨B, hEqB⟩ := (hCol_sub.2 t ht).2.1
    have hP1 : K₀.pos τ.1 ∈ annTriSet (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) :=
      subset_convexHull ℝ _ (by simp)
    have hP2 : K₀.pos τ.2.1 ∈ annTriSet (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) :=
      subset_convexHull ℝ _ (by simp)
    have hP3 : K₀.pos τ.2.2 ∈ annTriSet (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) :=
      subset_convexHull ℝ _ (by simp)
    have hcen_in : z_cen ∈ annTriSet (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) :=
      hCombo3InHull (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hv₀_T : K₀.pos v₀ ∈
        polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv₀_in
      rcases hv₀_in with rfl | rfl | rfl
      · exact hSubT hP1
      · exact hSubT hP2
      · exact hSubT hP3
    have hex_σ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ y ∈ polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)),
          ℓ_buf ≤ σ * Φ_step y 0 := by
      rcases (hCol_sub.2 t ht).2.2 with hS1 | hS2 | hS3 | hS4 | hS5
      · exfalso; linarith [hS1 _ hv₀_T]
      · exact ⟨1, Or.inl rfl, fun y hy => by linarith [(hS2 y hy).1]⟩
      · exact ⟨1, Or.inl rfl, fun y hy => by linarith [hS3 y hy]⟩
      · exact ⟨-1, Or.inr rfl, fun y hy => by linarith [(hS4 y hy).2]⟩
      · exact ⟨-1, Or.inr rfl, fun y hy => by linarith [hS5 y hy]⟩
    obtain ⟨σ, hσ, hSlab_σ⟩ := hex_σ
    have hcen_coord : Φ_step z_cen 0 =
        (1 / 3 : ℝ) * Φ_step (K₀.pos τ.1) 0 +
        (1 / 3 : ℝ) * Φ_step (K₀.pos τ.2.1) 0 +
        (1 / 3 : ℝ) * Φ_step (K₀.pos τ.2.2) 0 := by
      have haff : Φ_step z_cen =
          (1 / 3 : ℝ) • Φ_step (K₀.pos τ.1) +
          (1 / 3 : ℝ) • Φ_step (K₀.pos τ.2.1) +
          (1 / 3 : ℝ) • Φ_step (K₀.pos τ.2.2) := by
        rw [hEqB (hSubT hcen_in), hEqB (hSubT hP1), hEqB (hSubT hP2), hEqB (hSubT hP3)]
        exact hAff3 B (1 / 3) (1 / 3) (1 / 3) _ _ _ (by norm_num)
      rw [haff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hge1 := hSlab_σ _ (hSubT hP1)
    have hge2 := hSlab_σ _ (hSubT hP2)
    have hge3 := hSlab_σ _ (hSubT hP3)
    have hv₀_σ_gt : ℓ_buf < σ * Φ_step (K₀.pos v₀) 0 := by
      have hge_v₀ := hSlab_σ _ hv₀_T
      rcases hσ with rfl | rfl
      · linarith [abs_of_pos (show 0 < Φ_step (K₀.pos v₀) 0 by linarith)]
      · linarith [abs_of_neg (show Φ_step (K₀.pos v₀) 0 < 0 by linarith)]
    have hcen_σ_coord : σ * Φ_step z_cen 0 =
        (1 / 3 : ℝ) * (σ * Φ_step (K₀.pos τ.1) 0) +
        (1 / 3 : ℝ) * (σ * Φ_step (K₀.pos τ.2.1) 0) +
        (1 / 3 : ℝ) * (σ * Φ_step (K₀.pos τ.2.2) 0) := by
      rw [hcen_coord]; ring
    have hcen_σ_gt : ℓ_buf < σ * Φ_step z_cen 0 := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv₀_in
      rcases hv₀_in with rfl | rfl | rfl <;> linarith
    have hcen_abs_eq : |Φ_step z_cen 0| = σ * Φ_step z_cen 0 := by
      rcases hσ with rfl | rfl
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    refine ⟨by linarith, ?_⟩
    have hcen_le2 : |Φ_step z_cen 0| ≤ ℓ₂ := hW_le2 z_cen (hSubW hcen_in)
    refine lt_of_le_of_ne hcen_le2 ?_
    intro heq2
    have hle1 : σ * Φ_step (K₀.pos τ.1) 0 ≤ ℓ₂ := by
      have := hW_le2 _ (hSubW hP1)
      rcases hσ with rfl | rfl
      · linarith [le_abs_self (Φ_step (K₀.pos τ.1) 0)]
      · linarith [neg_le_abs (Φ_step (K₀.pos τ.1) 0)]
    have hle2 : σ * Φ_step (K₀.pos τ.2.1) 0 ≤ ℓ₂ := by
      have := hW_le2 _ (hSubW hP2)
      rcases hσ with rfl | rfl
      · linarith [le_abs_self (Φ_step (K₀.pos τ.2.1) 0)]
      · linarith [neg_le_abs (Φ_step (K₀.pos τ.2.1) 0)]
    have hle3 : σ * Φ_step (K₀.pos τ.2.2) 0 ≤ ℓ₂ := by
      have := hW_le2 _ (hSubW hP3)
      rcases hσ with rfl | rfl
      · linarith [le_abs_self (Φ_step (K₀.pos τ.2.2) 0)]
      · linarith [neg_le_abs (Φ_step (K₀.pos τ.2.2) 0)]
    have heq_all : Φ_step (K₀.pos τ.1) 0 = σ * ℓ₂ ∧
        Φ_step (K₀.pos τ.2.1) 0 = σ * ℓ₂ ∧
        Φ_step (K₀.pos τ.2.2) 0 = σ * ℓ₂ := by
      rcases hσ with rfl | rfl <;> refine ⟨by linarith, by linarith, by linarith⟩
    have habs_c : ℓ_buf ≤ |σ * ℓ₂| := by
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]; linarith
      · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]; linarith
    exact hNoFlatSlice τ hτ (σ * ℓ₂) habs_c heq_all

  have hC9_nbdry : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, ∀ c₁ c₂ : Fin K₀.n,
      u ≠ v → c₁ ≠ c₂ → dTriFinset τ₁ = {u, v, c₁} → dTriFinset τ₂ = {u, v, c₂} →
      ¬ (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ ({u, v} : Finset (Fin K₀.n)) ⊆ f) := by
    intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12 hd1 hd2 ⟨f, hf_bdry, huv_f⟩
    let P_u := K₀.pos u
    let P_v := K₀.pos v
    let P_c1 := K₀.pos c₁
    let P_c2 := K₀.pos c₂
    let Δ₁ : AnnTri3 := (K₀.pos τ₁.1, K₀.pos τ₁.2.1, K₀.pos τ₁.2.2)
    let Δ₂ : AnnTri3 := (K₀.pos τ₂.1, K₀.pos τ₂.2.1, K₀.pos τ₂.2.2)
    have hVertSetEq : ∀ {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n} {c : Fin K₀.n},
        dTriFinset τ = {u, v, c} →
        ({K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2} : Set R3) = {P_u, P_v, K₀.pos c} := by
      intro τ c hd
      ext z
      have hiff : ∀ w : Fin K₀.n, w ∈ dTriFinset τ ↔ w ∈ ({u, v, c} : Finset (Fin K₀.n)) :=
        fun w => by rw [hd]
      constructor
      · intro hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        have hex : ∃ w ∈ dTriFinset τ, K₀.pos w = z := by
          rcases hz with rfl | rfl | rfl
          · exact ⟨τ.1, by simp [dTriFinset], rfl⟩
          · exact ⟨τ.2.1, by simp [dTriFinset], rfl⟩
          · exact ⟨τ.2.2, by simp [dTriFinset], rfl⟩
        rcases hex with ⟨w, hw, rfl⟩
        rw [hiff] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp [P_u, P_v]
      · intro hz
        simp only [P_u, P_v, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        have hex : ∃ w ∈ ({u, v, c} : Finset (Fin K₀.n)), K₀.pos w = z := by
          rcases hz with rfl | rfl | rfl
          · exact ⟨u, by simp, rfl⟩
          · exact ⟨v, by simp, rfl⟩
          · exact ⟨c, by simp, rfl⟩
        rcases hex with ⟨w, hw, rfl⟩
        rw [← hiff] at hw
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp
    have hSet1 : ({K₀.pos τ₁.1, K₀.pos τ₁.2.1, K₀.pos τ₁.2.2} : Set R3) = {P_u, P_v, P_c1} :=
      hVertSetEq hd1
    have hSet2 : ({K₀.pos τ₂.1, K₀.pos τ₂.2.1, K₀.pos τ₂.2.2} : Set R3) = {P_u, P_v, P_c2} :=
      hVertSetEq hd2
    have hHull1 : annTriSet Δ₁ = convexHull ℝ ({P_u, P_v, P_c1} : Set R3) := by
      unfold annTriSet; rw [hSet1]
    have hHull2 : annTriSet Δ₂ = convexHull ℝ ({P_u, P_v, P_c2} : Set R3) := by
      unfold annTriSet; rw [hSet2]
    have hAbs_u : |Φ_step P_u 0| = ℓ₂ :=
      hBdryVertEq2 hf_bdry (huv_f (by simp)) hu
    have hAbs_v : |Φ_step P_v 0| = ℓ₂ :=
      hBdryVertEq2 hf_bdry (huv_f (by simp)) hv
    let σ : ℝ := if 0 ≤ Φ_step P_u 0 then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by
      dsimp only [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hPu0 : Φ_step P_u 0 = σ * ℓ₂ := by
      dsimp only [σ]
      split_ifs with hnn
      · linarith [abs_of_nonneg hnn]
      · linarith [abs_of_neg (not_le.mp hnn)]
    obtain ⟨hSubW₁, hSubF₁, t₁, ht₁, hSubT₁⟩ := hTriSubWF τ₁ hτ₁
    obtain ⟨hSubW₂, hSubF₂, t₂, ht₂, hSubT₂⟩ := hTriSubWF τ₂ hτ₂
    obtain ⟨B₁, hEqB₁⟩ := (hCol_sub.2 t₁ ht₁).2.1
    obtain ⟨B₂, hEqB₂⟩ := (hCol_sub.2 t₂ ht₂).2.1
    have hSlabEnd : ∀ {t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n},
        t ∈ K₀.tets →
        P_u ∈ polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) →
        ∀ y ∈ polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)),
          ℓ_a ≤ σ * Φ_step y 0 := by
      intro t ht hPu_T y hy
      rcases (hCol_sub.2 t ht).2.2 with hS1 | hS2 | hS3 | hS4 | hS5
      · exfalso; linarith [hS1 P_u hPu_T]
      · exfalso
        have h := hS2 P_u hPu_T
        have : |Φ_step P_u 0| ≤ ℓ_a := abs_le.mpr ⟨by linarith, h.2⟩
        linarith
      · rcases hσ with hs | hs
        · rw [hs]; linarith [hS3 y hy]
        · exfalso; rw [hs] at hPu0; linarith [hS3 P_u hPu_T]
      · exfalso
        have h := hS4 P_u hPu_T
        have : |Φ_step P_u 0| ≤ ℓ_a := abs_le.mpr ⟨h.1, by linarith⟩
        linarith
      · rcases hσ with hs | hs
        · exfalso; rw [hs] at hPu0; linarith [hS5 P_u hPu_T]
        · rw [hs]; linarith [hS5 y hy]
    have hPu_Δ₁ : P_u ∈ annTriSet Δ₁ := by rw [hHull1]; exact subset_convexHull ℝ _ (by simp)
    have hPv_Δ₁ : P_v ∈ annTriSet Δ₁ := by rw [hHull1]; exact subset_convexHull ℝ _ (by simp)
    have hPc1_Δ₁ : P_c1 ∈ annTriSet Δ₁ := by rw [hHull1]; exact subset_convexHull ℝ _ (by simp)
    have hPu_Δ₂ : P_u ∈ annTriSet Δ₂ := by rw [hHull2]; exact subset_convexHull ℝ _ (by simp)
    have hPv_Δ₂ : P_v ∈ annTriSet Δ₂ := by rw [hHull2]; exact subset_convexHull ℝ _ (by simp)
    have hPc2_Δ₂ : P_c2 ∈ annTriSet Δ₂ := by rw [hHull2]; exact subset_convexHull ℝ _ (by simp)
    have hColΔ₁ : ∀ y ∈ annTriSet Δ₁, h_tilde (Φ_step y) = y ∧ ρ_step y = r₀ := by
      intro y hy
      have hge_a : ℓ_a ≤ σ * Φ_step y 0 := hSlabEnd ht₁ (hSubT₁ hPu_Δ₁) y (hSubT₁ hy)
      have hge_buf : ℓ_buf ≤ |Φ_step y 0| := by
        rcases hσ with hs | hs <;> rw [hs] at hge_a
        · linarith [le_abs_self (Φ_step y 0)]
        · linarith [neg_le_abs (Φ_step y 0)]
      have hc := hCol_sub.1 y (hSubW₁ hy) hge_buf
      exact ⟨hc.1, hc.2.mp (hSubF₁ hy)⟩
    have hColΔ₂ : ∀ y ∈ annTriSet Δ₂, h_tilde (Φ_step y) = y ∧ ρ_step y = r₀ := by
      intro y hy
      have hge_a : ℓ_a ≤ σ * Φ_step y 0 := hSlabEnd ht₂ (hSubT₂ hPu_Δ₂) y (hSubT₂ hy)
      have hge_buf : ℓ_buf ≤ |Φ_step y 0| := by
        rcases hσ with hs | hs <;> rw [hs] at hge_a
        · linarith [le_abs_self (Φ_step y 0)]
        · linarith [neg_le_abs (Φ_step y 0)]
      have hc := hCol_sub.1 y (hSubW₂ hy) hge_buf
      exact ⟨hc.1, hc.2.mp (hSubF₂ hy)⟩
    have hPv0 : Φ_step P_v 0 = σ * ℓ₂ := by
      have hge_a : ℓ_a ≤ σ * Φ_step P_v 0 := hSlabEnd ht₁ (hSubT₁ hPu_Δ₁) P_v (hSubT₁ hPv_Δ₁)
      rcases hσ with hs | hs <;> rw [hs] at hge_a ⊢
      · linarith [abs_of_pos (show 0 < Φ_step P_v 0 by linarith)]
      · linarith [abs_of_neg (show Φ_step P_v 0 < 0 by linarith)]
    let X_u := Φ_step P_u
    let X_v := Φ_step P_v
    let X_c1 := Φ_step P_c1
    let X_c2 := Φ_step P_c2
    let d₁ : ℝ := ℓ₂ - σ * X_c1 0
    let d₂ : ℝ := ℓ₂ - σ * X_c2 0
    have hd_pos : ∀ {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n} {c : Fin K₀.n},
        τ ∈ S₀ → dTriFinset τ = {u, v, c} → 0 < ℓ₂ - σ * Φ_step (K₀.pos c) 0 := by
      intro τ c hτ hdc
      have hc_le : |Φ_step (K₀.pos c) 0| ≤ ℓ₂ := hW_le2 (K₀.pos c) (hPosInW c)
      have hle : σ * Φ_step (K₀.pos c) 0 ≤ ℓ₂ := by
        rcases hσ with hs | hs <;> rw [hs]
        · linarith [le_abs_self (Φ_step (K₀.pos c) 0)]
        · linarith [neg_le_abs (Φ_step (K₀.pos c) 0)]
      refine lt_of_le_of_ne (by linarith) ?_
      intro heq0
      have hc0 : Φ_step (K₀.pos c) 0 = σ * ℓ₂ := by
        rcases hσ with hs | hs <;> rw [hs] at heq0 ⊢ <;> linarith
      have hall : ∀ x ∈ ({K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2} : Set R3),
          Φ_step x 0 = σ * ℓ₂ := by
        rw [hVertSetEq hdc]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact hPu0
        · exact hPv0
        · exact hc0
      have habs_c : ℓ_buf ≤ |σ * ℓ₂| := by
        rcases hσ with hs | hs <;> rw [hs]
        · rw [one_mul, abs_of_pos (by linarith)]; linarith
        · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]; linarith
      exact hNoFlatSlice τ hτ (σ * ℓ₂) habs_c
        ⟨hall _ (by simp), hall _ (by simp), hall _ (by simp)⟩
    have hd1_pos : 0 < d₁ := hd_pos hτ₁ hd1
    have hd2_pos : 0 < d₂ := hd_pos hτ₂ hd2
    let P_m : R3 := (1 / 2 : ℝ) • P_u + (1 / 2 : ℝ) • P_v
    have hPm_Δ₁ : P_m ∈ annTriSet Δ₁ :=
      (convex_convexHull ℝ _) hPu_Δ₁ hPv_Δ₁ (by norm_num) (by norm_num) (by norm_num)
    let X_m : R3 := Φ_step P_m
    have hXm_eq : X_m = (1 / 2 : ℝ) • X_u + (1 / 2 : ℝ) • X_v := by
      dsimp only [X_m, P_m, X_u, X_v]
      rw [hEqB₁ (hSubT₁ hPm_Δ₁), hEqB₁ (hSubT₁ hPu_Δ₁), hEqB₁ (hSubT₁ hPv_Δ₁)]
      exact hAff2 B₁ (1 / 2) (1 / 2) P_u P_v (by norm_num)
    obtain ⟨k, j, p_k, p_j, hXm_k, hRho_kj, hFin3⟩ :=
      hMaxAxisChoice X_m (hColΔ₁ P_m hPm_Δ₁).2
    let τ_sgn : ℝ := if 0 ≤ X_m k - p_k then 1 else -1
    have hτ_sgn : τ_sgn = 1 ∨ τ_sgn = -1 := by
      dsimp only [τ_sgn]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hτ_sq : τ_sgn * τ_sgn = 1 := by
      rcases hτ_sgn with hs | hs <;> rw [hs] <;> norm_num
    have hXm_k_sgn : τ_sgn * (X_m k - p_k) = r₀ := by
      dsimp only [τ_sgn]
      split_ifs with hnn
      · linarith [abs_of_nonneg hnn]
      · linarith [abs_of_neg (not_le.mp hnn)]
    have hXm_coord : ∀ i : Fin 3, X_m i = (1 / 2 : ℝ) * X_u i + (1 / 2 : ℝ) * X_v i := by
      intro i; rw [hXm_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hXu_k_le : τ_sgn * (X_u k - p_k) ≤ r₀ := by
      have hle : |X_u k - p_k| ≤ r₀ := by
        rw [← (hColΔ₁ P_u hPu_Δ₁).2]; exact (hRho_kj P_u).1
      rcases hτ_sgn with hs | hs <;> rw [hs]
      · linarith [le_abs_self (X_u k - p_k)]
      · linarith [neg_le_abs (X_u k - p_k)]
    have hXv_k_le : τ_sgn * (X_v k - p_k) ≤ r₀ := by
      have hle : |X_v k - p_k| ≤ r₀ := by
        rw [← (hColΔ₁ P_v hPv_Δ₁).2]; exact (hRho_kj P_v).1
      rcases hτ_sgn with hs | hs <;> rw [hs]
      · linarith [le_abs_self (X_v k - p_k)]
      · linarith [neg_le_abs (X_v k - p_k)]
    have hXm_k_avg : τ_sgn * (X_m k - p_k) =
        (1 / 2 : ℝ) * (τ_sgn * (X_u k - p_k)) +
        (1 / 2 : ℝ) * (τ_sgn * (X_v k - p_k)) := by
      rw [hXm_coord k]; ring
    have hXu_k : X_u k = p_k + τ_sgn * r₀ := by
      have huk : τ_sgn * (X_u k - p_k) = r₀ := by linarith
      calc X_u k = p_k + (τ_sgn * τ_sgn) * (X_u k - p_k) := by rw [hτ_sq]; ring
        _ = p_k + τ_sgn * (τ_sgn * (X_u k - p_k)) := by ring
        _ = p_k + τ_sgn * r₀ := by rw [huk]
    have hXv_k : X_v k = p_k + τ_sgn * r₀ := by
      have hvk : τ_sgn * (X_v k - p_k) = r₀ := by linarith
      calc X_v k = p_k + (τ_sgn * τ_sgn) * (X_v k - p_k) := by rw [hτ_sq]; ring
        _ = p_k + τ_sgn * (τ_sgn * (X_v k - p_k)) := by ring
        _ = p_k + τ_sgn * r₀ := by rw [hvk]
    have hXuv_j_ne : X_u j ≠ X_v j := by
      intro heq_j
      have hX_eq : X_u = X_v := by
        ext i
        rcases hFin3 i with rfl | rfl | rfl
        · exact hPu0.trans hPv0.symm
        · exact hXu_k.trans hXv_k.symm
        · exact heq_j
      have hP_eq : P_u = P_v := by
        calc P_u = h_tilde X_u := (hColΔ₁ P_u hPu_Δ₁).1.symm
          _ = h_tilde X_v := by rw [hX_eq]
          _ = P_v := (hColΔ₁ P_v hPv_Δ₁).1
      exact huv (hPosInj hP_eq)
    have hXu_j_abs : |X_u j - p_j| ≤ r₀ := by
      rw [← (hColΔ₁ P_u hPu_Δ₁).2]; exact (hRho_kj P_u).2.1
    have hXv_j_abs : |X_v j - p_j| ≤ r₀ := by
      rw [← (hColΔ₁ P_v hPv_Δ₁).2]; exact (hRho_kj P_v).2.1
    have hXm_j_lt : |X_m j - p_j| < r₀ := by
      rcases abs_le.mp hXu_j_abs with ⟨hu_lo, hu_hi⟩
      rcases abs_le.mp hXv_j_abs with ⟨hv_lo, hv_hi⟩
      have hmj := hXm_coord j
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · by_contra hle; exact hXuv_j_ne (by linarith [not_lt.mp hle])
      · by_contra hge; exact hXuv_j_ne (by linarith [not_lt.mp hge])
    let gap_m : ℝ := r₀ - |X_m j - p_j|
    have hgap_pos : 0 < gap_m := by dsimp only [gap_m]; linarith
    have hPinApexK : ∀ {P_c : R3} {Δ : AnnTri3}
        {t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n} {B : R3 →ᵃ[ℝ] R3},
        annTriSet Δ = convexHull ℝ ({P_u, P_v, P_c} : Set R3) →
        annTriSet Δ ⊆
          polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) →
        Set.EqOn Φ_step B
          (polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2))) →
        (∀ y ∈ annTriSet Δ, h_tilde (Φ_step y) = y ∧ ρ_step y = r₀) →
        Φ_step P_c k = p_k + τ_sgn * r₀ := by
      intro P_c Δ t B hHull hSubT hEqB hColΔ
      let X_c := Φ_step P_c
      let D_c : ℝ := |X_c j - X_m j| + 1
      have hDc_pos : 0 < D_c := by dsimp only [D_c]; positivity
      let ε : ℝ := min (1 / 3 : ℝ) (gap_m / (2 * D_c))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
      have hε_le3 : ε ≤ 1 / 3 := min_le_left _ _
      have hε_le_gap : ε ≤ gap_m / (2 * D_c) := min_le_right _ _
      let y : R3 := ((1 - ε) / 2) • P_u + ((1 - ε) / 2) • P_v + ε • P_c
      have hy_in : y ∈ annTriSet Δ := by
        rw [hHull]
        exact hCombo3InHull (by linarith) (by linarith) (le_of_lt hε_pos) (by ring)
      have hPu_in : P_u ∈ annTriSet Δ := by rw [hHull]; exact subset_convexHull ℝ _ (by simp)
      have hPv_in : P_v ∈ annTriSet Δ := by rw [hHull]; exact subset_convexHull ℝ _ (by simp)
      have hPc_in : P_c ∈ annTriSet Δ := by rw [hHull]; exact subset_convexHull ℝ _ (by simp)
      have hΦ_y : Φ_step y = (1 - ε) • X_m + ε • X_c := by
        have haff : Φ_step y =
            ((1 - ε) / 2) • X_u + ((1 - ε) / 2) • X_v + ε • X_c := by
          dsimp only [y, X_u, X_v, X_c]
          rw [hEqB (hSubT hy_in), hEqB (hSubT hPu_in), hEqB (hSubT hPv_in), hEqB (hSubT hPc_in)]
          exact hAff3 B ((1 - ε) / 2) ((1 - ε) / 2) ε P_u P_v P_c (by ring)
        rw [haff, hXm_eq]
        module
      have hy_j_lt : |Φ_step y j - p_j| < r₀ := by
        have hdiff : Φ_step y j - p_j = (X_m j - p_j) + ε * (X_c j - X_m j) := by
          rw [hΦ_y]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hmul_le : ε * |X_c j - X_m j| ≤ gap_m / 2 := by
          have h1 : |X_c j - X_m j| ≤ D_c := by dsimp only [D_c]; linarith
          have h2 : ε * D_c ≤ gap_m / 2 := by
            have := mul_le_mul_of_nonneg_right hε_le_gap (le_of_lt hDc_pos)
            have hsimp : gap_m / (2 * D_c) * D_c = gap_m / 2 := by
              field_simp [ne_of_gt hDc_pos]
            linarith
          exact le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)) h2
        calc |Φ_step y j - p_j|
            = |(X_m j - p_j) + ε * (X_c j - X_m j)| := by rw [hdiff]
          _ ≤ |X_m j - p_j| + |ε * (X_c j - X_m j)| := abs_add_le _ _
          _ = |X_m j - p_j| + ε * |X_c j - X_m j| := by rw [abs_mul, abs_of_pos hε_pos]
          _ ≤ |X_m j - p_j| + gap_m / 2 := by linarith
          _ < r₀ := by dsimp only [gap_m]; linarith
      have hy_k_abs : |Φ_step y k - p_k| = r₀ := by
        have hmax_y : max (|Φ_step y k - p_k|) (|Φ_step y j - p_j|) = r₀ :=
          (hRho_kj y).2.2.trans (hColΔ y hy_in).2
        rcases max_choice (|Φ_step y k - p_k|) (|Φ_step y j - p_j|) with hk_c | hj_c
        · exact hk_c.symm.trans hmax_y
        · exfalso; linarith
      have hXc_k_abs : |X_c k - p_k| ≤ r₀ := by
        rw [← (hColΔ P_c hPc_in).2]; exact (hRho_kj P_c).1
      have hXc_k_lo : -r₀ ≤ τ_sgn * (X_c k - p_k) := by
        rcases abs_le.mp hXc_k_abs with ⟨hlo, hhi⟩
        rcases hτ_sgn with hs | hs <;> rw [hs] <;> linarith
      have hy_k_coord : Φ_step y k - p_k =
          (1 - ε) * (X_m k - p_k) + ε * (X_c k - p_k) := by
        rw [hΦ_y]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hy_k_sgn_pos : 0 < τ_sgn * (Φ_step y k - p_k) := by
        have hexp : τ_sgn * (Φ_step y k - p_k) =
            (1 - ε) * (τ_sgn * (X_m k - p_k)) + ε * (τ_sgn * (X_c k - p_k)) := by
          rw [hy_k_coord]; ring
        rw [hexp, hXm_k_sgn]
        have hε_lo : ε * (-r₀) ≤ ε * (τ_sgn * (X_c k - p_k)) :=
          mul_le_mul_of_nonneg_left hXc_k_lo (le_of_lt hε_pos)
        nlinarith
      have hy_k_sgn_eq : τ_sgn * (Φ_step y k - p_k) = r₀ := by
        rcases hτ_sgn with hs | hs <;> rw [hs] at hy_k_sgn_pos ⊢
        · linarith [abs_of_pos (show 0 < Φ_step y k - p_k by linarith)]
        · linarith [abs_of_neg (show Φ_step y k - p_k < 0 by linarith)]
      have hexp : τ_sgn * (Φ_step y k - p_k) =
          (1 - ε) * (τ_sgn * (X_m k - p_k)) + ε * (τ_sgn * (X_c k - p_k)) := by
        rw [hy_k_coord]; ring
      rw [hy_k_sgn_eq, hXm_k_sgn] at hexp
      have hmul_zero : ε * (τ_sgn * (X_c k - p_k) - r₀) = 0 := by linarith
      have hXc_sgn : τ_sgn * (X_c k - p_k) = r₀ := by
        rcases mul_eq_zero.mp hmul_zero with h0 | h0
        · exfalso; linarith
        · linarith
      rcases hτ_sgn with hs | hs <;> rw [hs] at hXc_sgn ⊢ <;> linarith
    have hXc1_k : X_c1 k = p_k + τ_sgn * r₀ :=
      hPinApexK hHull1 hSubT₁ hEqB₁ hColΔ₁
    have hXc2_k : X_c2 k = p_k + τ_sgn * r₀ :=
      hPinApexK hHull2 hSubT₂ hEqB₂ hColΔ₂
    have hDiff_uv_ne : X_v j - X_u j ≠ 0 := sub_ne_zero.mpr hXuv_j_ne.symm
    have hAbs_uv_pos : 0 < |X_v j - X_u j| := abs_pos.mpr hDiff_uv_ne
    let M₁ : ℝ := |X_m j - X_c1 j| / |X_v j - X_u j|
    let M₂ : ℝ := |X_m j - X_c2 j| / |X_v j - X_u j|
    have hM1_nn : 0 ≤ M₁ := div_nonneg (abs_nonneg _) (le_of_lt hAbs_uv_pos)
    have hM2_nn : 0 ≤ M₂ := div_nonneg (abs_nonneg _) (le_of_lt hAbs_uv_pos)
    let δ : ℝ := (1 / 2 : ℝ) * min (d₁ / (1 + 2 * M₁)) (d₂ / (1 + 2 * M₂))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact mul_pos (by norm_num)
        (lt_min (div_pos hd1_pos (by linarith)) (div_pos hd2_pos (by linarith)))
    have hMakeIntPt : ∀ {P_c : R3} {Δ : AnnTri3}
        {t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n} {B : R3 →ᵃ[ℝ] R3},
        annTriSet Δ = convexHull ℝ ({P_u, P_v, P_c} : Set R3) →
        annTriSet Δ ⊆
          polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2)) →
        Set.EqOn Φ_step B
          (polyCellSet (tetCell (K₀.pos t.1, K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2))) →
        Φ_step P_c k = p_k + τ_sgn * r₀ →
        0 < ℓ₂ - σ * Φ_step P_c 0 →
        δ ≤ (1 / 2 : ℝ) * ((ℓ₂ - σ * Φ_step P_c 0) /
          (1 + 2 * (|X_m j - Φ_step P_c j| / |X_v j - X_u j|))) →
        ∃ q ∈ annTriSet Δ,
          Φ_step q 0 = σ * (ℓ₂ - δ) ∧
          Φ_step q k = p_k + τ_sgn * r₀ ∧
          Φ_step q j = X_m j := by
      intro P_c Δ t B hHull hSubT hEqB hXc_k hd_c hδ_le
      let d_c : ℝ := ℓ₂ - σ * Φ_step P_c 0
      let M_c : ℝ := |X_m j - Φ_step P_c j| / |X_v j - X_u j|
      have hMc_nn : 0 ≤ M_c := div_nonneg (abs_nonneg _) (le_of_lt hAbs_uv_pos)
      have h12M_pos : 0 < 1 + 2 * M_c := by linarith
      let β : ℝ := δ / d_c
      have hβ_pos : 0 < β := div_pos hδ_pos hd_c
      have hβ_bound : β * (1 + 2 * M_c) ≤ 1 / 2 := by
        have h1 : δ * (1 + 2 * M_c) ≤ (1 / 2 : ℝ) * d_c := by
          have := mul_le_mul_of_nonneg_right hδ_le (le_of_lt h12M_pos)
          have hsimp : (1 / 2 : ℝ) * (d_c / (1 + 2 * M_c)) * (1 + 2 * M_c) = (1 / 2 : ℝ) * d_c := by
            rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt h12M_pos)]
          dsimp only [d_c, M_c] at hsimp ⊢
          linarith
        dsimp only [β]
        rw [div_mul_eq_mul_div, div_le_iff₀ hd_c]
        linarith
      let γ : ℝ := β * ((X_m j - Φ_step P_c j) / (X_v j - X_u j))
      have hγ_abs : |γ| = β * M_c := by
        dsimp only [γ, M_c, β]
        rw [abs_mul, abs_div, abs_div, abs_of_pos hδ_pos, abs_of_pos hd_c]
      rcases le_abs_self γ, neg_le_abs γ with ⟨_, _⟩
      let w_u : ℝ := (1 - β) / 2 - γ
      let w_v : ℝ := (1 - β) / 2 + γ
      have hwu_nn : 0 ≤ w_u := by
        dsimp only [w_u]; linarith [le_abs_self γ]
      have hwv_nn : 0 ≤ w_v := by
        dsimp only [w_v]; linarith [neg_le_abs γ]
      let q : R3 := w_u • P_u + w_v • P_v + β • P_c
      have hq_in : q ∈ annTriSet Δ := by
        rw [hHull]
        exact hCombo3InHull hwu_nn hwv_nn (le_of_lt hβ_pos) (by dsimp [w_u, w_v]; ring)
      have hPu_in : P_u ∈ annTriSet Δ := by rw [hHull]; exact subset_convexHull ℝ _ (by simp)
      have hPv_in : P_v ∈ annTriSet Δ := by rw [hHull]; exact subset_convexHull ℝ _ (by simp)
      have hPc_in : P_c ∈ annTriSet Δ := by rw [hHull]; exact subset_convexHull ℝ _ (by simp)
      have hΦ_q : Φ_step q = w_u • X_u + w_v • X_v + β • Φ_step P_c := by
        dsimp only [q, X_u, X_v]
        rw [hEqB (hSubT hq_in), hEqB (hSubT hPu_in), hEqB (hSubT hPv_in), hEqB (hSubT hPc_in)]
        exact hAff3 B w_u w_v β P_u P_v P_c (by dsimp [w_u, w_v]; ring)
      refine ⟨q, hq_in, ?_, ?_, ?_⟩
      · rw [hΦ_q]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hXc0 : Φ_step P_c 0 = σ * (ℓ₂ - d_c) := by
          dsimp only [d_c]
          rcases hσ with hs | hs <;> rw [hs] <;> ring
        have hβd : β * d_c = δ := div_mul_cancel₀ δ (ne_of_gt hd_c)
        change w_u * Φ_step P_u 0 + w_v * Φ_step P_v 0 + β * Φ_step P_c 0 = σ * (ℓ₂ - δ)
        rw [hPu0, hPv0, hXc0]
        dsimp only [w_u, w_v]
        calc ((1 - β) / 2 - γ) * (σ * ℓ₂) + ((1 - β) / 2 + γ) * (σ * ℓ₂) + β * (σ * (ℓ₂ - d_c))
            = σ * (ℓ₂ - β * d_c) := by ring
          _ = σ * (ℓ₂ - δ) := by rw [hβd]
      · rw [hΦ_q]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hXu_k, hXv_k, hXc_k]
        dsimp only [w_u, w_v]
        ring
      · rw [hΦ_q]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hmj := hXm_coord j
        have hγ_cancel : γ * (X_v j - X_u j) = β * (X_m j - Φ_step P_c j) := by
          dsimp only [γ]
          rw [mul_assoc, div_mul_cancel₀ _ hDiff_uv_ne]
        dsimp only [w_u, w_v]
        calc ((1 - β) / 2 - γ) * X_u j + ((1 - β) / 2 + γ) * X_v j + β * Φ_step P_c j
            = (1 - β) * ((1 / 2 : ℝ) * X_u j + (1 / 2 : ℝ) * X_v j) +
              γ * (X_v j - X_u j) + β * Φ_step P_c j := by ring
          _ = (1 - β) * X_m j + β * (X_m j - Φ_step P_c j) + β * Φ_step P_c j := by
              rw [← hmj, hγ_cancel]
          _ = X_m j := by ring
    obtain ⟨q₁, hq₁_in, hq₁_0, hq₁_k, hq₁_j⟩ :=
      hMakeIntPt hHull1 hSubT₁ hEqB₁ hXc1_k hd1_pos
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    obtain ⟨q₂, hq₂_in, hq₂_0, hq₂_k, hq₂_j⟩ :=
      hMakeIntPt hHull2 hSubT₂ hEqB₂ hXc2_k hd2_pos
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    have hΦ_q12 : Φ_step q₁ = Φ_step q₂ := by
      ext i
      rcases hFin3 i with rfl | rfl | rfl
      · exact hq₁_0.trans hq₂_0.symm
      · exact hq₁_k.trans hq₂_k.symm
      · exact hq₁_j.trans hq₂_j.symm
    have hq_eq : q₁ = q₂ := by
      calc q₁ = h_tilde (Φ_step q₁) := (hColΔ₁ q₁ hq₁_in).1.symm
        _ = h_tilde (Φ_step q₂) := by rw [hΦ_q12]
        _ = q₂ := (hColΔ₂ q₂ hq₂_in).1
    have hq₁_inter : q₁ ∈ annTriSet Δ₁ ∩ annTriSet Δ₂ := ⟨hq₁_in, hq_eq ▸ hq₂_in⟩
    have hInterEq := hOri_S0.2.2.2.1 Δ₁ (List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩)
      Δ₂ (List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩)
    rw [hInterEq, hSet1, hSet2] at hq₁_inter
    have hSub_uv : ({P_u, P_v, P_c1} : Set R3) ∩ {P_u, P_v, P_c2} ⊆ {P_u, P_v} := by
      rintro z ⟨hz1, hz2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2 ⊢
      rcases hz1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hz2 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; exact hc12 (hPosInj h)
    have hq₁_uv : q₁ ∈ convexHull ℝ ({P_u, P_v} : Set R3) :=
      convexHull_mono hSub_uv hq₁_inter
    have hConvEnd : Convex ℝ {y : R3 | B₁ y 0 = σ * ℓ₂} := by
      intro x hx y hy a b _ _ hab
      change B₁ (a • x + b • y) 0 = σ * ℓ₂
      rw [hAff2 B₁ a b x y hab]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hx' : B₁ x 0 = σ * ℓ₂ := hx
      have hy' : B₁ y 0 = σ * ℓ₂ := hy
      rw [hx', hy', ← add_mul, hab, one_mul]
    have hUvSubEnd : ({P_u, P_v} : Set R3) ⊆ {y : R3 | B₁ y 0 = σ * ℓ₂} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · change B₁ P_u 0 = σ * ℓ₂; rw [← hEqB₁ (hSubT₁ hPu_Δ₁)]; exact hPu0
      · change B₁ P_v 0 = σ * ℓ₂; rw [← hEqB₁ (hSubT₁ hPv_Δ₁)]; exact hPv0
    have hq₁_end : B₁ q₁ 0 = σ * ℓ₂ := convexHull_min hUvSubEnd hConvEnd hq₁_uv
    rw [← hEqB₁ (hSubT₁ hq₁_in), hq₁_0] at hq₁_end
    rcases hσ with hs | hs <;> rw [hs] at hq₁_end <;> linarith

  have hC9 : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, ∀ c₁ c₂ : Fin K₀.n,
      u ≠ v → c₁ ≠ c₂ → dTriFinset τ₁ = {u, v, c₁} → dTriFinset τ₂ = {u, v, c₂} →
      ¬ (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ ({u, v} : Finset (Fin K₀.n)) ⊆ f) ∧
      ((zhEvenCycle3 u v c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 v u c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true) ∨
       (zhEvenCycle3 v u c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 u v c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true)) ∧
      (∀ τ₃ ∈ S₀, ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ₃ → τ₃ = τ₁ ∨ τ₃ = τ₂) := by
    intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12 hd1 hd2
    obtain ⟨hpar, hmult⟩ := hC9_comb τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12 hd1 hd2
    exact ⟨hC9_nbdry τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12 hd1 hd2, hpar, hmult⟩

  exact ⟨hPosInj, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10⟩


theorem comb_surf_seed_tets_and_sector_coherence (M : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
    (hLoc : IsLocalCombMan3 M K₀)
    (hS0_simps : ∀ τ ∈ S₀,
      (dTriFinset τ).card = 3 ∧ K₀.isSimplexOf (dTriFinset τ) ∧ dTriFinset τ ⊆ V_S₀)
    (hFull0 : ∀ v ∈ V_S₀, ∃ τ ∈ S₀, v ∈ dTriFinset τ)
    (hFull1 : ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, u ≠ v → K₀.isSimplexOf ({u, v} : Finset (Fin K₀.n)) →
      ∃ τ ∈ S₀, ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ)
    (hFull2 : ∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
      (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f))
    (hFull3 : ∀ t ∈ K₀.tets, ¬ (tetFinset t ⊆ V_S₀))
    (hTriUniq : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂)
    (hNotBdryTri : ∀ τ ∈ S₀, ¬ K₀.isBdryFace (dTriFinset τ))
    (hSharedEdge : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, ∀ c₁ c₂ : Fin K₀.n,
      u ≠ v → c₁ ≠ c₂ → dTriFinset τ₁ = {u, v, c₁} → dTriFinset τ₂ = {u, v, c₂} →
      ¬ (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ ({u, v} : Finset (Fin K₀.n)) ⊆ f) ∧
      ((zhEvenCycle3 u v c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 v u c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true) ∨
       (zhEvenCycle3 v u c₁ τ₁.1 τ₁.2.1 τ₁.2.2 = true ∧ zhEvenCycle3 u v c₂ τ₂.1 τ₂.2.1 τ₂.2.2 = true)) ∧
      (∀ τ₃ ∈ S₀, ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ₃ → τ₃ = τ₁ ∨ τ₃ = τ₂)) :
    let IsSeed := fun (τ : Fin K₀.n × Fin K₀.n × Fin K₀.n) (sgn : ℝ)
        (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) =>
      t₀ ∈ K₀.tets ∧ dTriFinset τ ⊆ tetFinset t₀ ∧
      ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ ∧
        0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                          (K₀.pos τ.2.2 - K₀.pos τ.1)
    (∀ t ∈ K₀.tets, (tetFinset t).card = 4) ∧
    (∀ τ ∈ S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ∃! t₀, IsSeed τ sgn t₀) ∧
    (∀ τ ∈ S₀, ∀ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ →
      IsSeed τ 1 t₀ ∨ IsSeed τ (-1) t₀) ∧
    (∀ τ : Fin K₀.n × Fin K₀.n × Fin K₀.n, ∀ u z₀ z₁ w : Fin K₀.n,
      zhEvenCycle3 u z₀ z₁ τ.1 τ.2.1 τ.2.2 = true →
      det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1) (K₀.pos τ.2.2 - K₀.pos τ.1) =
        - det3Vec (K₀.pos z₀ - K₀.pos u) (K₀.pos z₁ - K₀.pos u) (K₀.pos w - K₀.pos u)) ∧
    (∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, u ≠ v →
      ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ₁ →
      ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ₂ →
      ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∀ t₁ t₂, IsSeed τ₁ sgn t₁ → IsSeed τ₂ sgn t₂ →
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ u) t₁ t₂) ∧
    (∀ t ∈ K₀.tets, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, u ≠ v →
      u ∈ tetFinset t → v ∈ tetFinset t →
      ∃ τ ∈ S₀, ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ t_seed,
        ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ ∧
        IsSeed τ sgn t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ u) t_seed t ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_seed t) ∧
    (∀ v ∈ V_S₀, ∀ t ∈ K₀.tets, v ∈ tetFinset t →
      ∃ τ ∈ S₀, v ∈ dTriFinset τ ∧ ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ t_seed,
        IsSeed τ sgn t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_seed t) ∧
    (∀ s : Finset (Fin K₀.n), ∀ v ∈ s ∩ V_S₀, ¬ (s ⊆ V_S₀) →
      ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, s ⊆ tetFinset t₁ → s ⊆ tetFinset t₂ →
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t₁ t₂) :=
by
  intro IsSeed
  obtain ⟨Fmid, hFmidDef⟩ : ∃ Fmid : Fin K₀.n → Fin K₀.n → Fin K₀.n → Fin K₀.n → ℝ,
      ∀ a b c w, Fmid a b c w =
        det3Vec (K₀.pos b - K₀.pos a) (K₀.pos w - K₀.pos a) (K₀.pos c - K₀.pos a) :=
    ⟨fun a b c w => det3Vec (K₀.pos b - K₀.pos a) (K₀.pos w - K₀.pos a) (K₀.pos c - K₀.pos a),
     fun _ _ _ _ => rfl⟩

  have hAdd_c : ∀ (u v : R3) (k : Fin 3), (u + v) k = u k + v k := fun _ _ _ => rfl
  have hSub_c : ∀ (u v : R3) (k : Fin 3), (u - v) k = u k - v k := fun _ _ _ => rfl
  have hSmul_c : ∀ (r : ℝ) (u : R3) (k : Fin 3), (r • u) k = r * u k := fun _ _ _ => rfl

  have hTetSetInj : ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    fun t₁ ht₁ t₂ ht₂ heq => List.inj_on_of_nodup_map hLoc.2.1 ht₁ ht₂ heq

  have hTetsNodup : K₀.tets.Nodup := List.Nodup.of_map tetFinset hLoc.2.1

  
  have hTetCard4 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hpos := hLoc.2.2.2.1 t ht
    rcases t with ⟨x₀, x₁, x₂, x₃⟩
    change 0 < det3Vec (K₀.pos x₁ - K₀.pos x₀) (K₀.pos x₂ - K₀.pos x₀) (K₀.pos x₃ - K₀.pos x₀) at hpos
    have h01 : x₀ ≠ x₁ := by
      intro h; subst h
      have hz : det3Vec (K₀.pos x₀ - K₀.pos x₀) (K₀.pos x₂ - K₀.pos x₀) (K₀.pos x₃ - K₀.pos x₀) = 0 := by
        dsimp only [det3Vec]; simp only [hSub_c]; ring
      linarith
    have h02 : x₀ ≠ x₂ := by
      intro h; subst h
      have hz : det3Vec (K₀.pos x₁ - K₀.pos x₀) (K₀.pos x₀ - K₀.pos x₀) (K₀.pos x₃ - K₀.pos x₀) = 0 := by
        dsimp only [det3Vec]; simp only [hSub_c]; ring
      linarith
    have h03 : x₀ ≠ x₃ := by
      intro h; subst h
      have hz : det3Vec (K₀.pos x₁ - K₀.pos x₀) (K₀.pos x₂ - K₀.pos x₀) (K₀.pos x₀ - K₀.pos x₀) = 0 := by
        dsimp only [det3Vec]; simp only [hSub_c]; ring
      linarith
    have h12 : x₁ ≠ x₂ := by
      intro h; subst h
      have hz : det3Vec (K₀.pos x₁ - K₀.pos x₀) (K₀.pos x₁ - K₀.pos x₀) (K₀.pos x₃ - K₀.pos x₀) = 0 := by
        dsimp only [det3Vec]; simp only [hSub_c]; ring
      linarith
    have h13 : x₁ ≠ x₃ := by
      intro h; subst h
      have hz : det3Vec (K₀.pos x₁ - K₀.pos x₀) (K₀.pos x₂ - K₀.pos x₀) (K₀.pos x₁ - K₀.pos x₀) = 0 := by
        dsimp only [det3Vec]; simp only [hSub_c]; ring
      linarith
    have h23 : x₂ ≠ x₃ := by
      intro h; subst h
      have hz : det3Vec (K₀.pos x₁ - K₀.pos x₀) (K₀.pos x₂ - K₀.pos x₀) (K₀.pos x₂ - K₀.pos x₀) = 0 := by
        dsimp only [det3Vec]; simp only [hSub_c]; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]

  have hFmidNeZero : ∀ t ∈ K₀.tets, ∀ a b c w : Fin K₀.n,
      tetFinset t = {a, b, c, w} → Fmid a b c w ≠ 0 := by
    have hDetMult : ∀ (d₁₀ d₁₁ d₁₂ d₂₀ d₂₁ d₂₂ d₃₀ d₃₁ d₃₂ : ℝ) (U V W : R3),
        det3Vec (d₁₀ • U + d₁₁ • V + d₁₂ • W)
                (d₂₀ • U + d₂₁ • V + d₂₂ • W)
                (d₃₀ • U + d₃₁ • V + d₃₂ • W) =
          (d₁₀ * (d₂₁ * d₃₂ - d₂₂ * d₃₁) -
           d₁₁ * (d₂₀ * d₃₂ - d₂₂ * d₃₀) +
           d₁₂ * (d₂₀ * d₃₁ - d₂₁ * d₃₀)) * det3Vec U V W := by
      intro d₁₀ d₁₁ d₁₂ d₂₀ d₂₁ d₂₂ d₃₀ d₃₁ d₃₂ U V W
      dsimp only [det3Vec]
      simp only [hAdd_c, hSmul_c]
      ring
    intro t ht a b c w hset hzero
    rw [hFmidDef] at hzero
    have hpos := hLoc.2.2.2.1 t ht
    let U : R3 := K₀.pos b - K₀.pos a
    let V : R3 := K₀.pos w - K₀.pos a
    let W : R3 := K₀.pos c - K₀.pos a
    have hSpan : ∀ z ∈ tetFinset t, ∃ α β γ : ℝ, K₀.pos z - K₀.pos a = α • U + β • V + γ • W := by
      intro z hz
      rw [hset] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, 0, 0, by simp⟩
      · exact ⟨1, 0, 0, by simp [U]⟩
      · exact ⟨0, 0, 1, by simp [W]⟩
      · exact ⟨0, 1, 0, by simp [V]⟩
    obtain ⟨α₀, β₀, γ₀, h₀⟩ := hSpan t.1 (by simp [tetFinset])
    obtain ⟨α₁, β₁, γ₁, h₁⟩ := hSpan t.2.1 (by simp [tetFinset])
    obtain ⟨α₂, β₂, γ₂, h₂⟩ := hSpan t.2.2.1 (by simp [tetFinset])
    obtain ⟨α₃, β₃, γ₃, h₃⟩ := hSpan t.2.2.2 (by simp [tetFinset])
    have hd1 : K₀.pos t.2.1 - K₀.pos t.1 =
        (α₁ - α₀) • U + (β₁ - β₀) • V + (γ₁ - γ₀) • W := by
      have hsub : K₀.pos t.2.1 - K₀.pos t.1 = (K₀.pos t.2.1 - K₀.pos a) - (K₀.pos t.1 - K₀.pos a) := by
        abel
      rw [hsub, h₁, h₀]; ext k; simp only [hAdd_c, hSub_c, hSmul_c]; ring
    have hd2 : K₀.pos t.2.2.1 - K₀.pos t.1 =
        (α₂ - α₀) • U + (β₂ - β₀) • V + (γ₂ - γ₀) • W := by
      have hsub : K₀.pos t.2.2.1 - K₀.pos t.1 = (K₀.pos t.2.2.1 - K₀.pos a) - (K₀.pos t.1 - K₀.pos a) := by
        abel
      rw [hsub, h₂, h₀]; ext k; simp only [hAdd_c, hSub_c, hSmul_c]; ring
    have hd3 : K₀.pos t.2.2.2 - K₀.pos t.1 =
        (α₃ - α₀) • U + (β₃ - β₀) • V + (γ₃ - γ₀) • W := by
      have hsub : K₀.pos t.2.2.2 - K₀.pos t.1 = (K₀.pos t.2.2.2 - K₀.pos a) - (K₀.pos t.1 - K₀.pos a) := by
        abel
      rw [hsub, h₃, h₀]; ext k; simp only [hAdd_c, hSub_c, hSmul_c]; ring
    rw [hd1, hd2, hd3, hDetMult] at hpos
    change det3Vec U V W = 0 at hzero
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos

  
  have hCyclicDet : ∀ τ : Fin K₀.n × Fin K₀.n × Fin K₀.n, ∀ u z₀ z₁ w : Fin K₀.n,
      zhEvenCycle3 u z₀ z₁ τ.1 τ.2.1 τ.2.2 = true →
      det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1) (K₀.pos τ.2.2 - K₀.pos τ.1) =
        - det3Vec (K₀.pos z₀ - K₀.pos u) (K₀.pos z₁ - K₀.pos u) (K₀.pos w - K₀.pos u) := by
    intro τ u z₀ z₁ w hcyc
    rcases decide_eq_true_eq.mp hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2, h3]; dsimp only [det3Vec]; simp only [hSub_c]; ring
    · rw [h1, h2, h3]; dsimp only [det3Vec]; simp only [hSub_c]; ring
    · rw [h1, h2, h3]; dsimp only [det3Vec]; simp only [hSub_c]; ring

  have hEvenCycleFmid : ∀ τ : Fin K₀.n × Fin K₀.n × Fin K₀.n, ∀ u z₀ z₁ w : Fin K₀.n,
      zhEvenCycle3 u z₀ z₁ τ.1 τ.2.1 τ.2.2 = true →
      Fmid τ.1 τ.2.1 τ.2.2 w = Fmid u z₀ z₁ w := by
    intro τ u z₀ z₁ w hcyc
    rw [hFmidDef, hFmidDef, hCyclicDet τ u z₀ z₁ w hcyc]
    dsimp only [det3Vec]; simp only [hSub_c]; ring

  have hFmidSwap12 : ∀ u v c w : Fin K₀.n, Fmid v u c w = - Fmid u v c w := by
    intro u v c w; rw [hFmidDef, hFmidDef]; dsimp only [det3Vec]; simp only [hSub_c]; ring

  have hFmidIntra : ∀ u v c w : Fin K₀.n, Fmid u w v c = Fmid u v c w := by
    intro u v c w; rw [hFmidDef, hFmidDef]; dsimp only [det3Vec]; simp only [hSub_c]; ring

  have hFmidSwap24 : ∀ u v x y : Fin K₀.n, Fmid u y v x = - Fmid u x v y := by
    intro u v x y; rw [hFmidDef, hFmidDef]; dsimp only [det3Vec]; simp only [hSub_c]; ring

  have hFmidSwap23 : ∀ u v c w : Fin K₀.n, Fmid u c v w = - Fmid u v c w := by
    intro u v c w; rw [hFmidDef, hFmidDef]; dsimp only [det3Vec]; simp only [hSub_c]; ring

  
  have hSharedFaceOpp : ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, t₁ ≠ t₂ →
      ∀ a b c : Fin K₀.n, a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin K₀.n)) ⊆ tetFinset t₁ →
      ({a, b, c} : Finset (Fin K₀.n)) ⊆ tetFinset t₂ →
      ∀ w₁ ∈ tetFinset t₁ \ ({a, b, c} : Finset (Fin K₀.n)),
      ∀ w₂ ∈ tetFinset t₂ \ ({a, b, c} : Finset (Fin K₀.n)),
        Fmid a b c w₁ * Fmid a b c w₂ < 0 := by
    have hCramerId : ∀ (U₀ V₀ W₀ Y₀ : R3) (k : Fin 3),
        det3Vec U₀ V₀ W₀ * Y₀ k =
          det3Vec Y₀ V₀ W₀ * U₀ k + det3Vec U₀ Y₀ W₀ * V₀ k + det3Vec U₀ V₀ Y₀ * W₀ k := by
      intro U₀ V₀ W₀ Y₀ k
      fin_cases k
      · change det3Vec U₀ V₀ W₀ * Y₀ 0 =
          det3Vec Y₀ V₀ W₀ * U₀ 0 + det3Vec U₀ Y₀ W₀ * V₀ 0 + det3Vec U₀ V₀ Y₀ * W₀ 0
        dsimp only [det3Vec]; ring
      · change det3Vec U₀ V₀ W₀ * Y₀ 1 =
          det3Vec Y₀ V₀ W₀ * U₀ 1 + det3Vec U₀ Y₀ W₀ * V₀ 1 + det3Vec U₀ V₀ Y₀ * W₀ 1
        dsimp only [det3Vec]; ring
      · change det3Vec U₀ V₀ W₀ * Y₀ 2 =
          det3Vec Y₀ V₀ W₀ * U₀ 2 + det3Vec U₀ Y₀ W₀ * V₀ 2 + det3Vec U₀ V₀ Y₀ * W₀ 2
        dsimp only [det3Vec]; ring
    intro t₁ ht₁ t₂ ht₂ ht₁₂ a b c hab hac hbc hsub₁ hsub₂ w₁ hw₁ w₂ hw₂
    let F : Finset (Fin K₀.n) := {a, b, c}
    have hF_card : F.card = 3 := by
      dsimp only [F]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]),
          Finset.card_singleton]
    have hInsSwap : ∀ w₀ : Fin K₀.n, insert w₀ F = {a, b, c, w₀} := by
      intro w₀; dsimp only [F]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
    have htet₁_eq : tetFinset t₁ = {a, b, c, w₁} := by
      have hw₁_in : w₁ ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hw₁).1
      have hw₁_not : w₁ ∉ F := (Finset.mem_sdiff.mp hw₁).2
      have hins_sub : insert w₁ F ⊆ tetFinset t₁ := Finset.insert_subset hw₁_in hsub₁
      have hins_card : (insert w₁ F).card = 4 := by
        rw [Finset.card_insert_of_notMem hw₁_not, hF_card]
      have heq := Finset.eq_of_subset_of_card_le hins_sub (by rw [hTetCard4 t₁ ht₁, hins_card])
      rw [← heq, hInsSwap w₁]
    have htet₂_eq : tetFinset t₂ = {a, b, c, w₂} := by
      have hw₂_in : w₂ ∈ tetFinset t₂ := (Finset.mem_sdiff.mp hw₂).1
      have hw₂_not : w₂ ∉ F := (Finset.mem_sdiff.mp hw₂).2
      have hins_sub : insert w₂ F ⊆ tetFinset t₂ := Finset.insert_subset hw₂_in hsub₂
      have hins_card : (insert w₂ F).card = 4 := by
        rw [Finset.card_insert_of_notMem hw₂_not, hF_card]
      have heq := Finset.eq_of_subset_of_card_le hins_sub (by rw [hTetCard4 t₂ ht₂, hins_card])
      rw [← heq, hInsSwap w₂]
    have hw₁₂_ne : w₁ ≠ w₂ := by
      intro h; subst h
      exact ht₁₂ (hTetSetInj t₁ ht₁ t₂ ht₂ (htet₁_eq.trans htet₂_eq.symm))
    have hw₂_not_F : w₂ ∉ F := (Finset.mem_sdiff.mp hw₂).2
    have hw₂_ne_a : w₂ ≠ a := fun h => hw₂_not_F (by simp [F, h])
    have hw₂_ne_b : w₂ ≠ b := fun h => hw₂_not_F (by simp [F, h])
    have hw₂_ne_c : w₂ ≠ c := fun h => hw₂_not_F (by simp [F, h])
    let U : R3 := K₀.pos b - K₀.pos a
    let V : R3 := K₀.pos w₁ - K₀.pos a
    let W : R3 := K₀.pos c - K₀.pos a
    let Y : R3 := K₀.pos w₂ - K₀.pos a
    let D₁ : ℝ := Fmid a b c w₁
    let D₂ : ℝ := Fmid a b c w₂
    have hD₁_ne : D₁ ≠ 0 := hFmidNeZero t₁ ht₁ a b c w₁ htet₁_eq
    have hD₂_ne : D₂ ≠ 0 := hFmidNeZero t₂ ht₂ a b c w₂ htet₂_eq
    by_contra hnot_lt
    have hprod_nonneg : 0 ≤ D₁ * D₂ := not_lt.mp hnot_lt
    have hprod_pos : 0 < D₁ * D₂ :=
      lt_of_le_of_ne hprod_nonneg (mul_ne_zero hD₁_ne hD₂_ne).symm
    let α : ℝ := det3Vec Y V W / D₁
    let γ : ℝ := D₂ / D₁
    let β : ℝ := det3Vec U V Y / D₁
    have hγ_pos : 0 < γ := by
      rcases lt_or_gt_of_ne hD₁_ne with hD₁_neg | hD₁_pos
      · have hD₂_neg : D₂ < 0 := by nlinarith
        exact div_pos_of_neg_of_neg hD₂_neg hD₁_neg
      · have hD₂_pos : 0 < D₂ := by nlinarith
        exact div_pos hD₂_pos hD₁_pos
    have hCramer : Y = α • U + γ • V + β • W := by
      ext k
      apply mul_left_cancel₀ hD₁_ne
      simp only [hAdd_c, hSmul_c]
      have hlin : D₁ * Y k = det3Vec Y V W * U k + D₂ * V k + det3Vec U V Y * W k := by
        dsimp only [D₁, D₂]
        rw [hFmidDef a b c w₁, hFmidDef a b c w₂]
        exact hCramerId U V W Y k
      calc D₁ * Y k
          = det3Vec Y V W * U k + D₂ * V k + det3Vec U V Y * W k := hlin
        _ = (D₁ * α) * U k + (D₁ * γ) * V k + (D₁ * β) * W k := by
              dsimp only [α, γ, β]
              rw [mul_div_cancel₀ _ hD₁_ne, mul_div_cancel₀ _ hD₁_ne, mul_div_cancel₀ _ hD₁_ne]
        _ = D₁ * (α * U k + γ * V k + β * W k) := by ring
    let αp : ℝ := max 0 α
    let αm : ℝ := max 0 (-α)
    let βp : ℝ := max 0 β
    let βm : ℝ := max 0 (-β)
    have hα_nn : 0 ≤ αp ∧ 0 ≤ αm := ⟨le_max_left 0 α, le_max_left 0 (-α)⟩
    have hβ_nn : 0 ≤ βp ∧ 0 ≤ βm := ⟨le_max_left 0 β, le_max_left 0 (-β)⟩
    have hα_diff : αp - αm = α := by
      rcases le_total 0 α with h | h
      · have hm : -α ≤ 0 := by linarith
        simp [αp, αm, max_eq_right h, max_eq_left hm]
      · have hm : 0 ≤ -α := by linarith
        simp [αp, αm, max_eq_left h, max_eq_right hm]
    have hβ_diff : βp - βm = β := by
      rcases le_total 0 β with h | h
      · have hm : -β ≤ 0 := by linarith
        simp [βp, βm, max_eq_right h, max_eq_left hm]
      · have hm : 0 ≤ -β := by linarith
        simp [βp, βm, max_eq_left h, max_eq_right hm]
    have hαp_le : αp ≤ |α| := max_le (abs_nonneg α) (le_abs_self α)
    have hαm_le : αm ≤ |α| := max_le (abs_nonneg α) (neg_le_abs α)
    have hβp_le : βp ≤ |β| := max_le (abs_nonneg β) (le_abs_self β)
    have hβm_le : βm ≤ |β| := max_le (abs_nonneg β) (neg_le_abs β)
    let Mden : ℝ := 8 * (1 + |α| + |β| + γ)
    have hMden_pos : 0 < Mden := by
      dsimp only [Mden]; linarith [abs_nonneg α, abs_nonneg β]
    let ε : ℝ := 1 / Mden
    have hε_pos : 0 < ε := div_pos zero_lt_one hMden_pos
    have hε_nn : 0 ≤ ε := le_of_lt hε_pos
    let S₁ : ℝ := ε * (αp + βp + γ)
    let S₂ : ℝ := ε * (αm + βm + 1)
    have h1S₁_nn : 0 ≤ 1 - S₁ := by
      have hnum : αp + βp + γ ≤ Mden := by dsimp only [Mden]; linarith [abs_nonneg α, abs_nonneg β]
      have hS₁_le : S₁ ≤ 1 := by
        dsimp only [S₁, ε]
        rw [one_div_mul_eq_div]
        exact (div_le_one hMden_pos).mpr hnum
      linarith
    have h1S₂_nn : 0 ≤ 1 - S₂ := by
      have hnum : αm + βm + 1 ≤ Mden := by dsimp only [Mden]; linarith [abs_nonneg α, abs_nonneg β]
      have hS₂_le : S₂ ≤ 1 := by
        dsimp only [S₂, ε]
        rw [one_div_mul_eq_div]
        exact (div_le_one hMden_pos).mpr hnum
      linarith
    let sg : Fin K₀.n → Fin K₀.n → ℝ := fun v₀ => Pi.single v₀ (1 : ℝ)
    have hsg_nn : ∀ v₀ i : Fin K₀.n, 0 ≤ sg v₀ i := by
      intro v₀ i; dsimp only [sg]; by_cases h : i = v₀ <;> simp [h]
    have hSumSg : ∀ (r : ℝ) (v₀ : Fin K₀.n), (∑ i : Fin K₀.n, r * sg v₀ i) = r := by
      intro r v₀
      rw [Fintype.sum_eq_single v₀ (fun i hi => by simp [sg, Pi.single_eq_of_ne hi])]
      simp [sg]
    have hGeomSg : ∀ (r : ℝ) (v₀ : Fin K₀.n),
        (∑ i : Fin K₀.n, (r * sg v₀ i) • K₀.pos i) = r • K₀.pos v₀ := by
      intro r v₀
      rw [Fintype.sum_eq_single v₀ (fun i hi => by simp [sg, Pi.single_eq_of_ne hi])]
      simp [sg]
    let z₁ : Fin K₀.n → ℝ :=
      (1 - S₁) • sg a + (ε * αp) • sg b + (ε * βp) • sg c + (ε * γ) • sg w₁
    let z₂ : Fin K₀.n → ℝ :=
      (1 - S₂) • sg a + (ε * αm) • sg b + (ε * βm) • sg c + ε • sg w₂
    have hz₁_star : z₁ ∈ K₀.closedStar a := by
      refine ⟨t₁, ht₁, by rw [htet₁_eq]; simp, fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp only [z₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg h1S₁_nn (hsg_nn a i))
          (mul_nonneg (mul_nonneg hε_nn hα_nn.1) (hsg_nn b i)))
          (mul_nonneg (mul_nonneg hε_nn hβ_nn.1) (hsg_nn c i)))
          (mul_nonneg (mul_nonneg hε_nn (le_of_lt hγ_pos)) (hsg_nn w₁ i))
      · dsimp only [z₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            hSumSg, hSumSg, hSumSg, hSumSg]
        dsimp only [S₁]; ring
      · rw [htet₁_eq] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hia, hib, hic, hiw₁⟩
        simp [z₁, sg, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib,
              Pi.single_eq_of_ne hic, Pi.single_eq_of_ne hiw₁]
    have hz₂_star : z₂ ∈ K₀.closedStar a := by
      refine ⟨t₂, ht₂, by rw [htet₂_eq]; simp, fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp only [z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg h1S₂_nn (hsg_nn a i))
          (mul_nonneg (mul_nonneg hε_nn hα_nn.2) (hsg_nn b i)))
          (mul_nonneg (mul_nonneg hε_nn hβ_nn.2) (hsg_nn c i)))
          (mul_nonneg hε_nn (hsg_nn w₂ i))
      · dsimp only [z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            hSumSg, hSumSg, hSumSg, hSumSg]
        dsimp only [S₂]; ring
      · rw [htet₂_eq] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hia, hib, hic, hiw₂⟩
        simp [z₂, sg, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib,
              Pi.single_eq_of_ne hic, Pi.single_eq_of_ne hiw₂]
    have hgeom_eq : K₀.geomMap z₁ = K₀.geomMap z₂ := by
      have hg₁ : K₀.geomMap z₁ =
          (1 - S₁) • K₀.pos a + (ε * αp) • K₀.pos b + (ε * βp) • K₀.pos c + (ε * γ) • K₀.pos w₁ := by
        dsimp only [CombMan3.geomMap, z₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [add_smul, Finset.sum_add_distrib]
        rw [hGeomSg, hGeomSg, hGeomSg, hGeomSg]
      have hg₂ : K₀.geomMap z₂ =
          (1 - S₂) • K₀.pos a + (ε * αm) • K₀.pos b + (ε * βm) • K₀.pos c + (ε * 1) • K₀.pos w₂ := by
        dsimp only [CombMan3.geomMap, z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [add_smul, Finset.sum_add_distrib]
        rw [hGeomSg, hGeomSg, hGeomSg]
        have hlast : (∑ i : Fin K₀.n, (ε * sg w₂ i) • K₀.pos i) = (ε * 1) • K₀.pos w₂ := by
          rw [hGeomSg, mul_one]
        rw [hlast]
      rw [hg₁, hg₂]
      ext k
      have hCk := congrArg (fun v : R3 => v k) hCramer
      simp only [hAdd_c, hSub_c, hSmul_c, U, V, W, Y] at hCk ⊢
      dsimp only [S₁, S₂]
      rw [← hα_diff, ← hβ_diff] at hCk
      have hPw₂ : (K₀.pos w₂) k = (K₀.pos a) k +
          (αp - αm) * ((K₀.pos b) k - (K₀.pos a) k) +
          γ * ((K₀.pos w₁) k - (K₀.pos a) k) +
          (βp - βm) * ((K₀.pos c) k - (K₀.pos a) k) := by linarith [hCk]
      rw [hPw₂]
      ring
    have hz_eq : z₁ = z₂ := hLoc.2.2.2.2.1 a hz₁_star hz₂_star hgeom_eq
    have hval := congrFun hz_eq w₂
    have hz₁_w₂ : z₁ w₂ = 0 := by
      simp [z₁, sg, Pi.single_eq_of_ne hw₂_ne_a, Pi.single_eq_of_ne hw₂_ne_b,
            Pi.single_eq_of_ne hw₂_ne_c, Pi.single_eq_of_ne hw₁₂_ne.symm]
    have hz₂_w₂ : z₂ w₂ = ε := by
      simp [z₂, sg, Pi.single_eq_of_ne hw₂_ne_a, Pi.single_eq_of_ne hw₂_ne_b,
            Pi.single_eq_of_ne hw₂_ne_c]
    rw [hz₁_w₂, hz₂_w₂] at hval
    linarith [hε_pos]

  
  have hFourthVert : ∀ {τ t₀}, τ ∈ S₀ → t₀ ∈ K₀.tets → dTriFinset τ ⊆ tetFinset t₀ →
      ∃ w₀ : Fin K₀.n,
        tetFinset t₀ \ dTriFinset τ = {w₀} ∧
        tetFinset t₀ = {τ.1, τ.2.1, τ.2.2, w₀} ∧
        w₀ ∉ V_S₀ ∧
        Fmid τ.1 τ.2.1 τ.2.2 w₀ ≠ 0 := by
    intro τ t₀ hτ ht₀ hsub
    have hc3 : (dTriFinset τ).card = 3 := (hS0_simps τ hτ).1
    have hc4 : (tetFinset t₀).card = 4 := hTetCard4 t₀ ht₀
    have hc_sd : (tetFinset t₀ \ dTriFinset τ).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hc_sd
    have htet_eq : tetFinset t₀ = {τ.1, τ.2.1, τ.2.2, w₀} := by
      have hunion := Finset.sdiff_union_of_subset hsub
      rw [← hunion, hw₀_eq]
      dsimp only [dTriFinset]
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
    have hw₀_notVS : w₀ ∉ V_S₀ := by
      intro hwVS
      apply hFull3 t₀ ht₀
      rw [htet_eq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hS0_simps τ hτ).2.2 (by simp [dTriFinset])
      · exact (hS0_simps τ hτ).2.2 (by simp [dTriFinset])
      · exact (hS0_simps τ hτ).2.2 (by simp [dTriFinset])
      · exact hwVS
    exact ⟨w₀, hw₀_eq, htet_eq, hw₀_notVS, hFmidNeZero t₀ ht₀ τ.1 τ.2.1 τ.2.2 w₀ htet_eq⟩

  have hSeedDichot : ∀ τ ∈ S₀, ∀ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ →
      IsSeed τ 1 t₀ ∨ IsSeed τ (-1) t₀ := by
    intro τ hτ t₀ ht₀ hsub
    obtain ⟨w₀, hw₀_eq, _, hw₀_notVS, hF_ne⟩ := hFourthVert hτ ht₀ hsub
    rcases lt_or_gt_of_ne hF_ne with hneg | hpos
    · right
      refine ⟨ht₀, hsub, fun w hw => ?_⟩
      rw [hw₀_eq] at hw; rw [Finset.mem_singleton.mp hw]
      refine ⟨hw₀_notVS, ?_⟩
      rw [← hFmidDef τ.1 τ.2.1 τ.2.2 w₀]; linarith
    · left
      refine ⟨ht₀, hsub, fun w hw => ?_⟩
      rw [hw₀_eq] at hw; rw [Finset.mem_singleton.mp hw]
      refine ⟨hw₀_notVS, ?_⟩
      rw [← hFmidDef τ.1 τ.2.1 τ.2.2 w₀]; linarith

  have hSeedExUniq : ∀ τ ∈ S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ∃! t₀, IsSeed τ sgn t₀ := by
    have hTriDist : ∀ τ ∈ S₀, τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 := by
      intro τ hτ
      have hc3 : (dTriFinset τ).card = 3 := (hS0_simps τ hτ).1
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hsub : dTriFinset τ ⊆ {τ.2.1, τ.2.2} := by
          intro x hx; dsimp only [dTriFinset] at hx
          rw [h] at hx; simpa using hx
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        rw [Finset.card_singleton, hc3] at hle; omega
      · intro h
        have hsub : dTriFinset τ ⊆ {τ.2.1, τ.2.2} := by
          intro x hx; dsimp only [dTriFinset] at hx
          rw [h] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        rw [Finset.card_singleton, hc3] at hle; omega
      · intro h
        have hsub : dTriFinset τ ⊆ {τ.1, τ.2.2} := by
          intro x hx; dsimp only [dTriFinset] at hx
          rw [h] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        rw [Finset.card_singleton, hc3] at hle; omega
    intro τ hτ sgn hsgn
    let f : Finset (Fin K₀.n) := dTriFinset τ
    obtain ⟨hc3, hsimp, _⟩ := hS0_simps τ hτ
    obtain ⟨hd12, hd13, hd23⟩ := hTriDist τ hτ
    let filt := K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))
    have hlen12 := hLoc.2.2.2.2.2.1 f hc3 hsimp
    have hlen_ne1 : filt.length ≠ 1 := fun h1 => hNotBdryTri τ hτ ⟨hc3, h1⟩
    have hlen2 : filt.length = 2 := hlen12.resolve_left hlen_ne1
    have hfilt_nodup : filt.Nodup := hTetsNodup.filter _
    obtain ⟨t_A, t_B, hfilt_eq⟩ := List.length_eq_two.mp hlen2
    rw [hfilt_eq] at hfilt_nodup
    have htAB_ne : t_A ≠ t_B := by
      have hnd := List.nodup_cons.mp hfilt_nodup
      exact fun h => hnd.1 (by simp [h])
    have hA_mem : t_A ∈ filt := by rw [hfilt_eq]; simp
    have hB_mem : t_B ∈ filt := by rw [hfilt_eq]; simp
    have htA_tet : t_A ∈ K₀.tets := (List.mem_filter.mp hA_mem).1
    have htB_tet : t_B ∈ K₀.tets := (List.mem_filter.mp hB_mem).1
    have hf_A : f ⊆ tetFinset t_A := decide_eq_true_eq.mp (List.mem_filter.mp hA_mem).2
    have hf_B : f ⊆ tetFinset t_B := decide_eq_true_eq.mp (List.mem_filter.mp hB_mem).2
    have hInFilt : ∀ t₀, (t₀ ∈ K₀.tets ∧ f ⊆ tetFinset t₀) ↔ (t₀ = t_A ∨ t₀ = t_B) := by
      intro t₀
      have hmem : (t₀ ∈ K₀.tets ∧ f ⊆ tetFinset t₀) ↔ t₀ ∈ filt := by
        simp [filt, List.mem_filter, decide_eq_true_eq]
      rw [hmem, hfilt_eq]; simp
    obtain ⟨w_A, hwA_eq, _, hwA_notVS, _⟩ := hFourthVert hτ htA_tet hf_A
    obtain ⟨w_B, hwB_eq, _, hwB_notVS, _⟩ := hFourthVert hτ htB_tet hf_B
    have hwA_sd : w_A ∈ tetFinset t_A \ f := by dsimp only [f]; rw [hwA_eq]; simp
    have hwB_sd : w_B ∈ tetFinset t_B \ f := by dsimp only [f]; rw [hwB_eq]; simp
    have hOpp := hSharedFaceOpp t_A htA_tet t_B htB_tet htAB_ne τ.1 τ.2.1 τ.2.2
      hd12 hd13 hd23 hf_A hf_B w_A hwA_sd w_B hwB_sd
    have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hSgnProd : (sgn * Fmid τ.1 τ.2.1 τ.2.2 w_A) * (sgn * Fmid τ.1 τ.2.1 τ.2.2 w_B) < 0 := by
      calc (sgn * Fmid τ.1 τ.2.1 τ.2.2 w_A) * (sgn * Fmid τ.1 τ.2.1 τ.2.2 w_B)
          = (sgn * sgn) * (Fmid τ.1 τ.2.1 τ.2.2 w_A * Fmid τ.1 τ.2.1 τ.2.2 w_B) := by ring
        _ = Fmid τ.1 τ.2.1 τ.2.2 w_A * Fmid τ.1 τ.2.1 τ.2.2 w_B := by rw [hsgn_sq, one_mul]
        _ < 0 := hOpp
    by_cases hA_pos : 0 < sgn * Fmid τ.1 τ.2.1 τ.2.2 w_A
    · have hB_neg : sgn * Fmid τ.1 τ.2.1 τ.2.2 w_B < 0 := by nlinarith
      refine ⟨t_A, ⟨htA_tet, hf_A, fun w hw => ?_⟩, fun t' ht' => ?_⟩
      · rw [hwA_eq] at hw; rw [Finset.mem_singleton.mp hw]
        refine ⟨hwA_notVS, ?_⟩
        rw [← hFmidDef τ.1 τ.2.1 τ.2.2 w_A]; exact hA_pos
      · rcases (hInFilt t').mp ⟨ht'.1, ht'.2.1⟩ with rfl | rfl
        · rfl
        · have hB_pos := (ht'.2.2 w_B (by rw [hwB_eq]; simp)).2
          rw [← hFmidDef τ.1 τ.2.1 τ.2.2 w_B] at hB_pos
          linarith
    · have hA_nonpos : sgn * Fmid τ.1 τ.2.1 τ.2.2 w_A ≤ 0 := not_lt.mp hA_pos
      have hA_neg : sgn * Fmid τ.1 τ.2.1 τ.2.2 w_A < 0 := by
        rcases lt_or_eq_of_le hA_nonpos with hlt | heq
        · exact hlt
        · rw [heq, zero_mul] at hSgnProd; exact False.elim (lt_irrefl 0 hSgnProd)
      have hB_pos : 0 < sgn * Fmid τ.1 τ.2.1 τ.2.2 w_B := by nlinarith
      refine ⟨t_B, ⟨htB_tet, hf_B, fun w hw => ?_⟩, fun t' ht' => ?_⟩
      · rw [hwB_eq] at hw; rw [Finset.mem_singleton.mp hw]
        refine ⟨hwB_notVS, ?_⟩
        rw [← hFmidDef τ.1 τ.2.1 τ.2.2 w_B]; exact hB_pos
      · rcases (hInFilt t').mp ⟨ht'.1, ht'.2.1⟩ with rfl | rfl
        · have hAp := (ht'.2.2 w_A (by rw [hwA_eq]; simp)).2
          rw [← hFmidDef τ.1 τ.2.1 τ.2.2 w_A] at hAp
          linarith
        · rfl

  
  have hTwoRegArc : ∀ (verts : Finset (Fin K₀.n)) (edges : List (Finset (Fin K₀.n))),
      edges.Nodup →
      (∀ s ∈ edges, s.card = 2 ∧ s ⊆ verts) →
      IsSimpleGraphConn verts edges →
      (∀ z ∈ verts, (edges.filter (fun s => decide (z ∈ s))).length = 2) →
      ∀ c₁ ∈ verts, ∀ w₁ ∈ verts, ∀ c₂ ∈ verts,
        ({c₁, w₁} : Finset (Fin K₀.n)) ∈ edges →
        c₁ ≠ c₂ → w₁ ≠ c₂ →
        ∃ (m : ℕ) (arc : ℕ → Fin K₀.n),
          (∀ i ≤ m + 2, ∀ j ≤ m + 2, arc i = arc j → i = j) ∧
          arc 0 = c₁ ∧
          arc 1 = w₁ ∧
          arc (m + 2) = c₂ ∧
          (∀ r < m + 2, ({arc r, arc (r + 1)} : Finset (Fin K₀.n)) ∈ edges) := by
    intro verts edges hedges_nodup hedges_valid hConn hDeg2 c₁ hc₁ w₁ hw₁ c₂ hc₂ hc₁w₁ hc₁₂ hw₁c₂
    have hEdgeNe : ∀ x y : Fin K₀.n, ({x, y} : Finset (Fin K₀.n)) ∈ edges → x ≠ y := by
      intro x y hmem heq
      subst heq
      have hc2 := (hedges_valid {x, x} hmem).1
      simp at hc2
    have hDeg2Pair : ∀ v ∈ verts, ∀ u : Fin K₀.n, ({u, v} : Finset (Fin K₀.n)) ∈ edges →
        ∃ w ∈ verts, ({v, w} : Finset (Fin K₀.n)) ∈ edges ∧ w ≠ u ∧
          (∀ z : Fin K₀.n, ({v, z} : Finset (Fin K₀.n)) ∈ edges ↔ z = u ∨ z = w) := by
      intro v hv u huv
      let filt := edges.filter (fun s => decide (v ∈ s))
      have hlen2 : filt.length = 2 := hDeg2 v hv
      have hfnodup : filt.Nodup := hedges_nodup.filter _
      obtain ⟨e₁, e₂, hfeq⟩ := List.length_eq_two.mp hlen2
      rw [hfeq] at hfnodup
      have he₁₂_ne : e₁ ≠ e₂ := fun h => (List.nodup_cons.mp hfnodup).1 (by simp [h])
      have hInFilt : ∀ s, (s ∈ edges ∧ v ∈ s) ↔ (s = e₁ ∨ s = e₂) := by
        intro s
        have hm : (s ∈ edges ∧ v ∈ s) ↔ s ∈ filt := by
          simp [filt, List.mem_filter, decide_eq_true_eq]
        rw [hm, hfeq]; simp
      have huv_or : ({u, v} : Finset (Fin K₀.n)) = e₁ ∨ ({u, v} : Finset (Fin K₀.n)) = e₂ :=
        (hInFilt {u, v}).mp ⟨huv, by simp⟩
      have hex_other : ∃ e' ∈ edges, v ∈ e' ∧ e' ≠ ({u, v} : Finset (Fin K₀.n)) ∧
          ∀ s, (s ∈ edges ∧ v ∈ s) ↔ (s = {u, v} ∨ s = e') := by
        rcases huv_or with h1 | h2
        · refine ⟨e₂, ((hInFilt e₂).mpr (Or.inr rfl)).1, ((hInFilt e₂).mpr (Or.inr rfl)).2, ?_, ?_⟩
          · rw [h1]; exact he₁₂_ne.symm
          · intro s; rw [hInFilt s, h1]
        · refine ⟨e₁, ((hInFilt e₁).mpr (Or.inl rfl)).1, ((hInFilt e₁).mpr (Or.inl rfl)).2, ?_, ?_⟩
          · rw [h2]; exact he₁₂_ne
          · intro s; rw [hInFilt s, h2]; exact or_comm
      obtain ⟨e', he'_mem, hv_e', he'_ne, hiff_s⟩ := hex_other
      have he'_card : e'.card = 2 := (hedges_valid e' he'_mem).1
      have hsd_card : (e' \ {v}).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hv_e')
        rw [Finset.card_singleton, he'_card] at hadd; omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsd_card
      have hw_mem_sd : w ∈ e' \ {v} := by rw [hw_eq]; simp
      have hw_in_e' : w ∈ e' := (Finset.mem_sdiff.mp hw_mem_sd).1
      have hw_verts : w ∈ verts := (hedges_valid e' he'_mem).2 hw_in_e'
      have he'_pair : e' = {v, w} := by
        have hun := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hv_e')
        rw [← hun, hw_eq]
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        exact or_comm
      have hvw_mem : ({v, w} : Finset (Fin K₀.n)) ∈ edges := he'_pair ▸ he'_mem
      have hw_ne_u : w ≠ u := by
        intro hwu; apply he'_ne
        rw [he'_pair, hwu, Finset.pair_comm]
      refine ⟨w, hw_verts, hvw_mem, hw_ne_u, fun z => ?_⟩
      constructor
      · intro hvz
        rcases (hiff_s {v, z}).mp ⟨hvz, by simp⟩ with hz_uv | hz_vw
        · have hz_mem : z ∈ ({u, v} : Finset (Fin K₀.n)) := by rw [← hz_uv]; simp
          rcases Finset.mem_insert.mp hz_mem with rfl | hzv
          · exact Or.inl rfl
          · exact absurd (Finset.mem_singleton.mp hzv).symm (hEdgeNe v z hvz)
        · rw [he'_pair] at hz_vw
          have hz_mem : z ∈ ({v, w} : Finset (Fin K₀.n)) := by rw [← hz_vw]; simp
          rcases Finset.mem_insert.mp hz_mem with hzv | hzw
          · exact absurd hzv.symm (hEdgeNe v z hvz)
          · exact Or.inr (Finset.mem_singleton.mp hzw)
      · rintro (rfl | rfl)
        · rw [Finset.pair_comm]; exact huv
        · exact hvw_mem
    let DirEdge := { p : Fin K₀.n × Fin K₀.n // ({p.1, p.2} : Finset (Fin K₀.n)) ∈ edges }
    have hDirSecond : ∀ d : DirEdge, ∃ w ∈ verts,
        ({d.1.2, w} : Finset (Fin K₀.n)) ∈ edges ∧ w ≠ d.1.1 ∧
        (∀ z : Fin K₀.n, ({d.1.2, z} : Finset (Fin K₀.n)) ∈ edges ↔ z = d.1.1 ∨ z = w) := by
      intro d
      have hv2 : d.1.2 ∈ verts := (hedges_valid _ d.2).2 (by simp)
      exact hDeg2Pair d.1.2 hv2 d.1.1 d.2
    obtain ⟨nxt, hnxt_spec⟩ : ∃ nxt : DirEdge → Fin K₀.n, ∀ d : DirEdge, nxt d ∈ verts ∧
        ({d.1.2, nxt d} : Finset (Fin K₀.n)) ∈ edges ∧ nxt d ≠ d.1.1 ∧
        (∀ z : Fin K₀.n, ({d.1.2, z} : Finset (Fin K₀.n)) ∈ edges ↔ z = d.1.1 ∨ z = nxt d) :=
      ⟨fun d => Classical.choose (hDirSecond d), fun d => Classical.choose_spec (hDirSecond d)⟩
    clear hDirSecond
    let step : DirEdge → DirEdge := fun d => ⟨(d.1.2, nxt d), (hnxt_spec d).2.1⟩
    let d₀ : DirEdge := ⟨(c₁, w₁), hc₁w₁⟩
    let dSeq : ℕ → DirEdge := fun k => (step^[k]) d₀
    let a : ℕ → Fin K₀.n := fun k => (dSeq k).1.1
    have hd_succ : ∀ k : ℕ, dSeq (k + 1) = step (dSeq k) :=
      fun k => Function.iterate_succ_apply' step k d₀
    have hd_snd : ∀ k : ℕ, (dSeq k).1.2 = a (k + 1) := by
      intro k; dsimp only [a]; rw [hd_succ k]
    have ha_nxt : ∀ k : ℕ, a (k + 2) = nxt (dSeq k) := by
      intro k; rw [← hd_snd (k + 1), hd_succ k]
    have ha_edge : ∀ k : ℕ, ({a k, a (k + 1)} : Finset (Fin K₀.n)) ∈ edges := by
      intro k; rw [← hd_snd k]; exact (dSeq k).2
    have ha_ne_adj : ∀ k : ℕ, a k ≠ a (k + 1) :=
      fun k => hEdgeNe (a k) (a (k + 1)) (ha_edge k)
    have ha_no_back : ∀ k : ℕ, a (k + 2) ≠ a k := by
      intro k; rw [ha_nxt k]; exact (hnxt_spec (dSeq k)).2.2.1
    have ha_iff : ∀ k : ℕ, ∀ z : Fin K₀.n,
        ({a (k + 1), z} : Finset (Fin K₀.n)) ∈ edges ↔ z = a k ∨ z = a (k + 2) := by
      intro k z
      have h := (hnxt_spec (dSeq k)).2.2.2 z
      rw [hd_snd k, ← ha_nxt k] at h
      exact h
    have ha0 : a 0 = c₁ := rfl
    have ha1 : a 1 = w₁ := by rw [← hd_snd 0]; rfl
    let P_rep : ℕ → Prop := fun L => 1 ≤ L ∧ ∃ i : Fin L, a i.val = a L
    let hDecP : DecidablePred P_rep := fun L => inferInstance
    have hExRep : ∃ L : ℕ, P_rep L := by
      obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun j : Fin (K₀.n + 1) => a j.val) (by simp)
      have hval_ne : x.val ≠ y.val := fun h => hxy_ne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact ⟨y.val, by omega, ⟨x.val, hlt⟩, hxy_eq⟩
      · exact ⟨x.val, by omega, ⟨y.val, hgt⟩, hxy_eq.symm⟩
    have hLeastRep : ∃ L : ℕ, P_rep L ∧ ∀ m < L, ¬ P_rep m :=
      ⟨@Nat.find P_rep hDecP hExRep, @Nat.find_spec P_rep hDecP hExRep,
       fun m hm => @Nat.find_min P_rep hDecP hExRep m hm⟩
    obtain ⟨L, hL_spec, hL_min⟩ := hLeastRep
    have hInjBelow : ∀ p q : ℕ, p < L → q < L → a p = a q → p = q := by
      intro p q hp hq heq
      by_contra hpq
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact hL_min q hq ⟨by omega, ⟨p, hlt⟩, heq⟩
      · exact hL_min p hp ⟨by omega, ⟨q, hgt⟩, heq.symm⟩
    obtain ⟨hL_ge1, ⟨i₀, hi₀_lt⟩, hi₀_eq⟩ := hL_spec
    change a i₀ = a L at hi₀_eq
    have hi₀_zero : i₀ = 0 := by
      by_contra hi₀_ne0
      have hi₀_ge1 : 1 ≤ i₀ := Nat.pos_of_ne_zero hi₀_ne0
      have hL_ge2 : 2 ≤ L := by omega
      have hLm1_edge : ({a L, a (L - 1)} : Finset (Fin K₀.n)) ∈ edges := by
        rw [Finset.pair_comm]
        have heqL : L - 1 + 1 = L := by omega
        rw [← heqL]; exact ha_edge (L - 1)
      have hv_edge : ({a ((i₀ - 1) + 1), a (L - 1)} : Finset (Fin K₀.n)) ∈ edges := by
        have heq_i : (i₀ - 1) + 1 = i₀ := by omega
        rw [heq_i, hi₀_eq]; exact hLm1_edge
      rcases (ha_iff (i₀ - 1) (a (L - 1))).mp hv_edge with hprev | hnext
      · have heq_idx := hInjBelow (L - 1) (i₀ - 1) (by omega) (by omega) hprev
        omega
      · have h_ip1 : (i₀ - 1) + 2 = i₀ + 1 := by omega
        rw [h_ip1] at hnext
        rcases lt_trichotomy (i₀ + 1) (L - 1) with hlt | heq_m | hgt
        · have heq_idx := hInjBelow (L - 1) (i₀ + 1) (by omega) (by omega) hnext
          omega
        · have hL_eq : L = i₀ + 2 := by omega
          rw [hL_eq] at hi₀_eq
          exact ha_no_back i₀ hi₀_eq.symm
        · have hLm1_eq : L - 1 = i₀ := by omega
          have hne := ha_ne_adj (L - 1)
          have hL_eq : L - 1 + 1 = L := by omega
          rw [hL_eq, hLm1_eq] at hne
          exact hne hi₀_eq
    have haL_eq : a L = c₁ := by rw [← hi₀_eq, hi₀_zero, ha0]
    have hL_ge3 : 3 ≤ L := by
      by_contra hlt3
      have h12 : L = 1 ∨ L = 2 := by omega
      rcases h12 with hL1 | hL2
      · rw [hL1] at haL_eq; exact ha_ne_adj 0 (ha0.trans haL_eq.symm)
      · rw [hL2] at haL_eq; exact ha_no_back 0 (haL_eq.trans ha0.symm)
    let C : Finset (Fin K₀.n) := (Finset.range L).image a
    have hc₁_in_C : c₁ ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ha0⟩
    have hStepClosed : ∀ x ∈ C, ∀ y : Fin K₀.n,
        (∃ s ∈ edges, x ∈ s ∧ y ∈ s) → y ∈ C := by
      rintro x hx y ⟨s, hs_mem, hx_s, hy_s⟩
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · have hs_eq : s = {x, y} := by
          have hsub : ({x, y} : Finset (Fin K₀.n)) ⊆ s := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzy
            · exact hx_s
            · rw [Finset.mem_singleton.mp hzy]; exact hy_s
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [(hedges_valid s hs_mem).1, Finset.card_pair (Ne.symm hyx)])).symm
        have hxy_edge : ({x, y} : Finset (Fin K₀.n)) ∈ edges := hs_eq ▸ hs_mem
        rcases Finset.mem_image.mp hx with ⟨k, hk_range, rfl⟩
        have hk_lt : k < L := Finset.mem_range.mp hk_range
        by_cases hk0 : k = 0
        · subst hk0
          have hLm1_a0 : ({a (L - 1), a 0} : Finset (Fin K₀.n)) ∈ edges := by
            rw [ha0, ← haL_eq]
            have heqL : L - 1 + 1 = L := by omega
            rw [← heqL]; exact ha_edge (L - 1)
          obtain ⟨w_alt, _, hw_alt_edge, hw_alt_ne, hw_alt_iff⟩ :=
            hDeg2Pair (a 0) (ha0 ▸ hc₁) (a (L - 1)) hLm1_a0
          have ha1_edge : ({a 0, a 1} : Finset (Fin K₀.n)) ∈ edges := ha_edge 0
          have ha1_ne_Lm1 : a 1 ≠ a (L - 1) := fun h => by
            have := hInjBelow 1 (L - 1) (by omega) (by omega) h; omega
          have ha1_eq_w : a 1 = w_alt :=
            ((hw_alt_iff (a 1)).mp ha1_edge).resolve_left ha1_ne_Lm1
          rcases (hw_alt_iff y).mp hxy_edge with rfl | rfl
          · exact Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
          · rw [← ha1_eq_w]
            exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
        · have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hk_eq : (k - 1) + 1 = k := by omega
          rw [← hk_eq] at hxy_edge
          rcases (ha_iff (k - 1) y).mp hxy_edge with rfl | rfl
          · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
          · have hk2 : (k - 1) + 2 = k + 1 := by omega
            rw [hk2]
            by_cases hkp1 : k + 1 < L
            · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkp1, rfl⟩
            · have hkL : k + 1 = L := by omega
              rw [hkL, haL_eq]; exact hc₁_in_C
    have hc₂_in_C : c₂ ∈ C := by
      have hIndC : ∀ {z : Fin K₀.n},
          Relation.ReflTransGen (fun x y => ∃ s ∈ edges, x ∈ s ∧ y ∈ s) z c₂ →
          z ∈ C → c₂ ∈ C := by
        intro z hrel
        refine Relation.ReflTransGen.head_induction_on hrel (fun hz => hz) ?_
        intro x y hstep _ ih hx
        exact ih (hStepClosed x hx y hstep)
      exact hIndC (hConn.2 c₁ hc₁ c₂ hc₂) hc₁_in_C
    obtain ⟨k, hk_range, hak_c₂⟩ := Finset.mem_image.mp hc₂_in_C
    have hk_lt : k < L := Finset.mem_range.mp hk_range
    have hk_ne0 : k ≠ 0 := fun h => hc₁₂ (by rw [← ha0, ← h, hak_c₂])
    have hk_ne1 : k ≠ 1 := fun h => hw₁c₂ (by rw [← ha1, ← h, hak_c₂])
    have hk_ge2 : 2 ≤ k := by omega
    let m : ℕ := k - 2
    have hm_eq : m + 2 = k := by omega
    refine ⟨m, a, ?_, ha0, ha1, ?_, fun r _ => ha_edge r⟩
    · intro i hi j hj hij
      exact hInjBelow i j (by omega) (by omega) hij
    · rw [hm_eq]; exact hak_c₂

  
  have hSpokeCoh : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, u ≠ v →
      ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ₁ →
      ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ₂ →
      ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∀ t₁ t₂, IsSeed τ₁ sgn t₁ → IsSeed τ₂ sgn t₂ →
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ u) t₁ t₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv huv he_τ₁ he_τ₂ sgn hsgn t₁ t₂ hseed₁ hseed₂
    by_cases hTriEq : dTriFinset τ₁ = dTriFinset τ₂
    · have hτ_eq : τ₁ = τ₂ := hTriUniq τ₁ hτ₁ τ₂ hτ₂ hTriEq
      subst hτ_eq
      have ht_eq : t₁ = t₂ := (hSeedExUniq τ₁ hτ₁ sgn hsgn).unique hseed₁ hseed₂
      exact ht_eq ▸ Relation.ReflTransGen.refl
    · let e : Finset (Fin K₀.n) := {u, v}
      have he_card : e.card = 2 := Finset.card_pair huv
      have hThird : ∀ {τ}, τ ∈ S₀ → e ⊆ dTriFinset τ →
          ∃ c : Fin K₀.n, dTriFinset τ \ e = {c} ∧ c ∉ e ∧ c ∈ V_S₀ ∧
            dTriFinset τ = {u, v, c} := by
        intro τ hτ he_sub
        have hc3 := (hS0_simps τ hτ).1
        have hsd1 : (dTriFinset τ \ e).card = 1 := by
          have hadd := Finset.card_sdiff_add_card_eq_card he_sub
          omega
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsd1
        have hc_sd : c ∈ dTriFinset τ \ e := by rw [hc_eq]; simp
        have hc_in : c ∈ dTriFinset τ := (Finset.mem_sdiff.mp hc_sd).1
        have hc_not_e : c ∉ e := (Finset.mem_sdiff.mp hc_sd).2
        have hd_eq : dTriFinset τ = {u, v, c} := by
          have hun := Finset.sdiff_union_of_subset he_sub
          rw [← hun, hc_eq]; dsimp only [e]
          ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
        exact ⟨c, hc_eq, hc_not_e, (hS0_simps τ hτ).2.2 hc_in, hd_eq⟩
      obtain ⟨c₁, _, hc₁_not_e, hc₁_VS, hd₁_eq⟩ := hThird hτ₁ he_τ₁
      obtain ⟨c₂, _, hc₂_not_e, hc₂_VS, hd₂_eq⟩ := hThird hτ₂ he_τ₂
      have hc₁₂ : c₁ ≠ c₂ := fun h => hTriEq (by rw [hd₁_eq, hd₂_eq, h])
      obtain ⟨hNoBdry, hOppOri, hOnlyTwo⟩ :=
        hSharedEdge τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc₁₂ hd₁_eq hd₂_eq
      have he_simp : K₀.isSimplexOf e :=
        ⟨⟨u, by simp [e]⟩, t₁, hseed₁.1, he_τ₁.trans hseed₁.2.1⟩
      let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
        (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
      have hlkPair : IsSimpleGraphConn lkVerts lkEdges ∧
          (∀ z ∈ lkVerts, (lkEdges.filter (fun s => decide (z ∈ s))).length = 2) := by
        obtain ⟨hlkC, _, hlkD⟩ := hLoc.2.2.2.2.2.2.1 e he_card he_simp
        exact ⟨hlkC, hlkD hNoBdry⟩
      obtain ⟨hlkConn, hlkDeg2⟩ := hlkPair
      have hlkNodup : lkEdges.Nodup := by
        refine List.Nodup.map_on (fun t_a hta t_b htb hsdiff_eq => ?_) (hTetsNodup.filter _)
        have hta_tet : t_a ∈ K₀.tets := (List.mem_filter.mp hta).1
        have htb_tet : t_b ∈ K₀.tets := (List.mem_filter.mp htb).1
        have hea : e ⊆ tetFinset t_a := decide_eq_true_eq.mp (List.mem_filter.mp hta).2
        have heb : e ⊆ tetFinset t_b := decide_eq_true_eq.mp (List.mem_filter.mp htb).2
        have hset_eq : tetFinset t_a = tetFinset t_b := by
          rw [← Finset.sdiff_union_of_subset hea, ← Finset.sdiff_union_of_subset heb, hsdiff_eq]
        exact hTetSetInj t_a hta_tet t_b htb_tet hset_eq
      have hlkValid : ∀ s ∈ lkEdges, s.card = 2 ∧ s ⊆ lkVerts := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht_mem, rfl⟩
        have ht_tet : t ∈ K₀.tets := (List.mem_filter.mp ht_mem).1
        have het : e ⊆ tetFinset t := decide_eq_true_eq.mp (List.mem_filter.mp ht_mem).2
        have hscard : (tetFinset t \ e).card = 2 := by
          have hadd := Finset.card_sdiff_add_card_eq_card het
          rw [he_card, hTetCard4 t ht_tet] at hadd; omega
        refine ⟨hscard, fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, _, hs, hz⟩⟩
      obtain ⟨w₁, hw₁_eq, _, hw₁_notVS, _⟩ := hFourthVert hτ₁ hseed₁.1 hseed₁.2.1
      have hw₁_sd : w₁ ∈ tetFinset t₁ \ dTriFinset τ₁ := by rw [hw₁_eq]; simp
      have hw₁_not_e : w₁ ∉ e := fun h => (Finset.mem_sdiff.mp hw₁_sd).2 (he_τ₁ h)
      have htet₁_uvcw : tetFinset t₁ = {u, v, c₁, w₁} := by
        have hun := Finset.sdiff_union_of_subset hseed₁.2.1
        rw [← hun, hw₁_eq, hd₁_eq]
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl rfl
      have hsdiff_t₁ : tetFinset t₁ \ e = {c₁, w₁} := by
        rw [htet₁_uvcw]; ext x
        simp only [e, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact absurd (Or.inl rfl) hne
          · exact absurd (Or.inr rfl) hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simpa [e] using hc₁_not_e⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simpa [e] using hw₁_not_e⟩
      have hc₁w₁_lk : ({c₁, w₁} : Finset (Fin K₀.n)) ∈ lkEdges := by
        rw [← hsdiff_t₁]
        refine List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨hseed₁.1, ?_⟩, rfl⟩
        exact decide_eq_true (he_τ₁.trans hseed₁.2.1)
      have hc₁_lk : c₁ ∈ lkVerts := (hlkValid _ hc₁w₁_lk).2 (by simp)
      have hw₁_lk : w₁ ∈ lkVerts := (hlkValid _ hc₁w₁_lk).2 (by simp)
      have hc₂_lk : c₂ ∈ lkVerts := by
        have hs₂_lk : tetFinset t₂ \ e ∈ lkEdges :=
          List.mem_map.mpr ⟨t₂, List.mem_filter.mpr
            ⟨hseed₂.1, decide_eq_true (he_τ₂.trans hseed₂.2.1)⟩, rfl⟩
        have hc₂_in_t₂ : c₂ ∈ tetFinset t₂ := hseed₂.2.1 (by rw [hd₂_eq]; simp)
        exact (hlkValid _ hs₂_lk).2 (Finset.mem_sdiff.mpr ⟨hc₂_in_t₂, hc₂_not_e⟩)
      have hw₁_ne_c₂ : w₁ ≠ c₂ := fun h => hw₁_notVS (h ▸ hc₂_VS)
      obtain ⟨m, arc, harc_inj, harc0, harc1, harc_end, harc_edges⟩ :=
        hTwoRegArc lkVerts lkEdges hlkNodup hlkValid hlkConn hlkDeg2
          c₁ hc₁_lk w₁ hw₁_lk c₂ hc₂_lk hc₁w₁_lk hc₁₂ hw₁_ne_c₂
      have hex_tet : ∀ r : Fin (m + 2), ∃ t ∈ K₀.tets,
          e ⊆ tetFinset t ∧
          tetFinset t \ e = {arc r.val, arc (r.val + 1)} := by
        intro r
        have hmem := harc_edges r.val r.isLt
        rcases List.mem_map.mp hmem with ⟨t, ht_filt, hs_eq⟩
        exact ⟨t, (List.mem_filter.mp ht_filt).1,
          decide_eq_true_eq.mp (List.mem_filter.mp ht_filt).2, hs_eq⟩
      obtain ⟨tetAt, htetAt_spec⟩ :
          ∃ tetAt : Fin (m + 2) → Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
            ∀ r : Fin (m + 2),
              tetAt r ∈ K₀.tets ∧
              e ⊆ tetFinset (tetAt r) ∧
              tetFinset (tetAt r) \ e = {arc r.val, arc (r.val + 1)} :=
        ⟨fun r => Classical.choose (hex_tet r), fun r => Classical.choose_spec (hex_tet r)⟩
      clear hex_tet
      have htetAt_set : ∀ r : Fin (m + 2),
          tetFinset (tetAt r) = {u, v, arc r.val, arc (r.val + 1)} := by
        intro r
        have hun := Finset.sdiff_union_of_subset (htetAt_spec r).2.1
        rw [← hun, (htetAt_spec r).2.2]; dsimp only [e]
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | (rfl | rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
      have harc_not_e : ∀ k ≤ m + 2, arc k ∉ e := by
        intro k hk
        by_cases hk_lt : k < m + 2
        · let r : Fin (m + 2) := ⟨k, hk_lt⟩
          have hmem : arc k ∈ tetFinset (tetAt r) \ e := by
            rw [(htetAt_spec r).2.2]
            exact Finset.mem_insert_self _ _
          exact (Finset.mem_sdiff.mp hmem).2
        · have hk_eq : k = m + 2 := by omega
          let r : Fin (m + 2) := ⟨m + 1, by omega⟩
          have hmem : arc (m + 2) ∈ tetFinset (tetAt r) \ e := by
            rw [(htetAt_spec r).2.2]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rw [hk_eq]
          exact (Finset.mem_sdiff.mp hmem).2
      have htetAt0 : tetAt ⟨0, by omega⟩ = t₁ := by
        apply hTetSetInj _ (htetAt_spec ⟨0, by omega⟩).1 t₁ hseed₁.1
        rw [htetAt_set ⟨0, by omega⟩, htet₁_uvcw]
        change ({u, v, arc 0, arc 1} : Finset (Fin K₀.n)) = {u, v, c₁, w₁}
        rw [harc0, harc1]
      have hIntNotVS : ∀ (k : ℕ), 1 ≤ k → k ≤ m + 1 → arc k ∉ V_S₀ := by
        intro k hk1 hkm hk_VS
        let xk : Fin K₀.n := arc k
        have hxk_not_e : xk ∉ e := harc_not_e k (by omega)
        let fk : Finset (Fin K₀.n) := insert xk e
        have hfk_card : fk.card = 3 := by
          rw [Finset.card_insert_of_notMem hxk_not_e, he_card]
        let r_prev : Fin (m + 2) := ⟨k - 1, by omega⟩
        have hfk_sub_tet : fk ⊆ tetFinset (tetAt r_prev) := by
          intro z hz
          rw [htetAt_set r_prev]
          rcases Finset.mem_insert.mp hz with rfl | hze
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            right; right; right
            have hk_eq : (k - 1) + 1 = k := by omega
            change arc k = arc ((k - 1) + 1)
            rw [hk_eq]
          · rcases Finset.mem_insert.mp hze with rfl | hzv
            · simp
            · rw [Finset.mem_singleton.mp hzv]; simp
        have hfk_simp : K₀.isSimplexOf fk :=
          ⟨⟨u, by simp [fk, e]⟩, tetAt r_prev, (htetAt_spec r_prev).1, hfk_sub_tet⟩
        have hfk_VS : fk ⊆ V_S₀ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hze
          · exact hk_VS
          · rcases Finset.mem_insert.mp hze with rfl | hzv
            · exact hu
            · rw [Finset.mem_singleton.mp hzv]; exact hv
        obtain ⟨τ₃, hτ₃, hτ₃_eq⟩ := (hFull2 fk hfk_card hfk_simp).mp hfk_VS
        have he_fk : e ⊆ dTriFinset τ₃ := by rw [hτ₃_eq]; exact Finset.subset_insert xk e
        rcases hOnlyTwo τ₃ hτ₃ he_fk with rfl | rfl
        · have hxk_in : xk ∈ ({u, v, c₁} : Finset (Fin K₀.n)) := by
            rw [← hd₁_eq, hτ₃_eq]; exact Finset.mem_insert_self xk e
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxk_in
          rcases hxk_in with hxu | hxv | hxc₁
          · exact hxk_not_e (by simp [e, hxu])
          · exact hxk_not_e (by simp [e, hxv])
          · have hidx : k = 0 := harc_inj k (by omega) 0 (by omega) (hxc₁.trans harc0.symm)
            omega
        · have hxk_in : xk ∈ ({u, v, c₂} : Finset (Fin K₀.n)) := by
            rw [← hd₂_eq, hτ₃_eq]; exact Finset.mem_insert_self xk e
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxk_in
          rcases hxk_in with hxu | hxv | hxc₂
          · exact hxk_not_e (by simp [e, hxu])
          · exact hxk_not_e (by simp [e, hxv])
          · have hidx : k = m + 2 :=
              harc_inj k (by omega) (m + 2) (by omega) (hxc₂.trans harc_end.symm)
            omega
      have hArcNe : ∀ {i j : ℕ}, i ≤ m + 2 → j ≤ m + 2 → i ≠ j → arc i ≠ arc j :=
        fun hi hj hij heq => hij (harc_inj _ hi _ hj heq)
      have hStepAdj : ∀ (r : ℕ) (hr : r < m + 1),
          NonDiskDualStep K₀ V_S₀ u (tetAt ⟨r, by omega⟩) (tetAt ⟨r + 1, by omega⟩) := by
        intro r hr
        let r₀ : Fin (m + 2) := ⟨r, by omega⟩
        let r₁ : Fin (m + 2) := ⟨r + 1, by omega⟩
        let xr : Fin K₀.n := arc r
        let xm : Fin K₀.n := arc (r + 1)
        let xn : Fin K₀.n := arc (r + 2)
        have hxm_not_e : xm ∉ e := harc_not_e (r + 1) (by omega)
        have hxr_not_e : xr ∉ e := harc_not_e r (by omega)
        have hxr_ne_xm : xr ≠ xm := hArcNe (by omega) (by omega) (by omega)
        have hxr_ne_xn : xr ≠ xn := hArcNe (by omega) (by omega) (by omega)
        have hinter_eq : tetFinset (tetAt r₀) ∩ tetFinset (tetAt r₁) = insert xm e := by
          ext z
          rw [Finset.mem_inter, htetAt_set r₀, htetAt_set r₁]
          change (z ∈ ({u, v, xr, xm} : Finset (Fin K₀.n)) ∧
                  z ∈ ({u, v, xm, xn} : Finset (Fin K₀.n))) ↔ z ∈ insert xm e
          simp only [e, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, h₂⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · rcases h₂ with hzu | hzv | hzm | hzn
              · exact absurd (by simp [e, hzu]) hxr_not_e
              · exact absurd (by simp [e, hzv]) hxr_not_e
              · exact absurd hzm hxr_ne_xm
              · exact absurd hzn hxr_ne_xn
            · exact Or.inl rfl
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))⟩
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        have hinter_card : (tetFinset (tetAt r₀) ∩ tetFinset (tetAt r₁)).card = 3 := by
          rw [hinter_eq, Finset.card_insert_of_notMem hxm_not_e, he_card]
        have hinter_notVS : ¬ (tetFinset (tetAt r₀) ∩ tetFinset (tetAt r₁) ⊆ V_S₀) := by
          rw [hinter_eq]
          intro hsub
          exact hIntNotVS (r + 1) (by omega) (by omega) (hsub (Finset.mem_insert_self xm e))
        exact ⟨(htetAt_spec r₀).1, (htetAt_spec r₁).1,
          (htetAt_spec r₀).2.1 (by simp [e]), (htetAt_spec r₁).2.1 (by simp [e]),
          hinter_card, hinter_notVS⟩
      have hWalkTo : ∀ (k : ℕ) (hk : k ≤ m + 1),
          Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ u)
            (tetAt ⟨0, by omega⟩) (tetAt ⟨k, by omega⟩) := by
        intro k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hk1
          exact (ih (by omega)).tail (hStepAdj k (by omega))
      
      have hEndEq : tetAt ⟨m + 1, by omega⟩ = t₂ := by
        have hExEps : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
            (∀ w, Fmid τ₁.1 τ₁.2.1 τ₁.2.2 w = ε * Fmid u v c₁ w) ∧
            (∀ w, Fmid τ₂.1 τ₂.2.1 τ₂.2.2 w = ε * Fmid u c₂ v w) := by
          rcases hOppOri with ⟨hcyc1, hcyc2⟩ | ⟨hcyc1, hcyc2⟩
          · refine ⟨1, Or.inl rfl, fun w => ?_, fun w => ?_⟩
            · rw [hEvenCycleFmid τ₁ u v c₁ w hcyc1, one_mul]
            · rw [hEvenCycleFmid τ₂ v u c₂ w hcyc2, hFmidSwap12, hFmidSwap23, one_mul, neg_neg]
          · refine ⟨-1, Or.inr rfl, fun w => ?_, fun w => ?_⟩
            · rw [hEvenCycleFmid τ₁ v u c₁ w hcyc1, hFmidSwap12]; ring
            · rw [hEvenCycleFmid τ₂ u v c₂ w hcyc2, hFmidSwap23]; ring
        obtain ⟨ε, hε, hτ₁_eps, hτ₂_eps⟩ := hExEps
        obtain ⟨σ, hσ_def⟩ : ∃ σ : ℝ, σ = sgn * ε := ⟨sgn * ε, rfl⟩
        have hσ_sq : σ * σ = 1 := by
          rw [hσ_def]; rcases hsgn with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
        have hBase0 : 0 < σ * Fmid u (arc 1) v (arc 0) := by
          have hp := (hseed₁.2.2 w₁ hw₁_sd).2
          rw [← hFmidDef τ₁.1 τ₁.2.1 τ₁.2.2 w₁, hτ₁_eps w₁, ← mul_assoc, ← hσ_def] at hp
          rw [harc0, harc1, hFmidIntra]
          exact hp
        have hSignAt : ∀ (k : ℕ), k ≤ m + 1 →
            0 < σ * Fmid u (arc (k + 1)) v (arc k) := by
          intro k
          induction k with
          | zero => intro _; rw [Nat.zero_add]; exact hBase0
          | succ k ih =>
            intro hk1
            have hprev := ih (by omega)
            let r₀ : Fin (m + 2) := ⟨k, by omega⟩
            let r₁ : Fin (m + 2) := ⟨k + 1, by omega⟩
            let xk : Fin K₀.n := arc k
            let xm : Fin K₀.n := arc (k + 1)
            let xn : Fin K₀.n := arc (k + 2)
            have hxm_not_e : xm ∉ e := harc_not_e (k + 1) (by omega)
            have hu_ne_xm : u ≠ xm := fun h => hxm_not_e (by simp [e, h])
            have hxm_ne_v : xm ≠ v := fun h => hxm_not_e (by simp [e, h])
            have hxr_ne_xm : xk ≠ xm := hArcNe (by omega) (by omega) (by omega)
            have hxn_ne_xm : xn ≠ xm := hArcNe (by omega) (by omega) (by omega)
            have hxr_ne_xn : xk ≠ xn := hArcNe (by omega) (by omega) (by omega)
            have hxr_not_e : xk ∉ e := harc_not_e k (by omega)
            have hxn_not_e : xn ∉ e := harc_not_e (k + 2) (by omega)
            have htet_ne : tetAt r₀ ≠ tetAt r₁ := by
              intro heq
              have hmem : xk ∈ tetFinset (tetAt r₁) := by
                rw [← heq, htetAt_set r₀]
                change xk ∈ ({u, v, xk, xm} : Finset (Fin K₀.n))
                simp
              rw [htetAt_set r₁] at hmem
              change xk ∈ ({u, v, xm, xn} : Finset (Fin K₀.n)) at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hxu | hxv | hxm' | hxn'
              · exact hxr_not_e (by simp [e, hxu])
              · exact hxr_not_e (by simp [e, hxv])
              · exact hxr_ne_xm hxm'
              · exact hxr_ne_xn hxn'
            have hf_r₀ : ({u, xm, v} : Finset (Fin K₀.n)) ⊆ tetFinset (tetAt r₀) := by
              rw [htetAt_set r₀]
              change ({u, xm, v} : Finset (Fin K₀.n)) ⊆ {u, v, xk, xm}
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inl rfl)
            have hf_r₁ : ({u, xm, v} : Finset (Fin K₀.n)) ⊆ tetFinset (tetAt r₁) := by
              rw [htetAt_set r₁]
              change ({u, xm, v} : Finset (Fin K₀.n)) ⊆ {u, v, xm, xn}
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inl rfl)
            have hxk_sd : xk ∈ tetFinset (tetAt r₀) \ ({u, xm, v} : Finset (Fin K₀.n)) := by
              refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
              · rw [htetAt_set r₀]
                change xk ∈ ({u, v, xk, xm} : Finset (Fin K₀.n))
                simp
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hxr_not_e (by simp [e, h]), hxr_ne_xm,
                  fun h => hxr_not_e (by simp [e, h])⟩
            have hxn_sd : xn ∈ tetFinset (tetAt r₁) \ ({u, xm, v} : Finset (Fin K₀.n)) := by
              refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
              · rw [htetAt_set r₁]
                change xn ∈ ({u, v, xm, xn} : Finset (Fin K₀.n))
                simp
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hxn_not_e (by simp [e, h]), hxn_ne_xm,
                  fun h => hxn_not_e (by simp [e, h])⟩
            have hopp := hSharedFaceOpp (tetAt r₀) (htetAt_spec r₀).1
              (tetAt r₁) (htetAt_spec r₁).1 htet_ne u xm v hu_ne_xm huv hxm_ne_v
              hf_r₀ hf_r₁ xk hxk_sd xn hxn_sd
            have hσ_prod : (σ * Fmid u xm v xk) * (σ * Fmid u xm v xn) < 0 := by
              calc (σ * Fmid u xm v xk) * (σ * Fmid u xm v xn)
                  = (σ * σ) * (Fmid u xm v xk * Fmid u xm v xn) := by ring
                _ = Fmid u xm v xk * Fmid u xm v xn := by rw [hσ_sq, one_mul]
                _ < 0 := hopp
            have hneg_xn : σ * Fmid u xm v xn < 0 := by
              change 0 < σ * Fmid u xm v xk at hprev
              nlinarith
            change 0 < σ * Fmid u xn v xm
            rw [hFmidSwap24]
            linarith
        have hEndSign := hSignAt (m + 1) le_rfl
        have hEndSeed : IsSeed τ₂ sgn (tetAt ⟨m + 1, by omega⟩) := by
          let r_last : Fin (m + 2) := ⟨m + 1, by omega⟩
          have hw_last_notVS : arc (m + 1) ∉ V_S₀ := hIntNotVS (m + 1) (by omega) le_rfl
          have htet_last : tetFinset (tetAt r_last) = {u, v, arc (m + 1), c₂} := by
            rw [htetAt_set r_last]
            change ({u, v, arc (m + 1), arc (m + 2)} : Finset (Fin K₀.n)) =
              {u, v, arc (m + 1), c₂}
            rw [harc_end]
          have hsub_τ₂ : dTriFinset τ₂ ⊆ tetFinset (tetAt r_last) := by
            rw [hd₂_eq, htet_last]
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
          refine ⟨(htetAt_spec r_last).1, hsub_τ₂, fun w hw => ?_⟩
          rw [htet_last, hd₂_eq] at hw
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
          have hw_eq : w = arc (m + 1) := by
            rcases hw with ⟨rfl | rfl | rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr (Or.inl rfl)) hnot
            · rfl
            · exact absurd (Or.inr (Or.inr rfl)) hnot
          subst hw_eq
          refine ⟨hw_last_notVS, ?_⟩
          rw [← hFmidDef τ₂.1 τ₂.2.1 τ₂.2.2 (arc (m + 1)),
              hτ₂_eps (arc (m + 1)), ← mul_assoc, ← hσ_def, ← harc_end]
          exact hEndSign
        exact (hSeedExUniq τ₂ hτ₂ sgn hsgn).unique hEndSeed hseed₂
      have hwalk := hWalkTo (m + 1) le_rfl
      rwa [htetAt0, hEndEq] at hwalk

  clear hTwoRegArc hSharedFaceOpp hFourthVert hFmidNeZero hEvenCycleFmid
    hFmidSwap12 hFmidIntra hFmidSwap24 hFmidSwap23

  
  have hAdjFaceStep : ∀ {t_A t_B : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n}
      {f : Finset (Fin K₀.n)} (v : Fin K₀.n),
      t_A ∈ K₀.tets → t_B ∈ K₀.tets →
      f.card = 3 → ¬ (f ⊆ V_S₀) → v ∈ f →
      f ⊆ tetFinset t_A → f ⊆ tetFinset t_B →
      Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_A t_B := by
    intro t_A t_B f v ht_A ht_B hf_card hf_notVS hv_f hf_A hf_B
    let I := tetFinset t_A ∩ tetFinset t_B
    have hf_I : f ⊆ I := Finset.subset_inter hf_A hf_B
    have hI_le : I.card ≤ 4 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq (hTetCard4 t_A ht_A))
    have hI_ge : 3 ≤ I.card := hf_card ▸ Finset.card_le_card hf_I
    have h34 : I.card = 3 ∨ I.card = 4 := by omega
    rcases h34 with hc3 | hc4
    · have hf_eq_I : f = I := Finset.eq_of_subset_of_card_le hf_I (by omega)
      have hI_notVS : ¬ (tetFinset t_A ∩ tetFinset t_B ⊆ V_S₀) := by
        change ¬ (I ⊆ V_S₀); rwa [← hf_eq_I]
      exact Relation.ReflTransGen.single
        ⟨ht_A, ht_B, hf_A hv_f, hf_B hv_f, hc3, hI_notVS⟩
    · have hI_eq_A : I = tetFinset t_A :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hTetCard4 t_A ht_A, hc4])
      have hI_eq_B : I = tetFinset t_B :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hTetCard4 t_B ht_B, hc4])
      have ht_eq : t_A = t_B := hTetSetInj t_A ht_A t_B ht_B (hI_eq_A.symm.trans hI_eq_B)
      exact ht_eq ▸ Relation.ReflTransGen.refl

  have hMixedConn : ∀ s : Finset (Fin K₀.n), ∀ v ∈ s ∩ V_S₀, ¬ (s ⊆ V_S₀) →
      ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, s ⊆ tetFinset t₁ → s ⊆ tetFinset t₂ →
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t₁ t₂ := by
    intro s v hv_inter hs_notVS t₁ ht₁ t₂ ht₂ hs_t₁ hs_t₂
    have hv_s : v ∈ s := (Finset.mem_inter.mp hv_inter).1
    have hv_VS : v ∈ V_S₀ := (Finset.mem_inter.mp hv_inter).2
    have hex_w : ∃ w ∈ s, w ∉ V_S₀ := by
      by_contra hAll
      exact hs_notVS (fun w hws => by_contra (fun hwnot => hAll ⟨w, hws, hwnot⟩))
    obtain ⟨w, hw_s, hw_notVS⟩ := hex_w
    have hvw_ne : v ≠ w := fun h => hw_notVS (h ▸ hv_VS)
    let e : Finset (Fin K₀.n) := {v, w}
    have he_card : e.card = 2 := Finset.card_pair hvw_ne
    have he_s : e ⊆ s := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxw
      · exact hv_s
      · rw [Finset.mem_singleton.mp hxw]; exact hw_s
    have he_t₁ : e ⊆ tetFinset t₁ := he_s.trans hs_t₁
    have he_t₂ : e ⊆ tetFinset t₂ := he_s.trans hs_t₂
    have he_simp : K₀.isSimplexOf e := ⟨⟨v, by simp [e]⟩, t₁, ht₁, he_t₁⟩
    let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
      (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun u => ∃ s_lk ∈ lkEdges, u ∈ s_lk)
    have hlkConn : IsSimpleGraphConn lkVerts lkEdges := (hLoc.2.2.2.2.2.2.1 e he_card he_simp).1
    have hex_z : ∀ t ∈ K₀.tets, e ⊆ tetFinset t → ∃ z ∈ tetFinset t \ e, z ∈ lkVerts := by
      intro t ht het
      have hsd_c : (tetFinset t \ e).card = 2 := by
        have hadd := Finset.card_sdiff_add_card_eq_card het
        rw [he_card, hTetCard4 t ht] at hadd; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t \ e).card)
      have hs_mem : tetFinset t \ e ∈ lkEdges :=
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true het⟩, rfl⟩
      exact ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ z, _, hs_mem, hz⟩⟩
    obtain ⟨z₁, hz₁_sd, hz₁_lk⟩ := hex_z t₁ ht₁ he_t₁
    obtain ⟨z₂, hz₂_sd, hz₂_lk⟩ := hex_z t₂ ht₂ he_t₂
    have hwalk := hlkConn.2 z₁ hz₁_lk z₂ hz₂_lk
    have hInd : ∀ {a : Fin K₀.n},
        Relation.ReflTransGen (fun x y => ∃ s_lk ∈ lkEdges, x ∈ s_lk ∧ y ∈ s_lk) a z₂ →
        ∀ t_a ∈ K₀.tets, e ⊆ tetFinset t_a → a ∈ tetFinset t_a \ e →
          Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_a t₂ := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro t_a hta he_ta hz₂_ta
        let f := insert z₂ e
        have hz₂_not_e : z₂ ∉ e := (Finset.mem_sdiff.mp hz₂_sd).2
        have hf_c : f.card = 3 := by rw [Finset.card_insert_of_notMem hz₂_not_e, he_card]
        have hf_notVS : ¬ (f ⊆ V_S₀) := fun h => hw_notVS (h (by simp [f, e]))
        exact hAdjFaceStep v hta ht₂ hf_c hf_notVS (by simp [f, e])
          (Finset.insert_subset (Finset.mem_sdiff.mp hz₂_ta).1 he_ta)
          (Finset.insert_subset (Finset.mem_sdiff.mp hz₂_sd).1 he_t₂)
      · intro x y hstep _ ih t_a hta he_ta ha_ta
        rcases hstep with ⟨s_lk, hslk_mem, ha_slk, hc_slk⟩
        rcases List.mem_map.mp hslk_mem with ⟨t_m, htm_filt, rfl⟩
        have htm : t_m ∈ K₀.tets := (List.mem_filter.mp htm_filt).1
        have he_tm : e ⊆ tetFinset t_m := decide_eq_true_eq.mp (List.mem_filter.mp htm_filt).2
        let f := insert x e
        have ha_not_e : x ∉ e := (Finset.mem_sdiff.mp ha_ta).2
        have hf_c : f.card = 3 := by rw [Finset.card_insert_of_notMem ha_not_e, he_card]
        have hf_notVS : ¬ (f ⊆ V_S₀) := fun h => hw_notVS (h (by simp [f, e]))
        have h1 := hAdjFaceStep v hta htm hf_c hf_notVS (by simp [f, e])
          (Finset.insert_subset (Finset.mem_sdiff.mp ha_ta).1 he_ta)
          (Finset.insert_subset (Finset.mem_sdiff.mp ha_slk).1 he_tm)
        exact h1.trans (ih t_m htm he_tm hc_slk)
    exact hInd hwalk t₁ ht₁ he_t₁ hz₁_sd

  have hSharedReach : ∀ t ∈ K₀.tets, ∀ u ∈ V_S₀, ∀ v ∈ V_S₀, u ≠ v →
      u ∈ tetFinset t → v ∈ tetFinset t →
      ∃ τ ∈ S₀, ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ t_seed,
        ({u, v} : Finset (Fin K₀.n)) ⊆ dTriFinset τ ∧
        IsSeed τ sgn t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ u) t_seed t ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_seed t := by
    intro t ht u hu v hv huv hu_t hv_t
    let e : Finset (Fin K₀.n) := {u, v}
    have he_card : e.card = 2 := Finset.card_pair huv
    have he_t : e ⊆ tetFinset t := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxv
      · exact hu_t
      · rw [Finset.mem_singleton.mp hxv]; exact hv_t
    have he_simp : K₀.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t, ht, he_t⟩
    let GoodEdgeTet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Prop := fun t_cur =>
      ∃ τ ∈ S₀, ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ t_seed,
        e ⊆ dTriFinset τ ∧
        IsSeed τ sgn t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ u) t_seed t_cur ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_seed t_cur
    have hEdgeBridge : ∀ {t_A t_B} {x : Fin K₀.n},
        t_A ∈ K₀.tets → t_B ∈ K₀.tets →
        e ⊆ tetFinset t_A → e ⊆ tetFinset t_B →
        x ∈ tetFinset t_A \ e → x ∈ tetFinset t_B \ e →
        GoodEdgeTet t_A → GoodEdgeTet t_B := by
      intro t_A t_B x ht_A ht_B he_A he_B hx_A hx_B hGoodA
      have hx_not_e : x ∉ e := (Finset.mem_sdiff.mp hx_A).2
      let f : Finset (Fin K₀.n) := insert x e
      have hf_card : f.card = 3 := by rw [Finset.card_insert_of_notMem hx_not_e, he_card]
      have hf_A : f ⊆ tetFinset t_A := Finset.insert_subset (Finset.mem_sdiff.mp hx_A).1 he_A
      have hf_B : f ⊆ tetFinset t_B := Finset.insert_subset (Finset.mem_sdiff.mp hx_B).1 he_B
      by_cases hx_VS : x ∈ V_S₀
      · have hf_VS : f ⊆ V_S₀ := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hze
          · exact hx_VS
          · rcases Finset.mem_insert.mp hze with rfl | hzv
            · exact hu
            · rw [Finset.mem_singleton.mp hzv]; exact hv
        have hf_simp : K₀.isSimplexOf f := ⟨⟨u, by simp [f, e]⟩, t_B, ht_B, hf_B⟩
        obtain ⟨τ_new, hτ_new, hd_new⟩ := (hFull2 f hf_card hf_simp).mp hf_VS
        have hsub_new : dTriFinset τ_new ⊆ tetFinset t_B := hd_new ▸ hf_B
        have he_τnew : e ⊆ dTriFinset τ_new := hd_new ▸ Finset.subset_insert x e
        rcases hSeedDichot τ_new hτ_new t_B ht_B hsub_new with hs1 | hs2
        · exact ⟨τ_new, hτ_new, 1, Or.inl rfl, t_B, he_τnew, hs1, .refl, .refl⟩
        · exact ⟨τ_new, hτ_new, -1, Or.inr rfl, t_B, he_τnew, hs2, .refl, .refl⟩
      · have hf_notVS : ¬ (f ⊆ V_S₀) := fun h => hx_VS (h (by simp [f]))
        have hpu := hAdjFaceStep u ht_A ht_B hf_card hf_notVS (by simp [f, e]) hf_A hf_B
        have hpv := hAdjFaceStep v ht_A ht_B hf_card hf_notVS (by simp [f, e]) hf_A hf_B
        rcases hGoodA with ⟨τ, hτ, sgn, hsgn, t_s, he_τ, hseed, hwu, hwv⟩
        exact ⟨τ, hτ, sgn, hsgn, t_s, he_τ, hseed, hwu.trans hpu, hwv.trans hpv⟩
    obtain ⟨τ₀, hτ₀, he_τ₀⟩ := hFull1 u hu v hv huv he_simp
    obtain ⟨_, ⟨_, t₀, ht₀, hd₀_t₀⟩, _⟩ := hS0_simps τ₀ hτ₀
    have he_t₀ : e ⊆ tetFinset t₀ := he_τ₀.trans hd₀_t₀
    have hGood₀ : GoodEdgeTet t₀ := by
      rcases hSeedDichot τ₀ hτ₀ t₀ ht₀ hd₀_t₀ with hs1 | hs2
      · exact ⟨τ₀, hτ₀, 1, Or.inl rfl, t₀, he_τ₀, hs1, .refl, .refl⟩
      · exact ⟨τ₀, hτ₀, -1, Or.inr rfl, t₀, he_τ₀, hs2, .refl, .refl⟩
    let lkEdges := (K₀.tets.filter (fun t' => decide (e ⊆ tetFinset t'))).map
      (fun t' => tetFinset t' \ e)
    let lkVerts := Finset.univ.filter (fun z => ∃ s_lk ∈ lkEdges, z ∈ s_lk)
    have hlkConn : IsSimpleGraphConn lkVerts lkEdges := (hLoc.2.2.2.2.2.2.1 e he_card he_simp).1
    have hex_z : ∀ t' ∈ K₀.tets, e ⊆ tetFinset t' → ∃ z ∈ tetFinset t' \ e, z ∈ lkVerts := by
      intro t' ht' het'
      have hsd_c : (tetFinset t' \ e).card = 2 := by
        have hadd := Finset.card_sdiff_add_card_eq_card het'
        rw [he_card, hTetCard4 t' ht'] at hadd; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t' \ e).card)
      have hs_mem : tetFinset t' \ e ∈ lkEdges :=
        List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht', decide_eq_true het'⟩, rfl⟩
      exact ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ z, _, hs_mem, hz⟩⟩
    obtain ⟨z₀, hz₀_sd, hz₀_lk⟩ := hex_z t₀ ht₀ he_t₀
    obtain ⟨z_t, hzt_sd, hzt_lk⟩ := hex_z t ht he_t
    have hwalk := hlkConn.2 z₀ hz₀_lk z_t hzt_lk
    have hInd : ∀ {a : Fin K₀.n},
        Relation.ReflTransGen (fun x y => ∃ s_lk ∈ lkEdges, x ∈ s_lk ∧ y ∈ s_lk) a z_t →
        ∀ t_a ∈ K₀.tets, e ⊆ tetFinset t_a → a ∈ tetFinset t_a \ e →
          GoodEdgeTet t_a → GoodEdgeTet t := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro t_a hta he_ta hzt_ta hGa
        exact hEdgeBridge hta ht he_ta he_t hzt_ta hzt_sd hGa
      · intro x y hstep _ ih t_a hta he_ta ha_ta hGa
        rcases hstep with ⟨s_lk, hslk_mem, ha_slk, hc_slk⟩
        rcases List.mem_map.mp hslk_mem with ⟨t_m, htm_filt, rfl⟩
        have htm : t_m ∈ K₀.tets := (List.mem_filter.mp htm_filt).1
        have he_tm : e ⊆ tetFinset t_m := decide_eq_true_eq.mp (List.mem_filter.mp htm_filt).2
        exact ih t_m htm he_tm hc_slk (hEdgeBridge hta htm he_ta he_tm ha_ta ha_slk hGa)
    exact hInd hwalk t₀ ht₀ he_t₀ hz₀_sd hGood₀

  have hVertReach : ∀ v ∈ V_S₀, ∀ t ∈ K₀.tets, v ∈ tetFinset t →
      ∃ τ ∈ S₀, v ∈ dTriFinset τ ∧ ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ t_seed,
        IsSeed τ sgn t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_seed t := by
    intro v hv t ht hv_t
    let GoodVertTet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Prop := fun t_cur =>
      ∃ τ ∈ S₀, v ∈ dTriFinset τ ∧ ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ t_seed,
        IsSeed τ sgn t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₀ V_S₀ v) t_seed t_cur
    have hVertBridge : ∀ {t_A t_B} {y : Fin K₀.n},
        t_A ∈ K₀.tets → t_B ∈ K₀.tets →
        v ∈ tetFinset t_A → v ∈ tetFinset t_B →
        y ∈ tetFinset t_A \ {v} → y ∈ tetFinset t_B \ {v} →
        GoodVertTet t_A → GoodVertTet t_B := by
      intro t_A t_B y ht_A ht_B hv_A hv_B hy_A hy_B hGoodA
      have hyv_ne : v ≠ y := fun h => (Finset.mem_sdiff.mp hy_A).2 (by simp [h])
      have hy_in_A : y ∈ tetFinset t_A := (Finset.mem_sdiff.mp hy_A).1
      have hy_in_B : y ∈ tetFinset t_B := (Finset.mem_sdiff.mp hy_B).1
      by_cases hy_VS : y ∈ V_S₀
      · obtain ⟨τ_new, hτ_new, sgn_new, hsgn_new, t_s, hsub_vy, hseed, hpv, _⟩ :=
          hSharedReach t_B ht_B v hv y hy_VS hyv_ne hv_B hy_in_B
        exact ⟨τ_new, hτ_new, hsub_vy (by simp), sgn_new, hsgn_new, t_s, hseed, hpv⟩
      · let s_vy : Finset (Fin K₀.n) := {v, y}
        have hv_in_inter : v ∈ s_vy ∩ V_S₀ := Finset.mem_inter.mpr ⟨by simp [s_vy], hv⟩
        have hs_notVS : ¬ (s_vy ⊆ V_S₀) := fun h => hy_VS (h (by simp [s_vy]))
        have hs_A : s_vy ⊆ tetFinset t_A := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzy
          · exact hv_A
          · rw [Finset.mem_singleton.mp hzy]; exact hy_in_A
        have hs_B : s_vy ⊆ tetFinset t_B := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzy
          · exact hv_B
          · rw [Finset.mem_singleton.mp hzy]; exact hy_in_B
        have hpAB := hMixedConn s_vy v hv_in_inter hs_notVS t_A ht_A t_B ht_B hs_A hs_B
        rcases hGoodA with ⟨τ, hτ, hv_τ, sgn, hsgn, t_s, hseed, hpA⟩
        exact ⟨τ, hτ, hv_τ, sgn, hsgn, t_s, hseed, hpA.trans hpAB⟩
    obtain ⟨τ₀, hτ₀, hv_τ₀⟩ := hFull0 v hv
    obtain ⟨_, ⟨_, t₀, ht₀, hd₀_t₀⟩, _⟩ := hS0_simps τ₀ hτ₀
    have hv_t₀ : v ∈ tetFinset t₀ := hd₀_t₀ hv_τ₀
    have hGood₀ : GoodVertTet t₀ := by
      rcases hSeedDichot τ₀ hτ₀ t₀ ht₀ hd₀_t₀ with hs1 | hs2
      · exact ⟨τ₀, hτ₀, hv_τ₀, 1, Or.inl rfl, t₀, hs1, .refl⟩
      · exact ⟨τ₀, hτ₀, hv_τ₀, -1, Or.inr rfl, t₀, hs2, .refl⟩
    let lkTris := (K₀.tets.filter (fun t' => decide (v ∈ tetFinset t'))).map
      (fun t' => tetFinset t' \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ f_lk ∈ lkTris, u ∈ f_lk)
    have hlkConn : IsSimpleGraphConn lkVerts lkTris := (hLoc.2.2.2.2.2.2.2.1 v).1
    have hex_y : ∀ t' ∈ K₀.tets, v ∈ tetFinset t' → ∃ y ∈ tetFinset t' \ {v}, y ∈ lkVerts := by
      intro t' ht' hvt'
      have hsd_c : (tetFinset t' \ {v}).card = 3 := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hvt')
        rw [Finset.card_singleton, hTetCard4 t' ht'] at hadd; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t' \ {v}).card)
      have hf_mem : tetFinset t' \ {v} ∈ lkTris :=
        List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht', decide_eq_true hvt'⟩, rfl⟩
      exact ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ y, _, hf_mem, hy⟩⟩
    obtain ⟨y₀, hy₀_sd, hy₀_lk⟩ := hex_y t₀ ht₀ hv_t₀
    obtain ⟨y_t, hyt_sd, hyt_lk⟩ := hex_y t ht hv_t
    have hwalk := hlkConn.2 y₀ hy₀_lk y_t hyt_lk
    have hInd : ∀ {a : Fin K₀.n},
        Relation.ReflTransGen (fun x y => ∃ f_lk ∈ lkTris, x ∈ f_lk ∧ y ∈ f_lk) a y_t →
        ∀ t_a ∈ K₀.tets, v ∈ tetFinset t_a → a ∈ tetFinset t_a \ {v} →
          GoodVertTet t_a → GoodVertTet t := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro t_a hta hv_ta hyt_ta hGa
        exact hVertBridge hta ht hv_ta hv_t hyt_ta hyt_sd hGa
      · intro x y hstep _ ih t_a hta hv_ta ha_ta hGa
        rcases hstep with ⟨f_lk, hflk_mem, ha_flk, hc_flk⟩
        rcases List.mem_map.mp hflk_mem with ⟨t_m, htm_filt, rfl⟩
        have htm : t_m ∈ K₀.tets := (List.mem_filter.mp htm_filt).1
        have hv_tm : v ∈ tetFinset t_m := decide_eq_true_eq.mp (List.mem_filter.mp htm_filt).2
        exact ih t_m htm hv_tm hc_flk (hVertBridge hta htm hv_ta hv_tm ha_ta ha_flk hGa)
    exact hInd hwalk t₀ ht₀ hv_t₀ hy₀_sd hGood₀

  exact ⟨hTetCard4, hSeedExUniq, hSeedDichot, hCyclicDet, hSpokeCoh,
    hSharedReach, hVertReach, hMixedConn⟩

