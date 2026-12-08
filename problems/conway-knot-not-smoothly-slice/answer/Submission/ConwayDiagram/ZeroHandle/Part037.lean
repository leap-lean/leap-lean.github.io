import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part035
import Submission.ConwayDiagram.ZeroHandle.Part036

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbccp_uca_strict_dichotomy_and_plug_chords : SSBCCP3DPAEngineSpec →
    SSBCCPUcaCollarCupEngineSpec →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N : R3 → (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      IsSSBCValidPAHandle N m S_fam bic_fam u_N c_in c_out j_a E_N →
      SSBCCPPlugInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      SSBCCPBicollarEvalInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      ∃ Λ₁ : List (Fin N.n → ℝ),
        let S_orig : Fin m → Set (Fin N.n → ℝ) :=
          fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
        let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
        let X_rem := S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
        let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
        let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
        (∀ t ∈ N.tets, ∀ P ⊆ zhSimplexCarrier N.n (zhTetFinset t),
          Convex ℝ P →
          (∀ ℓ ∈ Λ₁, (∀ w ∈ P, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P, pecsLinEval ℓ w = 0) ∨
            (∀ w ∈ P, 0 < pecsLinEval ℓ w)) →
          ((∀ S₀ ∈ ({S_all, S_orig j_a, X_rem, E_hat '' ssbcMidWall, E_hat '' ssbcLidPos,
                E_hat '' ssbcLidNeg,
                B_all '' (S_all ×ˢ {(-2 : ℝ)}), B_all '' (S_all ×ˢ {(-1 : ℝ)}),
                B_all '' (S_all ×ˢ {(1 : ℝ)}), B_all '' (S_all ×ˢ {(2 : ℝ)}),
                B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) (-1)),
                B_all '' (S_all ×ˢ Set.Icc (-1 : ℝ) 0),
                B_all '' (S_all ×ˢ Set.Icc (0 : ℝ) 1),
                B_all '' (S_all ×ˢ Set.Icc (1 : ℝ) 2)} : Set (Set (Fin N.n → ℝ))),
              P ⊆ S₀ ∨ Disjoint P S₀) ∧
           (∀ j : Fin m, ∀ f ∈ (S_fam j).tris,
              P ⊆ pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) ∨
              Disjoint P (pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f))) ∧
           (∀ k : Fin 2, ∀ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
              let wallFace := {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}
              P ⊆ E_hat '' wallFace ∨ Disjoint P (E_hat '' wallFace)) ∧
           ((interior ((zhStdTetEmbed N.n t) ⁻¹' P)).Nonempty →
              Disjoint P (B_all '' (S_all ×ˢ ({-2, -1, 0, 1, 2} : Set ℝ))) ∧
              Disjoint P (S_orig j_a)))) ∧
        (∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
          (∃ t ∈ N.tets, ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
            Convex ℝ C ∧ E_hat x₁ ∈ C ∧ E_hat x₂ ∈ C ∧
            (∀ ℓ ∈ Λ₁, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w))) →
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂) :=
by
  classical
  intro _hEng hCup N B_in B_out m S_fam ι_fam bic_fam
    U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
    hStarN hSep _hHandle hPlug hBic
  let S_orig : Fin m → Set (Fin N.n → ℝ) :=
    fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
  let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
  let X_rem := S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
  let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
  let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
  let D_amb : Set (Fin N.n → ℝ) :=
    {w : Fin N.n → ℝ | (∀ i : Fin N.n, 0 ≤ w i) ∧ ∑ i : Fin N.n, w i = 1}
  let SameStrictSign : List (Fin N.n → ℝ) → (Fin N.n → ℝ) → (Fin N.n → ℝ) → Prop :=
    fun Λ w₁ w₂ =>
      ∀ ℓ ∈ Λ,
        (pecsLinEval ℓ w₁ < 0 ↔ pecsLinEval ℓ w₂ < 0) ∧
        (pecsLinEval ℓ w₁ = 0 ↔ pecsLinEval ℓ w₂ = 0) ∧
        (0 < pecsLinEval ℓ w₁ ↔ 0 < pecsLinEval ℓ w₂)
  let IsLambdaBool : List (Fin N.n → ℝ) → Set (Fin N.n → ℝ) → Prop :=
    fun Λ S => ∀ w₁ ∈ D_amb, ∀ w₂ ∈ D_amb, SameStrictSign Λ w₁ w₂ → (w₁ ∈ S ↔ w₂ ∈ S)

  
  have hBool_mono : ∀ {Λ' Λ : List (Fin N.n → ℝ)} {S : Set (Fin N.n → ℝ)},
      (∀ ℓ ∈ Λ', ℓ ∈ Λ) → IsLambdaBool Λ' S → IsLambdaBool Λ S :=
    fun hSub hS w₁ hw₁ w₂ hw₂ hSame => hS w₁ hw₁ w₂ hw₂ (fun ℓ hℓ => hSame ℓ (hSub ℓ hℓ))
  have hBool_union : ∀ {Λ : List (Fin N.n → ℝ)} {S₁ S₂ : Set (Fin N.n → ℝ)},
      IsLambdaBool Λ S₁ → IsLambdaBool Λ S₂ → IsLambdaBool Λ (S₁ ∪ S₂) := by
    intro Λ S₁ S₂ h₁ h₂ w₁ hw₁ w₂ hw₂ hSame
    exact or_congr (h₁ w₁ hw₁ w₂ hw₂ hSame) (h₂ w₁ hw₁ w₂ hw₂ hSame)
  have hBool_inter : ∀ {Λ : List (Fin N.n → ℝ)} {S₁ S₂ : Set (Fin N.n → ℝ)},
      IsLambdaBool Λ S₁ → IsLambdaBool Λ S₂ → IsLambdaBool Λ (S₁ ∩ S₂) := by
    intro Λ S₁ S₂ h₁ h₂ w₁ hw₁ w₂ hw₂ hSame
    exact and_congr (h₁ w₁ hw₁ w₂ hw₂ hSame) (h₂ w₁ hw₁ w₂ hw₂ hSame)
  have hBool_sdiff : ∀ {Λ : List (Fin N.n → ℝ)} {S₁ S₂ : Set (Fin N.n → ℝ)},
      IsLambdaBool Λ S₁ → IsLambdaBool Λ S₂ → IsLambdaBool Λ (S₁ \ S₂) := by
    intro Λ S₁ S₂ h₁ h₂ w₁ hw₁ w₂ hw₂ hSame
    exact and_congr (h₁ w₁ hw₁ w₂ hw₂ hSame) (not_congr (h₂ w₁ hw₁ w₂ hw₂ hSame))
  have hBool_biUnion_list : ∀ {α : Type} {Λ : List (Fin N.n → ℝ)}
      (L : List α) (F : α → Set (Fin N.n → ℝ)),
      (∀ a ∈ L, IsLambdaBool Λ (F a)) → IsLambdaBool Λ (⋃ a ∈ L, F a) := by
    intro α Λ L F hF w₁ hw₁ w₂ hw₂ hSame
    simp only [Set.mem_iUnion, exists_prop]
    exact exists_congr fun a => and_congr_right fun ha => hF a ha w₁ hw₁ w₂ hw₂ hSame
  have hBool_biUnion_finset : ∀ {α : Type} {Λ : List (Fin N.n → ℝ)}
      (S_idx : Finset α) (F : α → Set (Fin N.n → ℝ)),
      (∀ a ∈ S_idx, IsLambdaBool Λ (F a)) → IsLambdaBool Λ (⋃ a ∈ S_idx, F a) := by
    intro α Λ S_idx F hF w₁ hw₁ w₂ hw₂ hSame
    simp only [Set.mem_iUnion, exists_prop]
    exact exists_congr fun a => and_congr_right fun ha => hF a ha w₁ hw₁ w₂ hw₂ hSame
  have hBool_dich : ∀ {Λ : List (Fin N.n → ℝ)} {P S₀ : Set (Fin N.n → ℝ)},
      P ⊆ D_amb →
      (∀ ℓ ∈ Λ, (∀ w ∈ P, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P, pecsLinEval ℓ w = 0) ∨
        (∀ w ∈ P, 0 < pecsLinEval ℓ w)) →
      IsLambdaBool Λ S₀ →
      P ⊆ S₀ ∨ Disjoint P S₀ := by
    intro Λ P S₀ hPD hSignP hS₀
    have hSameP : ∀ w₁ ∈ P, ∀ w₂ ∈ P, SameStrictSign Λ w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂ ℓ hℓ
      rcases hSignP ℓ hℓ with hlt | heq | hgt
      · have h1 := hlt w₁ hw₁; have h2 := hlt w₂ hw₂
        exact ⟨⟨fun _ => h2, fun _ => h1⟩,
          ⟨fun e => absurd e (ne_of_lt h1), fun e => absurd e (ne_of_lt h2)⟩,
          ⟨fun g => absurd g (not_lt_of_gt h1), fun g => absurd g (not_lt_of_gt h2)⟩⟩
      · have h1 := heq w₁ hw₁; have h2 := heq w₂ hw₂
        rw [h1, h2]
        exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
      · have h1 := hgt w₁ hw₁; have h2 := hgt w₂ hw₂
        exact ⟨⟨fun l => absurd l (not_lt_of_gt h1), fun l => absurd l (not_lt_of_gt h2)⟩,
          ⟨fun e => absurd e (ne_of_gt h1), fun e => absurd e (ne_of_gt h2)⟩,
          ⟨fun _ => h2, fun _ => h1⟩⟩
    by_cases hNon : (P ∩ S₀).Nonempty
    · rcases hNon with ⟨w₀, hw₀P, hw₀S⟩
      exact Or.inl fun w hwP =>
        (hS₀ w (hPD hwP) w₀ (hPD hw₀P) (hSameP w hwP w₀ hw₀P)).mpr hw₀S
    · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hNon))

  
  have hAff_decomp : ∀ (A : R3 →ᵃ[ℝ] (Fin N.n → ℝ)) (x : R3),
      A x = A.linear x + A 0 := by
    intro A x
    have hx : x = x +ᵥ (0 : R3) := by simp [vadd_eq_add]
    conv_lhs => rw [hx]
    simpa [vadd_eq_add] using A.map_vadd (0 : R3) x
  have hLinEval_vec : ∀ (f : (Fin N.n → ℝ) →ₗ[ℝ] ℝ) (w : Fin N.n → ℝ),
      pecsLinEval (fun i => f (Pi.single i 1)) w = f w := by
    intro f w
    have hw_eq : w = ∑ i : Fin N.n, w i • Pi.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hw_eq, map_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]).symm
  have hLinEval_sub : ∀ (ℓ₁ ℓ₂ w : Fin N.n → ℝ),
      pecsLinEval (ℓ₁ - ℓ₂) w = pecsLinEval ℓ₁ w - pecsLinEval ℓ₂ w := by
    intro ℓ₁ ℓ₂ w
    dsimp [pecsLinEval]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => sub_mul (ℓ₁ i) (ℓ₂ i) (w i)
  let evalAff : ((Fin N.n → ℝ) × ℝ) → (Fin N.n → ℝ) → ℝ :=
    fun u w => pecsLinEval u.1 w + u.2
  let affToLin : ((Fin N.n → ℝ) × ℝ) → (Fin N.n → ℝ) :=
    fun u i => u.1 i + u.2
  have hAffEval_eq : ∀ (u : (Fin N.n → ℝ) × ℝ) (w : Fin N.n → ℝ),
      (∑ i : Fin N.n, w i = 1) → pecsLinEval (affToLin u) w = evalAff u w := by
    intro u w hsum
    calc pecsLinEval (affToLin u) w
        = ∑ i : Fin N.n, (u.1 i + u.2) * w i := rfl
      _ = ∑ i : Fin N.n, (u.1 i * w i + u.2 * w i) :=
            Finset.sum_congr rfl fun i _ => add_mul _ _ _
      _ = (∑ i : Fin N.n, u.1 i * w i) + ∑ i : Fin N.n, u.2 * w i :=
            Finset.sum_add_distrib
      _ = pecsLinEval u.1 w + u.2 * ∑ i : Fin N.n, w i := by rw [← Finset.mul_sum]; rfl
      _ = evalAff u w := by rw [hsum, mul_one]

  
  have hEngine : ∀ (X : Set R3) (E : R3 → (Fin N.n → ℝ)) (c_list : List ℝ),
      IsZHChartPAOn X E →
      Set.InjOn E X →
      ∃ Λ_E : List (Fin N.n → ℝ),
        IsLambdaBool Λ_E (E '' X) ∧
        (∀ k : Fin 3, ∀ c ∈ c_list,
          IsLambdaBool Λ_E (E '' {x ∈ X | x k < c}) ∧
          IsLambdaBool Λ_E (E '' {x ∈ X | x k ≤ c}) ∧
          IsLambdaBool Λ_E (E '' {x ∈ X | x k = c}) ∧
          IsLambdaBool Λ_E (E '' {x ∈ X | c ≤ x k}) ∧
          IsLambdaBool Λ_E (E '' {x ∈ X | c < x k})) ∧
        (∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (P : Set (Fin N.n → ℝ)),
          (zhTetFinset t).card = 4 →
          P ⊆ zhSimplexCarrier N.n (zhTetFinset t) →
          (∀ ℓ ∈ Λ_E, (∀ w ∈ P, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P, pecsLinEval ℓ w = 0) ∨
            (∀ w ∈ P, 0 < pecsLinEval ℓ w)) →
          (interior ((zhStdTetEmbed N.n t) ⁻¹' P)).Nonempty →
          ∀ k : Fin 3, ∀ c ∈ c_list, Disjoint P (E '' {x ∈ X | x k = c})) ∧
        (∀ x₁ ∈ X, ∀ x₂ ∈ X,
          (∃ C ⊆ {w : Fin N.n → ℝ | ∑ i : Fin N.n, w i = 1},
            E x₁ ∈ C ∧ E x₂ ∈ C ∧
            (∀ ℓ ∈ Λ_E, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w))) →
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            E ((1 - α) • x₁ + α • x₂) = (1 - α) • E x₁ + α • E x₂) := by
    intro X E c_list hPA hInj
    rcases hPA with ⟨_, cells, ⟨hIntCells, _, hX_eq⟩, hAff⟩
    have hSubX : ∀ s : {K // K ∈ cells}, polyCellSet s.1 ⊆ X :=
      fun s x hx => by rw [hX_eq]; exact ⟨s.1, s.2, hx⟩
    let A_of : {K // K ∈ cells} → (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) :=
      fun s => Classical.choose (hAff s.1 s.2)
    have hA_eq : ∀ s : {K // K ∈ cells}, Set.EqOn E (A_of s) (polyCellSet s.1) :=
      fun s => Classical.choose_spec (hAff s.1 s.2)
    have hKerBot : ∀ s : {K // K ∈ cells}, LinearMap.ker (A_of s).linear = ⊥ := by
      intro s
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      let v : R3 := x - y
      have hv_lin : (A_of s).linear v = 0 := by
        dsimp [v]; rw [map_sub, hxy, sub_self]
      by_contra hne
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      rcases hIntCells s.1 s.2 with ⟨z₀, hz₀⟩
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀) with ⟨ρ, hρ, hBall⟩
      let δ : ℝ := ρ / (2 * ‖v‖)
      have hδ_pos : 0 < δ := div_pos hρ (by linarith)
      have hz₀_mem : z₀ ∈ polyCellSet s.1 := hBall (Metric.mem_ball_self hρ)
      have hz₁_ball : z₀ + δ • v ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have hmul : δ * ‖v‖ = ρ / 2 := by dsimp [δ]; field_simp [ne_of_gt hv_pos]
        linarith
      have hz₁_mem : z₀ + δ • v ∈ polyCellSet s.1 := hBall hz₁_ball
      have hEz : E (z₀ + δ • v) = E z₀ := by
        rw [hA_eq s hz₁_mem, hA_eq s hz₀_mem, hAff_decomp (A_of s) (z₀ + δ • v),
          hAff_decomp (A_of s) z₀, map_add, map_smul, hv_lin, smul_zero, add_zero]
      have hz_eq : z₀ + δ • v = z₀ :=
        hInj (hSubX s hz₁_mem) (hSubX s hz₀_mem) hEz
      have hδv : δ • v = 0 := by
        calc δ • v = (z₀ + δ • v) - z₀ := (add_sub_cancel_left z₀ (δ • v)).symm
          _ = z₀ - z₀ := by rw [hz_eq]
          _ = 0 := sub_self z₀
      rcases smul_eq_zero.mp hδv with hδ0 | hv0
      · linarith
      · exact hv_ne hv0
    have hLeftEx : ∀ s : {K // K ∈ cells},
        ∃ g : (Fin N.n → ℝ) →ₗ[ℝ] R3, g.comp (A_of s).linear = LinearMap.id :=
      fun s => LinearMap.exists_leftInverse_of_injective (A_of s).linear (hKerBot s)
    let L_inv : {K // K ∈ cells} → ((Fin N.n → ℝ) →ₗ[ℝ] R3) :=
      fun s => Classical.choose (hLeftEx s)
    have hL_inv : ∀ (s : {K // K ∈ cells}) (v : R3), L_inv s ((A_of s).linear v) = v :=
      fun s v => LinearMap.congr_fun (Classical.choose_spec (hLeftEx s)) v
    let b_of : {K // K ∈ cells} → R3 := fun s => - L_inv s ((A_of s) 0)
    let A_inv : {K // K ∈ cells} → (Fin N.n → ℝ) → R3 := fun s w => L_inv s w + b_of s
    have hA_left : ∀ (s : {K // K ∈ cells}) (x : R3), A_inv s ((A_of s) x) = x := by
      intro s x
      dsimp [A_inv, b_of]
      rw [hAff_decomp (A_of s) x, map_add, hL_inv s x, add_neg_cancel_right]

    let coordR3 : Fin 3 → (R3 →ₗ[ℝ] ℝ) := fun k =>
      { toFun := fun x => x k
        map_add' := fun x y => by simp [PiLp.add_apply]
        map_smul' := fun r x => by simp [PiLp.smul_apply, smul_eq_mul] }
    let innerR3 : R3 → (R3 →ₗ[ℝ] ℝ) := fun q =>
      { toFun := fun x => inner ℝ q x
        map_add' := fun x y => inner_add_right q x y
        map_smul' := fun r x => by simp [inner_smul_right] }

    let u_pos : {K // K ∈ cells} → Fin N.n → ((Fin N.n → ℝ) × ℝ) := fun s i =>
      let f_i : (Fin N.n → ℝ) →ₗ[ℝ] ℝ :=
        (LinearMap.proj i).comp ((A_of s).linear.comp (L_inv s) - LinearMap.id)
      (fun j => f_i (Pi.single j 1), ((A_of s).linear (b_of s) + (A_of s) 0) i)
    let u_neg : {K // K ∈ cells} → Fin N.n → ((Fin N.n → ℝ) × ℝ) := fun s i =>
      (fun j => - (u_pos s i).1 j, - (u_pos s i).2)
    let u_cell : {K // K ∈ cells} → (R3 × ℝ) → ((Fin N.n → ℝ) × ℝ) := fun s p =>
      let f_p : (Fin N.n → ℝ) →ₗ[ℝ] ℝ := (innerR3 p.1).comp (L_inv s)
      (fun j => f_p (Pi.single j 1), inner ℝ p.1 (b_of s) - p.2)
    let I_of : {K // K ∈ cells} → List ((Fin N.n → ℝ) × ℝ) := fun s =>
      (List.finRange N.n).flatMap (fun i => [u_pos s i, u_neg s i]) ++ s.1.map (u_cell s)
    let u_coord : {K // K ∈ cells} → Fin 3 → ℝ → ((Fin N.n → ℝ) × ℝ) := fun s k c =>
      let f_k : (Fin N.n → ℝ) →ₗ[ℝ] ℝ := (coordR3 k).comp (L_inv s)
      (fun j => f_k (Pi.single j 1), (b_of s) k - c)

    have hEval_upos : ∀ (s : {K // K ∈ cells}) (i : Fin N.n) (w : Fin N.n → ℝ),
        evalAff (u_pos s i) w = ((A_of s) (A_inv s w)) i - w i := by
      intro s i w
      let f_i : (Fin N.n → ℝ) →ₗ[ℝ] ℝ :=
        (LinearMap.proj i).comp ((A_of s).linear.comp (L_inv s) - LinearMap.id)
      change pecsLinEval (fun j => f_i (Pi.single j 1)) w +
        ((A_of s).linear (b_of s) + (A_of s) 0) i = _
      rw [hLinEval_vec f_i w, hAff_decomp (A_of s) (A_inv s w)]
      dsimp [f_i, A_inv]
      rw [map_add]
      simp only [Pi.add_apply]
      ring
    have hEval_uneg : ∀ (s : {K // K ∈ cells}) (i : Fin N.n) (w : Fin N.n → ℝ),
        evalAff (u_neg s i) w = w i - ((A_of s) (A_inv s w)) i := by
      intro s i w
      have hneg : pecsLinEval (u_neg s i).1 w = - pecsLinEval (u_pos s i).1 w := by
        dsimp [pecsLinEval, u_neg]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => neg_mul _ _
      change pecsLinEval (u_neg s i).1 w + (- (u_pos s i).2) = _
      rw [hneg]
      linarith [hEval_upos s i w]
    have hEval_ucell : ∀ (s : {K // K ∈ cells}) (p : R3 × ℝ) (w : Fin N.n → ℝ),
        evalAff (u_cell s p) w = inner ℝ p.1 (A_inv s w) - p.2 := by
      intro s p w
      let f_p : (Fin N.n → ℝ) →ₗ[ℝ] ℝ := (innerR3 p.1).comp (L_inv s)
      change pecsLinEval (fun j => f_p (Pi.single j 1)) w + (inner ℝ p.1 (b_of s) - p.2) = _
      rw [hLinEval_vec f_p w]
      dsimp [f_p, innerR3, A_inv]
      rw [inner_add_right]
      ring
    have hEval_ucoord : ∀ (s : {K // K ∈ cells}) (k : Fin 3) (c : ℝ) (w : Fin N.n → ℝ),
        evalAff (u_coord s k c) w = (A_inv s w) k - c := by
      intro s k c w
      let f_k : (Fin N.n → ℝ) →ₗ[ℝ] ℝ := (coordR3 k).comp (L_inv s)
      change pecsLinEval (fun j => f_k (Pi.single j 1)) w + ((b_of s) k - c) = _
      rw [hLinEval_vec f_k w]
      change (L_inv s w) k + ((b_of s) k - c) = (L_inv s w + b_of s) k - c
      simp only [PiLp.add_apply]
      ring

    have hCellImg : ∀ (s : {K // K ∈ cells}) (Φ : R3 → Prop) (w : Fin N.n → ℝ),
        w ∈ E '' {x ∈ polyCellSet s.1 | Φ x} ↔
          (∀ u ∈ I_of s, evalAff u w ≤ 0) ∧ Φ (A_inv s w) := by
      intro s Φ w
      constructor
      · rintro ⟨x, ⟨hxCell, hxΦ⟩, rfl⟩
        have hEqA : E x = (A_of s) x := hA_eq s hxCell
        have hInv : A_inv s (E x) = x := by rw [hEqA, hA_left s x]
        refine ⟨?_, by rwa [hInv]⟩
        intro u hu
        rcases List.mem_append.mp hu with hPair | hHalf
        · rcases List.mem_flatMap.mp hPair with ⟨i, _, hiPair⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hiPair
          rcases hiPair with rfl | rfl
          · rw [hEval_upos, hInv, ← hEqA, sub_self]
          · rw [hEval_uneg, hInv, ← hEqA, sub_self]
        · rcases List.mem_map.mp hHalf with ⟨p, hp, rfl⟩
          rw [hEval_ucell, hInv]
          linarith [hxCell p hp]
      · rintro ⟨hAll, hΦ⟩
        have hRound : (A_of s) (A_inv s w) = w := by
          ext i
          have h1 : evalAff (u_pos s i) w ≤ 0 :=
            hAll _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩))
          have h2 : evalAff (u_neg s i) w ≤ 0 :=
            hAll _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩))
          rw [hEval_upos] at h1
          rw [hEval_uneg] at h2
          linarith
        have hInCell : A_inv s w ∈ polyCellSet s.1 := by
          intro p hp
          have hp0 : evalAff (u_cell s p) w ≤ 0 :=
            hAll _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
          rw [hEval_ucell] at hp0
          linarith
        exact ⟨A_inv s w, ⟨hInCell, hΦ⟩, (hA_eq s hInCell).trans hRound⟩

    have hXImg : ∀ (Φ : R3 → Prop) (w : Fin N.n → ℝ),
        w ∈ E '' {x ∈ X | Φ x} ↔
          ∃ s ∈ cells.attach, (∀ u ∈ I_of s, evalAff u w ≤ 0) ∧ Φ (A_inv s w) := by
      intro Φ w
      constructor
      · rintro ⟨x, ⟨hxX, hxΦ⟩, rfl⟩
        rw [hX_eq] at hxX
        rcases hxX with ⟨K, hK, hxK⟩
        let s : {K // K ∈ cells} := ⟨K, hK⟩
        have hm : E x ∈ E '' {y ∈ polyCellSet s.1 | Φ y} := ⟨x, ⟨hxK, hxΦ⟩, rfl⟩
        exact ⟨s, List.mem_attach cells s, (hCellImg s Φ (E x)).mp hm⟩
      · rintro ⟨s, _, hAll, hΦ⟩
        rcases (hCellImg s Φ w).mpr ⟨hAll, hΦ⟩ with ⟨x, ⟨hxK, hxΦ⟩, rfl⟩
        exact ⟨x, ⟨hSubX s hxK, hxΦ⟩, rfl⟩

    let baseAffs : List ((Fin N.n → ℝ) × ℝ) :=
      cells.attach.flatMap (fun s =>
        I_of s ++ (List.finRange 3).flatMap (fun k => c_list.map (fun c => u_coord s k c)))
    let baseLins : List (Fin N.n → ℝ) := baseAffs.map affToLin
    let diffLins : List (Fin N.n → ℝ) :=
      baseLins.flatMap (fun ℓ₁ => baseLins.map (fun ℓ₂ => ℓ₁ - ℓ₂))
    let Λ_E : List (Fin N.n → ℝ) := baseLins ++ diffLins

    have hMemBase_I : ∀ (s : {K // K ∈ cells}), ∀ u ∈ I_of s, u ∈ baseAffs := by
      intro s u hu
      exact List.mem_flatMap.mpr ⟨s, List.mem_attach cells s, List.mem_append_left _ hu⟩
    have hMemBase_coord : ∀ (s : {K // K ∈ cells}) (k : Fin 3), ∀ c ∈ c_list,
        u_coord s k c ∈ baseAffs := by
      intro s k c hc
      exact List.mem_flatMap.mpr ⟨s, List.mem_attach cells s,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
          List.mem_map.mpr ⟨c, hc, rfl⟩⟩)⟩
    have hMemΛ_base : ∀ u ∈ baseAffs, affToLin u ∈ Λ_E :=
      fun u hu => List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)

    have hAffSame : ∀ u ∈ baseAffs, ∀ w₁ ∈ D_amb, ∀ w₂ ∈ D_amb,
        SameStrictSign Λ_E w₁ w₂ →
        (evalAff u w₁ < 0 ↔ evalAff u w₂ < 0) ∧
        (evalAff u w₁ = 0 ↔ evalAff u w₂ = 0) ∧
        (0 < evalAff u w₁ ↔ 0 < evalAff u w₂) ∧
        (evalAff u w₁ ≤ 0 ↔ evalAff u w₂ ≤ 0) ∧
        (0 ≤ evalAff u w₁ ↔ 0 ≤ evalAff u w₂) := by
      intro u hu w₁ hw₁ w₂ hw₂ hSame
      have hℓ := hSame (affToLin u) (hMemΛ_base u hu)
      rw [hAffEval_eq u w₁ hw₁.2, hAffEval_eq u w₂ hw₂.2] at hℓ
      refine ⟨hℓ.1, hℓ.2.1, hℓ.2.2, ?_, ?_⟩
      · rw [le_iff_lt_or_eq, le_iff_lt_or_eq]; exact or_congr hℓ.1 hℓ.2.1
      · rw [le_iff_eq_or_lt, le_iff_eq_or_lt, eq_comm (a := (0 : ℝ)), eq_comm (a := (0 : ℝ))]
        exact or_congr hℓ.2.1 hℓ.2.2

    refine ⟨Λ_E, ?_, ?_, ?_, ?_⟩
    · 
      intro w₁ hw₁ w₂ hw₂ hSame
      have hEqX : E '' X = E '' {x ∈ X | True} := by simp
      rw [hEqX, hXImg (fun _ => True) w₁, hXImg (fun _ => True) w₂]
      exact exists_congr fun s => and_congr_right fun _ =>
        and_congr (forall_congr' fun u => imp_congr_right fun hu =>
          (hAffSame u (hMemBase_I s u hu) w₁ hw₁ w₂ hw₂ hSame).2.2.2.1) Iff.rfl
    · 
      intro k c hc
      have hCellBool : ∀ s : {K // K ∈ cells}, ∀ w₁ ∈ D_amb, ∀ w₂ ∈ D_amb,
          SameStrictSign Λ_E w₁ w₂ →
          ((∀ u ∈ I_of s, evalAff u w₁ ≤ 0) ↔ (∀ u ∈ I_of s, evalAff u w₂ ≤ 0)) :=
        fun s w₁ hw₁ w₂ hw₂ hSame =>
          forall_congr' fun u => imp_congr_right fun hu =>
            (hAffSame u (hMemBase_I s u hu) w₁ hw₁ w₂ hw₂ hSame).2.2.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro w₁ hw₁ w₂ hw₂ hSame
        rw [hXImg _ w₁, hXImg _ w₂]
        exact exists_congr fun s => and_congr_right fun _ =>
          and_congr (hCellBool s w₁ hw₁ w₂ hw₂ hSame) (by
            have hγ := (hAffSame _ (hMemBase_coord s k c hc) w₁ hw₁ w₂ hw₂ hSame).1
            rw [hEval_ucoord, hEval_ucoord] at hγ
            exact ⟨fun h => lt_of_sub_neg (hγ.mp (sub_neg.mpr h)),
                   fun h => lt_of_sub_neg (hγ.mpr (sub_neg.mpr h))⟩)
      · intro w₁ hw₁ w₂ hw₂ hSame
        rw [hXImg _ w₁, hXImg _ w₂]
        exact exists_congr fun s => and_congr_right fun _ =>
          and_congr (hCellBool s w₁ hw₁ w₂ hw₂ hSame) (by
            have hγ := (hAffSame _ (hMemBase_coord s k c hc) w₁ hw₁ w₂ hw₂ hSame).2.2.2.1
            rw [hEval_ucoord, hEval_ucoord] at hγ
            exact ⟨fun h => le_of_sub_nonpos (hγ.mp (sub_nonpos.mpr h)),
                   fun h => le_of_sub_nonpos (hγ.mpr (sub_nonpos.mpr h))⟩)
      · intro w₁ hw₁ w₂ hw₂ hSame
        rw [hXImg _ w₁, hXImg _ w₂]
        exact exists_congr fun s => and_congr_right fun _ =>
          and_congr (hCellBool s w₁ hw₁ w₂ hw₂ hSame) (by
            have hγ := (hAffSame _ (hMemBase_coord s k c hc) w₁ hw₁ w₂ hw₂ hSame).2.1
            rw [hEval_ucoord, hEval_ucoord] at hγ
            exact ⟨fun h => sub_eq_zero.mp (hγ.mp (sub_eq_zero.mpr h)),
                   fun h => sub_eq_zero.mp (hγ.mpr (sub_eq_zero.mpr h))⟩)
      · intro w₁ hw₁ w₂ hw₂ hSame
        rw [hXImg _ w₁, hXImg _ w₂]
        exact exists_congr fun s => and_congr_right fun _ =>
          and_congr (hCellBool s w₁ hw₁ w₂ hw₂ hSame) (by
            have hγ := (hAffSame _ (hMemBase_coord s k c hc) w₁ hw₁ w₂ hw₂ hSame).2.2.2.2
            rw [hEval_ucoord, hEval_ucoord] at hγ
            exact ⟨fun h => le_of_sub_nonneg (hγ.mp (sub_nonneg.mpr h)),
                   fun h => le_of_sub_nonneg (hγ.mpr (sub_nonneg.mpr h))⟩)
      · intro w₁ hw₁ w₂ hw₂ hSame
        rw [hXImg _ w₁, hXImg _ w₂]
        exact exists_congr fun s => and_congr_right fun _ =>
          and_congr (hCellBool s w₁ hw₁ w₂ hw₂ hSame) (by
            have hγ := (hAffSame _ (hMemBase_coord s k c hc) w₁ hw₁ w₂ hw₂ hSame).2.2.1
            rw [hEval_ucoord, hEval_ucoord] at hγ
            exact ⟨fun h => lt_of_sub_pos (hγ.mp (sub_pos.mpr h)),
                   fun h => lt_of_sub_pos (hγ.mpr (sub_pos.mpr h))⟩)
    · 
      intro t P hCard4 hP_sub hP_sign hInt k c hc
      rw [Set.disjoint_left]
      intro w₀ hw₀P hw₀Img
      rcases (hXImg (fun x => x k = c) w₀).mp hw₀Img with ⟨s, _, hI_w₀, hCoord_w₀⟩
      have hP_sum1 : ∀ w ∈ P, ∑ i : Fin N.n, w i = 1 :=
        fun w hw => (hP_sub hw).2.1
      have hP_in_I : ∀ u ∈ I_of s, ∀ w ∈ P, evalAff u w ≤ 0 := by
        intro u hu w hw
        have hℓ := hMemΛ_base u (hMemBase_I s u hu)
        rcases hP_sign (affToLin u) hℓ with hlt | heq | hgt
        · exact le_of_lt (by rw [← hAffEval_eq u w (hP_sum1 w hw)]; exact hlt w hw)
        · exact le_of_eq (by rw [← hAffEval_eq u w (hP_sum1 w hw)]; exact heq w hw)
        · exfalso
          have hw₀_pos := hgt w₀ hw₀P
          rw [hAffEval_eq u w₀ (hP_sum1 w₀ hw₀P)] at hw₀_pos
          linarith [hI_w₀ u hu]
      have hP_round : ∀ w ∈ P, (A_of s) (A_inv s w) = w := by
        intro w hw
        rcases (hCellImg s (fun _ => True) w).mpr ⟨fun u hu => hP_in_I u hu w hw, trivial⟩ with
          ⟨x, ⟨hxK, _⟩, rfl⟩
        have hEqA : E x = (A_of s) x := hA_eq s hxK
        rw [hEqA, hA_left s x]
      have hP_coord : ∀ w ∈ P, (A_inv s w) k = c := by
        intro w hw
        let u₀ := u_coord s k c
        have hu₀_w₀ : evalAff u₀ w₀ = 0 := by
          rw [hEval_ucoord, hCoord_w₀, sub_self]
        have hℓ := hMemΛ_base u₀ (hMemBase_coord s k c hc)
        rcases hP_sign (affToLin u₀) hℓ with hlt | heq | hgt
        · exfalso
          have h := hlt w₀ hw₀P
          rw [hAffEval_eq u₀ w₀ (hP_sum1 w₀ hw₀P), hu₀_w₀] at h
          exact lt_irrefl 0 h
        · have h := heq w hw
          rw [hAffEval_eq u₀ w (hP_sum1 w hw), hEval_ucoord] at h
          exact sub_eq_zero.mp h
        · exfalso
          have h := hgt w₀ hw₀P
          rw [hAffEval_eq u₀ w₀ (hP_sum1 w₀ hw₀P), hu₀_w₀] at h
          exact lt_irrefl 0 h

      
      have ht01 : t.1 ≠ t.2.1 := by
        intro h
        have hc4 : (zhTetFinset t).card ≤ 3 := by
          dsimp [zhTetFinset]; rw [h, Finset.insert_idem]
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        omega
      have ht02 : t.1 ≠ t.2.2.1 := by
        intro h
        have hc4 : (zhTetFinset t).card ≤ 3 := by
          dsimp [zhTetFinset]; rw [h, Finset.insert_comm t.2.2.1 t.2.1, Finset.insert_idem]
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        omega
      have ht03 : t.1 ≠ t.2.2.2 := by
        intro h
        have hc4 : (zhTetFinset t).card ≤ 3 := by
          have hEq : ({t.2.2.2, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)) =
              {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp
          dsimp [zhTetFinset]; rw [h, hEq]
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        omega
      have ht12 : t.2.1 ≠ t.2.2.1 := by
        intro h
        have hc4 : (zhTetFinset t).card ≤ 3 := by
          have hEq : ({t.1, t.2.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)) =
              {t.1, t.2.2.1, t.2.2.2} := by ext z; simp
          dsimp [zhTetFinset]; rw [h, hEq]
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        omega
      have ht13 : t.2.1 ≠ t.2.2.2 := by
        intro h
        have hc4 : (zhTetFinset t).card ≤ 3 := by
          have hEq : ({t.1, t.2.2.2, t.2.2.1, t.2.2.2} : Finset (Fin N.n)) =
              {t.1, t.2.2.1, t.2.2.2} := by ext z; simp
          dsimp [zhTetFinset]; rw [h, hEq]
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        omega
      have ht23 : t.2.2.1 ≠ t.2.2.2 := by
        intro h
        have hc4 : (zhTetFinset t).card ≤ 3 := by
          have hEq : ({t.1, t.2.1, t.2.2.2, t.2.2.2} : Finset (Fin N.n)) =
              {t.1, t.2.1, t.2.2.2} := by ext z; simp
          dsimp [zhTetFinset]; rw [h, hEq]
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        omega

      have hTet_inj : Function.Injective (zhStdTetEmbed N.n t) := by
        intro u₁ u₂ hEq
        have hc0 : ∀ u : R3, zhStdTetEmbed N.n t u t.2.1 = u 0 := by
          intro u
          simp [zhStdTetEmbed, zhTetBaryComb, ht01.symm, ht12, ht13]
        have hc1 : ∀ u : R3, zhStdTetEmbed N.n t u t.2.2.1 = u 1 := by
          intro u
          simp [zhStdTetEmbed, zhTetBaryComb, ht02.symm, ht12.symm, ht23]
        have hc2 : ∀ u : R3, zhStdTetEmbed N.n t u t.2.2.2 = u 2 := by
          intro u
          simp [zhStdTetEmbed, zhTetBaryComb, ht03.symm, ht13.symm, ht23.symm]
        ext j
        fin_cases j
        · change u₁ 0 = u₂ 0; rw [← hc0 u₁, ← hc0 u₂, hEq]
        · change u₁ 1 = u₂ 1; rw [← hc1 u₁, ← hc1 u₂, hEq]
        · change u₁ 2 = u₂ 2; rw [← hc2 u₁, ← hc2 u₂, hEq]

      let L_tet : R3 →ₗ[ℝ] (Fin N.n → ℝ) :=
        { toFun := fun u =>
            (-(u 0 + u 1 + u 2)) • Pi.single t.1 (1 : ℝ) +
            u 0 • Pi.single t.2.1 (1 : ℝ) +
            u 1 • Pi.single t.2.2.1 (1 : ℝ) +
            u 2 • Pi.single t.2.2.2 (1 : ℝ)
          map_add' := fun u v => by
            ext i; simp [PiLp.add_apply, Pi.add_apply, Pi.smul_apply]; ring
          map_smul' := fun r u => by
            ext i; simp [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
      have hTet_aff : ∀ u : R3,
          zhStdTetEmbed N.n t u = L_tet u + Pi.single t.1 (1 : ℝ) := by
        intro u
        ext i
        simp [zhStdTetEmbed, zhTetBaryComb, L_tet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring

      let T_lin : R3 →ₗ[ℝ] R3 := (L_inv s).comp L_tet
      let q₀ : R3 := L_inv s (Pi.single t.1 (1 : ℝ)) + b_of s
      have hComp_aff : ∀ u : R3, A_inv s (zhStdTetEmbed N.n t u) = T_lin u + q₀ := by
        intro u
        dsimp [A_inv, T_lin, q₀]
        rw [hTet_aff u, map_add, add_assoc]

      rcases hInt with ⟨u_star, hu_star⟩
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_star) with ⟨ρ, hρ, hBallP⟩
      have hu_star_P : zhStdTetEmbed N.n t u_star ∈ P := hBallP (Metric.mem_ball_self hρ)

      have hT_inj : Function.Injective T_lin := by
        intro x y hxy
        let v : R3 := x - y
        have hv_lin : T_lin v = 0 := by dsimp [v]; rw [map_sub, hxy, sub_self]
        by_contra hne
        have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let δ : ℝ := ρ / (2 * ‖v‖)
        have hδ_pos : 0 < δ := div_pos hρ (by linarith)
        have hu1_ball : u_star + δ • v ∈ Metric.ball u_star ρ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hmul : δ * ‖v‖ = ρ / 2 := by dsimp [δ]; field_simp [ne_of_gt hv_pos]
          linarith
        have hu1_P : zhStdTetEmbed N.n t (u_star + δ • v) ∈ P := hBallP hu1_ball
        have hAinv_eq :
            A_inv s (zhStdTetEmbed N.n t (u_star + δ • v)) =
            A_inv s (zhStdTetEmbed N.n t u_star) := by
          rw [hComp_aff, hComp_aff, map_add, map_smul, hv_lin, smul_zero, add_zero]
        have hEmb_eq :
            zhStdTetEmbed N.n t (u_star + δ • v) = zhStdTetEmbed N.n t u_star := by
          rw [← hP_round _ hu1_P, ← hP_round _ hu_star_P, hAinv_eq]
        have hu_eq : u_star + δ • v = u_star := hTet_inj hEmb_eq
        have hδv : δ • v = 0 := by
          calc δ • v = (u_star + δ • v) - u_star := (add_sub_cancel_left u_star (δ • v)).symm
            _ = u_star - u_star := by rw [hu_eq]
            _ = 0 := sub_self u_star
        rcases smul_eq_zero.mp hδv with hδ0 | hv0
        · linarith
        · exact hv_ne hv0

      let eT : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo T_lin hT_inj
      let e_k : R3 := WithLp.toLp 2 (Pi.single k (1 : ℝ))
      let v₀ : R3 := eT.symm e_k
      have hTv₀ : T_lin v₀ = e_k := eT.apply_symm_apply e_k
      have hv₀_ne : v₀ ≠ 0 := by
        intro hv0
        have h1 : (T_lin v₀) k = 0 := by rw [hv0, map_zero]; rfl
        have h2 : (T_lin v₀) k = 1 := by rw [hTv₀]; simp [e_k]
        linarith
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      let η : ℝ := ρ / (2 * ‖v₀‖)
      have hη_pos : 0 < η := div_pos hρ (by linarith)
      have hu_eta_ball : u_star + η • v₀ ∈ Metric.ball u_star ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hη_pos)]
        have hmul : η * ‖v₀‖ = ρ / 2 := by dsimp [η]; field_simp [ne_of_gt hv₀_pos]
        linarith
      have hu_eta_P : zhStdTetEmbed N.n t (u_star + η • v₀) ∈ P := hBallP hu_eta_ball
      have hc_star : (A_inv s (zhStdTetEmbed N.n t u_star)) k = c := hP_coord _ hu_star_P
      have hc_eta : (A_inv s (zhStdTetEmbed N.n t (u_star + η • v₀))) k = c := hP_coord _ hu_eta_P
      rw [hComp_aff] at hc_star hc_eta
      rw [map_add, map_smul, hTv₀] at hc_eta
      have hek_apply : e_k k = 1 := by simp [e_k]
      have hlin_k : (T_lin u_star + η • e_k + q₀) k = (T_lin u_star + q₀) k + η := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hek_apply, mul_one]
        ring
      rw [hlin_k, hc_star] at hc_eta
      linarith

    · 
      rintro x₁ hx₁ x₂ hx₂ ⟨C, hC_sum, hx₁C, hx₂C, hSignC⟩ α ⟨hα0, hα1⟩
      have hEx1 : ∃ K ∈ cells, x₁ ∈ polyCellSet K := by rwa [hX_eq] at hx₁
      have hEx2 : ∃ K ∈ cells, x₂ ∈ polyCellSet K := by rwa [hX_eq] at hx₂
      rcases hEx1 with ⟨K₁, hK₁, hx₁K₁⟩
      rcases hEx2 with ⟨K₂, hK₂, hx₂K₂⟩
      let s₁ : {K // K ∈ cells} := ⟨K₁, hK₁⟩
      let s₂ : {K // K ∈ cells} := ⟨K₂, hK₂⟩
      have hI1_x1 : ∀ u ∈ I_of s₁, evalAff u (E x₁) ≤ 0 :=
        ((hCellImg s₁ (fun _ => True) (E x₁)).mp ⟨x₁, ⟨hx₁K₁, trivial⟩, rfl⟩).1
      have hI2_x2 : ∀ u ∈ I_of s₂, evalAff u (E x₂) ≤ 0 :=
        ((hCellImg s₂ (fun _ => True) (E x₂)).mp ⟨x₂, ⟨hx₂K₂, trivial⟩, rfl⟩).1
      have hSingleCell :
          (∀ u ∈ I_of s₂, evalAff u (E x₁) ≤ 0) ∨ (∀ u ∈ I_of s₁, evalAff u (E x₂) ≤ 0) := by
        by_contra hNotOr
        push Not at hNotOr
        rcases hNotOr with ⟨⟨u₂, hu₂, hu₂_pos⟩, ⟨u₁, hu₁, hu₁_pos⟩⟩
        let ℓ₁ := affToLin u₁
        let ℓ₂ := affToLin u₂
        have hℓ₁_base : ℓ₁ ∈ baseLins := List.mem_map.mpr ⟨u₁, hMemBase_I s₁ u₁ hu₁, rfl⟩
        have hℓ₂_base : ℓ₂ ∈ baseLins := List.mem_map.mpr ⟨u₂, hMemBase_I s₂ u₂ hu₂, rfl⟩
        have hℓ_diff : ℓ₁ - ℓ₂ ∈ Λ_E :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨ℓ₁, hℓ₁_base,
            List.mem_map.mpr ⟨ℓ₂, hℓ₂_base, rfl⟩⟩)
        have hv1 : pecsLinEval (ℓ₁ - ℓ₂) (E x₁) < 0 := by
          rw [hLinEval_sub, hAffEval_eq u₁ (E x₁) (hC_sum hx₁C),
            hAffEval_eq u₂ (E x₁) (hC_sum hx₁C)]
          linarith [hI1_x1 u₁ hu₁]
        have hv2 : 0 < pecsLinEval (ℓ₁ - ℓ₂) (E x₂) := by
          rw [hLinEval_sub, hAffEval_eq u₁ (E x₂) (hC_sum hx₂C),
            hAffEval_eq u₂ (E x₂) (hC_sum hx₂C)]
          linarith [hI2_x2 u₂ hu₂]
        rcases hSignC (ℓ₁ - ℓ₂) hℓ_diff with hle | hge
        · linarith [hle (E x₂) hx₂C]
        · linarith [hge (E x₁) hx₁C]
      have hCommon : ∃ s : {K // K ∈ cells}, x₁ ∈ polyCellSet s.1 ∧ x₂ ∈ polyCellSet s.1 := by
        rcases hSingleCell with h1_in_2 | h2_in_1
        · rcases (hCellImg s₂ (fun _ => True) (E x₁)).mpr ⟨h1_in_2, trivial⟩ with
            ⟨x₁', ⟨hx₁'K₂, _⟩, hEx₁'⟩
          have hx_eq : x₁' = x₁ := hInj (hSubX s₂ hx₁'K₂) hx₁ hEx₁'
          exact ⟨s₂, hx_eq ▸ hx₁'K₂, hx₂K₂⟩
        · rcases (hCellImg s₁ (fun _ => True) (E x₂)).mpr ⟨h2_in_1, trivial⟩ with
            ⟨x₂', ⟨hx₂'K₁, _⟩, hEx₂'⟩
          have hx_eq : x₂' = x₂ := hInj (hSubX s₁ hx₂'K₁) hx₂ hEx₂'
          exact ⟨s₁, hx₁K₁, hx_eq ▸ hx₂'K₁⟩
      rcases hCommon with ⟨s, hx₁s, hx₂s⟩
      have hSeg_in : (1 - α) • x₁ + α • x₂ ∈ polyCellSet s.1 := by
        intro p hp
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have h1 := hx₁s p hp
        have h2 := hx₂s p hp
        have h1α : 0 ≤ 1 - α := by linarith
        nlinarith
      rw [hA_eq s hSeg_in, hA_eq s hx₁s, hA_eq s hx₂s,
        hAff_decomp (A_of s) ((1 - α) • x₁ + α • x₂),
        hAff_decomp (A_of s) x₁, hAff_decomp (A_of s) x₂,
        map_add, map_smul, map_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

  
  have hSurfAll := hSep.2.2.2.2.2.2.2.2.2.1
  have hPush_eval_hit : ∀ {k_n : ℕ} {ι : Fin k_n → Fin N.n} (hι : Function.Injective ι)
      (u : Fin k_n → ℝ) (k : Fin k_n), pbtcPushLinear ι u (ι k) = u k := by
    intro k_n ι hι u k
    dsimp [pbtcPushLinear]
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : ι k ≠ ι k' := fun h => hk' (hι h).symm
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hPush_eval_miss : ∀ {k_n : ℕ} {ι : Fin k_n → Fin N.n}
      (u : Fin k_n → ℝ) (i : Fin N.n),
      (∀ k : Fin k_n, ι k ≠ i) → pbtcPushLinear ι u i = 0 := by
    intro k_n ι u i hmiss
    dsimp [pbtcPushLinear]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : i ≠ ι k := (hmiss k).symm
    simp [hne]
  have hPush_sum : ∀ {k_n : ℕ} (ι : Fin k_n → Fin N.n) (u : Fin k_n → ℝ),
      ∑ i : Fin N.n, pbtcPushLinear ι u i = ∑ k : Fin k_n, u k := by
    intro k_n ι u
    dsimp [pbtcPushLinear]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    have h1 : (∑ i : Fin N.n, (Pi.single (ι k) (1 : ℝ) : Fin N.n → ℝ) i) = 1 := by
      rw [Finset.sum_eq_single (ι k)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, mul_one]

  have hTriPush : ∀ j : Fin m, ∀ f ∈ (S_fam j).tris,
      pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) =
        zhSimplexCarrier N.n ((pbtcTriFinset f).image (ι_fam j)) := by
    intro j f _hf
    have hι : Function.Injective (ι_fam j) := (hSurfAll j).2.2.1
    ext w
    constructor
    · rintro ⟨u, ⟨hu0, hu1, hu_supp⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp [pbtcPushLinear]
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun k _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        refine mul_nonneg (hu0 k) ?_
        by_cases h : i = ι_fam j k <;> simp [h]
      · rw [hPush_sum, hu1]
      · intro i hi_not
        dsimp [pbtcPushLinear]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases h : i = ι_fam j k
        · have hk_not : k ∉ pbtcTriFinset f :=
            fun hk => hi_not (h ▸ Finset.mem_image_of_mem (ι_fam j) hk)
          rw [hu_supp k hk_not, zero_mul]
        · simp [h]
    · rintro ⟨hw0, hw1, hw_supp⟩
      let u : Fin (S_fam j).n → ℝ := fun k => w (ι_fam j k)
      have hPush_u : pbtcPushLinear (ι_fam j) u = w := by
        ext i
        by_cases hex : ∃ k : Fin (S_fam j).n, ι_fam j k = i
        · rcases hex with ⟨k, rfl⟩
          exact hPush_eval_hit hι u k
        · push Not at hex
          have hi_not : i ∉ (pbtcTriFinset f).image (ι_fam j) := by
            intro hi_mem
            rcases Finset.mem_image.mp hi_mem with ⟨k, _, hk_eq⟩
            exact hex k hk_eq
          rw [hPush_eval_miss u i hex, hw_supp i hi_not]
      refine ⟨u, ⟨fun k => hw0 (ι_fam j k), ?_, ?_⟩, hPush_u⟩
      · rw [← hPush_sum (ι_fam j) u, hPush_u, hw1]
      · intro k hk_not
        refine hw_supp (ι_fam j k) ?_
        intro h_in
        rcases Finset.mem_image.mp h_in with ⟨k', hk', hEq⟩
        exact hk_not (hι hEq ▸ hk')

  have hTriDist : ∀ j : Fin m, ∀ f ∈ (S_fam j).tris,
      f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2 := by
    intro j f hf
    have hCard3 : (pbtcTriFinset f).card = 3 := (hSurfAll j).1.2.2.1 f hf
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hc : (pbtcTriFinset f).card ≤ 2 := by
        dsimp [pbtcTriFinset]; rw [h, Finset.insert_idem]
        exact le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    · intro h
      have hc : (pbtcTriFinset f).card ≤ 2 := by
        have hEq : ({f.2.2, f.2.1, f.2.2} : Finset (Fin (S_fam j).n)) = {f.2.1, f.2.2} := by
          ext z; simp
        dsimp [pbtcTriFinset]; rw [h, hEq]
        exact le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    · intro h
      have hc : (pbtcTriFinset f).card ≤ 2 := by
        have hEq : ({f.1, f.2.2, f.2.2} : Finset (Fin (S_fam j).n)) = {f.1, f.2.2} := by
          ext z; simp
        dsimp [pbtcTriFinset]; rw [h, hEq]
        exact le_trans (Finset.card_insert_le _ _) (by simp)
      omega

  have hStdTri_mem : ∀ (j : Fin m) (f : Fin (S_fam j).n × Fin (S_fam j).n × Fin (S_fam j).n),
      f ∈ (S_fam j).tris →
      ∀ x : R3, 0 ≤ x 0 → 0 ≤ x 1 → x 0 + x 1 ≤ 1 →
        pecsStdTriEmbed (S_fam j).n f x ∈ zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) := by
    intro j f hf x hx0 hx1 hx01
    rcases hTriDist j f hf with ⟨h01, h02, h12⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      unfold pecsStdTriEmbed
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h10 : 0 ≤ 1 - x 0 - x 1 := by linarith
      refine add_nonneg (add_nonneg (mul_nonneg h10 ?_) (mul_nonneg hx0 ?_)) (mul_nonneg hx1 ?_)
      · by_cases h : i = f.1 <;> simp [h]
      · by_cases h : i = f.2.1 <;> simp [h]
      · by_cases h : i = f.2.2 <;> simp [h]
    · have h1 : ∀ v : Fin (S_fam j).n,
          (∑ i : Fin (S_fam j).n, (Pi.single v (1 : ℝ) : Fin (S_fam j).n → ℝ) i) = 1 := by
        intro v
        rw [Finset.sum_eq_single v]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ v) h
      unfold pecsStdTriEmbed
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1, mul_one]
      ring
    · intro i hi_not
      have hi1 : i ≠ f.1 := fun h => hi_not (by simp [pbtcTriFinset, h])
      have hi2 : i ≠ f.2.1 := fun h => hi_not (by simp [pbtcTriFinset, h])
      have hi3 : i ≠ f.2.2 := fun h => hi_not (by simp [pbtcTriFinset, h])
      simp [pecsStdTriEmbed, hi1, hi2, hi3]

  have hPrismInj : ∀ j : Fin m, ∀ f ∈ (S_fam j).tris,
      Set.InjOn (fun x : R3 => bic_fam j (pecsStdTriEmbed (S_fam j).n f x, x 2))
        (pecsStdTriPrism3 (-2) 2) := by
    intro j f hf x₁ hx₁ x₂ hx₂ hEq
    rcases hTriDist j f hf with ⟨h01, h02, h12⟩
    have hMem : ∀ x ∈ pecsStdTriPrism3 (-2) 2,
        (pecsStdTriEmbed (S_fam j).n f x, x 2) ∈
          (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 := by
      rintro x ⟨h0, h1, h01_le, h2a, h2b⟩
      exact ⟨⟨f, hf, hStdTri_mem j f hf x h0 h1 h01_le⟩, ⟨h2a, h2b⟩⟩
    have hPairEq := (hSurfAll j).2.2.2.2.2.1 (hMem x₁ hx₁) (hMem x₂ hx₂) hEq
    have huEq : pecsStdTriEmbed (S_fam j).n f x₁ = pecsStdTriEmbed (S_fam j).n f x₂ :=
      congrArg Prod.fst hPairEq
    have hzEq : x₁ 2 = x₂ 2 := congrArg Prod.snd hPairEq
    have hc0 : ∀ x : R3, pecsStdTriEmbed (S_fam j).n f x f.2.1 = x 0 := by
      intro x; simp [pecsStdTriEmbed, h01.symm, h12]
    have hc1 : ∀ x : R3, pecsStdTriEmbed (S_fam j).n f x f.2.2 = x 1 := by
      intro x; simp [pecsStdTriEmbed, h02.symm, h12.symm]
    ext k
    fin_cases k
    · change x₁ 0 = x₂ 0; rw [← hc0 x₁, ← hc0 x₂, huEq]
    · change x₁ 1 = x₂ 1; rw [← hc1 x₁, ← hc1 x₂, huEq]
    · exact hzEq

  have hPrismBand : ∀ j : Fin m, ∀ I : Set ℝ, I ⊆ Set.Icc (-2 : ℝ) 2 →
      bic_fam j '' ((S_fam j).carrier ×ˢ {s : ℝ | 8 * s ∈ I}) =
        ⋃ f ∈ (S_fam j).tris,
          (fun x : R3 => bic_fam j (pecsStdTriEmbed (S_fam j).n f x, x 2)) ''
            {x ∈ pecsStdTriPrism3 (-2) 2 | 8 * x 2 ∈ I} := by
    intro j I hI
    ext w
    simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨u, s⟩, ⟨⟨f, hf, hu0, hu1, hu_supp⟩, hsI⟩, rfl⟩
      rcases hTriDist j f hf with ⟨h01, h02, h12⟩
      rcases hI hsI with ⟨hI_lo, hI_hi⟩
      have hu_sum3 : u f.1 + u f.2.1 + u f.2.2 = 1 := by
        have hSub : ∑ i : Fin (S_fam j).n, u i = ∑ i ∈ pbtcTriFinset f, u i :=
          (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu_supp i hi)).symm
        rw [hu1] at hSub
        dsimp [pbtcTriFinset] at hSub
        have hnot1 : f.1 ∉ ({f.2.1, f.2.2} : Finset (Fin (S_fam j).n)) := by simp [h01, h02]
        have hnot2 : f.2.1 ∉ ({f.2.2} : Finset (Fin (S_fam j).n)) := by simp [h12]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton] at hSub
        linarith
      let x : R3 := BraidClosure.mkR3 (u f.2.1) (u f.2.2) s
      have hx0 : x 0 = u f.2.1 := by simp [x, BraidClosure.mkR3]
      have hx1 : x 1 = u f.2.2 := by simp [x, BraidClosure.mkR3]
      have hx2 : x 2 = s := by simp [x, BraidClosure.mkR3]
      have hxPrism : x ∈ pecsStdTriPrism3 (-2) 2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hx0]; exact hu0 f.2.1
        · rw [hx1]; exact hu0 f.2.2
        · rw [hx0, hx1]; linarith [hu0 f.1]
        · rw [hx2]; linarith
        · rw [hx2]; linarith
      have hEmb_eq : pecsStdTriEmbed (S_fam j).n f x = u := by
        ext i
        unfold pecsStdTriEmbed
        rw [hx0, hx1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi1 : i = f.1
        · subst hi1; simp [h01, h02]; linarith
        · by_cases hi2 : i = f.2.1
          · subst hi2; simp [hi1, h12]
          · by_cases hi3 : i = f.2.2
            · subst hi3; simp [hi1, hi2]
            · have hi_not : i ∉ pbtcTriFinset f := by simp [pbtcTriFinset, hi1, hi2, hi3]
              simp only [Pi.single_apply, hi1, hi2, hi3, ↓reduceIte, mul_zero, add_zero]
              exact (hu_supp i hi_not).symm
      refine ⟨f, hf, x, ⟨hxPrism, by rwa [hx2]⟩, ?_⟩
      rw [hEmb_eq, hx2]
    · rintro ⟨f, hf, x, ⟨⟨hx0, hx1, hx01, _, _⟩, hxI⟩, rfl⟩
      exact ⟨(pecsStdTriEmbed (S_fam j).n f x, x 2),
        ⟨⟨f, hf, hStdTri_mem j f hf x hx0 hx1 hx01⟩, hxI⟩, rfl⟩

  
  have hCupFwd : ∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      ssbccpCupPlusFwd x τ ∈ ssbcPlugBox := hCup.2.2.2.2.2.2.2.2.2.2.2.1
  have hPlugWallConv : ∀ w ∈ S_orig j_a ∩ E_hat '' ssbcPlugBox,
      ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ E_hat x = w :=
    hPlug.2.2.2.2.2.2.2.1
  have hPlugRimCollar : ∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 →
      ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc (1 : ℝ) 2,
        let q_rim := BraidClosure.mkR3 q.1 q.2 z
        let xy := ssbccpISym2D r q
        let u := (ssbccpBicInvPair S_fam bic_fam j_a (E_N q_rim)).1
        u ∈ (S_fam j_a).carrier ∧
          E_hat (BraidClosure.mkR3 xy.1 xy.2 z) = bic_fam j_a (u, 3 - 2 * r) :=
    hPlug.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBicCupPlus : ∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      B_all (E_hat x, τ) = E_hat (ssbccpCupPlusFwd x τ) :=
    hBic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBicCupMinus : ∀ x ∈ ssbccpCupMinusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      B_all (E_hat x, τ) = E_hat (reflectZ (ssbccpCupPlusFwd (reflectZ x) τ)) :=
    hBic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBicPlugIff : ∀ y ∈ ssbcPlugBox, ∀ I : Set ℝ, I ⊆ Set.Icc (-2 : ℝ) 2 →
      (E_hat y ∈ B_all '' (S_all ×ˢ I) ↔ ssbcTauPlug y ∈ I) :=
    hBic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBicExt : ∀ j : Fin m, ∀ u ∈ (S_fam j).carrier, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      (j ≠ j_a ∨ pbtcPushLinear (ι_fam j) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4}) →
      B_all (pbtcPushLinear (ι_fam j) u, τ) = bic_fam j (u, τ / 8) := by
    intro j u hu τ hτ hCond
    exact (hBic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j u hu τ hτ hCond).1

  have hEta_bound : ∀ y : ℝ, |y| ≤ 3 / 2 → |ssbccpEtaSym (3 / 2) y| ≤ 1 := by
    intro y hy
    rcases abs_le.mp hy with ⟨hlo, hhi⟩
    dsimp [ssbccpEtaSym]
    split_ifs with h0
    · rw [abs_le]
      exact ⟨le_trans (by linarith) (le_max_left _ _), max_le (by linarith) (by linarith)⟩
    · rw [abs_le]
      exact ⟨le_min (by linarith) (by linarith), le_trans (min_le_left _ _) (by linarith)⟩

  have hYSym_bound : ∀ r u : ℝ, r ∈ Set.Icc (1 : ℝ) 2 → |u| ≤ 1 → |ssbccpYSym r u| ≤ 2 := by
    rintro r u ⟨hr1, hr2⟩ hu
    rcases abs_le.mp hu with ⟨hlo, hhi⟩
    dsimp [ssbccpYSym]
    split_ifs with h0
    · rw [abs_le]
      exact ⟨le_min (by linarith) (by linarith), le_trans (min_le_left _ _) (by linarith)⟩
    · rw [abs_le]
      exact ⟨le_trans (by linarith) (le_max_left _ _), max_le (by linarith) (by linarith)⟩

  have hBAllBand : ∀ I : Set ℝ, I ⊆ Set.Icc (-2 : ℝ) 2 →
      B_all '' (S_all ×ˢ I) =
        E_hat '' {y ∈ ssbcPlugBox | ssbcTauPlug y ∈ I} ∪
        (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {s : ℝ | 8 * s ∈ I}) \ E_hat '' ssbcPlugBox) ∪
        ⋃ j ∈ Finset.univ.erase j_a,
          bic_fam j '' ((S_fam j).carrier ×ˢ {s : ℝ | 8 * s ∈ I}) := by
    intro I hI
    ext w
    constructor
    · intro hwLHS
      by_cases hwPlug : w ∈ E_hat '' ssbcPlugBox
      · rcases hwPlug with ⟨y, hyBox, rfl⟩
        exact Or.inl (Or.inl ⟨y, ⟨hyBox, (hBicPlugIff y hyBox I hI).mp hwLHS⟩, rfl⟩)
      · rcases hwLHS with ⟨⟨p, τ⟩, ⟨hpS, hτI⟩, rfl⟩
        have hτIcc : τ ∈ Set.Icc (-2 : ℝ) 2 := hI hτI
        have hpNotPlus : p ∉ E_hat '' ssbccpCupPlusSet := by
          rintro ⟨x, hxCup, rfl⟩
          apply hwPlug
          rw [hBicCupPlus x hxCup τ hτIcc]
          exact ⟨ssbccpCupPlusFwd x τ, hCupFwd x hxCup τ hτIcc, rfl⟩
        have hpNotMinus : p ∉ E_hat '' ssbccpCupMinusSet := by
          rintro ⟨x, hxCup, rfl⟩
          apply hwPlug
          have hrxCup : reflectZ x ∈ ssbccpCupPlusSet := by
            have hr0 : (reflectZ x) 0 = x 0 := by simp [reflectZ]
            have hr1 : (reflectZ x) 1 = x 1 := by simp [reflectZ]
            have hr2 : (reflectZ x) 2 = -(x 2) := by simp [reflectZ]
            rcases hxCup with ⟨hxMax, hxZ⟩ | ⟨hxMax, hxLo, hxHi⟩
            · exact Or.inl ⟨by rwa [hr0, hr1], by rw [hr2]; linarith⟩
            · exact Or.inr ⟨by rwa [hr0, hr1], by rw [hr2]; linarith, by rw [hr2]; linarith⟩
          have hFwdBox : ssbccpCupPlusFwd (reflectZ x) τ ∈ ssbcPlugBox :=
            hCupFwd (reflectZ x) hrxCup τ hτIcc
          have hReflBox : reflectZ (ssbccpCupPlusFwd (reflectZ x) τ) ∈ ssbcPlugBox := by
            set y := ssbccpCupPlusFwd (reflectZ x) τ
            have hy0 : (reflectZ y) 0 = y 0 := by simp [reflectZ]
            have hy1 : (reflectZ y) 1 = y 1 := by simp [reflectZ]
            have hy2 : (reflectZ y) 2 = -(y 2) := by simp [reflectZ]
            exact ⟨by rw [hy0, hy1]; exact hFwdBox.1, by rw [hy2, abs_neg]; exact hFwdBox.2⟩
          rw [hBicCupMinus x hxCup τ hτIcc]
          exact ⟨reflectZ (ssbccpCupPlusFwd (reflectZ x) τ), hReflBox, rfl⟩
        rcases hpS with ((hpRem | hpLidPos) | hpLidNeg) | hpInact
        · 
          rcases hpRem with ⟨⟨u, huCarr, rfl⟩, hpNotMid⟩
          have hpNotPlug : pbtcPushLinear (ι_fam j_a) u ∉ E_hat '' ssbcPlugBox := by
            intro hpInPlug
            rcases hPlugWallConv _ ⟨⟨u, huCarr, rfl⟩, hpInPlug⟩ with ⟨x, hxBox, hxMax, hxEq⟩
            have hxNotMid : ¬ (|x 2| < 1 / 2) :=
              fun hlt => hpNotMid ⟨x, ⟨hxBox, hlt⟩, hxEq⟩
            have hxGe : 1 / 2 ≤ |x 2| := not_lt.mp hxNotMid
            rcases abs_le.mp hxBox.2 with ⟨hxZ_lo, hxZ_hi⟩
            rcases le_abs.mp hxGe with hxPos | hxNeg
            · exact hpNotPlus ⟨x, Or.inr ⟨hxMax, hxPos, hxZ_hi⟩, hxEq⟩
            · exact hpNotMinus ⟨x, Or.inr ⟨hxMax, hxZ_lo, by linarith⟩, hxEq⟩
          have hpNot34 : pbtcPushLinear (ι_fam j_a) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} :=
            fun ⟨x, ⟨hxBox, _⟩, hxEq⟩ => hpNotPlug ⟨x, hxBox, hxEq⟩
          have hEval := hBicExt j_a u huCarr τ hτIcc (Or.inr hpNot34)
          have h8τ : 8 * (τ / 8) = τ := by ring
          refine Or.inl (Or.inr ⟨?_, hwPlug⟩)
          exact ⟨(u, τ / 8), ⟨huCarr, show 8 * (τ / 8) ∈ I by rwa [h8τ]⟩, hEval.symm⟩
        · exfalso
          rcases hpLidPos with ⟨x, hxLid, rfl⟩
          exact hpNotPlus ⟨x, Or.inl hxLid, rfl⟩
        · exfalso
          rcases hpLidNeg with ⟨x, hxLid, rfl⟩
          exact hpNotMinus ⟨x, Or.inl hxLid, rfl⟩
        · rcases Set.mem_iUnion₂.mp hpInact with ⟨j, hjErase, ⟨u, huCarr, rfl⟩⟩
          have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hjErase).1
          have hEval := hBicExt j u huCarr τ hτIcc (Or.inl hj_ne)
          have h8τ : 8 * (τ / 8) = τ := by ring
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hjErase,
            ⟨(u, τ / 8), ⟨huCarr, show 8 * (τ / 8) ∈ I by rwa [h8τ]⟩, hEval.symm⟩⟩)
    · rintro ((hwPlug | ⟨⟨⟨u, s⟩, ⟨huCarr, hsI⟩, rfl⟩, hwNotPlug⟩) | hwInact)
      · rcases hwPlug with ⟨y, ⟨hyBox, hyTau⟩, rfl⟩
        exact (hBicPlugIff y hyBox I hI).mpr hyTau
      · 
        let τ : ℝ := 8 * s
        have hτI : τ ∈ I := hsI
        have hτIcc : τ ∈ Set.Icc (-2 : ℝ) 2 := hI hτI
        have hpNotPlug : pbtcPushLinear (ι_fam j_a) u ∉ E_hat '' ssbcPlugBox := by
          intro hpInPlug
          apply hwNotPlug
          rcases hPlugWallConv _ ⟨⟨u, huCarr, rfl⟩, hpInPlug⟩ with ⟨x₀, hx₀Box, hx₀Max, hx₀Eq⟩
          let q := ssbccpRhoSym2D (x₀ 0) (x₀ 1)
          let z := x₀ 2
          have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx₀Box.2
          have hx₀_0_le : |x₀ 0| ≤ 3 / 2 := by linarith [le_max_left (|x₀ 0|) (|x₀ 1|)]
          have hx₀_1_le : |x₀ 1| ≤ 3 / 2 := by linarith [le_max_right (|x₀ 0|) (|x₀ 1|)]
          have hqMax : max (|q.1|) (|q.2|) = 1 := by
            dsimp [q, ssbccpRhoSym2D]
            rw [hx₀Max]
            split_ifs
            · simp [max_eq_left (hEta_bound (x₀ 1) hx₀_1_le)]
            · simp [max_eq_right (hEta_bound (x₀ 0) hx₀_0_le)]
            · simp [max_eq_left (hEta_bound (x₀ 1) hx₀_1_le)]
            · simp [max_eq_right (hEta_bound (x₀ 0) hx₀_0_le)]
          let u' := (ssbccpBicInvPair S_fam bic_fam j_a (E_N (BraidClosure.mkR3 q.1 q.2 z))).1
          have hu'Carr : u' ∈ (S_fam j_a).carrier :=
            (hPlugRimCollar q hqMax z hzIcc (3 / 2) ⟨by norm_num, by norm_num⟩).1
          have hEhat_x₀ : E_hat x₀ = bic_fam j_a (u', 0) := by
            dsimp [E_hat, ssbccpEHat]
            rw [hx₀Max, if_neg (by norm_num : ¬ ((3 / 2 : ℝ) ≤ 1))]
            have h32 : (3 : ℝ) - 2 * (3 / 2) = 0 := by norm_num
            change bic_fam j_a (u', 3 - 2 * (3 / 2)) = bic_fam j_a (u', 0)
            rw [h32]
          have hBic_u0 : bic_fam j_a (u, 0) = pbtcPushLinear (ι_fam j_a) u :=
            (hSurfAll j_a).2.2.2.2.2.2.2.1 u huCarr
          have hu'_eq_u : u' = u := by
            have hEq0 : bic_fam j_a (u', 0) = bic_fam j_a (u, 0) := by
              rw [← hEhat_x₀, hx₀Eq, hBic_u0]
            have hPair0 : (u', (0 : ℝ)) = (u, (0 : ℝ)) :=
              @(hSurfAll j_a).2.2.2.2.2.1 (u', 0) ⟨hu'Carr, by norm_num, by norm_num⟩
                (u, 0) ⟨huCarr, by norm_num, by norm_num⟩ hEq0
            exact congrArg Prod.fst hPair0
          let r' : ℝ := (3 - s) / 2
          have hr'Icc : r' ∈ Set.Icc (1 : ℝ) 2 := by
            dsimp [r', τ] at hτIcc ⊢
            exact ⟨by linarith [hτIcc.2], by linarith [hτIcc.1]⟩
          let xy := ssbccpISym2D r' q
          have hRim_r' := (hPlugRimCollar q hqMax z hzIcc r' hr'Icc).2
          have h32r' : 3 - 2 * r' = s := by dsimp [r']; ring
          have hEhat_y' : E_hat (BraidClosure.mkR3 xy.1 xy.2 z) = bic_fam j_a (u, s) := by
            change E_hat (BraidClosure.mkR3 xy.1 xy.2 z) = bic_fam j_a (u', 3 - 2 * r') at hRim_r'
            rwa [hu'_eq_u, h32r'] at hRim_r'
          have hy'Box : BraidClosure.mkR3 xy.1 xy.2 z ∈ ssbcPlugBox := by
            have hy0 : (BraidClosure.mkR3 xy.1 xy.2 z) 0 = xy.1 := by simp [BraidClosure.mkR3]
            have hy1 : (BraidClosure.mkR3 xy.1 xy.2 z) 1 = xy.2 := by simp [BraidClosure.mkR3]
            have hy2 : (BraidClosure.mkR3 xy.1 xy.2 z) 2 = z := by simp [BraidClosure.mkR3]
            refine ⟨?_, by rw [hy2]; exact hx₀Box.2⟩
            rw [hy0, hy1]
            have hq1_le : |q.1| ≤ 1 := by linarith [le_max_left (|q.1|) (|q.2|)]
            have hq2_le : |q.2| ≤ 1 := by linarith [le_max_right (|q.1|) (|q.2|)]
            have hr'_abs : |r'| ≤ 2 := abs_le.mpr ⟨by linarith [hr'Icc.1], hr'Icc.2⟩
            have hr'_neg : |-r'| ≤ 2 := by rwa [abs_neg]
            dsimp [xy, ssbccpISym2D]
            split_ifs
            · exact max_le hr'_abs (hYSym_bound r' q.2 hr'Icc hq2_le)
            · exact max_le (hYSym_bound r' q.1 hr'Icc hq1_le) hr'_abs
            · exact max_le hr'_neg (hYSym_bound r' q.2 hr'Icc hq2_le)
            · exact max_le (hYSym_bound r' q.1 hr'Icc hq1_le) hr'_neg
          exact ⟨BraidClosure.mkR3 xy.1 xy.2 z, hy'Box, hEhat_y'⟩
        have hpInS : pbtcPushLinear (ι_fam j_a) u ∈ S_all :=
          Or.inl (Or.inl (Or.inl ⟨⟨u, huCarr, rfl⟩,
            fun ⟨x, ⟨hxBox, _⟩, hxEq⟩ => hpNotPlug ⟨x, hxBox, hxEq⟩⟩))
        have hpNot34 : pbtcPushLinear (ι_fam j_a) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} :=
          fun ⟨x, ⟨hxBox, _⟩, hxEq⟩ => hpNotPlug ⟨x, hxBox, hxEq⟩
        have hEval := hBicExt j_a u huCarr τ hτIcc (Or.inr hpNot34)
        have hτ8 : τ / 8 = s := by dsimp [τ]; ring
        rw [hτ8] at hEval
        exact ⟨(pbtcPushLinear (ι_fam j_a) u, τ), ⟨hpInS, hτI⟩, hEval⟩
      · rcases Set.mem_iUnion₂.mp hwInact with ⟨j, hjErase, ⟨⟨u, s⟩, ⟨huCarr, hsI⟩, rfl⟩⟩
        have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hjErase).1
        let τ : ℝ := 8 * s
        have hτI : τ ∈ I := hsI
        have hτIcc : τ ∈ Set.Icc (-2 : ℝ) 2 := hI hτI
        have hpInS : pbtcPushLinear (ι_fam j) u ∈ S_all :=
          Or.inr (Set.mem_iUnion₂.mpr ⟨j, hjErase, ⟨u, huCarr, rfl⟩⟩)
        have hEval := hBicExt j u huCarr τ hτIcc (Or.inl hj_ne)
        have hτ8 : τ / 8 = s := by dsimp [τ]; ring
        rw [hτ8] at hEval
        exact ⟨(pbtcPushLinear (ι_fam j) u, τ), ⟨hpInS, hτI⟩, hEval⟩

  
  let Λ_coords : List (Fin N.n → ℝ) :=
    (List.finRange N.n).map (fun i => Pi.single i (1 : ℝ))
  let c_plug : List ℝ :=
    [-(1 / 2 : ℝ), 1 / 2, -(3 / 2), 3 / 2,
     -(3 / 8), 3 / 8, -(7 / 16), 7 / 16, -(9 / 16), 9 / 16, -(5 / 8), 5 / 8,
     -(11 / 8), 11 / 8, -(23 / 16), 23 / 16, -(25 / 16), 25 / 16, -(13 / 8), 13 / 8]
  let c_prism : List ℝ := [-(1 / 4 : ℝ), -(1 / 8), 0, 1 / 8, 1 / 4]

  obtain ⟨Λ_plug, hPlugBoolX, hPlugBoolCoord, hPlugIntDisj, hPlugChord⟩ :=
    hEngine ssbcPlugBox E_hat c_plug hPlug.1 hPlug.2.1

  let ψ_pf : (j : Fin m) → (Fin (S_fam j).n × Fin (S_fam j).n × Fin (S_fam j).n) →
      R3 → (Fin N.n → ℝ) :=
    fun j f x => bic_fam j (pecsStdTriEmbed (S_fam j).n f x, x 2)
  have hPrismEx : ∀ (j : Fin m) (s : {f // f ∈ (S_fam j).tris}),
      ∃ Λ_pf : List (Fin N.n → ℝ),
        IsLambdaBool Λ_pf (ψ_pf j s.1 '' pecsStdTriPrism3 (-2) 2) ∧
        (∀ k : Fin 3, ∀ c ∈ c_prism,
          IsLambdaBool Λ_pf (ψ_pf j s.1 '' {x ∈ pecsStdTriPrism3 (-2) 2 | x k < c}) ∧
          IsLambdaBool Λ_pf (ψ_pf j s.1 '' {x ∈ pecsStdTriPrism3 (-2) 2 | x k ≤ c}) ∧
          IsLambdaBool Λ_pf (ψ_pf j s.1 '' {x ∈ pecsStdTriPrism3 (-2) 2 | x k = c}) ∧
          IsLambdaBool Λ_pf (ψ_pf j s.1 '' {x ∈ pecsStdTriPrism3 (-2) 2 | c ≤ x k}) ∧
          IsLambdaBool Λ_pf (ψ_pf j s.1 '' {x ∈ pecsStdTriPrism3 (-2) 2 | c < x k})) ∧
        (∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (P : Set (Fin N.n → ℝ)),
          (zhTetFinset t).card = 4 →
          P ⊆ zhSimplexCarrier N.n (zhTetFinset t) →
          (∀ ℓ ∈ Λ_pf, (∀ w ∈ P, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P, pecsLinEval ℓ w = 0) ∨
            (∀ w ∈ P, 0 < pecsLinEval ℓ w)) →
          (interior ((zhStdTetEmbed N.n t) ⁻¹' P)).Nonempty →
          ∀ k : Fin 3, ∀ c ∈ c_prism,
            Disjoint P (ψ_pf j s.1 '' {x ∈ pecsStdTriPrism3 (-2) 2 | x k = c})) ∧
        (∀ x₁ ∈ pecsStdTriPrism3 (-2) 2, ∀ x₂ ∈ pecsStdTriPrism3 (-2) 2,
          (∃ C ⊆ {w : Fin N.n → ℝ | ∑ i : Fin N.n, w i = 1},
            ψ_pf j s.1 x₁ ∈ C ∧ ψ_pf j s.1 x₂ ∈ C ∧
            (∀ ℓ ∈ Λ_pf, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w))) →
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            ψ_pf j s.1 ((1 - α) • x₁ + α • x₂) =
              (1 - α) • ψ_pf j s.1 x₁ + α • ψ_pf j s.1 x₂) :=
    fun j s => hEngine (pecsStdTriPrism3 (-2) 2) (ψ_pf j s.1) c_prism
      ((hSurfAll j).2.2.2.2.2.2.2.2.2.2.1 s.1 s.2) (hPrismInj j s.1 s.2)

  let Λ_pf_of : (j : Fin m) → {f // f ∈ (S_fam j).tris} → List (Fin N.n → ℝ) :=
    fun j s => Classical.choose (hPrismEx j s)
  have hΛ_pf_spec := fun j s => Classical.choose_spec (hPrismEx j s)
  let Λ_prisms : List (Fin N.n → ℝ) :=
    (List.finRange m).flatMap (fun j => (S_fam j).tris.attach.flatMap (fun s => Λ_pf_of j s))
  let Λ₁ : List (Fin N.n → ℝ) := Λ_coords ++ Λ_plug ++ Λ_prisms

  have hSub_coords : ∀ ℓ ∈ Λ_coords, ℓ ∈ Λ₁ :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have hSub_plug : ∀ ℓ ∈ Λ_plug, ℓ ∈ Λ₁ :=
    fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  have hSub_pf : ∀ (j : Fin m) (s : {f // f ∈ (S_fam j).tris}),
      ∀ ℓ ∈ Λ_pf_of j s, ℓ ∈ Λ₁ := fun j s _ h =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_flatMap.mpr ⟨s, List.mem_attach _ s, h⟩⟩)

  
  have hSimplexBool : ∀ F : Finset (Fin N.n), IsLambdaBool Λ₁ (zhSimplexCarrier N.n F) := by
    intro F w₁ hw₁ w₂ hw₂ hSame
    have hSingleEval : ∀ (i : Fin N.n) (w : Fin N.n → ℝ),
        pecsLinEval (Pi.single i (1 : ℝ)) w = w i := by
      intro i w
      dsimp [pecsLinEval]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hZeroIff : ∀ i : Fin N.n, w₁ i = 0 ↔ w₂ i = 0 := by
      intro i
      have hMem : (Pi.single i (1 : ℝ) : Fin N.n → ℝ) ∈ Λ₁ :=
        hSub_coords _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      have h0 := (hSame _ hMem).2.1
      rwa [hSingleEval i w₁, hSingleEval i w₂] at h0
    dsimp [zhSimplexCarrier]
    exact ⟨fun ⟨_, _, hsupp⟩ => ⟨hw₂.1, hw₂.2, fun i hi => (hZeroIff i).mp (hsupp i hi)⟩,
           fun ⟨_, _, hsupp⟩ => ⟨hw₁.1, hw₁.2, fun i hi => (hZeroIff i).mpr (hsupp i hi)⟩⟩

  have hTriBool : ∀ j : Fin m, ∀ f ∈ (S_fam j).tris,
      IsLambdaBool Λ₁ (pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) :=
    fun j f hf => by rw [hTriPush j f hf]; exact hSimplexBool _

  have hOrigBool : ∀ j : Fin m, IsLambdaBool Λ₁ (S_orig j) := by
    intro j
    have hEq : S_orig j =
        ⋃ f ∈ (S_fam j).tris,
          pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) := by
      ext w
      simp only [S_orig, PBTCCombSurf2.carrier, Set.mem_image, Set.mem_ofPred_eq,
        Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨u, ⟨f, hf, hu⟩, hw⟩ => ⟨f, hf, u, hu, hw⟩,
             fun ⟨f, hf, u, hu, hw⟩ => ⟨u, ⟨f, hf, hu⟩, hw⟩⟩
    rw [hEq]
    exact hBool_biUnion_list (S_fam j).tris _ (fun f hf => hTriBool j f hf)

  
  let IsPlugBool : (R3 → Prop) → Prop :=
    fun Φ => IsLambdaBool Λ₁ (E_hat '' {x ∈ ssbcPlugBox | Φ x})
  have hPlug_congr : ∀ {Φ₁ Φ₂ : R3 → Prop},
      (∀ x ∈ ssbcPlugBox, Φ₁ x ↔ Φ₂ x) → IsPlugBool Φ₁ → IsPlugBool Φ₂ := by
    intro Φ₁ Φ₂ hEqv h₁
    have hSetEq : {x ∈ ssbcPlugBox | Φ₂ x} = {x ∈ ssbcPlugBox | Φ₁ x} := by
      ext x; exact and_congr_right fun hx => (hEqv x hx).symm
    dsimp [IsPlugBool] at h₁ ⊢
    rwa [hSetEq]
  have hPlug_and : ∀ {Φ₁ Φ₂ : R3 → Prop},
      IsPlugBool Φ₁ → IsPlugBool Φ₂ → IsPlugBool (fun x => Φ₁ x ∧ Φ₂ x) := by
    intro Φ₁ Φ₂ h₁ h₂
    have hSetEq : E_hat '' {x ∈ ssbcPlugBox | Φ₁ x ∧ Φ₂ x} =
        E_hat '' {x ∈ ssbcPlugBox | Φ₁ x} ∩ E_hat '' {x ∈ ssbcPlugBox | Φ₂ x} := by
      have hInter : {x ∈ ssbcPlugBox | Φ₁ x ∧ Φ₂ x} =
          {x ∈ ssbcPlugBox | Φ₁ x} ∩ {x ∈ ssbcPlugBox | Φ₂ x} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
      rw [hInter]
      exact hPlug.2.1.image_inter (fun _ h => h.1) (fun _ h => h.1)
    dsimp [IsPlugBool]
    rw [hSetEq]
    exact hBool_inter h₁ h₂
  have hPlug_or : ∀ {Φ₁ Φ₂ : R3 → Prop},
      IsPlugBool Φ₁ → IsPlugBool Φ₂ → IsPlugBool (fun x => Φ₁ x ∨ Φ₂ x) := by
    intro Φ₁ Φ₂ h₁ h₂
    have hSetEq : E_hat '' {x ∈ ssbcPlugBox | Φ₁ x ∨ Φ₂ x} =
        E_hat '' {x ∈ ssbcPlugBox | Φ₁ x} ∪ E_hat '' {x ∈ ssbcPlugBox | Φ₂ x} := by
      have hUn : {x ∈ ssbcPlugBox | Φ₁ x ∨ Φ₂ x} =
          {x ∈ ssbcPlugBox | Φ₁ x} ∪ {x ∈ ssbcPlugBox | Φ₂ x} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
      rw [hUn, Set.image_union]
    dsimp [IsPlugBool]
    rw [hSetEq]
    exact hBool_union h₁ h₂

  have hPlug_lt : ∀ (k : Fin 3), ∀ c ∈ c_plug, IsPlugBool (fun x => x k < c) :=
    fun k c hc => hBool_mono hSub_plug (hPlugBoolCoord k c hc).1
  have hPlug_le : ∀ (k : Fin 3), ∀ c ∈ c_plug, IsPlugBool (fun x => x k ≤ c) :=
    fun k c hc => hBool_mono hSub_plug (hPlugBoolCoord k c hc).2.1
  have hPlug_eq : ∀ (k : Fin 3), ∀ c ∈ c_plug, IsPlugBool (fun x => x k = c) :=
    fun k c hc => hBool_mono hSub_plug (hPlugBoolCoord k c hc).2.2.1
  have hPlug_ge : ∀ (k : Fin 3), ∀ c ∈ c_plug, IsPlugBool (fun x => c ≤ x k) :=
    fun k c hc => hBool_mono hSub_plug (hPlugBoolCoord k c hc).2.2.2.1
  have hPlug_gt : ∀ (k : Fin 3), ∀ c ∈ c_plug, IsPlugBool (fun x => c < x k) :=
    fun k c hc => hBool_mono hSub_plug (hPlugBoolCoord k c hc).2.2.2.2

  have hMem_cplug_s : ∀ s ∈ ({-2, -1, 0, 1, 2} : Set ℝ),
      (1 / 2 + s / 16) ∈ c_plug ∧ (-(1 / 2 + s / 16)) ∈ c_plug ∧
      (3 / 2 - s / 16) ∈ c_plug ∧ (-(3 / 2 - s / 16)) ∈ c_plug := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp [c_plug]; norm_num)
  have hMem_cprism_s : ∀ s ∈ ({-2, -1, 0, 1, 2} : Set ℝ), (s / 8) ∈ c_prism := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp [c_prism]; norm_num)

  have hc_p12 : (1 / 2 : ℝ) ∈ c_plug := by dsimp [c_plug]; norm_num
  have hc_m12 : (-(1 / 2 : ℝ)) ∈ c_plug := by dsimp [c_plug]; norm_num
  have hc_p32 : (3 / 2 : ℝ) ∈ c_plug := by dsimp [c_plug]; norm_num
  have hc_m32 : (-(3 / 2 : ℝ)) ∈ c_plug := by dsimp [c_plug]; norm_num

  have hPlugBoxBool : IsLambdaBool Λ₁ (E_hat '' ssbcPlugBox) :=
    hBool_mono hSub_plug hPlugBoolX

  have hOpenZBool : IsLambdaBool Λ₁ (E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}) := by
    refine hPlug_congr (fun x _ => ?_) (hPlug_and (hPlug_lt 2 _ hc_p12) (hPlug_gt 2 _ hc_m12))
    rw [abs_lt]; tauto

  have hXremBool : IsLambdaBool Λ₁ X_rem :=
    hBool_sdiff (hOrigBool j_a) hOpenZBool

  have hMaxLe32Bool : IsPlugBool (fun x => max (|x 0|) (|x 1|) ≤ 3 / 2) := by
    refine hPlug_congr (fun x _ => ?_)
      (hPlug_and (hPlug_and (hPlug_le 0 _ hc_p32) (hPlug_ge 0 _ hc_m32))
                 (hPlug_and (hPlug_le 1 _ hc_p32) (hPlug_ge 1 _ hc_m32)))
    rw [max_le_iff, abs_le, abs_le]; tauto

  have hMaxEq32Bool : IsPlugBool (fun x => max (|x 0|) (|x 1|) = 3 / 2) := by
    refine hPlug_congr (fun x _ => ?_)
      (hPlug_and hMaxLe32Bool
        (hPlug_or (hPlug_or (hPlug_eq 0 _ hc_p32) (hPlug_eq 0 _ hc_m32))
                  (hPlug_or (hPlug_eq 1 _ hc_p32) (hPlug_eq 1 _ hc_m32))))
    constructor
    · rintro ⟨hMaxLe, hEq4⟩
      refine le_antisymm hMaxLe ?_
      rcases hEq4 with (h | h) | (h | h)
      · exact le_trans (by rw [h]; norm_num) (le_max_left _ _)
      · exact le_trans (by rw [h]; norm_num) (le_max_left _ _)
      · exact le_trans (by rw [h]; norm_num) (le_max_right _ _)
      · exact le_trans (by rw [h]; norm_num) (le_max_right _ _)
    · intro hEq
      have hLe : max (|x 0|) (|x 1|) ≤ 3 / 2 := le_of_eq hEq
      have hGe : 3 / 2 ≤ max (|x 0|) (|x 1|) := ge_of_eq hEq
      have h0Le : |x 0| ≤ 3 / 2 := le_trans (le_max_left _ _) hLe
      have h1Le : |x 1| ≤ 3 / 2 := le_trans (le_max_right _ _) hLe
      rcases abs_le.mp h0Le with ⟨h0a, h0b⟩
      rcases abs_le.mp h1Le with ⟨h1a, h1b⟩
      refine ⟨hLe, ?_⟩
      rcases le_max_iff.mp hGe with h0 | h1
      · rcases le_abs.mp h0 with h | h
        · exact Or.inl (Or.inl (by linarith))
        · exact Or.inl (Or.inr (by linarith))
      · rcases le_abs.mp h1 with h | h
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))

  have hMidWallBool : IsLambdaBool Λ₁ (E_hat '' ssbcMidWall) := by
    have hEq : ssbcMidWall = {x ∈ ssbcPlugBox | max (|x 0|) (|x 1|) = 3 / 2 ∧ |x 2| ≤ 1 / 2} := by
      ext x; constructor
      · rintro ⟨hm, hz⟩; exact ⟨⟨by linarith, by linarith⟩, hm, hz⟩
      · rintro ⟨_, hm, hz⟩; exact ⟨hm, hz⟩
    rw [hEq]
    refine hPlug_congr (fun x _ => ?_)
      (hPlug_and hMaxEq32Bool (hPlug_and (hPlug_le 2 _ hc_p12) (hPlug_ge 2 _ hc_m12)))
    rw [abs_le]; tauto

  have hLidPosBool : IsLambdaBool Λ₁ (E_hat '' ssbcLidPos) := by
    have hEq : ssbcLidPos = {x ∈ ssbcPlugBox | max (|x 0|) (|x 1|) ≤ 3 / 2 ∧ x 2 = 1 / 2} := by
      ext x; constructor
      · rintro ⟨hm, hz⟩; exact ⟨⟨by linarith, by rw [hz]; norm_num⟩, hm, hz⟩
      · rintro ⟨_, hm, hz⟩; exact ⟨hm, hz⟩
    rw [hEq]
    exact hPlug_and hMaxLe32Bool (hPlug_eq 2 _ hc_p12)

  have hLidNegBool : IsLambdaBool Λ₁ (E_hat '' ssbcLidNeg) := by
    have hEq : ssbcLidNeg = {x ∈ ssbcPlugBox | max (|x 0|) (|x 1|) ≤ 3 / 2 ∧ x 2 = -(1 / 2)} := by
      ext x; constructor
      · rintro ⟨hm, hz⟩; exact ⟨⟨by linarith, by rw [hz]; norm_num⟩, hm, hz⟩
      · rintro ⟨_, hm, hz⟩; exact ⟨hm, hz⟩
    rw [hEq]
    exact hPlug_and hMaxLe32Bool (hPlug_eq 2 _ hc_m12)

  have hSAllBool : IsLambdaBool Λ₁ S_all := by
    dsimp [S_all, ssbccpSAll, ssbccpX0]
    exact hBool_union (hBool_union (hBool_union hXremBool hLidPosBool) hLidNegBool)
      (hBool_biUnion_finset (Finset.univ.erase j_a) S_orig (fun j _ => hOrigBool j))

  have hWallFaceBool : ∀ (k : Fin 2), ∀ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
      IsLambdaBool Λ₁ (E_hat '' {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}) := by
    intro k sgn hsgn
    have hc_sgn : sgn * (3 / 2 : ℝ) ∈ c_plug := by
      rcases hsgn with rfl | rfl <;> (dsimp [c_plug]; norm_num)
    have hEq : {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)} =
        {x ∈ ssbcPlugBox | (max (|x 0|) (|x 1|) = 3 / 2 ∧ |x 2| ≤ 1 / 2) ∧
          x k.castSucc = sgn * (3 / 2 : ℝ)} := by
      ext x; constructor
      · rintro ⟨⟨hm, hz⟩, hk⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨hm, hz⟩, hk⟩
      · rintro ⟨_, ⟨hm, hz⟩, hk⟩; exact ⟨⟨hm, hz⟩, hk⟩
    rw [hEq]
    refine hPlug_and ?_ (hPlug_eq k.castSucc _ hc_sgn)
    refine hPlug_congr (fun x _ => ?_)
      (hPlug_and hMaxEq32Bool (hPlug_and (hPlug_le 2 _ hc_p12) (hPlug_ge 2 _ hc_m12)))
    rw [abs_le]; tauto

  have hTauGeBool : ∀ a ∈ ({-2, -1, 0, 1, 2} : Set ℝ),
      IsPlugBool (fun y => a ≤ ssbcTauPlug y) := by
    intro a ha
    rcases hMem_cplug_s a ha with ⟨hca_zp, hca_zm, hca_wp, hca_wm⟩
    refine hPlug_congr (fun y _ => ?_)
      (hPlug_and
        (hPlug_or (hPlug_ge 2 _ hca_zp) (hPlug_le 2 _ hca_zm))
        (hPlug_and (hPlug_and (hPlug_le 0 _ hca_wp) (hPlug_ge 0 _ hca_wm))
                   (hPlug_and (hPlug_le 1 _ hca_wp) (hPlug_ge 1 _ hca_wm))))
    dsimp [ssbcTauPlug]
    have h16 : a ≤ 16 * min (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) ↔
        a / 16 ≤ min (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) :=
      ⟨fun h => by linarith, fun h => by linarith⟩
    rw [h16, le_min_iff]
    have hz : a / 16 ≤ |y 2| - 1 / 2 ↔
        1 / 2 + a / 16 ≤ y 2 ∨ y 2 ≤ -(1 / 2 + a / 16) := by
      have h1 : a / 16 ≤ |y 2| - 1 / 2 ↔ 1 / 2 + a / 16 ≤ |y 2| :=
        ⟨fun h => by linarith, fun h => by linarith⟩
      rw [h1, le_abs]
      exact or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩
    have hw : a / 16 ≤ 3 / 2 - max (|y 0|) (|y 1|) ↔
        (y 0 ≤ 3 / 2 - a / 16 ∧ -(3 / 2 - a / 16) ≤ y 0) ∧
        (y 1 ≤ 3 / 2 - a / 16 ∧ -(3 / 2 - a / 16) ≤ y 1) := by
      have h1 : a / 16 ≤ 3 / 2 - max (|y 0|) (|y 1|) ↔
          max (|y 0|) (|y 1|) ≤ 3 / 2 - a / 16 :=
        ⟨fun h => by linarith, fun h => by linarith⟩
      rw [h1, max_le_iff, abs_le, abs_le]
      tauto
    rw [hz, hw]

  have hTauLeBool : ∀ b ∈ ({-2, -1, 0, 1, 2} : Set ℝ),
      IsPlugBool (fun y => ssbcTauPlug y ≤ b) := by
    intro b hb
    rcases hMem_cplug_s b hb with ⟨hcb_zp, hcb_zm, hcb_wp, hcb_wm⟩
    refine hPlug_congr (fun y _ => ?_)
      (hPlug_or
        (hPlug_and (hPlug_le 2 _ hcb_zp) (hPlug_ge 2 _ hcb_zm))
        (hPlug_or (hPlug_or (hPlug_ge 0 _ hcb_wp) (hPlug_le 0 _ hcb_wm))
                  (hPlug_or (hPlug_ge 1 _ hcb_wp) (hPlug_le 1 _ hcb_wm))))
    dsimp [ssbcTauPlug]
    have h16 : 16 * min (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) ≤ b ↔
        min (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) ≤ b / 16 :=
      ⟨fun h => by linarith, fun h => by linarith⟩
    rw [h16, min_le_iff]
    have hz : |y 2| - 1 / 2 ≤ b / 16 ↔
        y 2 ≤ 1 / 2 + b / 16 ∧ -(1 / 2 + b / 16) ≤ y 2 := by
      have h1 : |y 2| - 1 / 2 ≤ b / 16 ↔ |y 2| ≤ 1 / 2 + b / 16 :=
        ⟨fun h => by linarith, fun h => by linarith⟩
      rw [h1, abs_le]; tauto
    have hw : 3 / 2 - max (|y 0|) (|y 1|) ≤ b / 16 ↔
        (3 / 2 - b / 16 ≤ y 0 ∨ y 0 ≤ -(3 / 2 - b / 16)) ∨
        (3 / 2 - b / 16 ≤ y 1 ∨ y 1 ≤ -(3 / 2 - b / 16)) := by
      have h1 : 3 / 2 - max (|y 0|) (|y 1|) ≤ b / 16 ↔
          3 / 2 - b / 16 ≤ max (|y 0|) (|y 1|) :=
        ⟨fun h => by linarith, fun h => by linarith⟩
      rw [h1, le_max_iff, le_abs, le_abs]
      exact or_congr
        (or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩)
        (or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩)
    rw [hz, hw]

  have hBAllIccBool : ∀ (a b : ℝ),
      a ∈ ({-2, -1, 0, 1, 2} : Set ℝ) →
      b ∈ ({-2, -1, 0, 1, 2} : Set ℝ) →
      Set.Icc a b ⊆ Set.Icc (-2 : ℝ) 2 →
      IsLambdaBool Λ₁ (B_all '' (S_all ×ˢ Set.Icc a b)) := by
    intro a b ha hb hSubIcc
    rw [hBAllBand (Set.Icc a b) hSubIcc]
    have hPlugIccBool : IsLambdaBool Λ₁
        (E_hat '' {y ∈ ssbcPlugBox | ssbcTauPlug y ∈ Set.Icc a b}) :=
      hPlug_and (hTauGeBool a ha) (hTauLeBool b hb)
    have hBicIccBool : ∀ j : Fin m,
        IsLambdaBool Λ₁ (bic_fam j '' ((S_fam j).carrier ×ˢ {s : ℝ | 8 * s ∈ Set.Icc a b})) := by
      intro j
      rw [hPrismBand j (Set.Icc a b) hSubIcc]
      have hAttEq :
          (⋃ f ∈ (S_fam j).tris,
            ψ_pf j f '' {x ∈ pecsStdTriPrism3 (-2) 2 | 8 * x 2 ∈ Set.Icc a b}) =
          ⋃ s ∈ (S_fam j).tris.attach,
            ψ_pf j s.1 '' {x ∈ pecsStdTriPrism3 (-2) 2 | 8 * x 2 ∈ Set.Icc a b} := by
        ext w; simp only [Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨f, hf, hm⟩ => ⟨⟨f, hf⟩, List.mem_attach _ _, hm⟩,
               fun ⟨⟨f, hf⟩, _, hm⟩ => ⟨f, hf, hm⟩⟩
      rw [hAttEq]
      refine hBool_biUnion_list (S_fam j).tris.attach _ fun s _ => ?_
      have hInterEq :
          {x ∈ pecsStdTriPrism3 (-2) 2 | 8 * x 2 ∈ Set.Icc a b} =
          {x ∈ pecsStdTriPrism3 (-2) 2 | a / 8 ≤ x 2} ∩
          {x ∈ pecsStdTriPrism3 (-2) 2 | x 2 ≤ b / 8} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_inter_iff]
        exact ⟨fun ⟨hx, ha8, hb8⟩ => ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩,
               fun ⟨⟨hx, ha8⟩, ⟨_, hb8⟩⟩ => ⟨hx, by linarith, by linarith⟩⟩
      rw [hInterEq, (hPrismInj j s.1 s.2).image_inter (fun _ h => h.1) (fun _ h => h.1)]
      exact hBool_inter
        (hBool_mono (hSub_pf j s)
          ((hΛ_pf_spec j s).2.1 2 (a / 8) (hMem_cprism_s a ha)).2.2.2.1)
        (hBool_mono (hSub_pf j s)
          ((hΛ_pf_spec j s).2.1 2 (b / 8) (hMem_cprism_s b hb)).2.1)
    exact hBool_union
      (hBool_union hPlugIccBool (hBool_sdiff (hBicIccBool j_a) hPlugBoxBool))
      (hBool_biUnion_finset (Finset.univ.erase j_a) _ fun j _ => hBicIccBool j)

  have hTauEqCover : ∀ s : ℝ,
      {y ∈ ssbcPlugBox | ssbcTauPlug y = s} ⊆
        {y ∈ ssbcPlugBox | y 2 = 1 / 2 + s / 16} ∪
        {y ∈ ssbcPlugBox | y 2 = -(1 / 2 + s / 16)} ∪
        {y ∈ ssbcPlugBox | y 0 = 3 / 2 - s / 16} ∪
        {y ∈ ssbcPlugBox | y 0 = -(3 / 2 - s / 16)} ∪
        {y ∈ ssbcPlugBox | y 1 = 3 / 2 - s / 16} ∪
        {y ∈ ssbcPlugBox | y 1 = -(3 / 2 - s / 16)} := by
    rintro s y ⟨hyBox, hTau⟩
    dsimp [ssbcTauPlug] at hTau
    have hMin : min (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) = s / 16 := by linarith
    rcases min_choice (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) with hZ | hW
    · rw [hZ] at hMin
      have hAbsZ : |y 2| = 1 / 2 + s / 16 := by linarith
      rcases abs_choice (y 2) with hp | hm
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hyBox, by linarith⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hyBox, by linarith⟩))))
    · rw [hW] at hMin
      have hMaxW : max (|y 0|) (|y 1|) = 3 / 2 - s / 16 := by linarith
      rcases max_choice (|y 0|) (|y 1|) with h0 | h1
      · rw [h0] at hMaxW
        rcases abs_choice (y 0) with hp | hm
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hyBox, by linarith⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hyBox, by linarith⟩))
      · rw [h1] at hMaxW
        rcases abs_choice (y 1) with hp | hm
        · exact Or.inl (Or.inr ⟨hyBox, by linarith⟩)
        · exact Or.inr ⟨hyBox, by linarith⟩

  
  refine ⟨Λ₁, ?_, ?_⟩
  · intro t ht P hP_sub _hConvP hSignP
    have hP_D : P ⊆ D_amb := fun w hw => ⟨(hP_sub hw).1, (hP_sub hw).2.1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      intro S₀ hS₀
      apply hBool_dich hP_D hSignP
      rcases hS₀ with rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hSAllBool
      · exact hOrigBool j_a
      · exact hXremBool
      · exact hMidWallBool
      · exact hLidPosBool
      · exact hLidNegBool
      · rw [← Set.Icc_self (-2 : ℝ)]
        exact hBAllIccBool (-2) (-2) (by simp) (by simp)
          (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      · rw [← Set.Icc_self (-1 : ℝ)]
        exact hBAllIccBool (-1) (-1) (by simp) (by simp)
          (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      · rw [← Set.Icc_self (1 : ℝ)]
        exact hBAllIccBool 1 1 (by simp) (by simp)
          (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      · rw [← Set.Icc_self (2 : ℝ)]
        exact hBAllIccBool 2 2 (by simp) (by simp)
          (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      · exact hBAllIccBool (-2) (-1) (by simp) (by simp)
          (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      · exact hBAllIccBool (-1) 0 (by simp) (by simp)
          (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      · exact hBAllIccBool 0 1 (by simp) (by simp)
          (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      · exact hBAllIccBool 1 2 (by simp) (by simp)
          (fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    · 
      intro j f hf
      exact hBool_dich hP_D hSignP (hTriBool j f hf)
    · 
      intro k sgn hsgn
      exact hBool_dich hP_D hSignP (hWallFaceBool k sgn hsgn)
    · 
      intro hInt
      have hCard4 : (zhTetFinset t).card = 4 := hStarN.1.2.2.1 t ht
      have hDisjPlugSlice : ∀ k : Fin 3, ∀ c ∈ c_plug,
          Disjoint P (E_hat '' {x ∈ ssbcPlugBox | x k = c}) :=
        fun k c hc => hPlugIntDisj t P hCard4 hP_sub
          (fun ℓ hℓ => hSignP ℓ (hSub_plug ℓ hℓ)) hInt k c hc
      have hDisjBicSing : ∀ j : Fin m, ∀ s ∈ ({-2, -1, 0, 1, 2} : Set ℝ),
          Disjoint P (bic_fam j '' ((S_fam j).carrier ×ˢ {t_s : ℝ | 8 * t_s ∈ ({s} : Set ℝ)})) := by
        intro j s hs
        have hsIcc : ({s} : Set ℝ) ⊆ Set.Icc (-2 : ℝ) 2 := by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
        rw [hPrismBand j {s} hsIcc, Set.disjoint_iUnion₂_right]
        intro f hf
        let s_f : {f' // f' ∈ (S_fam j).tris} := ⟨f, hf⟩
        have hEqSlice : {x ∈ pecsStdTriPrism3 (-2) 2 | 8 * x 2 ∈ ({s} : Set ℝ)} =
            {x ∈ pecsStdTriPrism3 (-2) 2 | x 2 = s / 8} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
        rw [hEqSlice]
        exact (hΛ_pf_spec j s_f).2.2.1 t P hCard4 hP_sub
          (fun ℓ hℓ => hSignP ℓ (hSub_pf j s_f ℓ hℓ)) hInt 2 (s / 8) (hMem_cprism_s s hs)
      have hDisjBAllSing : ∀ s ∈ ({-2, -1, 0, 1, 2} : Set ℝ),
          Disjoint P (B_all '' (S_all ×ˢ {s})) := by
        intro s hs
        have hsIcc : ({s} : Set ℝ) ⊆ Set.Icc (-2 : ℝ) 2 := by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
        rw [hBAllBand {s} hsIcc]
        refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
        · rcases hMem_cplug_s s hs with ⟨hzp, hzm, hwp, hwm⟩
          have hSub6 : E_hat '' {y ∈ ssbcPlugBox | ssbcTauPlug y ∈ ({s} : Set ℝ)} ⊆
              E_hat '' {y ∈ ssbcPlugBox | y 2 = 1 / 2 + s / 16} ∪
              E_hat '' {y ∈ ssbcPlugBox | y 2 = -(1 / 2 + s / 16)} ∪
              E_hat '' {y ∈ ssbcPlugBox | y 0 = 3 / 2 - s / 16} ∪
              E_hat '' {y ∈ ssbcPlugBox | y 0 = -(3 / 2 - s / 16)} ∪
              E_hat '' {y ∈ ssbcPlugBox | y 1 = 3 / 2 - s / 16} ∪
              E_hat '' {y ∈ ssbcPlugBox | y 1 = -(3 / 2 - s / 16)} := by
            have h := Set.image_mono (f := E_hat) (hTauEqCover s)
            simpa only [Set.mem_singleton_iff, Set.image_union] using h
          exact Disjoint.mono_right hSub6
            (Disjoint.union_right
              (Disjoint.union_right
                (Disjoint.union_right
                  (Disjoint.union_right
                    (Disjoint.union_right (hDisjPlugSlice 2 _ hzp) (hDisjPlugSlice 2 _ hzm))
                    (hDisjPlugSlice 0 _ hwp))
                  (hDisjPlugSlice 0 _ hwm))
                (hDisjPlugSlice 1 _ hwp))
              (hDisjPlugSlice 1 _ hwm))
        · exact Disjoint.mono_right Set.sdiff_subset (hDisjBicSing j_a s hs)
        · rw [Set.disjoint_iUnion₂_right]
          intro j _
          exact hDisjBicSing j s hs
      refine ⟨?_, ?_⟩
      · have hProdUnion : B_all '' (S_all ×ˢ ({-2, -1, 0, 1, 2} : Set ℝ)) =
            B_all '' (S_all ×ˢ {(-2 : ℝ)}) ∪
            B_all '' (S_all ×ˢ {(-1 : ℝ)}) ∪
            B_all '' (S_all ×ˢ {(0 : ℝ)}) ∪
            B_all '' (S_all ×ˢ {(1 : ℝ)}) ∪
            B_all '' (S_all ×ˢ {(2 : ℝ)}) := by
          ext w
          simp only [Set.mem_image, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_union]
          constructor
          · rintro ⟨⟨p, s⟩, ⟨hp, rfl | rfl | rfl | rfl | rfl⟩, rfl⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(p, -2), ⟨hp, rfl⟩, rfl⟩)))
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(p, -1), ⟨hp, rfl⟩, rfl⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨(p, 0), ⟨hp, rfl⟩, rfl⟩))
            · exact Or.inl (Or.inr ⟨(p, 1), ⟨hp, rfl⟩, rfl⟩)
            · exact Or.inr ⟨(p, 2), ⟨hp, rfl⟩, rfl⟩
          · rintro ((((⟨⟨p, s⟩, ⟨hp, rfl⟩, rfl⟩ | ⟨⟨p, s⟩, ⟨hp, rfl⟩, rfl⟩) |
                      ⟨⟨p, s⟩, ⟨hp, rfl⟩, rfl⟩) | ⟨⟨p, s⟩, ⟨hp, rfl⟩, rfl⟩) |
                     ⟨⟨p, s⟩, ⟨hp, rfl⟩, rfl⟩)
            · exact ⟨(p, -2), ⟨hp, by simp⟩, rfl⟩
            · exact ⟨(p, -1), ⟨hp, by simp⟩, rfl⟩
            · exact ⟨(p, 0), ⟨hp, by simp⟩, rfl⟩
            · exact ⟨(p, 1), ⟨hp, by simp⟩, rfl⟩
            · exact ⟨(p, 2), ⟨hp, by simp⟩, rfl⟩
        rw [hProdUnion]
        exact Disjoint.union_right
          (Disjoint.union_right
            (Disjoint.union_right
              (Disjoint.union_right
                (hDisjBAllSing (-2) (by simp))
                (hDisjBAllSing (-1) (by simp)))
              (hDisjBAllSing 0 (by simp)))
            (hDisjBAllSing 1 (by simp)))
          (hDisjBAllSing 2 (by simp))
      · have hOrig_eq_bic0 : S_orig j_a ⊆
            bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {t_s : ℝ | 8 * t_s ∈ ({(0 : ℝ)} : Set ℝ)}) := by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨(u, 0), ⟨hu, by simp⟩, (hSurfAll j_a).2.2.2.2.2.2.2.1 u hu⟩
        exact Disjoint.mono_right hOrig_eq_bic0 (hDisjBicSing j_a 0 (by simp))
  · 
    rintro x₁ hx₁ x₂ hx₂ ⟨t, _ht, C, hC_sub, _hConvC, hx₁C, hx₂C, hSignC⟩
    exact hPlugChord x₁ hx₁ x₂ hx₂
      ⟨C, fun w hw => (hC_sub hw).2.1, hx₁C, hx₂C,
       fun ℓ hℓ => hSignC ℓ (hSub_plug ℓ hℓ)⟩


theorem ssbccp_uca_lcc_poly_toolkit : SSBCCPUcaCollarCupEngineSpec →
    SSBCCPUcaLccPolyToolkitSpec :=
by
  intro hCup
  have hBarySingle := hCup.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro X n F cells hPart hInjF hAff K hK
    obtain ⟨y_star, hy_star⟩ := hPart.1 K hK
    obtain ⟨ρ, hρ_pos, hBallInt⟩ := Metric.isOpen_iff.mp isOpen_interior y_star hy_star
    have hBall : Metric.ball y_star ρ ⊆ polyCellSet K :=
      fun z hz => interior_subset (hBallInt hz)
    have hy_star_K : y_star ∈ polyCellSet K := interior_subset hy_star
    have hSubX : polyCellSet K ⊆ X := by
      intro z hz
      rw [hPart.2.2]
      exact ⟨K, hK, hz⟩
    obtain ⟨A, hEqA⟩ := hAff K hK
    have hKer : A.linear.ker = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv0
      by_contra hv_ne
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let t : ℝ := ρ / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hρ_pos (mul_pos zero_lt_two hv_norm)
      let y' : R3 := t • v + y_star
      have hy'_ball : y' ∈ Metric.ball y_star ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y' - y_star = t • v := add_sub_cancel_right (t • v) y_star
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hmul : t * ‖v‖ = ρ / 2 := by
          dsimp only [t]
          have hne : ‖v‖ ≠ 0 := ne_of_gt hv_norm
          field_simp [hne]
        linarith
      have hy'_K : y' ∈ polyCellSet K := hBall hy'_ball
      have hAy' : A y' = A y_star := by
        have hvadd : y' = (t • v) +ᵥ y_star := rfl
        rw [hvadd, AffineMap.map_vadd, map_smul, hv0, smul_zero, zero_vadd]
      have hFy' : F y' = F y_star := by
        rw [hEqA hy'_K, hEqA hy_star_K, hAy']
      have hy_eq : y' = y_star := hInjF (hSubX hy'_K) (hSubX hy_star_K) hFy'
      have htv0 : t • v = 0 := by
        have hsub : y' - y_star = t • v := add_sub_cancel_right (t • v) y_star
        rw [← hsub, hy_eq, sub_self]
      rcases smul_eq_zero.mp htv0 with ht0 | hv_zero
      · exact (ne_of_gt ht_pos) ht0
      · exact hv_ne hv_zero
    obtain ⟨L_inv, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective A.linear hKer
    have hL_apply : ∀ v : R3, L_inv (A.linear v) = v := fun v => by
      have h := LinearMap.congr_fun hL_inv v
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
    let A_inv : (Fin n → ℝ) →ᵃ[ℝ] R3 :=
      L_inv.toAffineMap - AffineMap.const ℝ (Fin n → ℝ) (L_inv (A 0))
    have hA_inv_all : ∀ y : R3, A_inv (A y) = y := by
      intro y
      have hAy : A y = A.linear y + A 0 := by
        have hy0 : y = y +ᵥ (0 : R3) := (add_zero y).symm
        conv_lhs => rw [hy0]
        rw [AffineMap.map_vadd]
        rfl
      dsimp only [A_inv]
      simp only [AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
        AffineMap.const_apply]
      rw [hAy, map_add, hL_apply y, add_sub_cancel_right]
    let π_coord : Fin n → ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
      fun i => (LinearMap.proj i).toAffineMap
    let u_pos : Fin n → ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
      fun i => (π_coord i).comp (A.comp A_inv) - π_coord i
    let u_neg : Fin n → ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
      fun i => -(u_pos i)
    let u_cell : (R3 × ℝ) → ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
      fun p => ((innerSL ℝ p.1).toLinearMap.toAffineMap.comp A_inv) -
        AffineMap.const ℝ (Fin n → ℝ) p.2
    let I_K : List ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
      (List.finRange n).flatMap (fun i => [u_pos i, u_neg i]) ++ K.map u_cell
    have hu_pos_eval : ∀ (i : Fin n) (w : Fin n → ℝ), u_pos i w = A (A_inv w) i - w i := by
      intro i w
      dsimp only [u_pos, π_coord]
      simp only [AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply,
        LinearMap.coe_toAffineMap, LinearMap.proj_apply]
    have hu_neg_eval : ∀ (i : Fin n) (w : Fin n → ℝ), u_neg i w = -(A (A_inv w) i - w i) := by
      intro i w
      dsimp only [u_neg]
      rw [AffineMap.coe_neg, Pi.neg_apply, hu_pos_eval]
    have hu_cell_eval : ∀ (p : R3 × ℝ) (w : Fin n → ℝ),
        u_cell p w = inner ℝ p.1 (A_inv w) - p.2 := by
      intro p w
      dsimp only [u_cell]
      simp only [AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply,
        AffineMap.const_apply, LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
    refine ⟨A_inv, I_K, ?_, ?_⟩
    · intro y hy
      rw [hEqA hy]
      exact hA_inv_all y
    · intro w
      constructor
      · intro hAll
        have hAA : A (A_inv w) = w := by
          funext i
          have hi : i ∈ List.finRange n := List.mem_finRange i
          have hpos_mem : u_pos i ∈ I_K :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, by simp⟩)
          have hneg_mem : u_neg i ∈ I_K :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, by simp⟩)
          have h1 := hAll (u_pos i) hpos_mem
          have h2 := hAll (u_neg i) hneg_mem
          rw [hu_pos_eval] at h1
          rw [hu_neg_eval] at h2
          linarith
        have hMemK : A_inv w ∈ polyCellSet K := by
          intro p hp
          have hp_mem : u_cell p ∈ I_K :=
            List.mem_append_right _ (List.mem_map_of_mem hp)
          have h := hAll (u_cell p) hp_mem
          rw [hu_cell_eval] at h
          linarith
        exact ⟨A_inv w, hMemK, (hEqA hMemK).trans hAA⟩
      · rintro ⟨y, hyK, rfl⟩
        have hFy : F y = A y := hEqA hyK
        have hAinvFy : A_inv (F y) = y := by
          rw [hFy]
          exact hA_inv_all y
        have hAAFy : A (A_inv (F y)) = F y := by
          rw [hAinvFy, hFy]
        intro u hu
        rcases List.mem_append.mp hu with hCoord | hCell
        · rcases List.mem_flatMap.mp hCoord with ⟨i, _, hi_pair⟩
          rcases List.mem_cons.mp hi_pair with rfl | hrest
          · rw [hu_pos_eval, hAAFy, sub_self]
          · rcases List.mem_singleton.mp hrest with rfl
            rw [hu_neg_eval, hAAFy, sub_self, neg_zero]
        · rcases List.mem_map.mp hCell with ⟨p, hpK, rfl⟩
          rw [hu_cell_eval, hAinvFy]
          linarith [hyK p hpK]
  · intro n C w₀ Qs Λ_Q hConvC hw₀ hSum1 hSemidef hSegRay
    have hEval : ∀ (u : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (w : Fin n → ℝ),
        ∑ i : Fin n, w i = 1 → pecsLinEval (fun i => u (Pi.single i 1)) w = u w := by
      intro u w hw1
      have hBasis : ∑ i : Fin n, w i • Pi.single i (1 : ℝ) = w := by
        ext j
        simp [Pi.single_apply]
      have hu_decomp : ∀ z : Fin n → ℝ, u z = u.linear z + u 0 := by
        intro z
        have hz0 : z = z +ᵥ (0 : Fin n → ℝ) := (add_zero z).symm
        conv_lhs => rw [hz0]
        rw [AffineMap.map_vadd]
        rfl
      dsimp only [pecsLinEval]
      calc ∑ i : Fin n, u (Pi.single i 1) * w i
          = ∑ i : Fin n, (u.linear (Pi.single i 1) + u 0) * w i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hu_decomp (Pi.single i 1)]
        _ = (∑ i : Fin n, w i • u.linear (Pi.single i 1)) + (∑ i : Fin n, w i) * u 0 := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [smul_eq_mul]
              ring
        _ = u.linear (∑ i : Fin n, w i • Pi.single i 1) + 1 * u 0 := by
              rw [map_sum, hw1]
              congr 1
              exact Finset.sum_congr rfl fun i _ => (map_smul u.linear (w i) (Pi.single i 1)).symm
        _ = u.linear w + u 0 := by rw [hBasis, one_mul]
        _ = u w := (hu_decomp w).symm
    have hUSign : ∀ I ∈ Qs, ∀ u ∈ I, (∀ z ∈ C, u z ≤ 0) ∨ (∀ z ∈ C, 0 ≤ u z) := by
      intro I hI u hu
      have hℓ_mem : (fun i : Fin n => u (Pi.single i 1)) ∈ Λ_Q :=
        List.mem_map.mpr ⟨u, List.mem_flatMap.mpr ⟨I, hI, hu⟩, rfl⟩
      rcases hSemidef _ hℓ_mem with hLe | hGe
      · left
        intro z hz
        rw [← hEval u z (hSum1 z hz)]
        exact hLe z hz
      · right
        intro z hz
        rw [← hEval u z (hSum1 z hz)]
        exact hGe z hz
    have hCoverC : ∀ w ∈ C, ∃ I ∈ Qs, ∀ u ∈ I, u w ≤ 0 := by
      intro w hw
      obtain ⟨ε, hε_pos, hRay⟩ := hSegRay w hw
      let ε' : ℝ := min ε 1
      have hε'_pos : 0 < ε' := lt_min hε_pos zero_lt_one
      have hε'_le_ε : ε' ≤ ε := min_le_left ε 1
      have hε'_le_1 : ε' ≤ 1 := min_le_right ε 1
      let seg : Set (Fin n → ℝ) := (AffineMap.lineMap w₀ w) '' Set.Icc (0 : ℝ) ε'
      have hConvSeg : Convex ℝ seg :=
        (convex_Icc (0 : ℝ) ε').affine_image (AffineMap.lineMap w₀ w)
      have hSegNe : seg.Nonempty :=
        ⟨(AffineMap.lineMap w₀ w) 0, 0, ⟨le_rfl, le_of_lt hε'_pos⟩, rfl⟩
      have hSegSubC : seg ⊆ C := by
        rintro _ ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rw [AffineMap.lineMap_apply_module]
        have hα_le1 : α ≤ 1 := le_trans hα1 hε'_le_1
        exact hConvC hw₀ hw (by linarith) hα0 (by ring)
      have hCoverSeg : ∀ z ∈ seg, ∃ I ∈ Qs, ∀ u ∈ I, u z ≤ 0 := by
        rintro _ ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rw [AffineMap.lineMap_apply_module]
        exact hRay α ⟨hα0, le_trans hα1 hε'_le_ε⟩
      have hSignSeg : ∀ I ∈ Qs, ∀ u ∈ I, (∀ z ∈ seg, u z ≤ 0) ∨ (∀ z ∈ seg, 0 ≤ u z) := by
        intro I hI u hu
        rcases hUSign I hI u hu with hLe | hGe
        · exact Or.inl (fun z hz => hLe z (hSegSubC hz))
        · exact Or.inr (fun z hz => hGe z (hSegSubC hz))
      obtain ⟨I_w, hIw_mem, hIw_seg⟩ :=
        hBarySingle n seg Qs hConvSeg hSegNe hCoverSeg hSignSeg
      refine ⟨I_w, hIw_mem, ?_⟩
      intro u hu
      by_contra hNotLe
      have huw_pos : 0 < u w := lt_of_not_ge hNotLe
      rcases hUSign I_w hIw_mem u hu with hLe | hGe
      · exact hNotLe (hLe w hw)
      · have hu0_nonneg : 0 ≤ u w₀ := hGe w₀ hw₀
        have hz_mem : (AffineMap.lineMap w₀ w) ε' ∈ seg :=
          ⟨ε', ⟨le_of_lt hε'_pos, le_rfl⟩, rfl⟩
        have huz_le : u ((AffineMap.lineMap w₀ w) ε') ≤ 0 :=
          hIw_seg _ hz_mem u hu
        have huz_eq : u ((AffineMap.lineMap w₀ w) ε') = (1 - ε') * u w₀ + ε' * u w := by
          rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
          simp only [smul_eq_mul]
        have hterm1 : 0 ≤ (1 - ε') * u w₀ := mul_nonneg (by linarith) hu0_nonneg
        have hterm2 : 0 < ε' * u w := mul_pos hε'_pos huw_pos
        linarith
    exact hBarySingle n C Qs hConvC ⟨w₀, hw₀⟩ hCoverC hUSign
  · intro K H y_star hy_int hy_H hSign y hy_K p hp
    obtain ⟨ρ, hρ_pos, hBallInt⟩ := Metric.isOpen_iff.mp isOpen_interior y_star hy_int
    have hBall : Metric.ball y_star ρ ⊆ polyCellSet K :=
      fun z hz => interior_subset (hBallInt hz)
    have hy_star_le : inner ℝ p.1 y_star ≤ p.2 := hy_H p hp
    rcases hSign p hp with hLe | hGe
    · exact hLe y hy_K
    · by_cases hp0 : p.1 = 0
      · rw [hp0, inner_zero_left] at hy_star_le ⊢
        exact hy_star_le
      · exfalso
        have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
        let t : ℝ := ρ / (2 * ‖p.1‖)
        have ht_pos : 0 < t := div_pos hρ_pos (mul_pos zero_lt_two hnorm_pos)
        let y' : R3 := y_star - t • p.1
        have hy'_ball : y' ∈ Metric.ball y_star ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y' - y_star = -(t • p.1) := sub_sub_cancel_left y_star (t • p.1)
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hmul : t * ‖p.1‖ = ρ / 2 := by
            dsimp only [t]
            have hne : ‖p.1‖ ≠ 0 := ne_of_gt hnorm_pos
            field_simp [hne]
          linarith
        have hy'_ge : p.2 ≤ inner ℝ p.1 y' := hGe y' (hBall hy'_ball)
        have hy'_inner : inner ℝ p.1 y' = inner ℝ p.1 y_star - t * ‖p.1‖ ^ 2 := by
          dsimp only [y']
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hpos_drop : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm_pos)
        linarith


theorem ssbccp_uca_lcc_plug_cup_charts : SSBCCP3DPAEngineSpec →
    SSBCCPUcaCollarCupEngineSpec →
    SSBCCPUcaLccPolyToolkitSpec →
    ∀ (N : ZHCombMan3)
      (E_cup : R3 → (Fin N.n → ℝ))
      (S_all : Set (Fin N.n → ℝ))
      (B_all : (Fin N.n → ℝ) × ℝ → (Fin N.n → ℝ))
      (π_surf : (Fin N.n → ℝ) → (Fin N.n → ℝ))
      (τ_B : (Fin N.n → ℝ) → ℝ),
      IsPECSStarAffineMan3 N →
      IsZHChartPAOn ssbcPlugBox E_cup →
      Set.InjOn E_cup ssbcPlugBox →
      Set.MapsTo E_cup ssbcPlugBox N.carrier →
      E_cup '' ssbccpCupPlusSet ⊆ S_all →
      ContinuousOn B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) →
      Set.MapsTo B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) N.carrier →
      (∀ q ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2, π_surf (B_all q) = q.1 ∧ τ_B (B_all q) = q.2) →
      (∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
        B_all (E_cup x, τ) = E_cup (ssbccpCupPlusFwd x τ)) →
      (∀ y ∈ ssbcPlugBox, ∀ I : Set ℝ, I ⊆ Set.Icc (-2 : ℝ) 2 →
        (E_cup y ∈ B_all '' (S_all ×ˢ I) ↔ ssbcTauPlug y ∈ I)) →
      (∀ y ∈ ssbcPlugBox, ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 → 0 < y 2 →
        τ_B (E_cup y) = ssbcTauPlug y ∧ π_surf (E_cup y) = E_cup (ssbccpCupPlusInv y).1) →
      ∃ Λ_cup : List (Fin N.n → ℝ),
        ∀ x₀ ∈ ssbccpCupPlusSet, x₀ 2 ≤ 13 / 16 →
          ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
            let v_pt := E_cup x₀
            ∃ (χ_loc : (Fin N.n → ℝ) → ℝ × ℝ) (V_loc : Set (Fin N.n → ℝ)),
              χ_loc v_pt = (0, 0) ∧
              IsOpen V_loc ∧
              B_all (v_pt, s₀) ∈ V_loc ∧
              V_loc ∩ N.carrier ⊆ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
              (∀ t ∈ N.tets, ∀ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
                Convex ℝ C → B_all (v_pt, s₀) ∈ C →
                (∀ ℓ ∈ Λ_cup, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
                C ⊆ closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
                ∃ A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3,
                  ∀ w ∈ C, A_loc w =
                    BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ∧
              Set.InjOn (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀))
                (closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) ∧
              (∀ r > 0, ∃ δ > 0,
                Metric.ball (0 : R3) δ ⊆
                  (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ''
                    (Metric.ball (B_all (v_pt, s₀)) r ∩ N.carrier ∩
                      B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)))) :=
by
  intro hEng hCup hTool N E_cup S_all B_all π_surf τ_B
    hStarN hPA_E hInj_E hMaps_E hCup_sub hCont_B hMaps_B hColInv
    hFwd_eq hTau_iff hInv_eval
  have hEngOpen := hEng.2.2.2
  obtain ⟨hSplit, _hCompPA, _hConvQs, _hContChi, hContChiInv, _hMapsChi, hMapsChiInv,
    hChiLeft, hChiRight, hChiMargin, _hCupFaces, hFwdInBox, _hFwdPA,
    hInvInCup, hCollarCover, hCollarPA⟩ := hCup
  obtain ⟨hToolInv, hToolConv, hToolSub⟩ := hTool

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun y : R3 => y i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_tau : Continuous ssbcTauPlug := by
    unfold ssbcTauPlug
    exact continuous_const.mul (((hCont_coord 2).abs.sub continuous_const).min
      (continuous_const.sub ((hCont_coord 0).abs.max (hCont_coord 1).abs)))
  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i <;> assumption
  have hInner_mkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hBoxCell_eq : polyCellSet (ssbccpBoxCell 2 1) = ssbcPlugBox := by
    ext x
    change (∀ p ∈ ssbccpBoxCell 2 1, inner ℝ p.1 x ≤ p.2) ↔
      max (|x 0|) (|x 1|) ≤ 2 ∧ |x 2| ≤ 1
    simp only [ssbccpBoxCell, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hx
      have h0p : x 0 ≤ 2 := by
        have h := hx (BraidClosure.mkR3 1 0 0, 2) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h0n : -(x 0) ≤ 2 := by
        have h := hx (BraidClosure.mkR3 (-1) 0 0, 2) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h1p : x 1 ≤ 2 := by
        have h := hx (BraidClosure.mkR3 0 1 0, 2) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h1n : -(x 1) ≤ 2 := by
        have h := hx (BraidClosure.mkR3 0 (-1) 0, 2) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h2p : x 2 ≤ 1 := by
        have h := hx (BraidClosure.mkR3 0 0 1, 1) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h2n : -(x 2) ≤ 1 := by
        have h := hx (BraidClosure.mkR3 0 0 (-1), 1) (by simp)
        rw [hInner_mkR3] at h; linarith
      exact ⟨max_le (abs_le.mpr ⟨by linarith, h0p⟩) (abs_le.mpr ⟨by linarith, h1p⟩),
        abs_le.mpr ⟨by linarith, h2p⟩⟩
    · rintro ⟨hxy, hz⟩ p hp
      have hx0 := abs_le.mp (le_trans (le_max_left _ _) hxy)
      have hx1 := abs_le.mp (le_trans (le_max_right _ _) hxy)
      have hx2 := abs_le.mp hz
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [hInner_mkR3]; linarith)

  let O_plug : Set R3 := {y : R3 | max (|y 0|) (|y 1|) < 2 ∧ |y 2| < 1}
  have hO_plug_open : IsOpen O_plug :=
    (isOpen_lt ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
      (isOpen_lt (hCont_coord 2).abs continuous_const)
  have hO_plug_int : O_plug ⊆ interior (polyCellSet (ssbccpBoxCell 2 1)) := by
    refine hO_plug_open.subset_interior_iff.mpr ?_
    rw [hBoxCell_eq]
    rintro y ⟨hxy, hz⟩
    exact ⟨le_of_lt hxy, le_of_lt hz⟩
  have hIntBoxNe : (interior (polyCellSet (ssbccpBoxCell 2 1))).Nonempty := by
    refine ⟨0, hO_plug_int ?_⟩
    change max (|(0 : ℝ)|) (|(0 : ℝ)|) < 2 ∧ |(0 : ℝ)| < 1
    norm_num

  have hCupSubBox : ssbccpCupPlusSet ⊆ ssbcPlugBox := by
    rintro x (⟨hxy, hz⟩ | ⟨hxy, hz1, hz2⟩)
    · exact ⟨by linarith, by rw [hz]; norm_num⟩
    · exact ⟨by linarith, abs_le.mpr ⟨by linarith, hz2⟩⟩

  have hBoxPlus_iff : ∀ y : R3, y ∈ polyCellSet ssbccpUcaBoxPlusCell ↔
      max (|y 0|) (|y 1|) ≤ 7 / 4 ∧ 3 / 8 ≤ y 2 ∧ y 2 ≤ 7 / 8 := by
    intro y
    change (∀ p ∈ ssbccpUcaBoxPlusCell, inner ℝ p.1 y ≤ p.2) ↔
      max (|y 0|) (|y 1|) ≤ 7 / 4 ∧ 3 / 8 ≤ y 2 ∧ y 2 ≤ 7 / 8
    simp only [ssbccpUcaBoxPlusCell, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hy
      have h0p : y 0 ≤ 7 / 4 := by
        have h := hy (BraidClosure.mkR3 1 0 0, 7 / 4) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h0n : -(y 0) ≤ 7 / 4 := by
        have h := hy (BraidClosure.mkR3 (-1) 0 0, 7 / 4) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h1p : y 1 ≤ 7 / 4 := by
        have h := hy (BraidClosure.mkR3 0 1 0, 7 / 4) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h1n : -(y 1) ≤ 7 / 4 := by
        have h := hy (BraidClosure.mkR3 0 (-1) 0, 7 / 4) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h2p : y 2 ≤ 7 / 8 := by
        have h := hy (BraidClosure.mkR3 0 0 1, 7 / 8) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h2n : -(y 2) ≤ -(3 / 8) := by
        have h := hy (BraidClosure.mkR3 0 0 (-1), -(3 / 8)) (by simp)
        rw [hInner_mkR3] at h; linarith
      exact ⟨max_le (abs_le.mpr ⟨by linarith, h0p⟩) (abs_le.mpr ⟨by linarith, h1p⟩),
        by linarith, h2p⟩
    · rintro ⟨hxy, hz1, hz2⟩ p hp
      have hy0 := abs_le.mp (le_trans (le_max_left _ _) hxy)
      have hy1 := abs_le.mp (le_trans (le_max_right _ _) hxy)
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [hInner_mkR3]; linarith)

  have hBoxPlusSub : polyCellSet ssbccpUcaBoxPlusCell ⊆ ssbcPlugBox := by
    intro y hy
    obtain ⟨hxy, hz1, hz2⟩ := (hBoxPlus_iff y).mp hy
    exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

  have hBoxPlusPos : ∀ y ∈ polyCellSet ssbccpUcaBoxPlusCell, 0 < y 2 := by
    intro y hy
    obtain ⟨_, hz1, _⟩ := (hBoxPlus_iff y).mp hy
    linarith

  have hBoxPlusComp : IsCompact (polyCellSet ssbccpUcaBoxPlusCell) := by
    have hEq : polyCellSet ssbccpUcaBoxPlusCell =
        {y : R3 | max (|y 0|) (|y 1|) ≤ 7 / 4} ∩
        ({y : R3 | (3 / 8 : ℝ) ≤ y 2} ∩ {y : R3 | y 2 ≤ 7 / 8}) := by
      ext y
      exact hBoxPlus_iff y
    have hClosed : IsClosed (polyCellSet ssbccpUcaBoxPlusCell) := by
      rw [hEq]
      exact (isClosed_le ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (hCont_coord 2) continuous_const))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 4) hClosed ?_
    intro y hy
    obtain ⟨hxy, hz1, hz2⟩ := (hBoxPlus_iff y).mp hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy0 : |y 0| ≤ 7 / 4 := le_trans (le_max_left _ _) hxy
    have hy1 : |y 1| ≤ 7 / 4 := le_trans (le_max_right _ _) hxy
    have hy2 : |y 2| ≤ 7 / 8 := abs_le.mpr ⟨by linarith, hz2⟩
    have hsq0 : |y 0| ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (y 0)]
    have hsq1 : |y 1| ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (y 1)]
    have hsq2 : |y 2| ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by nlinarith [abs_nonneg (y 2)]
    have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin 3, ‖y.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) y
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖y.ofLp 0‖ ^ 2 = |y 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖y.ofLp 1‖ ^ 2 = |y 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖y.ofLp 2‖ ^ 2 = |y 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg y]

  let W_loc : ℝ → Set R3 := fun s₀ =>
    {y : R3 | max (|y 0|) (|y 1|) < 7 / 4 ∧ 3 / 8 < y 2 ∧ y 2 < 7 / 8 ∧
      s₀ - 1 < ssbcTauPlug y ∧ ssbcTauPlug y < s₀ + 1}

  have hW_open : ∀ s₀ : ℝ, IsOpen (W_loc s₀) := by
    intro s₀
    exact (isOpen_lt ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
      ((isOpen_lt continuous_const (hCont_coord 2)).inter
        ((isOpen_lt (hCont_coord 2) continuous_const).inter
          ((isOpen_lt continuous_const hCont_tau).inter
            (isOpen_lt hCont_tau continuous_const))))

  have hW_sub_int : ∀ s₀ : ℝ, W_loc s₀ ⊆ interior (polyCellSet (ssbccpBoxCell 2 1)) := by
    intro s₀ y ⟨hxy, hz1, hz2, _, _⟩
    exact hO_plug_int ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

  have hW_sub_boxPlus : ∀ s₀ : ℝ, W_loc s₀ ⊆ polyCellSet ssbccpUcaBoxPlusCell := by
    intro s₀ y ⟨hxy, hz1, hz2, _, _⟩
    exact (hBoxPlus_iff y).mpr ⟨le_of_lt hxy, le_of_lt hz1, le_of_lt hz2⟩

  
  
  
  let PhiCupPlus : R3 → R3 := fun y =>
    BraidClosure.mkR3
      (ssbccpUcaChiPlus (ssbccpCupPlusInv y).1).1
      (ssbccpUcaChiPlus (ssbccpCupPlusInv y).1).2
      (ssbcTauPlug y)

  let cellsOf : {B // B ∈ ssbccpUcaCollarBoxPlusCells} → List PolyCell3 :=
    fun b => Classical.choose (hCollarPA b.1 b.2).2
  have hCellsOf_spec : ∀ b : {B // B ∈ ssbccpUcaCollarBoxPlusCells},
      IsPolyCellPartition (polyCellSet b.1) (cellsOf b) ∧
      ∀ H ∈ cellsOf b, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn PhiCupPlus A (polyCellSet H) :=
    fun b => Classical.choose_spec (hCollarPA b.1 b.2).2

  let e0 : R3 := BraidClosure.mkR3 1 0 0
  let ne0 : R3 := BraidClosure.mkR3 (-1) 0 0
  let e1 : R3 := BraidClosure.mkR3 0 1 0
  let ne1 : R3 := BraidClosure.mkR3 0 (-1) 0
  let e2 : R3 := BraidClosure.mkR3 0 0 1
  let xyDirs : List R3 := [e0, ne0, e1, ne1]
  let zLevels : List ℝ := [3 / 8, 7 / 16, 1 / 2, 9 / 16, 5 / 8]
  let xyLevels : List ℝ := [11 / 8, 23 / 16, 3 / 2, 25 / 16, 13 / 8]
  let collarCells : List PolyCell3 := ssbccpUcaCollarBoxPlusCells.attach.flatMap cellsOf
  let fixedPlanes : List (R3 × ℝ) :=
    ssbccpUcaBoxPlusCell ++
    zLevels.map (fun c => (e2, c)) ++
    xyLevels.flatMap (fun c => xyDirs.map (fun v => (v, c)))
  let planes_cup : List (R3 × ℝ) := collarCells.flatMap id ++ fixedPlanes

  have hXyDir_le_max : ∀ (y : R3), ∀ v ∈ xyDirs, inner ℝ v y ≤ max (|y 0|) (|y 1|) := by
    intro y v hv
    have h0 := le_max_left (|y 0|) (|y 1|)
    have h1 := le_max_right (|y 0|) (|y 1|)
    simp only [xyDirs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [hInner_mkR3]; linarith [le_abs_self (y 0)]
    · rw [hInner_mkR3]; linarith [neg_le_abs (y 0)]
    · rw [hInner_mkR3]; linarith [le_abs_self (y 1)]
    · rw [hInner_mkR3]; linarith [neg_le_abs (y 1)]

  have hMax_le_of_xyDirs : ∀ (y : R3) (c : ℝ),
      (∀ v ∈ xyDirs, inner ℝ v y ≤ c) → max (|y 0|) (|y 1|) ≤ c := by
    intro y c hall
    have h0p : y 0 ≤ c := by
      have h := hall e0 (by simp [xyDirs]); rw [hInner_mkR3] at h; linarith
    have h0n : -(y 0) ≤ c := by
      have h := hall ne0 (by simp [xyDirs]); rw [hInner_mkR3] at h; linarith
    have h1p : y 1 ≤ c := by
      have h := hall e1 (by simp [xyDirs]); rw [hInner_mkR3] at h; linarith
    have h1n : -(y 1) ≤ c := by
      have h := hall ne1 (by simp [xyDirs]); rw [hInner_mkR3] at h; linarith
    exact max_le (abs_le.mpr ⟨by linarith, h0p⟩) (abs_le.mpr ⟨by linarith, h1p⟩)

  have hMax_lt_of_xyDirs : ∀ (y : R3) (c : ℝ),
      (∀ v ∈ xyDirs, inner ℝ v y < c) → max (|y 0|) (|y 1|) < c := by
    intro y c hall
    have h0p : y 0 < c := by
      have h := hall e0 (by simp [xyDirs]); rw [hInner_mkR3] at h; linarith
    have h0n : -(y 0) < c := by
      have h := hall ne0 (by simp [xyDirs]); rw [hInner_mkR3] at h; linarith
    have h1p : y 1 < c := by
      have h := hall e1 (by simp [xyDirs]); rw [hInner_mkR3] at h; linarith
    have h1n : -(y 1) < c := by
      have h := hall ne1 (by simp [xyDirs]); rw [hInner_mkR3] at h; linarith
    exact max_lt (abs_lt.mpr ⟨by linarith, h0p⟩) (abs_lt.mpr ⟨by linarith, h1p⟩)

  have hExists_xyDir_gt : ∀ (y : R3) (c : ℝ),
      c < max (|y 0|) (|y 1|) → ∃ v ∈ xyDirs, c < inner ℝ v y := by
    intro y c hlt
    by_contra hnot
    push_neg at hnot
    linarith [hMax_le_of_xyDirs y c hnot]

  have hInner_conv : ∀ (v y₀ y : R3) (α : ℝ),
      inner ℝ v ((1 - α) • y₀ + α • y) = (1 - α) * inner ℝ v y₀ + α * inner ℝ v y := by
    intro v y₀ y α
    rw [inner_add_right, inner_smul_right, inner_smul_right]

  have hCellPlanesSpec : ∀ (K : PolyCell3) (y₀ : R3) (s₀ : ℝ),
      s₀ = -1 ∨ s₀ = 0 ∨ s₀ = 1 →
      (interior (polyCellSet K)).Nonempty →
      (∀ p ∈ planes_cup,
        (∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 y)) →
      y₀ ∈ W_loc s₀ →
      y₀ ∈ polyCellSet K →
      polyCellSet K ⊆ polyCellSet ssbccpUcaBoxPlusCell ∧
      (∀ y ∈ polyCellSet K, ssbcTauPlug y ∈ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
      (∀ y ∈ polyCellSet K, ∀ α : ℝ, 0 ≤ α → α < 1 →
        (1 - α) • y₀ + α • y ∈ W_loc s₀) ∧
      (∃ A_cup : R3 →ᵃ[ℝ] R3, Set.EqOn PhiCupPlus A_cup (polyCellSet K)) := by
    intro K y₀ s₀ hs₀_cases hIntK hSignK hy₀_W hy₀_K
    have hStrictLe : ∀ p ∈ planes_cup, inner ℝ p.1 y₀ < p.2 →
        ∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2 := by
      intro p hp hlt
      rcases hSignK p hp with hle | hge
      · exact hle
      · exfalso; linarith [hge y₀ hy₀_K]
    have hStrictGe : ∀ p ∈ planes_cup, p.2 < inner ℝ p.1 y₀ →
        ∀ y ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 y := by
      intro p hp hgt
      rcases hSignK p hp with hle | hge
      · exfalso; linarith [hle y₀ hy₀_K]
      · exact hge

    obtain ⟨hy₀_xy, hy₀_z1, hy₀_z2, hy₀_tau1, hy₀_tau2⟩ := hy₀_W
    have hy₀_box_strict : ∀ p ∈ ssbccpUcaBoxPlusCell, inner ℝ p.1 y₀ < p.2 := by
      intro p hp
      have h0 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hy₀_xy)
      have h1 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hy₀_xy)
      simp only [ssbccpUcaBoxPlusCell, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [hInner_mkR3]; linarith)

    have hK_boxPlus : polyCellSet K ⊆ polyCellSet ssbccpUcaBoxPlusCell := by
      intro y hy p hp
      have hp_cup : p ∈ planes_cup :=
        List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hp))
      exact hStrictLe p hp_cup (hy₀_box_strict p hp) y hy

    have hRay_box : ∀ y ∈ polyCellSet K, ∀ α : ℝ, 0 ≤ α → α < 1 →
        let yα := (1 - α) • y₀ + α • y
        max (|yα 0|) (|yα 1|) < 7 / 4 ∧ 3 / 8 < yα 2 ∧ yα 2 < 7 / 8 := by
      intro y hy α hα0 hα1
      dsimp only
      obtain ⟨hy_xy, hy_z1, hy_z2⟩ := (hBoxPlus_iff y).mp (hK_boxPlus hy)
      have h0_y₀ := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hy₀_xy)
      have h1_y₀ := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hy₀_xy)
      have h0_y := abs_le.mp (le_trans (le_max_left _ _) hy_xy)
      have h1_y := abs_le.mp (le_trans (le_max_right _ _) hy_xy)
      have hc0 : ((1 - α) • y₀ + α • y) 0 = (1 - α) * y₀ 0 + α * y 0 := rfl
      have hc1 : ((1 - α) • y₀ + α • y) 1 = (1 - α) * y₀ 1 + α * y 1 := rfl
      have hc2 : ((1 - α) • y₀ + α • y) 2 = (1 - α) * y₀ 2 + α * y 2 := rfl
      refine ⟨max_lt (abs_lt.mpr ⟨?_, ?_⟩) (abs_lt.mpr ⟨?_, ?_⟩), ?_, ?_⟩
      · rw [hc0]; nlinarith
      · rw [hc0]; nlinarith
      · rw [hc1]; nlinarith
      · rw [hc1]; nlinarith
      · rw [hc2]; nlinarith
      · rw [hc2]; nlinarith

    let a_lo : ℝ := 1 / 2 + (s₀ - 1) / 16
    let b_lo : ℝ := 3 / 2 - (s₀ - 1) / 16
    let a_hi : ℝ := 1 / 2 + (s₀ + 1) / 16
    let b_hi : ℝ := 3 / 2 - (s₀ + 1) / 16

    have ha_lo_mem : a_lo ∈ zLevels := by
      rcases hs₀_cases with rfl | rfl | rfl <;>
        (dsimp only [a_lo, zLevels]; simp only [List.mem_cons, List.not_mem_nil, or_false]; norm_num)
    have ha_hi_mem : a_hi ∈ zLevels := by
      rcases hs₀_cases with rfl | rfl | rfl <;>
        (dsimp only [a_hi, zLevels]; simp only [List.mem_cons, List.not_mem_nil, or_false]; norm_num)
    have hb_lo_mem : b_lo ∈ xyLevels := by
      rcases hs₀_cases with rfl | rfl | rfl <;>
        (dsimp only [b_lo, xyLevels]; simp only [List.mem_cons, List.not_mem_nil, or_false]; norm_num)
    have hb_hi_mem : b_hi ∈ xyLevels := by
      rcases hs₀_cases with rfl | rfl | rfl <;>
        (dsimp only [b_hi, xyLevels]; simp only [List.mem_cons, List.not_mem_nil, or_false]; norm_num)

    have hZPlane_mem : ∀ c ∈ zLevels, (e2, c) ∈ planes_cup := fun c hc =>
      List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    have hXyPlane_mem : ∀ c ∈ xyLevels, ∀ v ∈ xyDirs, (v, c) ∈ planes_cup := fun c hc v hv =>
      List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨v, hv, rfl⟩⟩))

    have hy₀_abs2 : |y₀ 2| = y₀ 2 := abs_of_nonneg (by linarith)
    have hy₀_tau_unfold : ssbcTauPlug y₀ =
        16 * min (y₀ 2 - 1 / 2) (3 / 2 - max (|y₀ 0|) (|y₀ 1|)) := by
      unfold ssbcTauPlug; rw [hy₀_abs2]

    
    have hy₀_gt_alo : a_lo < inner ℝ e2 y₀ := by
      dsimp only [e2]; rw [hInner_mkR3]
      have hmin := min_le_left (y₀ 2 - 1 / 2) (3 / 2 - max (|y₀ 0|) (|y₀ 1|))
      dsimp only [a_lo]; linarith [hy₀_tau1, hy₀_tau_unfold]
    have hy₀_lt_blo : max (|y₀ 0|) (|y₀ 1|) < b_lo := by
      have hmin := min_le_right (y₀ 2 - 1 / 2) (3 / 2 - max (|y₀ 0|) (|y₀ 1|))
      dsimp only [b_lo]; linarith [hy₀_tau1, hy₀_tau_unfold]

    have hK_ge_alo : ∀ y ∈ polyCellSet K, a_lo ≤ y 2 := by
      intro y hy
      have h := hStrictGe (e2, a_lo) (hZPlane_mem a_lo ha_lo_mem) hy₀_gt_alo y hy
      dsimp only [e2] at h; rw [hInner_mkR3] at h; linarith
    have hK_le_blo : ∀ y ∈ polyCellSet K, max (|y 0|) (|y 1|) ≤ b_lo := by
      intro y hy
      refine hMax_le_of_xyDirs y b_lo (fun v hv => ?_)
      have hv_lt : inner ℝ v y₀ < b_lo := lt_of_le_of_lt (hXyDir_le_max y₀ v hv) hy₀_lt_blo
      exact hStrictLe (v, b_lo) (hXyPlane_mem b_lo hb_lo_mem v hv) hv_lt y hy

    have hK_tau_lo : ∀ y ∈ polyCellSet K, s₀ - 1 ≤ ssbcTauPlug y := by
      intro y hy
      have hy_pos : 0 < y 2 := hBoxPlusPos y (hK_boxPlus hy)
      unfold ssbcTauPlug
      rw [abs_of_pos hy_pos]
      have h1 := hK_ge_alo y hy
      have h2 := hK_le_blo y hy
      have hmin : (s₀ - 1) / 16 ≤ min (y 2 - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) :=
        le_min (by dsimp only [a_lo] at h1; linarith) (by dsimp only [b_lo] at h2; linarith)
      linarith

    have hRay_tau_lo : ∀ y ∈ polyCellSet K, ∀ α : ℝ, 0 ≤ α → α < 1 →
        s₀ - 1 < ssbcTauPlug ((1 - α) • y₀ + α • y) := by
      intro y hy α hα0 hα1
      let yα := (1 - α) • y₀ + α • y
      obtain ⟨_, hα_z1, _⟩ := hRay_box y hy α hα0 hα1
      have hα_pos : 0 < yα 2 := by linarith
      have hα_z_gt : a_lo < yα 2 := by
        have hc2 : yα 2 = (1 - α) * y₀ 2 + α * y 2 := rfl
        have h0_gt : a_lo < y₀ 2 := by
          dsimp only [e2] at hy₀_gt_alo; rw [hInner_mkR3] at hy₀_gt_alo; linarith
        have hy_ge := hK_ge_alo y hy
        rw [hc2]; nlinarith
      have hα_xy_lt : max (|yα 0|) (|yα 1|) < b_lo := by
        refine hMax_lt_of_xyDirs yα b_lo (fun v hv => ?_)
        have hv0 : inner ℝ v y₀ < b_lo := lt_of_le_of_lt (hXyDir_le_max y₀ v hv) hy₀_lt_blo
        have hvy : inner ℝ v y ≤ b_lo := le_trans (hXyDir_le_max y v hv) (hK_le_blo y hy)
        rw [hInner_conv v y₀ y α]
        nlinarith
      unfold ssbcTauPlug
      rw [abs_of_pos hα_pos]
      have hmin : (s₀ - 1) / 16 < min (yα 2 - 1 / 2) (3 / 2 - max (|yα 0|) (|yα 1|)) :=
        lt_min (by dsimp only [a_lo] at hα_z_gt; linarith)
          (by dsimp only [b_lo] at hα_xy_lt; linarith)
      linarith

    
    have hHi_split : y₀ 2 < a_hi ∨ b_hi < max (|y₀ 0|) (|y₀ 1|) := by
      by_contra hnot
      push_neg at hnot
      have hmin : (s₀ + 1) / 16 ≤ min (y₀ 2 - 1 / 2) (3 / 2 - max (|y₀ 0|) (|y₀ 1|)) :=
        le_min (by dsimp only [a_hi] at hnot; linarith [hnot.1])
          (by dsimp only [b_hi] at hnot; linarith [hnot.2])
      linarith [hy₀_tau2, hy₀_tau_unfold]

    have hK_and_Ray_hi :
        (∀ y ∈ polyCellSet K, ssbcTauPlug y ≤ s₀ + 1) ∧
        (∀ y ∈ polyCellSet K, ∀ α : ℝ, 0 ≤ α → α < 1 →
          ssbcTauPlug ((1 - α) • y₀ + α • y) < s₀ + 1) := by
      rcases hHi_split with hz_lt | hxy_gt
      · have hy₀_e2_lt : inner ℝ e2 y₀ < a_hi := by
          dsimp only [e2]; rw [hInner_mkR3]; linarith
        have hK_le_ahi : ∀ y ∈ polyCellSet K, y 2 ≤ a_hi := by
          intro y hy
          have h := hStrictLe (e2, a_hi) (hZPlane_mem a_hi ha_hi_mem) hy₀_e2_lt y hy
          dsimp only [e2] at h; rw [hInner_mkR3] at h; linarith
        refine ⟨?_, ?_⟩
        · intro y hy
          have hy_pos : 0 < y 2 := hBoxPlusPos y (hK_boxPlus hy)
          unfold ssbcTauPlug; rw [abs_of_pos hy_pos]
          have hmin := min_le_left (y 2 - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|))
          have hz_le := hK_le_ahi y hy
          dsimp only [a_hi] at hz_le; linarith
        · intro y hy α hα0 hα1
          let yα := (1 - α) • y₀ + α • y
          obtain ⟨_, hα_z1, _⟩ := hRay_box y hy α hα0 hα1
          have hα_pos : 0 < yα 2 := by linarith
          have hc2 : yα 2 = (1 - α) * y₀ 2 + α * y 2 := rfl
          have hz_le := hK_le_ahi y hy
          have hα_lt : yα 2 < a_hi := by rw [hc2]; nlinarith
          unfold ssbcTauPlug; rw [abs_of_pos hα_pos]
          have hmin := min_le_left (yα 2 - 1 / 2) (3 / 2 - max (|yα 0|) (|yα 1|))
          dsimp only [a_hi] at hα_lt; linarith
      · obtain ⟨v, hv_mem, hv_gt⟩ := hExists_xyDir_gt y₀ b_hi hxy_gt
        have hK_ge_bhi : ∀ y ∈ polyCellSet K, b_hi ≤ inner ℝ v y :=
          hStrictGe (v, b_hi) (hXyPlane_mem b_hi hb_hi_mem v hv_mem) hv_gt
        refine ⟨?_, ?_⟩
        · intro y hy
          have hmax_ge : b_hi ≤ max (|y 0|) (|y 1|) :=
            le_trans (hK_ge_bhi y hy) (hXyDir_le_max y v hv_mem)
          unfold ssbcTauPlug
          have hmin := min_le_right (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|))
          dsimp only [b_hi] at hmax_ge; linarith
        · intro y hy α hα0 hα1
          let yα := (1 - α) • y₀ + α • y
          have hv_y := hK_ge_bhi y hy
          have hv_yα : b_hi < inner ℝ v yα := by
            dsimp only [yα]; rw [hInner_conv v y₀ y α]; nlinarith
          have hmax_gt : b_hi < max (|yα 0|) (|yα 1|) :=
            lt_of_lt_of_le hv_yα (hXyDir_le_max yα v hv_mem)
          unfold ssbcTauPlug
          have hmin := min_le_right (|yα 2| - 1 / 2) (3 / 2 - max (|yα 0|) (|yα 1|))
          dsimp only [b_hi] at hmax_gt; linarith

    have hK_tauBand : ∀ y ∈ polyCellSet K, ssbcTauPlug y ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
      fun y hy => ⟨hK_tau_lo y hy, hK_and_Ray_hi.1 y hy⟩

    have hK_ray : ∀ y ∈ polyCellSet K, ∀ α : ℝ, 0 ≤ α → α < 1 →
        (1 - α) • y₀ + α • y ∈ W_loc s₀ := by
      intro y hy α hα0 hα1
      obtain ⟨hb1, hb2, hb3⟩ := hRay_box y hy α hα0 hα1
      exact ⟨hb1, hb2, hb3, hRay_tau_lo y hy α hα0 hα1, hK_and_Ray_hi.2 y hy α hα0 hα1⟩

    
    obtain ⟨y_star, hy_star_int⟩ := hIntK
    have hy_star_K : y_star ∈ polyCellSet K := interior_subset hy_star_int
    have hy_star_le2 : ssbcTauPlug y_star ≤ 2 := by
      have hhi := hK_and_Ray_hi.1 y_star hy_star_K
      rcases hs₀_cases with rfl | rfl | rfl <;> linarith
    have hy_star_cover : y_star ∈ {y : R3 | ∃ B ∈ ssbccpUcaCollarBoxPlusCells, y ∈ polyCellSet B} := by
      rw [← hCollarCover]
      exact ⟨hK_boxPlus hy_star_K, hy_star_le2⟩
    rcases hy_star_cover with ⟨B_star, hB_star_mem, hy_star_B⟩
    let b_star : {B // B ∈ ssbccpUcaCollarBoxPlusCells} := ⟨B_star, hB_star_mem⟩
    have hy_star_part : y_star ∈ {x : R3 | ∃ H ∈ cellsOf b_star, x ∈ polyCellSet H} := by
      rw [← (hCellsOf_spec b_star).1.2.2]
      exact hy_star_B
    rcases hy_star_part with ⟨H_star, hH_star_mem, hy_star_H⟩
    obtain ⟨A_cup, hA_cup_H⟩ := (hCellsOf_spec b_star).2 H_star hH_star_mem
    have hH_in_collar : H_star ∈ collarCells :=
      List.mem_flatMap.mpr ⟨b_star, List.mem_attach _ _, hH_star_mem⟩
    have hKH_sub : polyCellSet K ⊆ polyCellSet H_star := by
      refine hToolSub K H_star y_star hy_star_int hy_star_H (fun p hp => ?_)
      have hp_cup : p ∈ planes_cup :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨H_star, hH_in_collar, hp⟩)
      exact hSignK p hp_cup
    exact ⟨hK_boxPlus, hK_tauBand, hK_ray, ⟨A_cup, hA_cup_H.mono hKH_sub⟩⟩

  
  
  
  obtain ⟨hCont_E, cells_E0, hPart_E0, hAff_E0⟩ := hPA_E
  let plugCells : List PolyCell3 := ocSplitPolyCellsMany planes_cup cells_E0
  obtain ⟨hPart_plug, hRef_plug, hSign_plug⟩ := hSplit ssbcPlugBox planes_cup cells_E0 hPart_E0

  have hAff_plug : ∀ K ∈ plugCells, ∃ A : R3 →ᵃ[ℝ] (Fin N.n → ℝ), Set.EqOn E_cup A (polyCellSet K) := by
    intro K hK
    obtain ⟨H, hH, hKH⟩ := hRef_plug K hK
    obtain ⟨A, hA⟩ := hAff_E0 H hH
    exact ⟨A, hA.mono hKH⟩

  have hInv_all := hToolInv ssbcPlugBox N.n E_cup plugCells hPart_plug hInj_E hAff_plug
  let A_inv : {K // K ∈ plugCells} → ((Fin N.n → ℝ) →ᵃ[ℝ] R3) :=
    fun k => Classical.choose (hInv_all k.1 k.2)
  let I_cell : {K // K ∈ plugCells} → List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ) :=
    fun k => Classical.choose (Classical.choose_spec (hInv_all k.1 k.2))
  have hCellInv_spec : ∀ k : {K // K ∈ plugCells},
      (∀ y ∈ polyCellSet k.1, A_inv k (E_cup y) = y) ∧
      (∀ w : Fin N.n → ℝ, (∀ u ∈ I_cell k, u w ≤ 0) ↔ w ∈ E_cup '' polyCellSet k.1) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hInv_all k.1 k.2))

  let Qs_cup : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)) := plugCells.attach.map I_cell
  let Λ_cup : List (Fin N.n → ℝ) :=
    (Qs_cup.flatMap id).map (fun (u : (Fin N.n → ℝ) →ᵃ[ℝ] ℝ) (i : Fin N.n) => u (Pi.single i 1))

  have hPlugInv_eq : ∀ x ∈ ssbcPlugBox, ssbccpPlugInv E_cup (E_cup x) = x := by
    intro x hx
    have hex : ∃ x' ∈ ssbcPlugBox, E_cup x' = E_cup x := ⟨x, hx, rfl⟩
    have hval : ssbccpPlugInv E_cup (E_cup x) = Classical.choose hex := by
      unfold ssbccpPlugInv
      exact dif_pos hex
    obtain ⟨hx', hEq'⟩ := Classical.choose_spec hex
    exact hval.trans (hInj_E hx' hx hEq')

  refine ⟨Λ_cup, ?_⟩
  intro x₀ hx₀ hx₀_z s₀ hs₀
  dsimp only
  have hs₀_cases : s₀ = -1 ∨ s₀ = 0 ∨ s₀ = 1 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs₀
  have hs₀_Icc : s₀ ∈ Set.Icc (-2 : ℝ) 2 := by
    rcases hs₀_cases with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hSub_band : Set.Icc (s₀ - 1) (s₀ + 1) ⊆ Set.Icc (-2 : ℝ) 2 := by
    rintro τ ⟨h1, h2⟩
    rcases hs₀_cases with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩

  
  let y₀ : R3 := ssbccpCupPlusFwd x₀ s₀
  have hx₀_box : x₀ ∈ ssbcPlugBox := hCupSubBox hx₀
  have hv_pt_mem : E_cup x₀ ∈ S_all := hCup_sub ⟨x₀, hx₀, rfl⟩
  have hy₀_box : y₀ ∈ ssbcPlugBox := hFwdInBox x₀ hx₀ s₀ hs₀_Icc
  have hBall_eq_y₀ : B_all (E_cup x₀, s₀) = E_cup y₀ := hFwd_eq x₀ hx₀ s₀ hs₀_Icc

  have hTau_y₀ : ssbcTauPlug y₀ = s₀ := by
    have hmem : E_cup y₀ ∈ B_all '' (S_all ×ˢ ({s₀} : Set ℝ)) :=
      ⟨(E_cup x₀, s₀), ⟨hv_pt_mem, rfl⟩, hBall_eq_y₀⟩
    have hsing_sub : ({s₀} : Set ℝ) ⊆ Set.Icc (-2 : ℝ) 2 := by
      intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hs₀_Icc
    exact Set.mem_singleton_iff.mp ((hTau_iff y₀ hy₀_box {s₀} hsing_sub).mp hmem)

  have hy₀_z_bounds : 0 ≤ y₀ 2 ∧ y₀ 2 ≤ 13 / 16 := by
    dsimp only [y₀, ssbccpCupPlusFwd]
    by_cases hLid : x₀ 2 = 1 / 2 ∧ max (|x₀ 0|) (|x₀ 1|) ≤ 3 / 2
    · rw [if_pos hLid]
      by_cases hr1 : max (|x₀ 0|) (|x₀ 1|) ≤ 1
      · rw [if_pos hr1]
        change 0 ≤ 1 / 2 + s₀ / 2 / 8 ∧ 1 / 2 + s₀ / 2 / 8 ≤ 13 / 16
        rcases hs₀_cases with rfl | rfl | rfl <;> constructor <;> norm_num
      · rw [if_neg hr1]
        change 0 ≤ 1 / 2 + s₀ / 2 / 8 ∧ 1 / 2 + s₀ / 2 / 8 ≤ 13 / 16
        rcases hs₀_cases with rfl | rfl | rfl <;> constructor <;> norm_num
    · rw [if_neg hLid]
      change 0 ≤ ssbccpZWall34 (x₀ 2) (s₀ / 2) ∧ ssbccpZWall34 (x₀ 2) (s₀ / 2) ≤ 13 / 16
      have hx₀_ge12 : 1 / 2 ≤ x₀ 2 := by
        rcases hx₀ with ⟨hxy, hz⟩ | ⟨_, hz1, _⟩
        · exact False.elim (hLid ⟨hz, hxy⟩)
        · exact hz1
      unfold ssbccpZWall34
      by_cases hz34 : 3 / 4 ≤ x₀ 2
      · rw [if_pos hz34]; exact ⟨by linarith, hx₀_z⟩
      · rw [if_neg hz34]
        by_cases htp : 0 ≤ s₀ / 2
        · rw [if_pos htp]
          exact ⟨le_min (by linarith) (by linarith),
            le_trans (min_le_right _ _) (by linarith)⟩
        · rw [if_neg htp]
          have hs₀_ge : -1 ≤ s₀ := by
            rcases hs₀_cases with rfl | rfl | rfl <;> norm_num
          exact ⟨le_trans (by linarith) (le_max_left _ _),
            max_le (by linarith) (by linarith)⟩

  have hy₀_W : y₀ ∈ W_loc s₀ := by
    have hs₀_ge : -1 ≤ s₀ := by rcases hs₀_cases with rfl | rfl | rfl <;> norm_num
    have htau_unfold : 16 * min (y₀ 2 - 1 / 2) (3 / 2 - max (|y₀ 0|) (|y₀ 1|)) = s₀ := by
      have h := hTau_y₀
      unfold ssbcTauPlug at h
      rwa [abs_of_nonneg hy₀_z_bounds.1] at h
    have hmin1 := min_le_left (y₀ 2 - 1 / 2) (3 / 2 - max (|y₀ 0|) (|y₀ 1|))
    have hmin2 := min_le_right (y₀ 2 - 1 / 2) (3 / 2 - max (|y₀ 0|) (|y₀ 1|))
    exact ⟨by linarith, by linarith, by linarith [hy₀_z_bounds.2],
      by linarith [hTau_y₀], by linarith [hTau_y₀]⟩

  
  let c₀ : ℝ × ℝ := ssbccpUcaChiPlus x₀
  let χ_loc : (Fin N.n → ℝ) → ℝ × ℝ := fun p =>
    let q := ssbccpUcaChiPlus (ssbccpPlugInv E_cup p)
    (q.1 - c₀.1, q.2 - c₀.2)

  have hPA_box : IsZHChartPAOn (polyCellSet (ssbccpBoxCell 2 1)) E_cup := by
    rw [hBoxCell_eq]
    exact ⟨hCont_E, cells_E0, hPart_E0, hAff_E0⟩
  have hInj_box : Set.InjOn E_cup (polyCellSet (ssbccpBoxCell 2 1)) := by
    rwa [hBoxCell_eq]
  have hMaps_box : Set.MapsTo E_cup (polyCellSet (ssbccpBoxCell 2 1)) N.carrier := by
    rwa [hBoxCell_eq]

  obtain ⟨V_loc, hV_open, hV_inter⟩ :=
    hEngOpen N (ssbccpBoxCell 2 1) E_cup hStarN hIntBoxNe hPA_box hInj_box hMaps_box
      (W_loc s₀) (hW_open s₀) (hW_sub_int s₀)

  
  have h31a : χ_loc (E_cup x₀) = (0, 0) := by
    dsimp only [χ_loc, c₀]
    rw [hPlugInv_eq x₀ hx₀_box]
    exact Prod.ext (sub_self _) (sub_self _)

  have h31c : B_all (E_cup x₀, s₀) ∈ V_loc := by
    rw [hBall_eq_y₀]
    have hmem : E_cup y₀ ∈ V_loc ∩ N.carrier := by
      rw [hV_inter]
      exact ⟨y₀, hy₀_W, rfl⟩
    exact hmem.1

  have h31d : V_loc ∩ N.carrier ⊆ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) := by
    rw [hV_inter]
    rintro _ ⟨y, hyW, rfl⟩
    have hy_box : y ∈ ssbcPlugBox := hBoxPlusSub (hW_sub_boxPlus s₀ hyW)
    have htau_band : ssbcTauPlug y ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
      ⟨le_of_lt hyW.2.2.2.1, le_of_lt hyW.2.2.2.2⟩
    exact (hTau_iff y hy_box (Set.Icc (s₀ - 1) (s₀ + 1)) hSub_band).mpr htau_band

  
  have hCl_sub : closure (V_loc ∩ N.carrier) ⊆ E_cup '' polyCellSet ssbccpUcaBoxPlusCell := by
    have hCompImg : IsCompact (E_cup '' polyCellSet ssbccpUcaBoxPlusCell) :=
      hBoxPlusComp.image_of_continuousOn (hCont_E.mono hBoxPlusSub)
    refine hCompImg.isClosed.closure_subset_iff.mpr ?_
    rw [hV_inter]
    exact Set.image_mono (hW_sub_boxPlus s₀)

  let Φ_chart : (Fin N.n → ℝ) → R3 := fun w =>
    BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)

  have hChart_eq : ∀ y ∈ polyCellSet ssbccpUcaBoxPlusCell,
      ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 →
      Φ_chart (E_cup y) = PhiCupPlus y - BraidClosure.mkR3 c₀.1 c₀.2 s₀ := by
    intro y hy htau
    have hy_box : y ∈ ssbcPlugBox := hBoxPlusSub hy
    have hy_pos : 0 < y 2 := hBoxPlusPos y hy
    obtain ⟨hτ_eq, hπ_eq⟩ := hInv_eval y hy_box htau hy_pos
    have hx_inv_box : (ssbccpCupPlusInv y).1 ∈ ssbcPlugBox :=
      hCupSubBox (hInvInCup y hy)
    have hplug_inv : ssbccpPlugInv E_cup (π_surf (E_cup y)) = (ssbccpCupPlusInv y).1 := by
      rw [hπ_eq]
      exact hPlugInv_eq _ hx_inv_box
    refine hR3_ext ?_ ?_ ?_
    · change (χ_loc (π_surf (E_cup y))).1 = (ssbccpUcaChiPlus (ssbccpCupPlusInv y).1).1 - c₀.1
      dsimp only [χ_loc]; rw [hplug_inv]
    · change (χ_loc (π_surf (E_cup y))).2 = (ssbccpUcaChiPlus (ssbccpCupPlusInv y).1).2 - c₀.2
      dsimp only [χ_loc]; rw [hplug_inv]
    · change τ_B (E_cup y) - s₀ = ssbcTauPlug y - s₀
      rw [hτ_eq]

  
  have h31f : Set.InjOn Φ_chart
      (closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) := by
    rintro w₁ ⟨hw₁_cl, hw₁_band⟩ w₂ ⟨hw₂_cl, hw₂_band⟩ hEq
    rcases hCl_sub hw₁_cl with ⟨y₁, hy₁_bp, rfl⟩
    rcases hCl_sub hw₂_cl with ⟨y₂, hy₂_bp, rfl⟩
    have hw₁_full : E_cup y₁ ∈ B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) 2) :=
      Set.image_mono (Set.prod_mono_right hSub_band) hw₁_band
    have hw₂_full : E_cup y₂ ∈ B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) 2) :=
      Set.image_mono (Set.prod_mono_right hSub_band) hw₂_band
    have htau₁ : ssbcTauPlug y₁ ∈ Set.Icc (-2 : ℝ) 2 :=
      (hTau_iff y₁ (hBoxPlusSub hy₁_bp) (Set.Icc (-2 : ℝ) 2) Set.Subset.rfl).mp hw₁_full
    have htau₂ : ssbcTauPlug y₂ ∈ Set.Icc (-2 : ℝ) 2 :=
      (hTau_iff y₂ (hBoxPlusSub hy₂_bp) (Set.Icc (-2 : ℝ) 2) Set.Subset.rfl).mp hw₂_full
    have hτ_same : τ_B (E_cup y₁) = τ_B (E_cup y₂) := by
      have h2 : Φ_chart (E_cup y₁) 2 = Φ_chart (E_cup y₂) 2 := congrArg (fun u : R3 => u 2) hEq
      change τ_B (E_cup y₁) - s₀ = τ_B (E_cup y₂) - s₀ at h2
      linarith
    have hChart_diff := (hChart_eq y₁ hy₁_bp htau₁).symm.trans (hEq.trans (hChart_eq y₂ hy₂_bp htau₂))
    have hChi_same :
        ssbccpUcaChiPlus (ssbccpCupPlusInv y₁).1 = ssbccpUcaChiPlus (ssbccpCupPlusInv y₂).1 := by
      have h0 : (PhiCupPlus y₁ - BraidClosure.mkR3 c₀.1 c₀.2 s₀) 0 =
          (PhiCupPlus y₂ - BraidClosure.mkR3 c₀.1 c₀.2 s₀) 0 :=
        congrArg (fun u : R3 => u 0) hChart_diff
      have h1 : (PhiCupPlus y₁ - BraidClosure.mkR3 c₀.1 c₀.2 s₀) 1 =
          (PhiCupPlus y₂ - BraidClosure.mkR3 c₀.1 c₀.2 s₀) 1 :=
        congrArg (fun u : R3 => u 1) hChart_diff
      change (ssbccpUcaChiPlus (ssbccpCupPlusInv y₁).1).1 - c₀.1 =
        (ssbccpUcaChiPlus (ssbccpCupPlusInv y₂).1).1 - c₀.1 at h0
      change (ssbccpUcaChiPlus (ssbccpCupPlusInv y₁).1).2 - c₀.2 =
        (ssbccpUcaChiPlus (ssbccpCupPlusInv y₂).1).2 - c₀.2 at h1
      exact Prod.ext (by linarith) (by linarith)
    have hInv1_same : (ssbccpCupPlusInv y₁).1 = (ssbccpCupPlusInv y₂).1 := by
      calc (ssbccpCupPlusInv y₁).1
          = ssbccpUcaChiPlusInv (ssbccpUcaChiPlus (ssbccpCupPlusInv y₁).1) :=
            (hChiLeft _ (hInvInCup y₁ hy₁_bp)).symm
        _ = ssbccpUcaChiPlusInv (ssbccpUcaChiPlus (ssbccpCupPlusInv y₂).1) := by rw [hChi_same]
        _ = (ssbccpCupPlusInv y₂).1 := hChiLeft _ (hInvInCup y₂ hy₂_bp)
    have hπ_same : π_surf (E_cup y₁) = π_surf (E_cup y₂) := by
      rw [(hInv_eval y₁ (hBoxPlusSub hy₁_bp) htau₁ (hBoxPlusPos y₁ hy₁_bp)).2,
          (hInv_eval y₂ (hBoxPlusSub hy₂_bp) htau₂ (hBoxPlusPos y₂ hy₂_bp)).2, hInv1_same]
    rcases hw₁_full with ⟨q₁, hq₁, hEq₁⟩
    rcases hw₂_full with ⟨q₂, hq₂, hEq₂⟩
    have hRecons₁ : E_cup y₁ = B_all (π_surf (E_cup y₁), τ_B (E_cup y₁)) := by
      rw [← hEq₁, (hColInv q₁ hq₁).1, (hColInv q₁ hq₁).2]
    have hRecons₂ : E_cup y₂ = B_all (π_surf (E_cup y₂), τ_B (E_cup y₂)) := by
      rw [← hEq₂, (hColInv q₂ hq₂).1, (hColInv q₂ hq₂).2]
    rw [hRecons₁, hRecons₂, hπ_same, hτ_same]

  
  have h31e : ∀ t ∈ N.tets, ∀ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
      Convex ℝ C → B_all (E_cup x₀, s₀) ∈ C →
      (∀ ℓ ∈ Λ_cup, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
      C ⊆ closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
      ∃ A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3,
        ∀ w ∈ C, A_loc w = Φ_chart w := by
    intro t ht C hC hConvC hw₀C hSignC
    let w₀ : Fin N.n → ℝ := B_all (E_cup x₀, s₀)
    have hSum1 : ∀ w ∈ C, ∑ i : Fin N.n, w i = 1 :=
      fun w hw => (hC hw).2.1
    have hInitSeg : ∀ w ∈ C, ∃ ε > 0, ∀ α ∈ Set.Icc (0 : ℝ) ε,
        ∃ I ∈ Qs_cup, ∀ u ∈ I, u ((1 - α) • w₀ + α • w) ≤ 0 := by
      intro w hw
      let γ : ℝ → (Fin N.n → ℝ) := fun α => (1 - α) • w₀ + α • w
      have hCont_γ : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have h0_mem : (0 : ℝ) ∈ γ ⁻¹' V_loc := by
        change (1 - (0 : ℝ)) • w₀ + (0 : ℝ) • w ∈ V_loc
        simpa using h31c
      obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
        Metric.isOpen_iff.mp (hV_open.preimage hCont_γ) 0 h0_mem
      refine ⟨min (1 / 2 : ℝ) (δ₀ / 2), lt_min (by norm_num) (by linarith), ?_⟩
      rintro α ⟨hα0, hα_le⟩
      have hα_lt_δ : α ∈ Metric.ball (0 : ℝ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hα0]
        linarith [min_le_right (1 / 2 : ℝ) (δ₀ / 2)]
      have hγ_V : γ α ∈ V_loc := hδ₀_ball hα_lt_δ
      have hα_le1 : α ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (δ₀ / 2)]
      have hγ_C : γ α ∈ C := hConvC hw₀C hw (by linarith) hα0 (by ring)
      have hγ_N : γ α ∈ N.carrier := ⟨t, ht, hC hγ_C⟩
      have hγ_img : γ α ∈ E_cup '' W_loc s₀ := by
        rw [← hV_inter]
        exact ⟨hγ_V, hγ_N⟩
      rcases hγ_img with ⟨y, hyW, hEy⟩
      have hy_box : y ∈ ssbcPlugBox := hBoxPlusSub (hW_sub_boxPlus s₀ hyW)
      have hy_part : y ∈ {x : R3 | ∃ K ∈ plugCells, x ∈ polyCellSet K} := by
        rw [← hPart_plug.2.2]
        exact hy_box
      rcases hy_part with ⟨K, hK_mem, hyK⟩
      let k : {K // K ∈ plugCells} := ⟨K, hK_mem⟩
      exact ⟨I_cell k, List.mem_map.mpr ⟨k, List.mem_attach _ _, rfl⟩,
        ((hCellInv_spec k).2 (γ α)).mpr ⟨y, hyK, hEy⟩⟩

    obtain ⟨I_star, hI_star_mem, hI_star_le⟩ :=
      hToolConv N.n C w₀ Qs_cup hConvC hw₀C hSum1 hSignC hInitSeg
    rcases List.mem_map.mp hI_star_mem with ⟨k_star, _, rfl⟩

    have hCell_sub_box : polyCellSet k_star.1 ⊆ ssbcPlugBox := by
      intro y hy
      rw [hPart_plug.2.2]
      exact ⟨k_star.1, k_star.2, hy⟩

    have hC_sub_cell : ∀ w ∈ C, w ∈ E_cup '' polyCellSet k_star.1 :=
      fun w hw => ((hCellInv_spec k_star).2 w).mp (hI_star_le w hw)

    rcases hC_sub_cell w₀ hw₀C with ⟨y₀', hy₀'_K, hEy₀'⟩
    have hy₀'_eq : y₀' = y₀ :=
      hInj_E (hCell_sub_box hy₀'_K) hy₀_box (hEy₀'.trans hBall_eq_y₀)
    have hy₀_K : y₀ ∈ polyCellSet k_star.1 := hy₀'_eq ▸ hy₀'_K

    obtain ⟨hK_boxPlus, hK_tauBand, hK_ray, ⟨A_cup, hA_cup_eq⟩⟩ :=
      hCellPlanesSpec k_star.1 y₀ s₀ hs₀_cases
        (hPart_plug.1 k_star.1 k_star.2) (hSign_plug k_star.1 k_star.2) hy₀_W hy₀_K

    refine ⟨?_, ?_⟩
    · intro w hw
      rcases hC_sub_cell w hw with ⟨y, hy_K, rfl⟩
      have hy_box : y ∈ ssbcPlugBox := hCell_sub_box hy_K
      have hBand_mem : E_cup y ∈ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) :=
        (hTau_iff y hy_box (Set.Icc (s₀ - 1) (s₀ + 1)) hSub_band).mpr (hK_tauBand y hy_K)
      have hCl_mem : E_cup y ∈ closure (V_loc ∩ N.carrier) := by
        rw [hV_inter, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ_y, hδ_y_pos, hδ_y_cont⟩ :=
          Metric.continuousOn_iff.mp hCont_E y hy_box ε hε
        let D : ℝ := ‖y₀ - y‖ + 1
        have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg (y₀ - y)]
        let θ : ℝ := min (1 / 2 : ℝ) (δ_y / (2 * D))
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ_y_pos (by linarith))
        have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let α : ℝ := 1 - θ
        let z : R3 := (1 - α) • y₀ + α • y
        have hz_W : z ∈ W_loc s₀ := hK_ray y hy_K α (by dsimp only [α]; linarith)
          (by dsimp only [α]; linarith)
        have hz_box : z ∈ ssbcPlugBox := hBoxPlusSub (hW_sub_boxPlus s₀ hz_W)
        have hz_diff : z - y = θ • (y₀ - y) := by
          dsimp only [z, α]; module
        have hdist_lt : dist z y < δ_y := by
          rw [dist_eq_norm, hz_diff, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
          have h1 : θ * ‖y₀ - y‖ ≤ θ * D :=
            mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) (le_of_lt hθ_pos)
          have h2 : θ * D ≤ (δ_y / (2 * D)) * D :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hD_pos)
          have h3 : (δ_y / (2 * D)) * D = δ_y / 2 := by
            have hD_ne : D ≠ 0 := ne_of_gt hD_pos
            field_simp [hD_ne]
          linarith
        exact ⟨E_cup z, ⟨z, hz_W, rfl⟩,
          by rw [dist_comm]; exact hδ_y_cont z hz_box hdist_lt⟩
      exact ⟨hCl_mem, hBand_mem⟩
    · let A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3 :=
        (A_cup.comp (A_inv k_star)) +
          AffineMap.const ℝ (Fin N.n → ℝ) (-BraidClosure.mkR3 c₀.1 c₀.2 s₀)
      refine ⟨A_loc, fun w hw => ?_⟩
      rcases hC_sub_cell w hw with ⟨y, hy_K, rfl⟩
      have htau_y : ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 := hSub_band (hK_tauBand y hy_K)
      rw [hChart_eq y (hK_boxPlus hy_K) htau_y]
      change A_cup (A_inv k_star (E_cup y)) + (-BraidClosure.mkR3 c₀.1 c₀.2 s₀) =
        PhiCupPlus y - BraidClosure.mkR3 c₀.1 c₀.2 s₀
      rw [(hCellInv_spec k_star).1 y hy_K, ← hA_cup_eq hy_K, sub_eq_add_neg]

  
  have h31g : ∀ r > 0, ∃ δ > 0,
      Metric.ball (0 : R3) δ ⊆
        Φ_chart '' (Metric.ball (B_all (E_cup x₀, s₀)) r ∩ N.carrier ∩
          B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) := by
    intro r hr
    let U_ball : Set R3 := Metric.ball (0 : R3) (1 / 8)
    let g : R3 → ℝ × ℝ := fun u => (c₀.1 + u 0, c₀.2 + u 1)
    have hCont_g : Continuous g :=
      (continuous_const.add (hCont_coord 0)).prodMk (continuous_const.add (hCont_coord 1))
    have hMargin0 : max (|c₀.1|) (|c₀.2|) ≤ 29 / 16 := hChiMargin x₀ hx₀ hx₀_z

    have hu_coords : ∀ u ∈ U_ball, |u 0| < 1 / 8 ∧ |u 1| < 1 / 8 ∧ |u 2| < 1 / 8 := by
      intro u hu
      have hnorm : ‖u‖ < 1 / 8 := by simpa [U_ball, Metric.mem_ball, dist_zero_right] using hu
      have hc : ∀ i : Fin 3, |u i| ≤ ‖u‖ := fun i => by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
      exact ⟨lt_of_le_of_lt (hc 0) hnorm, lt_of_le_of_lt (hc 1) hnorm,
        lt_of_le_of_lt (hc 2) hnorm⟩

    have hg_maps : Set.MapsTo g U_ball {p : ℝ × ℝ | max (|p.1|) (|p.2|) ≤ 2} := by
      intro u hu
      obtain ⟨hu0, hu1, _⟩ := hu_coords u hu
      have hc1 : |c₀.1| ≤ 29 / 16 := le_trans (le_max_left _ _) hMargin0
      have hc2 : |c₀.2| ≤ 29 / 16 := le_trans (le_max_right _ _) hMargin0
      have h1 : |c₀.1 + u 0| ≤ 2 := le_trans (abs_add_le _ _) (by linarith)
      have h2 : |c₀.2 + u 1| ≤ 2 := le_trans (abs_add_le _ _) (by linarith)
      exact max_le h1 h2

    let xOf : R3 → R3 := fun u => ssbccpUcaChiPlusInv (g u)
    have hxOf_cup : ∀ u ∈ U_ball, xOf u ∈ ssbccpCupPlusSet :=
      fun u hu => hMapsChiInv (hg_maps hu)
    have hContOn_xOf : ContinuousOn xOf U_ball :=
      hContChiInv.comp hCont_g.continuousOn hg_maps

    let pOf : R3 → (Fin N.n → ℝ) := fun u => E_cup (xOf u)
    have hContOn_pOf : ContinuousOn pOf U_ball :=
      hCont_E.comp hContOn_xOf (fun u hu => hCupSubBox (hxOf_cup u hu))

    have hPair_maps_band : ∀ u ∈ U_ball,
        (pOf u, s₀ + u 2) ∈ S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1) := by
      intro u hu
      obtain ⟨_, _, hu2⟩ := hu_coords u hu
      have hu2_bounds := abs_lt.mp hu2
      exact ⟨hCup_sub ⟨xOf u, hxOf_cup u hu, rfl⟩, ⟨by linarith, by linarith⟩⟩

    have hPair_maps_full : Set.MapsTo (fun u : R3 => (pOf u, s₀ + u 2)) U_ball
        (S_all ×ˢ Set.Icc (-2 : ℝ) 2) :=
      fun u hu => ⟨(hPair_maps_band u hu).1, hSub_band (hPair_maps_band u hu).2⟩

    let Ψ : R3 → (Fin N.n → ℝ) := fun u => B_all (pOf u, s₀ + u 2)
    have hContOn_Ψ : ContinuousOn Ψ U_ball :=
      hCont_B.comp (hContOn_pOf.prodMk (continuous_const.add (hCont_coord 2)).continuousOn)
        hPair_maps_full
    have hContAt_Ψ : ContinuousAt Ψ 0 :=
      hContOn_Ψ.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

    have hΨ0 : Ψ 0 = B_all (E_cup x₀, s₀) := by
      have hg0 : g 0 = c₀ := Prod.ext (by change c₀.1 + (0 : ℝ) = c₀.1; ring)
        (by change c₀.2 + (0 : ℝ) = c₀.2; ring)
      have hx0 : xOf 0 = x₀ := by
        dsimp only [xOf]; rw [hg0]; exact hChiLeft x₀ hx₀
      have hs0 : s₀ + (0 : R3) 2 = s₀ := by change s₀ + (0 : ℝ) = s₀; ring
      dsimp only [Ψ, pOf]
      rw [hx0, hs0]

    obtain ⟨δ₁, hδ₁_pos, hδ₁_cont⟩ := Metric.continuousAt_iff.mp hContAt_Ψ r hr
    refine ⟨min (1 / 8 : ℝ) δ₁, lt_min (by norm_num) hδ₁_pos, ?_⟩
    intro u hu
    have hu_U : u ∈ U_ball :=
      Metric.ball_subset_ball (min_le_left _ _) hu
    have hu_δ₁ : dist u 0 < δ₁ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _)
    have hΨ_ball : Ψ u ∈ Metric.ball (B_all (E_cup x₀, s₀)) r := by
      rw [Metric.mem_ball, ← hΨ0]
      exact hδ₁_cont hu_δ₁
    have hΨ_N : Ψ u ∈ N.carrier := hMaps_B (hPair_maps_full hu_U)
    have hΨ_band : Ψ u ∈ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) :=
      ⟨(pOf u, s₀ + u 2), hPair_maps_band u hu_U, rfl⟩
    have hChart_Ψ : Φ_chart (Ψ u) = u := by
      obtain ⟨hπ_u, hτ_u⟩ := hColInv (pOf u, s₀ + u 2) (hPair_maps_full hu_U)
      have hplug_u : ssbccpPlugInv E_cup (π_surf (Ψ u)) = xOf u := by
        dsimp only [Ψ]
        rw [hπ_u]
        exact hPlugInv_eq (xOf u) (hCupSubBox (hxOf_cup u hu_U))
      have hchi_u : ssbccpUcaChiPlus (xOf u) = g u :=
        hChiRight (g u) (hg_maps hu_U)
      refine hR3_ext ?_ ?_ ?_
      · change (χ_loc (π_surf (Ψ u))).1 = u 0
        dsimp only [χ_loc, g] at hchi_u ⊢
        rw [hplug_u, hchi_u]; ring
      · change (χ_loc (π_surf (Ψ u))).2 = u 1
        dsimp only [χ_loc, g] at hchi_u ⊢
        rw [hplug_u, hchi_u]; ring
      · change τ_B (Ψ u) - s₀ = u 2
        dsimp only [Ψ]
        rw [hτ_u]; ring
    exact ⟨Ψ u, ⟨⟨hΨ_ball, hΨ_N⟩, hΨ_band⟩, hChart_Ψ⟩

  exact ⟨χ_loc, V_loc, h31a, hV_open, h31c, h31d, h31e, h31f, h31g⟩


theorem ssbccp_uca_lcc_exterior_slice_charts : SSBCCP3DPAEngineSpec →
    SSBCCPUcaCollarCupEngineSpec →
    SSBCCPUcaLccPolyToolkitSpec →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N : R3 → (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      SSBCCPPlugInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      SSBCCPBicollarEvalInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      ∃ Λ_ext : List (Fin N.n → ℝ),
        let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
        let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
        let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
        let π_surf := fun w => (ssbccpCollarInv S_all B_all w).1
        let τ_B := fun w => (ssbccpCollarInv S_all B_all w).2
        ∀ (j : Fin m) (u₀ : Fin (S_fam j).n → ℝ),
          u₀ ∈ (S_fam j).carrier →
          pbtcPushLinear (ι_fam j) u₀ ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 13 / 16} →
          ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
            let v_pt := pbtcPushLinear (ι_fam j) u₀
            ∃ (χ_loc : (Fin N.n → ℝ) → ℝ × ℝ) (V_loc : Set (Fin N.n → ℝ)),
              χ_loc v_pt = (0, 0) ∧
              IsOpen V_loc ∧
              B_all (v_pt, s₀) ∈ V_loc ∧
              V_loc ∩ N.carrier ⊆ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
              (∀ t ∈ N.tets, ∀ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
                Convex ℝ C → B_all (v_pt, s₀) ∈ C →
                (∀ ℓ ∈ Λ_ext, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
                C ⊆ closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
                ∃ A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3,
                  ∀ w ∈ C, A_loc w =
                    BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ∧
              Set.InjOn (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀))
                (closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) ∧
              (∀ r > 0, ∃ δ > 0,
                Metric.ball (0 : R3) δ ⊆
                  (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ''
                    (Metric.ball (B_all (v_pt, s₀)) r ∩ N.carrier ∩
                      B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)))) :=
by
  classical
  intro hEng hCup hTool N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
    u_N c_in c_out j_a E_N hStarN hSep hPlug hBic
  have hInner_mk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hPolyConv : ∀ K : PolyCell3, Convex ℝ (polyCellSet K) := by
    intro K x hx y hy a b ha hb hab p hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hBoxCell_eq : ∀ a b : ℝ,
      polyCellSet (ssbccpBoxCell a b) = {x : R3 | max (|x 0|) (|x 1|) ≤ a ∧ |x 2| ≤ b} := by
    intro a b
    ext x
    simp only [polyCellSet, ssbccpBoxCell, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hx
      have h0p := hx (BraidClosure.mkR3 1 0 0, a) (by simp); rw [hInner_mk] at h0p
      have h0n := hx (BraidClosure.mkR3 (-1) 0 0, a) (by simp); rw [hInner_mk] at h0n
      have h1p := hx (BraidClosure.mkR3 0 1 0, a) (by simp); rw [hInner_mk] at h1p
      have h1n := hx (BraidClosure.mkR3 0 (-1) 0, a) (by simp); rw [hInner_mk] at h1n
      have h2p := hx (BraidClosure.mkR3 0 0 1, b) (by simp); rw [hInner_mk] at h2p
      have h2n := hx (BraidClosure.mkR3 0 0 (-1), b) (by simp); rw [hInner_mk] at h2n
      exact ⟨max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩),
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hxy, hz⟩ p hp
      have hx0 := abs_le.mp (le_trans (le_max_left _ _) hxy)
      have hx1 := abs_le.mp (le_trans (le_max_right _ _) hxy)
      have hx2 := abs_le.mp hz
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [hInner_mk]; linarith)
  have hComp_cube : ∀ R : ℝ, 0 ≤ R → IsCompact (closedCube3 R) := by
    intro R hR
    have hClosed : IsClosed (closedCube3 R) := by
      have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * R)) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ R ^ 2 := by
      intro i
      have hi := hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hPrismSlice :
      ∀ (n_N : ℕ) (S : PBTCCombSurf2) (ι : Fin S.n → Fin n_N)
        (bic : (Fin S.n → ℝ) × ℝ → (Fin n_N → ℝ))
        (K_34 O_13 K_13 : Set (Fin n_N → ℝ))
        (Qs_13 : List (List ((Fin n_N → ℝ) →ᵃ[ℝ] ℝ))),
        (∀ f ∈ S.tris, (pbtcTriFinset f).card = 3) →
        Set.InjOn bic (S.carrier ×ˢ Set.Icc (-2 : ℝ) 2) →
        (∀ f ∈ S.tris, IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
          (fun x => bic (pecsStdTriEmbed S.n f x, x 2))) →
        IsOpen O_13 →
        (∀ u ∈ S.carrier, pbtcPushLinear ι u ∈ K_34 → pbtcPushLinear ι u ∈ O_13) →
        (∀ u ∈ S.carrier, pbtcPushLinear ι u ∈ O_13 →
          ∃ I ∈ Qs_13, ∀ q ∈ I, q (pbtcPushLinear ι u) ≤ 0) →
        (∀ I ∈ Qs_13, ∀ w : Fin n_N → ℝ, (∀ q ∈ I, q w ≤ 0) → w ∈ K_13) →
        ∃ Λ_S : List (Fin n_N → ℝ),
          ∀ (v_S : Fin S.n) (u₀ : Fin S.n → ℝ),
            u₀ ∈ S.carrier →
            0 < u₀ v_S →
            pbtcPushLinear ι u₀ ∉ K_13 →
            ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
              ∀ C : Set (Fin n_N → ℝ),
                Convex ℝ C →
                bic (u₀, s₀ / 8) ∈ C →
                (∀ w ∈ C, ∑ i : Fin n_N, w i = 1) →
                (∀ ℓ ∈ Λ_S, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
                (∀ w ∈ C, ∃ ε > 0, ∀ α ∈ Set.Icc (0 : ℝ) ε,
                  (1 - α) • bic (u₀, s₀ / 8) + α • w ∈ bic '' (S.carrier ×ˢ Set.Icc (-2 : ℝ) 2)) →
                ∃ (A_inv : (Fin n_N → ℝ) →ᵃ[ℝ] R3) (Φ_aff : (Fin n_N → ℝ) →ᵃ[ℝ] (Fin n_N → ℝ)),
                  ∀ w ∈ C,
                    (∃ u_w ∈ S.carrier,
                      pbtcPushLinear ι u_w ∉ K_34 ∧
                      Φ_aff w = pbtcPushLinear ι u_w ∧
                      (A_inv w) 2 ∈ Set.Icc ((s₀ - 1) / 8) ((s₀ + 1) / 8) ∧
                      w = bic (u_w, (A_inv w) 2)) ∧
                    w ∈ closure (bic '' ({u ∈ S.carrier | 0 < u v_S ∧ pbtcPushLinear ι u ∉ K_34} ×ˢ
                      Set.Ioo ((s₀ - 1) / 8) ((s₀ + 1) / 8))) := by
    clear hEng N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
      u_N c_in c_out j_a E_N hStarN hSep hPlug hBic hCont_coord hBoxCell_eq hComp_cube
    have hCup1 := hCup.1
    clear hCup
    intro n_N S ι bic K_34 O_13 K_13 Qs_13 hCard hInj_bic hPA_prism hOpen_O13
      hGuard_34_13 hGuard_13_Qs hGuard_Qs_K13
    have hTriDist : ∀ f ∈ S.tris, f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2 := by
      intro f hf
      have hc := hCard f hf
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        have hsub : pbtcTriFinset f = {f.2.1, f.2.2} := by ext i; simp [pbtcTriFinset, hEq]
        rw [hsub] at hc
        have hle := Finset.card_insert_le f.2.1 ({f.2.2} : Finset (Fin S.n))
        simp only [Finset.card_singleton] at hle; omega
      · intro hEq
        have hsub : pbtcTriFinset f = {f.2.1, f.2.2} := by ext i; simp [pbtcTriFinset, hEq]
        rw [hsub] at hc
        have hle := Finset.card_insert_le f.2.1 ({f.2.2} : Finset (Fin S.n))
        simp only [Finset.card_singleton] at hle; omega
      · intro hEq
        have hsub : pbtcTriFinset f = {f.1, f.2.2} := by ext i; simp [pbtcTriFinset, hEq]
        rw [hsub] at hc
        have hle := Finset.card_insert_le f.1 ({f.2.2} : Finset (Fin S.n))
        simp only [Finset.card_singleton] at hle; omega
    have hTriEval : ∀ f ∈ S.tris, ∀ x : R3,
        (pecsStdTriEmbed S.n f x) f.2.1 = x 0 ∧ (pecsStdTriEmbed S.n f x) f.2.2 = x 1 := by
      intro f hf x
      rcases hTriDist f hf with ⟨h01, h02, h12⟩
      constructor
      · simp [pecsStdTriEmbed, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm,
          Pi.single_eq_of_ne h12]
      · simp [pecsStdTriEmbed, Pi.single_eq_same, Pi.single_eq_of_ne h02.symm,
          Pi.single_eq_of_ne h12.symm]
    have hSumSingle : ∀ v : Fin S.n, ∑ i : Fin S.n, (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i = 1 := by
      intro v
      rw [Fintype.sum_eq_single v (fun i hi => by simp [hi]), Pi.single_eq_same]
    have hPrismToSimp : ∀ f ∈ S.tris, ∀ x ∈ pecsStdTriPrism3 (-2) 2,
        pecsStdTriEmbed S.n f x ∈ zhSimplexCarrier S.n (pbtcTriFinset f) := by
      intro f _ x hx
      rcases hx with ⟨hx0, hx1, hx01, _, _⟩
      have h10 : 0 ≤ 1 - x 0 - x 1 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [pecsStdTriEmbed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hnonneg_single : ∀ v : Fin S.n, 0 ≤ (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i := by
          intro v; by_cases h : i = v <;> simp [h]
        exact add_nonneg
          (add_nonneg (mul_nonneg h10 (hnonneg_single f.1)) (mul_nonneg hx0 (hnonneg_single f.2.1)))
          (mul_nonneg hx1 (hnonneg_single f.2.2))
      · dsimp only [pecsStdTriEmbed]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSumSingle]
        ring
      · intro i hi
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [pecsStdTriEmbed, Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2.1,
          Pi.single_eq_of_ne hi.2.2]
    have hSimpToPrism : ∀ f ∈ S.tris, ∀ u ∈ zhSimplexCarrier S.n (pbtcTriFinset f),
        ∀ t ∈ Set.Icc (-2 : ℝ) 2,
        let x := BraidClosure.mkR3 (u f.2.1) (u f.2.2) t
        x ∈ pecsStdTriPrism3 (-2) 2 ∧ pecsStdTriEmbed S.n f x = u := by
      intro f hf u hu t ht
      rcases hTriDist f hf with ⟨h01, h02, h12⟩
      have hsum3 : u f.1 + u f.2.1 + u f.2.2 = 1 := by
        have hsub : ∑ i ∈ pbtcTriFinset f, u i = ∑ i : Fin S.n, u i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu.2.2 i hi)
        rw [hu.2.1] at hsub
        have hmem1 : f.1 ∉ ({f.2.1, f.2.2} : Finset (Fin S.n)) := by simp [h01, h02]
        have hmem2 : f.2.1 ∉ ({f.2.2} : Finset (Fin S.n)) := by simp [h12]
        dsimp only [pbtcTriFinset] at hsub
        rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at hsub
        linarith
      have hx0 : (BraidClosure.mkR3 (u f.2.1) (u f.2.2) t) 0 = u f.2.1 := by
        simp [BraidClosure.mkR3]
      have hx1 : (BraidClosure.mkR3 (u f.2.1) (u f.2.2) t) 1 = u f.2.2 := by
        simp [BraidClosure.mkR3]
      have hx2 : (BraidClosure.mkR3 (u f.2.1) (u f.2.2) t) 2 = t := by
        simp [BraidClosure.mkR3]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hx0]; exact hu.1 f.2.1
      · rw [hx1]; exact hu.1 f.2.2
      · rw [hx0, hx1]; linarith [hu.1 f.1]
      · rw [hx2]; exact ht.1
      · rw [hx2]; exact ht.2
      · ext i
        dsimp only [pecsStdTriEmbed]
        rw [hx0, hx1]
        by_cases hi0 : i = f.1
        · subst hi0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
          linarith
        · by_cases hi1 : i = f.2.1
          · subst hi1
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne h12]
          · by_cases hi2 : i = f.2.2
            · subst hi2
              simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1]
            · have hnot : i ∉ pbtcTriFinset f := by simp [pbtcTriFinset, hi0, hi1, hi2]
              rw [hu.2.2 i hnot]
              simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
    let ψ_f : (Fin S.n × Fin S.n × Fin S.n) → R3 → (Fin n_N → ℝ) :=
      fun f x => bic (pecsStdTriEmbed S.n f x, x 2)
    have hInj_ψf : ∀ f ∈ S.tris, Set.InjOn (ψ_f f) (pecsStdTriPrism3 (-2) 2) := by
      intro f hf x hx y hy hEq
      have hx_mem : (pecsStdTriEmbed S.n f x, x 2) ∈ S.carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
        ⟨⟨f, hf, hPrismToSimp f hf x hx⟩, hx.2.2.2.1, hx.2.2.2.2⟩
      have hy_mem : (pecsStdTriEmbed S.n f y, y 2) ∈ S.carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
        ⟨⟨f, hf, hPrismToSimp f hf y hy⟩, hy.2.2.2.1, hy.2.2.2.2⟩
      have hPair := hInj_bic hx_mem hy_mem hEq
      have hEmb : pecsStdTriEmbed S.n f x = pecsStdTriEmbed S.n f y := congrArg Prod.fst hPair
      have hz : x 2 = y 2 := congrArg Prod.snd hPair
      have hx0 : x 0 = y 0 := by
        rw [← (hTriEval f hf x).1, ← (hTriEval f hf y).1, hEmb]
      have hx1 : x 1 = y 1 := by
        rw [← (hTriEval f hf x).2, ← (hTriEval f hf y).2, hEmb]
      ext i; fin_cases i
      · exact hx0
      · exact hx1
      · exact hz
    let embedLin : (Fin S.n × Fin S.n × Fin S.n) → R3 →ₗ[ℝ] (Fin S.n → ℝ) :=
      fun f =>
        { toFun := fun v =>
            v 0 • (Pi.single f.2.1 (1 : ℝ) - Pi.single f.1 (1 : ℝ)) +
            v 1 • (Pi.single f.2.2 (1 : ℝ) - Pi.single f.1 (1 : ℝ))
          map_add' := fun u v => by
            ext i
            simp only [PiLp.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          map_smul' := fun r v => by
            ext i
            simp only [PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            ring }
    let embedAff : (Fin S.n × Fin S.n × Fin S.n) → R3 →ᵃ[ℝ] (Fin S.n → ℝ) :=
      fun f => (embedLin f).toAffineMap +
        AffineMap.const ℝ R3 (Pi.single f.1 (1 : ℝ) : Fin S.n → ℝ)
    have hEmbedAff_eq : ∀ f x, embedAff f x = pecsStdTriEmbed S.n f x := by
      intro f x
      ext i
      dsimp only [embedAff, embedLin, pecsStdTriEmbed]
      simp only [AffineMap.coe_add, LinearMap.coe_toAffineMap, AffineMap.const_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    let Φ_f : (Fin S.n × Fin S.n × Fin S.n) → R3 →ᵃ[ℝ] (Fin n_N → ℝ) :=
      fun f => (pbtcPushLinear ι).toAffineMap.comp (embedAff f)
    have hΦ_eq : ∀ f x, Φ_f f x = pbtcPushLinear ι (pecsStdTriEmbed S.n f x) := by
      intro f x
      dsimp only [Φ_f]
      rw [AffineMap.comp_apply, LinearMap.coe_toAffineMap, hEmbedAff_eq]
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let pullbackPlane : (R3 →ᵃ[ℝ] (Fin n_N → ℝ)) → ((Fin n_N → ℝ) →ᵃ[ℝ] ℝ) → R3 × ℝ :=
      fun Φ q =>
        let g := q.comp Φ
        (BraidClosure.mkR3 (g.linear e₀) (g.linear e₁) (g.linear e₂), - g 0)
    have hPull_eval : ∀ (Φ : R3 →ᵃ[ℝ] (Fin n_N → ℝ)) (q : (Fin n_N → ℝ) →ᵃ[ℝ] ℝ) (z : R3),
        inner ℝ (pullbackPlane Φ q).1 z - (pullbackPlane Φ q).2 = q (Φ z) := by
      intro Φ q z
      let g := q.comp Φ
      have hz_decomp : z = z 0 • e₀ + z 1 • e₁ + z 2 • e₂ := by
        ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
      have hg_lin : g.linear z = z 0 * g.linear e₀ + z 1 * g.linear e₁ + z 2 * g.linear e₂ := by
        conv_lhs => rw [hz_decomp]
        simp only [map_add, map_smul, smul_eq_mul]
      have hg_val : g z = g.linear z + g 0 := by
        have hv := AffineMap.map_vadd g 0 z
        simpa only [vadd_eq_add, add_zero] using hv
      dsimp only [pullbackPlane]
      rw [hInner_mk, sub_neg_eq_add]
      change g.linear e₀ * z 0 + g.linear e₁ * z 1 + g.linear e₂ * z 2 + g 0 = g z
      rw [hg_val, hg_lin]
      ring
    let vertPlanes : List (R3 × ℝ) :=
      [(-(1 / 4 : ℝ)), -(1 / 8), 0, 1 / 8, 1 / 4].map (fun c => (e₂, c))
    let prismPlanes : (Fin S.n × Fin S.n × Fin S.n) → List (R3 × ℝ) :=
      fun f => vertPlanes ++ (Qs_13.flatMap id).map (pullbackPlane (Φ_f f))
    obtain ⟨cells_f0, hCells_f0⟩ :
        ∃ cells_f0 : (f : Fin S.n × Fin S.n × Fin S.n) → f ∈ S.tris → List PolyCell3,
          ∀ f (hf : f ∈ S.tris),
            IsPolyCellPartition (pecsStdTriPrism3 (-2) 2) (cells_f0 f hf) ∧
            ∀ H ∈ cells_f0 f hf, ∃ A : R3 →ᵃ[ℝ] (Fin n_N → ℝ), Set.EqOn (ψ_f f) A (polyCellSet H) :=
      ⟨fun f hf => Classical.choose (hPA_prism f hf).2,
       fun f hf => Classical.choose_spec (hPA_prism f hf).2⟩
    obtain ⟨prismCells, hSplit_f⟩ :
        ∃ prismCells : (f : Fin S.n × Fin S.n × Fin S.n) → f ∈ S.tris → List PolyCell3,
          ∀ f (hf : f ∈ S.tris),
            IsPolyCellPartition (pecsStdTriPrism3 (-2) 2) (prismCells f hf) ∧
            (∀ K ∈ prismCells f hf, ∃ H ∈ cells_f0 f hf, polyCellSet K ⊆ polyCellSet H) ∧
            (∀ K ∈ prismCells f hf, ∀ p ∈ prismPlanes f,
              (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
              (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) :=
      ⟨fun f hf => ocSplitPolyCellsMany (prismPlanes f) (cells_f0 f hf),
       fun f hf => hCup1 (pecsStdTriPrism3 (-2) 2) (prismPlanes f) (cells_f0 f hf) (hCells_f0 f hf).1⟩
    have hAff_prism : ∀ f (hf : f ∈ S.tris), ∀ K ∈ prismCells f hf,
        ∃ A : R3 →ᵃ[ℝ] (Fin n_N → ℝ), Set.EqOn (ψ_f f) A (polyCellSet K) := by
      intro f hf K hK
      rcases (hSplit_f f hf).2.1 K hK with ⟨H, hH, hKH⟩
      rcases (hCells_f0 f hf).2 H hH with ⟨A, hEqA⟩
      exact ⟨A, hEqA.mono hKH⟩
    have hInv_f : ∀ f (hf : f ∈ S.tris), ∀ K ∈ prismCells f hf,
        ∃ (A_inv : (Fin n_N → ℝ) →ᵃ[ℝ] R3) (I_K : List ((Fin n_N → ℝ) →ᵃ[ℝ] ℝ)),
          (∀ y ∈ polyCellSet K, A_inv (ψ_f f y) = y) ∧
          (∀ w : Fin n_N → ℝ, (∀ u ∈ I_K, u w ≤ 0) ↔ w ∈ ψ_f f '' polyCellSet K) :=
      fun f hf => hTool.1 (pecsStdTriPrism3 (-2) 2) n_N (ψ_f f) (prismCells f hf)
        (hSplit_f f hf).1 (hInj_ψf f hf) (hAff_prism f hf)
    obtain ⟨A_prism_inv, I_prism, hSpec_prism⟩ :
        ∃ (A_prism_inv : (f : Fin S.n × Fin S.n × Fin S.n) → (hf : f ∈ S.tris) →
            (K : PolyCell3) → K ∈ prismCells f hf → ((Fin n_N → ℝ) →ᵃ[ℝ] R3))
          (I_prism : (f : Fin S.n × Fin S.n × Fin S.n) → (hf : f ∈ S.tris) →
            (K : PolyCell3) → K ∈ prismCells f hf → List ((Fin n_N → ℝ) →ᵃ[ℝ] ℝ)),
          ∀ f (hf : f ∈ S.tris) K (hK : K ∈ prismCells f hf),
            (∀ y ∈ polyCellSet K, A_prism_inv f hf K hK (ψ_f f y) = y) ∧
            (∀ w : Fin n_N → ℝ, (∀ u ∈ I_prism f hf K hK, u w ≤ 0) ↔ w ∈ ψ_f f '' polyCellSet K) :=
      ⟨fun f hf K hK => Classical.choose (hInv_f f hf K hK),
       fun f hf K hK => Classical.choose (Classical.choose_spec (hInv_f f hf K hK)),
       fun f hf K hK => Classical.choose_spec (Classical.choose_spec (hInv_f f hf K hK))⟩
    let pairs_S : List ((f : {f // f ∈ S.tris}) × {K // K ∈ prismCells f.1 f.2}) :=
      S.tris.attach.flatMap (fun f_sub =>
        (prismCells f_sub.1 f_sub.2).attach.map (fun K_sub => ⟨f_sub, K_sub⟩))
    let Qs_S : List (List ((Fin n_N → ℝ) →ᵃ[ℝ] ℝ)) :=
      pairs_S.map (fun pk => I_prism pk.1.1 pk.1.2 pk.2.1 pk.2.2)
    let Λ_S : List (Fin n_N → ℝ) :=
      (Qs_S.flatMap id).map (fun (u : (Fin n_N → ℝ) →ᵃ[ℝ] ℝ) (i : Fin n_N) => u (Pi.single i 1))
    refine ⟨Λ_S, ?_⟩
    intro v_S u₀ hu₀ hvS_pos hNot13 s₀ hs₀ C hConvC hw₀C hSum1 hSignC hRay
    have hRay_Qs : ∀ w ∈ C, ∃ ε > 0, ∀ α ∈ Set.Icc (0 : ℝ) ε,
        ∃ I ∈ Qs_S, ∀ u ∈ I, u ((1 - α) • bic (u₀, s₀ / 8) + α • w) ≤ 0 := by
      intro w hw
      obtain ⟨ε, hε, hSeg⟩ := hRay w hw
      refine ⟨ε, hε, fun α hα => ?_⟩
      rcases hSeg α hα with ⟨⟨u_α, t_α⟩, ⟨⟨f_α, hf_α, hu_α_simp⟩, ht_α⟩, hEq_α⟩
      rcases hSimpToPrism f_α hf_α u_α hu_α_simp t_α ht_α with ⟨hx_α_prism, hx_α_emb⟩
      let x_α := BraidClosure.mkR3 (u_α f_α.2.1) (u_α f_α.2.2) t_α
      have hx_α_part : x_α ∈ {x : R3 | ∃ K ∈ prismCells f_α hf_α, x ∈ polyCellSet K} := by
        rw [← (hSplit_f f_α hf_α).1.2.2]
        exact hx_α_prism
      rcases hx_α_part with ⟨K_α, hK_α, hx_α_K⟩
      have hpk_mem : (⟨⟨f_α, hf_α⟩, ⟨K_α, hK_α⟩⟩ :
          (f : {f // f ∈ S.tris}) × {K // K ∈ prismCells f.1 f.2}) ∈ pairs_S :=
        List.mem_flatMap.mpr ⟨⟨f_α, hf_α⟩, List.mem_attach _ _,
          List.mem_map.mpr ⟨⟨K_α, hK_α⟩, List.mem_attach _ _, rfl⟩⟩
      refine ⟨I_prism f_α hf_α K_α hK_α,
        List.mem_map.mpr ⟨⟨⟨f_α, hf_α⟩, ⟨K_α, hK_α⟩⟩, hpk_mem, rfl⟩, ?_⟩
      rw [(hSpec_prism f_α hf_α K_α hK_α).2]
      refine ⟨x_α, hx_α_K, ?_⟩
      dsimp only [ψ_f]
      have hx_α_2 : x_α 2 = t_α := by simp [x_α, BraidClosure.mkR3]
      rw [hx_α_emb, hx_α_2, hEq_α]
    obtain ⟨I_star, hI_star, hAll_Istar⟩ :=
      hTool.2.1 n_N C (bic (u₀, s₀ / 8)) Qs_S hConvC hw₀C hSum1 hSignC hRay_Qs
    rcases List.mem_map.mp hI_star with ⟨⟨⟨f_star, hf_star⟩, ⟨K_star, hK_star⟩⟩, _, rfl⟩
    let A_inv := A_prism_inv f_star hf_star K_star hK_star
    let Φ_aff := (Φ_f f_star).comp A_inv
    have hC_in_Kstar : ∀ w ∈ C, w ∈ ψ_f f_star '' polyCellSet K_star :=
      fun w hw => ((hSpec_prism f_star hf_star K_star hK_star).2 w).mp (hAll_Istar w hw)
    have hKstar_sub_prism : polyCellSet K_star ⊆ pecsStdTriPrism3 (-2) 2 := by
      intro z hz
      rw [(hSplit_f f_star hf_star).1.2.2]
      exact ⟨K_star, hK_star, hz⟩
    rcases hC_in_Kstar (bic (u₀, s₀ / 8)) hw₀C with ⟨z₀, hz₀_K, hz₀_eq⟩
    have hs₀_div_mem : s₀ / 8 ∈ Set.Icc (-2 : ℝ) 2 := by
      rcases hs₀ with rfl | rfl | rfl <;> constructor <;> norm_num
    have hz₀_prism : z₀ ∈ pecsStdTriPrism3 (-2) 2 := hKstar_sub_prism hz₀_K
    have hz₀_pair : (pecsStdTriEmbed S.n f_star z₀, z₀ 2) = (u₀, s₀ / 8) :=
      hInj_bic ⟨⟨f_star, hf_star, hPrismToSimp f_star hf_star z₀ hz₀_prism⟩,
        hz₀_prism.2.2.2.1, hz₀_prism.2.2.2.2⟩ ⟨hu₀, hs₀_div_mem⟩ hz₀_eq
    have hz₀_emb : pecsStdTriEmbed S.n f_star z₀ = u₀ := congrArg Prod.fst hz₀_pair
    have hz₀_z : z₀ 2 = s₀ / 8 := congrArg Prod.snd hz₀_pair
    let c_lo : ℝ := (s₀ - 1) / 8
    let c_hi : ℝ := (s₀ + 1) / 8
    have hc_lo_lt : c_lo < s₀ / 8 := by dsimp [c_lo]; linarith
    have hc_hi_gt : s₀ / 8 < c_hi := by dsimp [c_hi]; linarith
    have hc_planes : (e₂, c_lo) ∈ prismPlanes f_star ∧ (e₂, c_hi) ∈ prismPlanes f_star := by
      constructor
      · apply List.mem_append_left
        rcases hs₀ with rfl | rfl | rfl
        · refine List.mem_map.mpr ⟨-(1 / 4 : ℝ), by simp, ?_⟩; dsimp [c_lo]; norm_num
        · refine List.mem_map.mpr ⟨-(1 / 8 : ℝ), by simp, ?_⟩; dsimp [c_lo]; norm_num
        · refine List.mem_map.mpr ⟨0, by simp, ?_⟩; dsimp [c_lo]; norm_num
      · apply List.mem_append_left
        rcases hs₀ with rfl | rfl | rfl
        · refine List.mem_map.mpr ⟨0, by simp, ?_⟩; dsimp [c_hi]; norm_num
        · refine List.mem_map.mpr ⟨1 / 8, by simp, ?_⟩; dsimp [c_hi]; norm_num
        · refine List.mem_map.mpr ⟨1 / 4, by simp, ?_⟩; dsimp [c_hi]; norm_num
    have hInner_e2 : ∀ z : R3, inner ℝ e₂ z = z 2 := by
      intro z; dsimp only [e₂]; rw [hInner_mk]; ring
    have hVert_Kstar : ∀ z ∈ polyCellSet K_star, z 2 ∈ Set.Icc c_lo c_hi := by
      intro z hz
      constructor
      · rcases (hSplit_f f_star hf_star).2.2 K_star hK_star (e₂, c_lo) hc_planes.1 with hLe | hGe
        · exfalso
          have h1 := hLe z₀ hz₀_K
          rw [hInner_e2, hz₀_z] at h1; linarith
        · have h2 := hGe z hz
          rwa [hInner_e2] at h2
      · rcases (hSplit_f f_star hf_star).2.2 K_star hK_star (e₂, c_hi) hc_planes.2 with hLe | hGe
        · have h1 := hLe z hz
          rwa [hInner_e2] at h1
        · exfalso
          have h2 := hGe z₀ hz₀_K
          rw [hInner_e2, hz₀_z] at h2; linarith
    have hAvoid_K34 : ∀ z ∈ polyCellSet K_star, Φ_f f_star z ∉ K_34 := by
      intro z₁ hz₁ hIn34
      have hu₁_carr : pecsStdTriEmbed S.n f_star z₁ ∈ S.carrier :=
        ⟨f_star, hf_star, hPrismToSimp f_star hf_star z₁ (hKstar_sub_prism hz₁)⟩
      rw [hΦ_eq] at hIn34
      have hIn13 : Φ_f f_star z₁ ∈ O_13 := by
        rw [hΦ_eq]
        exact hGuard_34_13 _ hu₁_carr hIn34
      obtain ⟨z_star, hz_star⟩ := (hSplit_f f_star hf_star).1.1 K_star hK_star
      obtain ⟨ρ_star, hρ_star, hBall_star⟩ := Metric.isOpen_iff.mp isOpen_interior z_star hz_star
      have hBall_K : Metric.ball z_star ρ_star ⊆ polyCellSet K_star :=
        hBall_star.trans interior_subset
      let γ : ℝ → (Fin n_N → ℝ) := fun t => Φ_f f_star ((1 - t) • z₁ + t • z_star)
      have hCont_γ : Continuous γ :=
        (Φ_f f_star).continuous_of_finiteDimensional.comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
      have hOpen_pre : IsOpen (γ ⁻¹' O_13) := hOpen_O13.preimage hCont_γ
      have h0_mem : (0 : ℝ) ∈ γ ⁻¹' O_13 := by
        change Φ_f f_star ((1 - 0) • z₁ + 0 • z_star) ∈ O_13
        simpa using hIn13
      obtain ⟨δ_t, hδ_t, hBall_t⟩ := Metric.isOpen_iff.mp hOpen_pre 0 h0_mem
      let t₀ : ℝ := min (δ_t / 2) (1 / 2)
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_t) (by norm_num)
      have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let z_int : R3 := (1 - t₀) • z₁ + t₀ • z_star
      have hz_int_O13 : Φ_f f_star z_int ∈ O_13 := by
        apply hBall_t
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_t)
      have hBall_int : Metric.ball z_int (t₀ * ρ_star) ⊆ polyCellSet K_star := by
        intro y hy
        let y' : R3 := z_star + t₀⁻¹ • (y - z_int)
        have hy'_ball : y' ∈ Metric.ball z_star ρ_star := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y' - z_star = t₀⁻¹ • (y - z_int) := add_sub_cancel_left _ _
          rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht₀_pos)),
            ← dist_eq_norm]
          have hy_dist : dist y z_int < t₀ * ρ_star := hy
          calc t₀⁻¹ * dist y z_int < t₀⁻¹ * (t₀ * ρ_star) :=
                mul_lt_mul_of_pos_left hy_dist (inv_pos.mpr ht₀_pos)
            _ = ρ_star := inv_mul_cancel_left₀ (ne_of_gt ht₀_pos) ρ_star
        have hy_comb : (1 - t₀) • z₁ + t₀ • y' = y := by
          dsimp only [y', z_int]
          rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht₀_pos), one_smul]
          abel
        rw [← hy_comb]
        exact hPolyConv K_star hz₁ (hBall_K hy'_ball) (by linarith) (le_of_lt ht₀_pos) (by ring)
      have hz_int_in : z_int ∈ interior (polyCellSet K_star) :=
        (Metric.isOpen_ball.subset_interior_iff.mpr hBall_int)
          (Metric.mem_ball_self (mul_pos ht₀_pos hρ_star))
      have hz_int_K : z_int ∈ polyCellSet K_star := interior_subset hz_int_in
      have hu_int_carr : pecsStdTriEmbed S.n f_star z_int ∈ S.carrier :=
        ⟨f_star, hf_star, hPrismToSimp f_star hf_star z_int (hKstar_sub_prism hz_int_K)⟩
      rw [hΦ_eq] at hz_int_O13
      obtain ⟨I', hI', hLe_I'⟩ := hGuard_13_Qs _ hu_int_carr hz_int_O13
      let H_pull : PolyCell3 := I'.map (pullbackPlane (Φ_f f_star))
      have hz_int_Hpull : z_int ∈ polyCellSet H_pull := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hval := hPull_eval (Φ_f f_star) q z_int
        rw [hΦ_eq] at hval
        linarith [hLe_I' q hq]
      have hSign_Hpull : ∀ p ∈ H_pull,
          (∀ y ∈ polyCellSet K_star, inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ polyCellSet K_star, p.2 ≤ inner ℝ p.1 y) := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hmem_pl : pullbackPlane (Φ_f f_star) q ∈ prismPlanes f_star :=
          List.mem_append_right _
            (List.mem_map.mpr ⟨q, List.mem_flatMap.mpr ⟨I', hI', hq⟩, rfl⟩)
        exact (hSplit_f f_star hf_star).2.2 K_star hK_star _ hmem_pl
      have hSub_Hpull : polyCellSet K_star ⊆ polyCellSet H_pull :=
        hTool.2.2 K_star H_pull z_int hz_int_in hz_int_Hpull hSign_Hpull
      have hz₀_Hpull : z₀ ∈ polyCellSet H_pull := hSub_Hpull hz₀_K
      have hz₀_I' : ∀ q ∈ I', q (pbtcPushLinear ι u₀) ≤ 0 := by
        intro q hq
        have hp : pullbackPlane (Φ_f f_star) q ∈ H_pull := List.mem_map.mpr ⟨q, hq, rfl⟩
        have hle := hz₀_Hpull _ hp
        have hval := hPull_eval (Φ_f f_star) q z₀
        rw [hΦ_eq, hz₀_emb] at hval
        linarith
      exact hNot13 (hGuard_Qs_K13 I' hI' _ hz₀_I')
    refine ⟨A_inv, Φ_aff, ?_⟩
    intro w hw
    rcases hC_in_Kstar w hw with ⟨y, hy_K, hy_eq⟩
    have hAinv_w : A_inv w = y := by
      rw [← hy_eq]
      exact (hSpec_prism f_star hf_star K_star hK_star).1 y hy_K
    let u_w := pecsStdTriEmbed S.n f_star y
    have hy_prism : y ∈ pecsStdTriPrism3 (-2) 2 := hKstar_sub_prism hy_K
    have hu_w_simp : u_w ∈ zhSimplexCarrier S.n (pbtcTriFinset f_star) :=
      hPrismToSimp f_star hf_star y hy_prism
    have hu_w_carr : u_w ∈ S.carrier := ⟨f_star, hf_star, hu_w_simp⟩
    have hu_w_not34 : pbtcPushLinear ι u_w ∉ K_34 := by
      have h := hAvoid_K34 y hy_K
      rwa [hΦ_eq] at h
    refine ⟨⟨u_w, hu_w_carr, hu_w_not34, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only [Φ_aff]
      rw [AffineMap.comp_apply, hAinv_w, hΦ_eq]
    · rw [hAinv_w]
      exact hVert_Kstar y hy_K
    · rw [hAinv_w, ← hy_eq]
    · rw [Metric.mem_closure_iff]
      intro ε_c hε_c
      let seg_f : ℝ → (Fin n_N → ℝ) := fun α => ψ_f f_star ((1 - α) • z₀ + α • y)
      have hCont_seg : ContinuousOn seg_f (Set.Icc (0 : ℝ) 1) := by
        refine (hPA_prism f_star hf_star).1.comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousOn ?_
        intro α hα
        exact hKstar_sub_prism (hPolyConv K_star hz₀_K hy_K (by linarith [hα.2]) hα.1 (by ring))
      obtain ⟨δ_c, hδ_c, hClose_c⟩ :=
        Metric.continuousOn_iff.mp hCont_seg 1 ⟨by norm_num, by norm_num⟩ ε_c hε_c
      let α₀ : ℝ := max (1 / 2) (1 - δ_c / 2)
      have hα₀_nonneg : 0 ≤ α₀ := le_trans (by norm_num) (le_max_left _ _)
      have hα₀_lt1 : α₀ < 1 := max_lt (by norm_num) (by linarith)
      have hα₀_mem : α₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₀_nonneg, le_of_lt hα₀_lt1⟩
      have hdist_α₀ : dist α₀ 1 < δ_c := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
        have hle : α₀ ≥ 1 - δ_c / 2 := le_max_right _ _
        linarith
      let y_α : R3 := (1 - α₀) • z₀ + α₀ • y
      have hy_α_K : y_α ∈ polyCellSet K_star :=
        hPolyConv K_star hz₀_K hy_K (by linarith) hα₀_nonneg (by ring)
      let u_α := pecsStdTriEmbed S.n f_star y_α
      have hu_α_carr : u_α ∈ S.carrier :=
        ⟨f_star, hf_star, hPrismToSimp f_star hf_star y_α (hKstar_sub_prism hy_α_K)⟩
      have hu_α_comb : u_α = (1 - α₀) • u₀ + α₀ • u_w := by
        rw [← hz₀_emb]
        ext i
        dsimp only [u_α, u_w, y_α, pecsStdTriEmbed]
        simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hu_α_pos : 0 < u_α v_S := by
        rw [hu_α_comb]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 < (1 - α₀) * u₀ v_S := mul_pos (by linarith) hvS_pos
        have h2 : 0 ≤ α₀ * u_w v_S := mul_nonneg hα₀_nonneg (hu_w_simp.1 v_S)
        linarith
      have hu_α_not34 : pbtcPushLinear ι u_α ∉ K_34 := by
        have h := hAvoid_K34 y_α hy_α_K
        rwa [hΦ_eq] at h
      have hy_α_z : y_α 2 ∈ Set.Ioo c_lo c_hi := by
        have hy_z := hVert_Kstar y hy_K
        have hEq_z : y_α 2 = (1 - α₀) * (s₀ / 8) + α₀ * y 2 := by
          dsimp only [y_α]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz₀_z]
        rw [hEq_z]
        constructor
        · have h1 : (1 - α₀) * c_lo < (1 - α₀) * (s₀ / 8) :=
            mul_lt_mul_of_pos_left hc_lo_lt (by linarith)
          have h2 : α₀ * c_lo ≤ α₀ * y 2 := mul_le_mul_of_nonneg_left hy_z.1 hα₀_nonneg
          linarith
        · have h1 : (1 - α₀) * (s₀ / 8) < (1 - α₀) * c_hi :=
            mul_lt_mul_of_pos_left hc_hi_gt (by linarith)
          have h2 : α₀ * y 2 ≤ α₀ * c_hi := mul_le_mul_of_nonneg_left hy_z.2 hα₀_nonneg
          linarith
      have hseg1 : seg_f 1 = w := by
        dsimp only [seg_f]
        rw [sub_self, zero_smul, one_smul, zero_add, hy_eq]
      refine ⟨seg_f α₀, ⟨(u_α, y_α 2), ⟨⟨hu_α_carr, hu_α_pos, hu_α_not34⟩, hy_α_z⟩, rfl⟩, ?_⟩
      rw [dist_comm, ← hseg1]
      exact hClose_c α₀ hα₀_mem hdist_α₀

  have hVertStar :
      ∀ (S : PBTCCombSurf2) (ι : Fin S.n → Fin N.n)
        (bic : (Fin S.n → ℝ) × ℝ → (Fin N.n → ℝ))
        (O_bic2 K_34 O_34 : Set (Fin N.n → ℝ)),
        Function.Injective ι →
        (∀ f ∈ S.tris, ∃ t ∈ N.tets, (pbtcTriFinset f).image ι ⊆ zhTetFinset t) →
        ContinuousOn bic (S.carrier ×ˢ Set.Icc (-2 : ℝ) 2) →
        Set.InjOn bic (S.carrier ×ˢ Set.Icc (-2 : ℝ) 2) →
        Set.MapsTo bic (S.carrier ×ˢ Set.Icc (-2 : ℝ) 2) (N.carrier \ N.bdryCarrier) →
        (∀ u ∈ S.carrier, bic (u, 0) = pbtcPushLinear ι u) →
        IsOpen O_bic2 →
        O_bic2 ∩ N.carrier = bic '' (S.carrier ×ˢ Set.Ioo (-2 : ℝ) 2) →
        (∀ v : Fin N.n, Pi.single v (1 : ℝ) ∈ bic '' (S.carrier ×ˢ {(0 : ℝ)}) →
          ∃ slicePos : Fin N.n → R3,
            let sliceMap : (Fin N.n → ℝ) → R3 := fun w => ∑ i : Fin N.n, w i • slicePos i
            slicePos v = 0 ∧
            Set.InjOn sliceMap (N.closedStar v) ∧
            (∀ w ∈ N.closedStar v, (sliceMap w) 2 = 0 ↔ w ∈ bic '' (S.carrier ×ˢ {(0 : ℝ)}))) →
        IsClosed K_34 →
        IsOpen O_34 →
        (∀ u ∈ S.carrier, pbtcPushLinear ι u ∈ O_34 → pbtcPushLinear ι u ∈ K_34) →
        ∀ u₀ ∈ S.carrier,
          pbtcPushLinear ι u₀ ∉ K_34 →
          ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
            ∃ (v_S : Fin S.n) (sliceLin : (Fin N.n → ℝ) →ₗ[ℝ] R3) (V_loc : Set (Fin N.n → ℝ)),
              let v_N := ι v_S
              let v_pt := pbtcPushLinear ι u₀
              let W_dom := {u ∈ S.carrier | 0 < u v_S ∧ pbtcPushLinear ι u ∉ K_34} ×ˢ
                Set.Ioo ((s₀ - 1) / 8) ((s₀ + 1) / 8)
              0 < u₀ v_S ∧
              0 < v_pt v_N ∧
              v_pt ∈ N.closedStar v_N ∧
              (∀ f_b : Finset (Fin N.n), N.isBdryFace f_b → v_N ∉ f_b) ∧
              Set.InjOn sliceLin (N.closedStar v_N) ∧
              (∀ w ∈ N.closedStar v_N, (sliceLin w) 2 = 0 ↔ w ∈ pbtcPushLinear ι '' S.carrier) ∧
              IsOpen V_loc ∧
              bic (u₀, s₀ / 8) ∈ V_loc ∧
              V_loc ∩ N.carrier = bic '' W_dom ∧
              closure (V_loc ∩ N.carrier) ⊆
                bic '' ({u ∈ S.carrier | pbtcPushLinear ι u ∈ N.closedStar v_N ∧
                  pbtcPushLinear ι u ∉ O_34} ×ˢ Set.Icc ((s₀ - 1) / 8) ((s₀ + 1) / 8)) := by
    clear hEng hCup hTool B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
      u_N c_in c_out j_a E_N hStarN hSep hPlug hBic hInner_mk hPolyConv hCont_coord
      hBoxCell_eq hComp_cube hPrismSlice
    intro S ι bic O_bic2 K_34 O_34 hInj_ι hTriTet hCont_bic hInj_bic hMaps_bic hBic0
      hOpen_Obic2 hObic2_eq hSliceEx hClosed_K34 hOpen_O34 hO34_to_K34
      u₀ hu₀ hNot_K34 s₀ hs₀
    rcases hu₀ with ⟨f₀, hf₀, hu₀_simp⟩
    have hex_vS : ∃ v_S : Fin S.n, 0 < u₀ v_S := by
      by_contra hnone
      have hall0 : ∀ i : Fin S.n, u₀ i = 0 := fun i =>
        le_antisymm (not_lt.mp fun hp => hnone ⟨i, hp⟩) (hu₀_simp.1 i)
      have hsum1 := hu₀_simp.2.1
      simp only [hall0, Finset.sum_const_zero] at hsum1
      norm_num at hsum1
    obtain ⟨v_S, hvS_pos⟩ := hex_vS
    have hvS_in_f0 : v_S ∈ pbtcTriFinset f₀ := by
      by_contra hnot
      have h0 := hu₀_simp.2.2 v_S hnot
      linarith
    let v_N : Fin N.n := ι v_S
    let v_pt : Fin N.n → ℝ := pbtcPushLinear ι u₀
    have hPush_eval : ∀ (u : Fin S.n → ℝ) (k : Fin S.n),
        (pbtcPushLinear ι u) (ι k) = u k := by
      intro u k
      dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_eq_single k]
      · simp
      · intro i hi
        have hne : ι k ≠ ι i := fun hEq => hi (hInj_ι hEq).symm
        simp [Pi.single_eq_of_ne hne]
    have hv_pt_pos : 0 < v_pt v_N := by
      dsimp only [v_pt, v_N]
      rw [hPush_eval]
      exact hvS_pos
    have hPush_single : pbtcPushLinear ι (Pi.single v_S (1 : ℝ)) = Pi.single v_N (1 : ℝ) := by
      dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, v_N]
      rw [Fintype.sum_eq_single v_S]
      · simp
      · intro i hi; simp [Pi.single_eq_of_ne hi]
    have hSumSingleN : ∀ v : Fin N.n, ∑ j : Fin N.n, (Pi.single v (1 : ℝ) : Fin N.n → ℝ) j = 1 := by
      intro v
      rw [Fintype.sum_eq_single v (fun j hj => by simp [hj]), Pi.single_eq_same]
    have hStarPush : ∀ f ∈ S.tris, v_S ∈ pbtcTriFinset f →
        ∀ u ∈ zhSimplexCarrier S.n (pbtcTriFinset f), pbtcPushLinear ι u ∈ N.closedStar v_N := by
      intro f hf hv_f u hu
      obtain ⟨t, ht, hSub_t⟩ := hTriTet f hf
      have hvN_t : v_N ∈ zhTetFinset t := hSub_t (Finset.mem_image_of_mem ι hv_f)
      refine ⟨t, ht, hvN_t, ?_, ?_, ?_⟩
      · intro j
        dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg fun i _ => mul_nonneg (hu.1 i) ?_
        by_cases h : j = ι i <;> simp [h]
      · dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hSumSingleN, mul_one]
        exact hu.2.1
      · intro j hj_not
        dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi_f : i ∈ pbtcTriFinset f
        · have hι_in : ι i ∈ zhTetFinset t := hSub_t (Finset.mem_image_of_mem ι hi_f)
          have hne : j ≠ ι i := fun hEq => hj_not (hEq ▸ hι_in)
          simp [Pi.single_eq_of_ne hne]
        · rw [hu.2.2 i hi_f, zero_mul]
    have hv_pt_star : v_pt ∈ N.closedStar v_N := hStarPush f₀ hf₀ hvS_in_f0 u₀ hu₀_simp
    have hSingle_vS_simp :
        (Pi.single v_S (1 : ℝ) : Fin S.n → ℝ) ∈ zhSimplexCarrier S.n (pbtcTriFinset f₀) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i; by_cases h : i = v_S <;> simp [h]
      · rw [Fintype.sum_eq_single v_S (fun i hi => by simp [hi]), Pi.single_eq_same]
      · intro i hi
        have hne : i ≠ v_S := fun hEq => hi (hEq ▸ hvS_in_f0)
        simp [Pi.single_eq_of_ne hne]
    have hSingle_vS_carr : (Pi.single v_S (1 : ℝ) : Fin S.n → ℝ) ∈ S.carrier :=
      ⟨f₀, hf₀, hSingle_vS_simp⟩
    have hSingle_vN_bic0 :
        (Pi.single v_N (1 : ℝ) : Fin N.n → ℝ) ∈ bic '' (S.carrier ×ˢ {(0 : ℝ)}) := by
      refine ⟨(Pi.single v_S (1 : ℝ), 0), ⟨hSingle_vS_carr, Set.mem_singleton 0⟩, ?_⟩
      rw [hBic0 _ hSingle_vS_carr, hPush_single]
    have hInt_vN : ∀ f_b : Finset (Fin N.n), N.isBdryFace f_b → v_N ∉ f_b := by
      intro f_b hfb hv_in
      have hmem_nb : (Pi.single v_N (1 : ℝ) : Fin N.n → ℝ) ∈ N.carrier \ N.bdryCarrier := by
        rw [← hPush_single, ← hBic0 _ hSingle_vS_carr]
        exact hMaps_bic ⟨hSingle_vS_carr, by norm_num, by norm_num⟩
      apply hmem_nb.2
      refine ⟨f_b, hfb, ?_, ?_, ?_⟩
      · intro j; by_cases h : j = v_N <;> simp [h]
      · exact hSumSingleN v_N
      · intro j hj
        have hne : j ≠ v_N := fun hEq => hj (hEq ▸ hv_in)
        simp [Pi.single_eq_of_ne hne]
    obtain ⟨slicePos, _, hInj_slice, hZero_slice0⟩ := hSliceEx v_N hSingle_vN_bic0
    let sliceLin : (Fin N.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => ∑ i : Fin N.n, w i • slicePos i
        map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    have hBic0_img : bic '' (S.carrier ×ˢ {(0 : ℝ)}) = pbtcPushLinear ι '' S.carrier := by
      ext w
      constructor
      · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        have ht0 : t = 0 := Set.mem_singleton_iff.mp ht
        rw [ht0, hBic0 u hu]
        exact Set.mem_image_of_mem _ hu
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(u, 0), ⟨hu, Set.mem_singleton 0⟩, hBic0 u hu⟩
    have hZero_slice : ∀ w ∈ N.closedStar v_N,
        (sliceLin w) 2 = 0 ↔ w ∈ pbtcPushLinear ι '' S.carrier := by
      intro w hw
      rw [← hBic0_img]
      exact hZero_slice0 w hw
    have hComp_simp : ∀ s : Finset (Fin S.n), IsCompact (zhSimplexCarrier S.n s) := by
      intro s
      have hEq : zhSimplexCarrier S.n s =
          ((⋂ i : Fin S.n, {w : Fin S.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin S.n → ℝ | ∑ i : Fin S.n, w i = 1}) ∩
          (⋂ i : Fin S.n, ⋂ (_ : i ∉ s), {w : Fin S.n → ℝ | w i = 0}) := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      have hClosed : IsClosed (zhSimplexCarrier S.n s) := by
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const)
      refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ : Fin S.n => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
        hClosed ?_
      intro w hw i _
      exact ⟨hw.1 i, by
        rw [← hw.2.1]
        exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
    have hCarr_eq : S.carrier =
        ⋃ f ∈ S.tris.toFinset, zhSimplexCarrier S.n (pbtcTriFinset f) := by
      ext u; simp [PBTCCombSurf2.carrier]
    have hComp_Scarr : IsCompact S.carrier := by
      rw [hCarr_eq]
      exact S.tris.toFinset.finite_toSet.isCompact_biUnion fun f _ => hComp_simp (pbtcTriFinset f)
    let T_star : Finset (Fin S.n × Fin S.n × Fin S.n) :=
      S.tris.toFinset.filter (fun f => v_S ∈ pbtcTriFinset f)
    let ClosedStar_S : Set (Fin S.n → ℝ) :=
      ⋃ f ∈ T_star, zhSimplexCarrier S.n (pbtcTriFinset f)
    have hComp_CS : IsCompact ClosedStar_S :=
      T_star.finite_toSet.isCompact_biUnion fun f _ => hComp_simp (pbtcTriFinset f)
    let D : Set ((Fin S.n → ℝ) × ℝ) := S.carrier ×ˢ Set.Icc (-2 : ℝ) 2
    have hComp_D : IsCompact D := hComp_Scarr.prod isCompact_Icc
    let c_lo : ℝ := (s₀ - 1) / 8
    let c_hi : ℝ := (s₀ + 1) / 8
    have hc_sub_Ioo : Set.Ioo c_lo c_hi ⊆ Set.Ioo (-2 : ℝ) 2 := by
      intro t ht
      rcases hs₀ with rfl | rfl | rfl <;>
        (dsimp [c_lo, c_hi] at ht; constructor <;> linarith [ht.1, ht.2])
    have hc_sub_Icc : Set.Icc c_lo c_hi ⊆ Set.Icc (-2 : ℝ) 2 := by
      intro t ht
      rcases hs₀ with rfl | rfl | rfl <;>
        (dsimp [c_lo, c_hi] at ht; constructor <;> linarith [ht.1, ht.2])
    let W_dom : Set ((Fin S.n → ℝ) × ℝ) :=
      {u ∈ S.carrier | 0 < u v_S ∧ pbtcPushLinear ι u ∉ K_34} ×ˢ Set.Ioo c_lo c_hi
    have hWdom_sub_open : W_dom ⊆ S.carrier ×ˢ Set.Ioo (-2 : ℝ) 2 :=
      fun _ hq => ⟨hq.1.1, hc_sub_Ioo hq.2⟩
    have hWdom_sub_D : W_dom ⊆ D :=
      fun _ hq => ⟨hq.1.1, Set.Ioo_subset_Icc_self (hc_sub_Ioo hq.2)⟩
    let F_bad : Set ((Fin S.n → ℝ) × ℝ) :=
      {q | q.1 v_S ≤ 0} ∪ {q | pbtcPushLinear ι q.1 ∈ K_34} ∪
        {q | q.2 ≤ c_lo} ∪ {q | c_hi ≤ q.2}
    have hClosed_Fbad : IsClosed F_bad :=
      (((isClosed_le ((continuous_apply v_S).comp continuous_fst) continuous_const).union
        (hClosed_K34.preimage
          ((pbtcPushLinear ι).continuous_of_finiteDimensional.comp continuous_fst))).union
        (isClosed_le continuous_snd continuous_const)).union
        (isClosed_le continuous_const continuous_snd)
    have hDiff_eq : D \ W_dom = D ∩ F_bad := by
      ext ⟨u, t⟩
      simp only [D, W_dom, F_bad, Set.mem_sdiff, Set.mem_prod, Set.mem_ofPred_eq,
        Set.mem_Ioo, Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨⟨hu, ht⟩, hnot⟩
        refine ⟨⟨hu, ht⟩, ?_⟩
        by_contra hnb
        rcases not_or.mp hnb with ⟨h123, h4⟩
        rcases not_or.mp h123 with ⟨h12, h3⟩
        rcases not_or.mp h12 with ⟨h1, h2⟩
        exact hnot ⟨⟨hu, not_le.mp h1, h2⟩, not_le.mp h3, not_le.mp h4⟩
      · rintro ⟨⟨hu, ht⟩, hbad⟩
        refine ⟨⟨hu, ht⟩, ?_⟩
        rintro ⟨⟨_, hpos, hnk⟩, hlo, hhi⟩
        rcases hbad with ((h1 | h2) | h3) | h4
        · linarith
        · exact hnk h2
        · linarith
        · linarith
    have hComp_Ddiff : IsCompact (D \ W_dom) := by
      rw [hDiff_eq]
      exact hComp_D.of_isClosed_subset (hComp_D.isClosed.inter hClosed_Fbad) Set.inter_subset_left
    have hClosed_bic_diff : IsClosed (bic '' (D \ W_dom)) :=
      (hComp_Ddiff.image_of_continuousOn (hCont_bic.mono Set.sdiff_subset)).isClosed
    let V_loc : Set (Fin N.n → ℝ) := O_bic2 \ (bic '' (D \ W_dom))
    have hOpen_Vloc : IsOpen V_loc := hOpen_Obic2.sdiff hClosed_bic_diff
    have hVloc_inter : V_loc ∩ N.carrier = bic '' W_dom := by
      ext w
      constructor
      · rintro ⟨⟨hw_O, hw_ndiff⟩, hw_N⟩
        have hw_img : w ∈ bic '' (S.carrier ×ˢ Set.Ioo (-2 : ℝ) 2) := by
          rw [← hObic2_eq]
          exact ⟨hw_O, hw_N⟩
        rcases hw_img with ⟨q, hq, rfl⟩
        have hq_D : q ∈ D := ⟨hq.1, Set.Ioo_subset_Icc_self hq.2⟩
        by_cases hq_W : q ∈ W_dom
        · exact Set.mem_image_of_mem bic hq_W
        · exact False.elim (hw_ndiff (Set.mem_image_of_mem bic ⟨hq_D, hq_W⟩))
      · rintro ⟨q, hq_W, rfl⟩
        have hq_open : bic q ∈ O_bic2 ∩ N.carrier := by
          rw [hObic2_eq]
          exact Set.mem_image_of_mem bic (hWdom_sub_open hq_W)
        refine ⟨⟨hq_open.1, ?_⟩, hq_open.2⟩
        rintro ⟨q', hq'_diff, hEq⟩
        have hqq' : q' = q := hInj_bic hq'_diff.1 (hWdom_sub_D hq_W) hEq
        exact hq'_diff.2 (hqq' ▸ hq_W)
    have hw0_Wdom : (u₀, s₀ / 8) ∈ W_dom :=
      ⟨⟨⟨f₀, hf₀, hu₀_simp⟩, hvS_pos, hNot_K34⟩,
        by dsimp [c_lo]; linarith, by dsimp [c_hi]; linarith⟩
    have hw0_Vloc : bic (u₀, s₀ / 8) ∈ V_loc := by
      have hmem : bic (u₀, s₀ / 8) ∈ V_loc ∩ N.carrier := by
        rw [hVloc_inter]
        exact Set.mem_image_of_mem bic hw0_Wdom
      exact hmem.1
    let U_cl : Set (Fin S.n → ℝ) := ClosedStar_S \ (pbtcPushLinear ι ⁻¹' O_34)
    have hComp_Ucl : IsCompact U_cl :=
      hComp_CS.diff (hOpen_O34.preimage (pbtcPushLinear ι).continuous_of_finiteDimensional)
    let W_cl : Set ((Fin S.n → ℝ) × ℝ) := U_cl ×ˢ Set.Icc c_lo c_hi
    have hComp_Wcl : IsCompact W_cl := hComp_Ucl.prod isCompact_Icc
    have hWcl_sub_D : W_cl ⊆ D := by
      rintro ⟨u, t⟩ ⟨⟨hu_cs, _⟩, ht⟩
      rcases Set.mem_iUnion₂.mp hu_cs with ⟨f, hf_T, hu_f⟩
      exact ⟨⟨f, List.mem_toFinset.mp (Finset.mem_filter.mp hf_T).1, hu_f⟩, hc_sub_Icc ht⟩
    have hClosed_bic_Wcl : IsClosed (bic '' W_cl) :=
      (hComp_Wcl.image_of_continuousOn (hCont_bic.mono hWcl_sub_D)).isClosed
    have hWdom_sub_Wcl : W_dom ⊆ W_cl := by
      rintro ⟨u, t⟩ ⟨⟨⟨f, hf, hu_f⟩, hv_pos, hnk⟩, ht⟩
      have hv_in_f : v_S ∈ pbtcTriFinset f := by
        by_contra hnot
        have h0 := hu_f.2.2 v_S hnot
        linarith
      have hu_cs : u ∈ ClosedStar_S :=
        Set.mem_iUnion₂.mpr ⟨f, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf, hv_in_f⟩, hu_f⟩
      have hno34 : u ∉ pbtcPushLinear ι ⁻¹' O_34 :=
        fun h34 => hnk (hO34_to_K34 u ⟨f, hf, hu_f⟩ h34)
      exact ⟨⟨hu_cs, hno34⟩, Set.Ioo_subset_Icc_self ht⟩
    have hCl_sub : closure (V_loc ∩ N.carrier) ⊆
        bic '' ({u ∈ S.carrier | pbtcPushLinear ι u ∈ N.closedStar v_N ∧
          pbtcPushLinear ι u ∉ O_34} ×ˢ Set.Icc c_lo c_hi) := by
      have h1 : closure (V_loc ∩ N.carrier) ⊆ bic '' W_cl := by
        rw [hVloc_inter]
        exact closure_minimal (Set.image_mono hWdom_sub_Wcl) hClosed_bic_Wcl
      refine h1.trans (Set.image_mono ?_)
      rintro ⟨u, t⟩ ⟨⟨hu_cs, hno34⟩, ht⟩
      rcases Set.mem_iUnion₂.mp hu_cs with ⟨f, hf_T, hu_f⟩
      rcases Finset.mem_filter.mp hf_T with ⟨hf_mem, hv_f⟩
      have hf : f ∈ S.tris := List.mem_toFinset.mp hf_mem
      exact ⟨⟨⟨f, hf, hu_f⟩, hStarPush f hf hv_f u hu_f, hno34⟩, ht⟩
    exact ⟨v_S, sliceLin, V_loc, hvS_pos, hv_pt_pos, hv_pt_star, hInt_vN,
      hInj_slice, hZero_slice, hOpen_Vloc, hw0_Vloc, hVloc_inter, hCl_sub⟩

  have hCubeSec :
      ∀ (v_N : Fin N.n) (sliceLin : (Fin N.n → ℝ) →ₗ[ℝ] R3)
        (S_zero K_avoid : Set (Fin N.n → ℝ)) (v_pt : Fin N.n → ℝ),
        (∀ f_b : Finset (Fin N.n), N.isBdryFace f_b → v_N ∉ f_b) →
        Set.InjOn sliceLin (N.closedStar v_N) →
        (∀ w ∈ N.closedStar v_N, (sliceLin w) 2 = 0 ↔ w ∈ S_zero) →
        v_pt ∈ N.closedStar v_N →
        v_pt ∈ S_zero →
        0 < v_pt v_N →
        IsClosed K_avoid →
        v_pt ∉ K_avoid →
        ∃ (ε_sec : ℝ) (p_sec : R3 → (Fin N.n → ℝ)),
          0 < ε_sec ∧
          ContinuousOn p_sec (Metric.ball (0 : R3) ε_sec) ∧
          p_sec 0 = v_pt ∧
          ∀ u ∈ Metric.ball (0 : R3) ε_sec,
            p_sec u ∈ S_zero \ K_avoid ∧
            (sliceLin (p_sec u)) 0 - (sliceLin v_pt) 0 = u 0 ∧
            (sliceLin (p_sec u)) 1 - (sliceLin v_pt) 1 = u 1 := by
    have hEng3 := hEng.2.2.1
    have hOriN := hStarN.1
    clear hEng hCup hTool B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
      u_N c_in c_out j_a E_N hStarN hSep hPlug hBic hInner_mk hPolyConv
      hPrismSlice hVertStar
    intro v_N sliceLin S_zero K_avoid v_pt hIntV hInj_slice hZero_slice
      hv_star hv_zero hv_pos hClosed_avoid hv_not_avoid
    obtain ⟨φ_v, ψ_v, _, hPA_ψ, _, hMaps_φ, hMaps_ψ, hLeft_φψ, hRight_φψ, _, hBdry_φ⟩ :=
      (hOriN.2.2.2.2.2.2 v_N).1 hIntV
    let x_pt : R3 := φ_v v_pt
    have hx_pt_closed : x_pt ∈ closedCube3 1 := hMaps_φ hv_star
    have hx_pt_ψ : ψ_v x_pt = v_pt := hLeft_φψ v_pt hv_star
    have hx_pt_open : x_pt ∈ openCube3 1 := by
      by_contra hnot
      have hmem : x_pt ∈ closedCube3 1 \ openCube3 1 := ⟨hx_pt_closed, hnot⟩
      rw [← hBdry_φ] at hmem
      rcases hmem with ⟨w', ⟨hw'_star, hw'_zero⟩, hw'_eq⟩
      have hw'_vpt : w' = v_pt := by
        calc w' = ψ_v (φ_v w') := (hLeft_φψ w' hw'_star).symm
          _ = ψ_v x_pt := by rw [hw'_eq]
          _ = v_pt := hx_pt_ψ
      rw [hw'_vpt] at hw'_zero
      linarith
    let F_star : R3 → R3 := sliceLin ∘ ψ_v
    have hCont_slice : Continuous sliceLin := sliceLin.continuous_of_finiteDimensional
    obtain ⟨hCont_ψ, cells_ψ, hPart_ψ, hAff_ψ⟩ := hPA_ψ
    have hPA_Fstar : IsPiecewiseAffineMapOn (closedCube3 1) F_star := by
      refine ⟨hCont_slice.comp_continuousOn hCont_ψ, cells_ψ, hPart_ψ, ?_⟩
      intro H hH
      obtain ⟨A, hEqA⟩ := hAff_ψ H hH
      refine ⟨sliceLin.toAffineMap.comp A, fun x hx => ?_⟩
      dsimp only [F_star, Function.comp_apply]
      rw [hEqA hx, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
    have hInj_Fstar : Set.InjOn F_star (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hψ_eq : ψ_v x₁ = ψ_v x₂ := hInj_slice (hMaps_ψ hx₁) (hMaps_ψ hx₂) hEq
      calc x₁ = φ_v (ψ_v x₁) := (hRight_φψ x₁ hx₁).symm
        _ = φ_v (ψ_v x₂) := by rw [hψ_eq]
        _ = x₂ := hRight_φψ x₂ hx₂
    have hBox1_eq : polyCellSet (ssbccpBoxCell 1 1) = closedCube3 1 := by
      rw [hBoxCell_eq 1 1]
      ext x
      simp only [closedCube3, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h01, h2⟩ i
        fin_cases i
        · exact le_trans (le_max_left _ _) h01
        · exact le_trans (le_max_right _ _) h01
        · exact h2
      · intro hx
        exact ⟨max_le (hx 0) (hx 1), hx 2⟩
    have hOpen_cube1 : IsOpen (openCube3 1) := by
      have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
        ext x; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hOpen_sub_int : openCube3 1 ⊆ interior (polyCellSet (ssbccpBoxCell 1 1)) := by
      refine hOpen_cube1.subset_interior_iff.mpr ?_
      rw [hBox1_eq]
      exact fun _ hx i => le_of_lt (hx i)
    have h0_open1 : (0 : R3) ∈ openCube3 1 := by intro i; simp
    have hInt_box1_ne : (interior (polyCellSet (ssbccpBoxCell 1 1))).Nonempty :=
      ⟨0, hOpen_sub_int h0_open1⟩
    have hOpen_img : IsOpen (F_star '' openCube3 1) :=
      hEng3 (ssbccpBoxCell 1 1) F_star hInt_box1_ne
        (by rwa [hBox1_eq]) (by rwa [hBox1_eq]) (openCube3 1) hOpen_cube1 hOpen_sub_int
    have hSlice_in_img : sliceLin v_pt ∈ F_star '' openCube3 1 := by
      refine ⟨x_pt, hx_pt_open, ?_⟩
      dsimp only [F_star, Function.comp_apply]
      rw [hx_pt_ψ]
    obtain ⟨ε₁, hε₁, hBall_ε₁⟩ := Metric.isOpen_iff.mp hOpen_img (sliceLin v_pt) hSlice_in_img
    let Y_cube : Set R3 := F_star '' closedCube3 1
    have hBall_sub_Y : Metric.ball (sliceLin v_pt) ε₁ ⊆ Y_cube :=
      hBall_ε₁.trans (Set.image_mono fun _ hx i => le_of_lt (hx i))
    have hComp_cube1 : IsCompact (closedCube3 1) := hComp_cube 1 (by norm_num)
    have : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp hComp_cube1
    let f_sub : ↥(closedCube3 1) → ↥Y_cube :=
      fun x => ⟨(closedCube3 1).domRestrict F_star x, Set.mem_image_of_mem F_star x.2⟩
    have hBij_fsub : Function.Bijective f_sub := by
      constructor
      · intro x₁ x₂ hEq
        exact Subtype.ext (hInj_Fstar x₁.2 x₂.2 (congrArg Subtype.val hEq))
      · rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    let g_cube : ↥(closedCube3 1) ≃ ↥Y_cube := Equiv.ofBijective f_sub hBij_fsub
    have hCont_gcube : Continuous g_cube := by
      change Continuous f_sub
      exact (continuousOn_iff_continuous_domRestrict.mp hPA_Fstar.1).subtype_mk _
    have hCont_gsymm : Continuous g_cube.symm :=
      hCont_gcube.continuous_symm_of_equiv_compact_to_t2
    let G_inv : ↥Y_cube → (Fin N.n → ℝ) :=
      fun y => (closedCube3 1).domRestrict ψ_v (g_cube.symm y)
    have hCont_Ginv : Continuous G_inv :=
      (continuousOn_iff_continuous_domRestrict.mp hCont_ψ).comp hCont_gsymm
    have hGinv_spec : ∀ y : ↥Y_cube,
        G_inv y ∈ N.closedStar v_N ∧ sliceLin (G_inv y) = y.1 := by
      intro y
      let x := g_cube.symm y
      have hx_eq : g_cube x = y := g_cube.apply_symm_apply y
      have hF_eq : F_star x.1 = y.1 := congrArg Subtype.val hx_eq
      exact ⟨hMaps_ψ x.2, hF_eq⟩
    have hv_z0 : (sliceLin v_pt) 2 = 0 := (hZero_slice v_pt hv_star).mpr hv_zero
    let y_of : R3 → R3 :=
      fun u => BraidClosure.mkR3 ((sliceLin v_pt) 0 + u 0) ((sliceLin v_pt) 1 + u 1) 0
    have hCont_yof : Continuous y_of := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · change Continuous (fun u : R3 => (sliceLin v_pt) 0 + u 0)
        exact continuous_const.add (hCont_coord 0)
      · change Continuous (fun u : R3 => (sliceLin v_pt) 1 + u 1)
        exact continuous_const.add (hCont_coord 1)
      · change Continuous (fun _ : R3 => (0 : ℝ))
        exact continuous_const
    let B₁ : Set R3 := Metric.ball (0 : R3) ε₁
    have hMem_Y : ∀ u ∈ B₁, y_of u ∈ Y_cube := by
      intro u hu
      apply hBall_sub_Y
      rw [Metric.mem_ball, dist_eq_norm]
      have hu_norm : ‖u‖ < ε₁ := by simpa [B₁, Metric.mem_ball, dist_zero_right] using hu
      let d : R3 := y_of u - sliceLin v_pt
      have hd0 : d.ofLp 0 = u.ofLp 0 := by
        change (y_of u) 0 - (sliceLin v_pt) 0 = u 0
        simp [y_of, BraidClosure.mkR3]
      have hd1 : d.ofLp 1 = u.ofLp 1 := by
        change (y_of u) 1 - (sliceLin v_pt) 1 = u 1
        simp [y_of, BraidClosure.mkR3]
      have hd2 : d.ofLp 2 = 0 := by
        change (y_of u) 2 - (sliceLin v_pt) 2 = 0
        rw [hv_z0]; simp [y_of, BraidClosure.mkR3]
      have hd_sq : ‖d‖ ^ 2 = ∑ i : Fin 3, ‖d.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) d
      have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
      rw [Fin.sum_univ_three, hd0, hd1, hd2, norm_zero] at hd_sq
      rw [Fin.sum_univ_three] at hu_sq
      have hnn_d : 0 ≤ ‖d‖ := norm_nonneg d
      have hnn_u : 0 ≤ ‖u‖ := norm_nonneg u
      have hnn_2 : 0 ≤ ‖u.ofLp 2‖ ^ 2 := sq_nonneg _
      change ‖d‖ < ε₁
      nlinarith
    let p_sec : R3 → (Fin N.n → ℝ) :=
      fun u => if hu : u ∈ B₁ then G_inv ⟨y_of u, hMem_Y u hu⟩ else v_pt
    have hContOn_psec : ContinuousOn p_sec B₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq_dom : B₁.domRestrict p_sec =
          fun u : ↥B₁ => G_inv ⟨y_of u.1, hMem_Y u.1 u.2⟩ := by
        funext u
        change p_sec u.1 = G_inv ⟨y_of u.1, hMem_Y u.1 u.2⟩
        simp only [p_sec, u.2, ↓reduceDIte]
      rw [hEq_dom]
      exact hCont_Ginv.comp ((hCont_yof.comp continuous_subtype_val).subtype_mk _)
    have h0_B₁ : (0 : R3) ∈ B₁ := Metric.mem_ball_self hε₁
    have hy0_eq : y_of 0 = sliceLin v_pt := by
      ext i; fin_cases i
      · simp [y_of, BraidClosure.mkR3]
      · simp [y_of, BraidClosure.mkR3]
      · change (y_of 0) 2 = (sliceLin v_pt) 2
        rw [hv_z0]; simp [y_of, BraidClosure.mkR3]
    have hp_sec_0 : p_sec 0 = v_pt := by
      dsimp only [p_sec]
      simp only [h0_B₁, ↓reduceDIte]
      have hsymm : g_cube.symm ⟨y_of 0, hMem_Y 0 h0_B₁⟩ = ⟨x_pt, hx_pt_closed⟩ := by
        rw [Equiv.symm_apply_eq]
        apply Subtype.ext
        dsimp only [g_cube]
        rw [Equiv.ofBijective_apply]
        change y_of 0 = F_star x_pt
        dsimp only [F_star, Function.comp_apply]
        rw [hx_pt_ψ, hy0_eq]
      dsimp only [G_inv]
      rw [hsymm]
      exact hx_pt_ψ
    have hContAt_0 : ContinuousAt p_sec 0 :=
      hContOn_psec.continuousAt (Metric.isOpen_ball.mem_nhds h0_B₁)
    have hNhds_avoid : p_sec ⁻¹' K_avoidᶜ ∈ nhds (0 : R3) :=
      hContAt_0 (hClosed_avoid.isOpen_compl.mem_nhds (by rw [hp_sec_0]; exact hv_not_avoid))
    obtain ⟨ε₂, hε₂, hBall_ε₂⟩ := Metric.mem_nhds_iff.mp hNhds_avoid
    let ε_sec : ℝ := min ε₁ ε₂
    have hε_sec : 0 < ε_sec := lt_min hε₁ hε₂
    refine ⟨ε_sec, p_sec, hε_sec,
      hContOn_psec.mono (Metric.ball_subset_ball (min_le_left _ _)), hp_sec_0, ?_⟩
    intro u hu
    have hu_B₁ : u ∈ B₁ := Metric.ball_subset_ball (min_le_left _ _) hu
    have hu_ε₂ : u ∈ Metric.ball (0 : R3) ε₂ := Metric.ball_subset_ball (min_le_right _ _) hu
    have hnot_av : p_sec u ∉ K_avoid := hBall_ε₂ hu_ε₂
    have hp_eq : p_sec u = G_inv ⟨y_of u, hMem_Y u hu_B₁⟩ := by
      simp only [p_sec, hu_B₁, ↓reduceDIte]
    rcases hGinv_spec ⟨y_of u, hMem_Y u hu_B₁⟩ with ⟨hp_star, hp_slice⟩
    rw [← hp_eq] at hp_star hp_slice
    have hp_zero : p_sec u ∈ S_zero := by
      rw [← hZero_slice (p_sec u) hp_star, hp_slice]
      simp [y_of, BraidClosure.mkR3]
    refine ⟨⟨hp_zero, hnot_av⟩, ?_, ?_⟩
    · rw [hp_slice]; simp [y_of, BraidClosure.mkR3]
    · rw [hp_slice]; simp [y_of, BraidClosure.mkR3]

  
  let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
  let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
  let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
  let π_surf := fun w => (ssbccpCollarInv S_all B_all w).1
  let τ_B := fun w => (ssbccpCollarInv S_all B_all w).2
  obtain ⟨hPA_Ehat, hInj_Ehat, _, hMaps_Ehat_full, _, hDisj_inact, _, hWall_conv,
    _, _, _, _, _, _, _, _⟩ := id hPlug
  obtain ⟨hCont_Ball, _, hMaps_Ball_full, _, _, _, hColInv_eq, _, _, _, _, _, _, _, _,
    _, _, _, _, hBic_rescaled⟩ := id hBic
  obtain ⟨_, _, _, _, _, _, _, _, _, hSurf10, _, _⟩ := hSep
  clear hPlug hBic
  have hMaps_Ehat : Set.MapsTo E_hat ssbcPlugBox N.carrier :=
    fun x hx => (hMaps_Ehat_full hx).1.1
  have hMaps_Ball : Set.MapsTo B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) N.carrier :=
    fun _ hq => (hMaps_Ball_full hq).1.1
  have hColInv : ∀ q ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2,
      π_surf (B_all q) = q.1 ∧ τ_B (B_all q) = q.2 := hColInv_eq
  have hBox21_eq : polyCellSet (ssbccpBoxCell 2 1) = ssbcPlugBox := hBoxCell_eq 2 1
  have hOpen_plug_sub : ∀ c : ℝ, c ≤ 1 →
      let O_c : Set R3 := {x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < c}
      IsOpen O_c ∧ O_c ⊆ interior (polyCellSet (ssbccpBoxCell 2 1)) := by
    intro c hc
    have hOpen : IsOpen {x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < c} :=
      (isOpen_lt (((hCont_coord 0).abs).max ((hCont_coord 1).abs)) continuous_const).inter
        (isOpen_lt ((hCont_coord 2).abs) continuous_const)
    refine ⟨hOpen, hOpen.subset_interior_iff.mpr ?_⟩
    rw [hBox21_eq]
    exact fun _ hx => ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hc⟩
  have hInt_plug_ne : (interior (polyCellSet (ssbccpBoxCell 2 1))).Nonempty :=
    ⟨0, (hOpen_plug_sub 1 le_rfl).2 (by simp)⟩
  let O_plug34 : Set R3 := {x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < 3 / 4}
  let O_plug13 : Set R3 := {x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < 13 / 16}
  obtain ⟨O_34, hOpen_O34, hO34_eq⟩ :=
    hEng.2.2.2 N (ssbccpBoxCell 2 1) E_hat hStarN hInt_plug_ne
      (by rwa [hBox21_eq]) (by rwa [hBox21_eq]) (by rwa [hBox21_eq])
      O_plug34 (hOpen_plug_sub (3 / 4) (by norm_num)).1 (hOpen_plug_sub (3 / 4) (by norm_num)).2
  obtain ⟨O_13, hOpen_O13, hO13_eq⟩ :=
    hEng.2.2.2 N (ssbccpBoxCell 2 1) E_hat hStarN hInt_plug_ne
      (by rwa [hBox21_eq]) (by rwa [hBox21_eq]) (by rwa [hBox21_eq])
      O_plug13 (hOpen_plug_sub (13 / 16) (by norm_num)).1 (hOpen_plug_sub (13 / 16) (by norm_num)).2
  let K_34 : Set (Fin N.n → ℝ) := E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 3 / 4}
  let K_13 : Set (Fin N.n → ℝ) := E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 13 / 16}
  have hClosed_K34 : IsClosed K_34 := by
    have hClosed_dom : IsClosed {x : R3 | x ∈ ssbcPlugBox ∧ |x 2| ≤ 3 / 4} :=
      ((isClosed_le (((hCont_coord 0).abs).max ((hCont_coord 1).abs)) continuous_const).inter
        (isClosed_le ((hCont_coord 2).abs) continuous_const)).inter
        (isClosed_le ((hCont_coord 2).abs) continuous_const)
    have hComp_dom : IsCompact {x : R3 | x ∈ ssbcPlugBox ∧ |x 2| ≤ 3 / 4} := by
      refine (hComp_cube 2 (by norm_num)).of_isClosed_subset hClosed_dom ?_
      rintro x ⟨⟨hxy, hz⟩, _⟩ i
      fin_cases i
      · exact le_trans (le_max_left _ _) hxy
      · exact le_trans (le_max_right _ _) hxy
      · exact le_trans hz (by norm_num)
    exact (hComp_dom.image_of_continuousOn (hPA_Ehat.1.mono fun _ hx => hx.1)).isClosed

  obtain ⟨hCont_Ehat, cells_E0, hPart_E0, hAff_E0⟩ := hPA_Ehat
  let planes_13 : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 0 0 1, 13 / 16), (BraidClosure.mkR3 0 0 (-1), 13 / 16)]
  obtain ⟨plugCells_ext, hPart_Eext, hSub_Eext, hSign_Eext⟩ :
      ∃ plugCells_ext : List PolyCell3,
        IsPolyCellPartition ssbcPlugBox plugCells_ext ∧
        (∀ K ∈ plugCells_ext, ∃ H ∈ cells_E0, polyCellSet K ⊆ polyCellSet H) ∧
        (∀ K ∈ plugCells_ext, ∀ p ∈ planes_13,
          (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) :=
    ⟨ocSplitPolyCellsMany planes_13 cells_E0, hCup.1 ssbcPlugBox planes_13 cells_E0 hPart_E0⟩
  have hAff_Eext : ∀ K ∈ plugCells_ext, ∃ A : R3 →ᵃ[ℝ] (Fin N.n → ℝ),
      Set.EqOn E_hat A (polyCellSet K) := by
    intro K hK
    rcases hSub_Eext K hK with ⟨H, hH, hKH⟩
    rcases hAff_E0 H hH with ⟨A, hEqA⟩
    exact ⟨A, hEqA.mono hKH⟩
  have hInv_plug := hTool.1 ssbcPlugBox N.n E_hat plugCells_ext hPart_Eext hInj_Ehat hAff_Eext
  obtain ⟨I_plug, hSpec_plug⟩ :
      ∃ I_plug : (K : PolyCell3) → K ∈ plugCells_ext → List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ),
        ∀ K (hK : K ∈ plugCells_ext) (w : Fin N.n → ℝ),
          (∀ u ∈ I_plug K hK, u w ≤ 0) ↔ w ∈ E_hat '' polyCellSet K :=
    ⟨fun K hK => Classical.choose (Classical.choose_spec (hInv_plug K hK)),
     fun K hK => (Classical.choose_spec (Classical.choose_spec (hInv_plug K hK))).2⟩
  let Qs_13 : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)) :=
    plugCells_ext.attach.filterMap (fun K_sub =>
      if ∀ y ∈ polyCellSet K_sub.1, |y 2| ≤ 13 / 16 then some (I_plug K_sub.1 K_sub.2) else none)

  have hSurfInN : ∀ (j : Fin m) (u : Fin (S_fam j).n → ℝ),
      u ∈ (S_fam j).carrier → pbtcPushLinear (ι_fam j) u ∈ N.carrier := by
    intro j u hu
    obtain ⟨_, _, _, _, _, _, hMaps_j, hBic0_j, _, _, _, _⟩ := hSurf10 j
    rw [← hBic0_j u hu]
    exact (hMaps_j ⟨hu, by norm_num, by norm_num⟩).1
  have hGuard_O34_K34 : ∀ (j : Fin m) (u : Fin (S_fam j).n → ℝ),
      u ∈ (S_fam j).carrier → pbtcPushLinear (ι_fam j) u ∈ O_34 →
      pbtcPushLinear (ι_fam j) u ∈ K_34 := by
    intro j u hu hIn
    have hmem : pbtcPushLinear (ι_fam j) u ∈ O_34 ∩ N.carrier := ⟨hIn, hSurfInN j u hu⟩
    rw [hO34_eq] at hmem
    rcases hmem with ⟨x, ⟨hxy, hz⟩, hEq⟩
    exact ⟨x, ⟨⟨le_of_lt hxy, le_trans (le_of_lt hz) (by norm_num)⟩, le_of_lt hz⟩, hEq⟩
  have hGuard_34_13 : ∀ (j : Fin m) (u : Fin (S_fam j).n → ℝ),
      u ∈ (S_fam j).carrier → pbtcPushLinear (ι_fam j) u ∈ K_34 →
      pbtcPushLinear (ι_fam j) u ∈ O_13 := by
    intro j u hu hIn
    rcases hIn with ⟨x, ⟨hx_box, hx_z⟩, hEq⟩
    by_cases hja : j = j_a
    · subst hja
      have hw_inter : pbtcPushLinear (ι_fam j) u ∈
          (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier) ∩ E_hat '' ssbcPlugBox :=
        ⟨Set.mem_image_of_mem _ hu, ⟨x, hx_box, hEq⟩⟩
      rcases hWall_conv _ hw_inter with ⟨x', hx'_box, hmax', hEq'⟩
      have hxx' : x' = x := hInj_Ehat hx'_box hx_box (hEq'.trans hEq.symm)
      subst hxx'
      have hx_in13 : x' ∈ O_plug13 := ⟨by linarith, by linarith⟩
      have hmem13 : pbtcPushLinear (ι_fam j) u ∈ O_13 ∩ N.carrier := by
        rw [hO13_eq, ← hEq]
        exact Set.mem_image_of_mem E_hat hx_in13
      exact hmem13.1
    · exfalso
      have hBic0_j := (hSurf10 j).2.2.2.2.2.2.2.1 u hu
      exact Set.disjoint_left.mp (hDisj_inact j hja)
        ⟨x, hx_box, hEq⟩ ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBic0_j⟩
  have hGuard_13_Qs : ∀ (j : Fin m) (u : Fin (S_fam j).n → ℝ),
      u ∈ (S_fam j).carrier → pbtcPushLinear (ι_fam j) u ∈ O_13 →
      ∃ I ∈ Qs_13, ∀ q ∈ I, q (pbtcPushLinear (ι_fam j) u) ≤ 0 := by
    intro j u hu hIn
    have hmem : pbtcPushLinear (ι_fam j) u ∈ O_13 ∩ N.carrier := ⟨hIn, hSurfInN j u hu⟩
    rw [hO13_eq] at hmem
    rcases hmem with ⟨x₀, ⟨hxy₀, hz₀⟩, hEq⟩
    have hx₀_box : x₀ ∈ ssbcPlugBox :=
      ⟨le_of_lt hxy₀, le_trans (le_of_lt hz₀) (by norm_num)⟩
    have hx₀_part : x₀ ∈ {x : R3 | ∃ K ∈ plugCells_ext, x ∈ polyCellSet K} := by
      rw [← hPart_Eext.2.2]
      exact hx₀_box
    rcases hx₀_part with ⟨K, hK, hx₀_K⟩
    rcases abs_lt.mp hz₀ with ⟨hz₀_lo, hz₀_hi⟩
    have hK_le13 : ∀ y ∈ polyCellSet K, |y 2| ≤ 13 / 16 := by
      intro y hy
      have h_up : y 2 ≤ 13 / 16 := by
        rcases hSign_Eext K hK (BraidClosure.mkR3 0 0 1, 13 / 16) (by simp [planes_13]) with
          hLe | hGe
        · have h := hLe y hy; rw [hInner_mk] at h; linarith
        · exfalso; have h := hGe x₀ hx₀_K; rw [hInner_mk] at h; linarith
      have h_dn : -(13 / 16 : ℝ) ≤ y 2 := by
        rcases hSign_Eext K hK (BraidClosure.mkR3 0 0 (-1), 13 / 16) (by simp [planes_13]) with
          hLe | hGe
        · have h := hLe y hy; rw [hInner_mk] at h; linarith
        · exfalso; have h := hGe x₀ hx₀_K; rw [hInner_mk] at h; linarith
      exact abs_le.mpr ⟨h_dn, h_up⟩
    refine ⟨I_plug K hK, List.mem_filterMap.mpr ⟨⟨K, hK⟩, List.mem_attach _ _,
      ite_eq_left_iff.mpr fun h => False.elim (h hK_le13)⟩, ?_⟩
    rw [hSpec_plug K hK]
    exact ⟨x₀, hx₀_K, hEq⟩
  have hGuard_Qs_K13 : ∀ I ∈ Qs_13, ∀ w : Fin N.n → ℝ, (∀ q ∈ I, q w ≤ 0) → w ∈ K_13 := by
    intro I hI w hw
    rcases List.mem_filterMap.mp hI with ⟨⟨K, hK⟩, _, hIf⟩
    split_ifs at hIf with hK_le13
    cases hIf
    rcases (hSpec_plug K hK w).mp hw with ⟨y, hy_K, rfl⟩
    have hy_box : y ∈ ssbcPlugBox := by
      rw [hPart_Eext.2.2]
      exact ⟨K, hK, hy_K⟩
    exact ⟨y, ⟨hy_box, hK_le13 y hy_K⟩, rfl⟩
  have hBridge : ∀ (j : Fin m) (u : Fin (S_fam j).n → ℝ),
      u ∈ (S_fam j).carrier → pbtcPushLinear (ι_fam j) u ∉ O_34 →
      ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
        let p := pbtcPushLinear (ι_fam j) u
        p ∈ S_all ∧
        B_all (p, τ) = bic_fam j (u, τ / 8) ∧
        π_surf (bic_fam j (u, τ / 8)) = p ∧
        τ_B (bic_fam j (u, τ / 8)) = τ := by
    intro j u hu hnot34 τ hτ
    let p := pbtcPushLinear (ι_fam j) u
    have hCond : j ≠ j_a ∨ p ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} := by
      by_cases hja : j = j_a
      · right
        subst hja
        rintro ⟨x, ⟨hx_box, hx_lt⟩, hEq⟩
        rcases hWall_conv p ⟨Set.mem_image_of_mem _ hu, ⟨x, hx_box, hEq⟩⟩ with
          ⟨x', hx'_box, hmax', hEq'⟩
        have hxx' : x' = x := hInj_Ehat hx'_box hx_box (hEq'.trans hEq.symm)
        subst hxx'
        have hp_mem : p ∈ O_34 ∩ N.carrier := by
          rw [hO34_eq, ← hEq]
          exact Set.mem_image_of_mem E_hat ⟨by linarith, hx_lt⟩
        exact hnot34 hp_mem.1
      · exact Or.inl hja
    have hp_Sall : p ∈ S_all := by
      by_cases hja : j = j_a
      · subst hja
        have hnot_plug34 : p ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} :=
          hCond.resolve_left (not_not.mpr rfl)
        refine Or.inl (Or.inl (Or.inl ⟨Set.mem_image_of_mem _ hu, ?_⟩))
        rintro ⟨x, ⟨hx_box, hx_lt12⟩, hEq⟩
        exact hnot_plug34 ⟨x, ⟨hx_box, lt_trans hx_lt12 (by norm_num)⟩, hEq⟩
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩,
          Set.mem_image_of_mem _ hu⟩)
    have hBall_eq : B_all (p, τ) = bic_fam j (u, τ / 8) :=
      (hBic_rescaled j u hu τ hτ hCond).1
    rcases hColInv (p, τ) ⟨hp_Sall, hτ⟩ with ⟨hπ, hτB⟩
    rw [hBall_eq] at hπ hτB
    exact ⟨hp_Sall, hBall_eq, hπ, hτB⟩

  
  have hEx_Λ : ∀ j : Fin m,
      ∃ Λ_S : List (Fin N.n → ℝ),
        ∀ (v_S : Fin (S_fam j).n) (u₀ : Fin (S_fam j).n → ℝ),
          u₀ ∈ (S_fam j).carrier →
          0 < u₀ v_S →
          pbtcPushLinear (ι_fam j) u₀ ∉ K_13 →
          ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
            ∀ C : Set (Fin N.n → ℝ),
              Convex ℝ C →
              bic_fam j (u₀, s₀ / 8) ∈ C →
              (∀ w ∈ C, ∑ i : Fin N.n, w i = 1) →
              (∀ ℓ ∈ Λ_S, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
              (∀ w ∈ C, ∃ ε > 0, ∀ α ∈ Set.Icc (0 : ℝ) ε,
                (1 - α) • bic_fam j (u₀, s₀ / 8) + α • w ∈
                  bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) →
              ∃ (A_inv : (Fin N.n → ℝ) →ᵃ[ℝ] R3) (Φ_aff : (Fin N.n → ℝ) →ᵃ[ℝ] (Fin N.n → ℝ)),
                ∀ w ∈ C,
                  (∃ u_w ∈ (S_fam j).carrier,
                    pbtcPushLinear (ι_fam j) u_w ∉ K_34 ∧
                    Φ_aff w = pbtcPushLinear (ι_fam j) u_w ∧
                    (A_inv w) 2 ∈ Set.Icc ((s₀ - 1) / 8) ((s₀ + 1) / 8) ∧
                    w = bic_fam j (u_w, (A_inv w) 2)) ∧
                  w ∈ closure (bic_fam j '' ({u ∈ (S_fam j).carrier |
                    0 < u v_S ∧ pbtcPushLinear (ι_fam j) u ∉ K_34} ×ˢ
                    Set.Ioo ((s₀ - 1) / 8) ((s₀ + 1) / 8))) := by
    intro j
    obtain ⟨hOri_j, _, _, _, _, hInj_bic_j, _, _, _, _, hPA_prism_j, _⟩ := hSurf10 j
    exact hPrismSlice N.n (S_fam j) (ι_fam j) (bic_fam j) K_34 O_13 K_13 Qs_13
      hOri_j.2.2.1 hInj_bic_j hPA_prism_j hOpen_O13
      (hGuard_34_13 j) (hGuard_13_Qs j) hGuard_Qs_K13
  obtain ⟨Λ_of, hΛ_spec⟩ :
      ∃ Λ_of : Fin m → List (Fin N.n → ℝ),
        ∀ (j : Fin m) (v_S : Fin (S_fam j).n) (u₀ : Fin (S_fam j).n → ℝ),
          u₀ ∈ (S_fam j).carrier →
          0 < u₀ v_S →
          pbtcPushLinear (ι_fam j) u₀ ∉ K_13 →
          ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
            ∀ C : Set (Fin N.n → ℝ),
              Convex ℝ C →
              bic_fam j (u₀, s₀ / 8) ∈ C →
              (∀ w ∈ C, ∑ i : Fin N.n, w i = 1) →
              (∀ ℓ ∈ Λ_of j, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
              (∀ w ∈ C, ∃ ε > 0, ∀ α ∈ Set.Icc (0 : ℝ) ε,
                (1 - α) • bic_fam j (u₀, s₀ / 8) + α • w ∈
                  bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) →
              ∃ (A_inv : (Fin N.n → ℝ) →ᵃ[ℝ] R3) (Φ_aff : (Fin N.n → ℝ) →ᵃ[ℝ] (Fin N.n → ℝ)),
                ∀ w ∈ C,
                  (∃ u_w ∈ (S_fam j).carrier,
                    pbtcPushLinear (ι_fam j) u_w ∉ K_34 ∧
                    Φ_aff w = pbtcPushLinear (ι_fam j) u_w ∧
                    (A_inv w) 2 ∈ Set.Icc ((s₀ - 1) / 8) ((s₀ + 1) / 8) ∧
                    w = bic_fam j (u_w, (A_inv w) 2)) ∧
                  w ∈ closure (bic_fam j '' ({u ∈ (S_fam j).carrier |
                    0 < u v_S ∧ pbtcPushLinear (ι_fam j) u ∉ K_34} ×ˢ
                    Set.Ioo ((s₀ - 1) / 8) ((s₀ + 1) / 8))) :=
    ⟨fun j => Classical.choose (hEx_Λ j), fun j => Classical.choose_spec (hEx_Λ j)⟩
  let Λ_ext : List (Fin N.n → ℝ) := (List.finRange m).flatMap Λ_of
  refine ⟨Λ_ext, ?_⟩
  dsimp only
  change ∀ (j : Fin m) (u₀ : Fin (S_fam j).n → ℝ),
    u₀ ∈ (S_fam j).carrier →
    pbtcPushLinear (ι_fam j) u₀ ∉ K_13 →
    ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
      let v_pt := pbtcPushLinear (ι_fam j) u₀
      ∃ (χ_loc : (Fin N.n → ℝ) → ℝ × ℝ) (V_loc : Set (Fin N.n → ℝ)),
        χ_loc v_pt = (0, 0) ∧
        IsOpen V_loc ∧
        B_all (v_pt, s₀) ∈ V_loc ∧
        V_loc ∩ N.carrier ⊆ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
        (∀ t ∈ N.tets, ∀ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
          Convex ℝ C → B_all (v_pt, s₀) ∈ C →
          (∀ ℓ ∈ Λ_ext, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
          C ⊆ closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
          ∃ A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3,
            ∀ w ∈ C, A_loc w =
              BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ∧
        Set.InjOn (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀))
          (closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) ∧
        (∀ r > 0, ∃ δ > 0,
          Metric.ball (0 : R3) δ ⊆
            (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ''
              (Metric.ball (B_all (v_pt, s₀)) r ∩ N.carrier ∩
                B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))))
  intro j u₀ hu₀ hNot13 s₀ hs₀
  let v_pt := pbtcPushLinear (ι_fam j) u₀
  have hv_not_K34 : v_pt ∉ K_34 := by
    intro hIn34
    obtain ⟨I, hI, hLeI⟩ := hGuard_13_Qs j u₀ hu₀ (hGuard_34_13 j u₀ hu₀ hIn34)
    exact hNot13 (hGuard_Qs_K13 I hI v_pt hLeI)
  have hv_not_O34 : v_pt ∉ O_34 :=
    fun hInO34 => hv_not_K34 (hGuard_O34_K34 j u₀ hu₀ hInO34)
  have hs₀_Icc2 : s₀ ∈ Set.Icc (-2 : ℝ) 2 := by
    rcases hs₀ with rfl | rfl | rfl <;> constructor <;> norm_num
  have hBand_sub2 : Set.Icc (s₀ - 1) (s₀ + 1) ⊆ Set.Icc (-2 : ℝ) 2 := by
    intro τ hτ
    rcases hs₀ with rfl | rfl | rfl <;> constructor <;> linarith [hτ.1, hτ.2]
  have hBall_vpt : B_all (v_pt, s₀) = bic_fam j (u₀, s₀ / 8) :=
    (hBridge j u₀ hu₀ hv_not_O34 s₀ hs₀_Icc2).2.1
  obtain ⟨_, _, hInj_ι_j, hTriTet_j, hCont_bic_j, hInj_bic_j, hMaps_bic_j, hBic0_j,
    _, ⟨O_bic2, hOpen_Obic2, hObic2_eq⟩, _, hSlice_s0_j⟩ := hSurf10 j
  have hSlice0_j : ∀ v : Fin N.n,
      Pi.single v (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {(0 : ℝ)}) →
      ∃ slicePos : Fin N.n → R3,
        let sliceMap : (Fin N.n → ℝ) → R3 := fun w => ∑ i : Fin N.n, w i • slicePos i
        slicePos v = 0 ∧
        Set.InjOn sliceMap (N.closedStar v) ∧
        (∀ w ∈ N.closedStar v,
          (sliceMap w) 2 = 0 ↔ w ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {(0 : ℝ)})) := by
    intro v hv
    obtain ⟨_, slicePos, hs0, hInj_s, hZero_s, _, _⟩ := (hSlice_s0_j 0 (by simp)).2 v hv
    exact ⟨slicePos, hs0, hInj_s, hZero_s⟩
  obtain ⟨v_S, sliceLin, V_loc, hvS_pos, hv_pt_pos, hv_pt_star, hInt_vN,
      hInj_slice, hZero_slice, hOpen_Vloc, hw0_Vloc, hVloc_inter, hCl_sub⟩ :=
    hVertStar (S_fam j) (ι_fam j) (bic_fam j) O_bic2 K_34 O_34
      hInj_ι_j hTriTet_j hCont_bic_j hInj_bic_j hMaps_bic_j hBic0_j
      hOpen_Obic2 hObic2_eq hSlice0_j hClosed_K34 hOpen_O34 (hGuard_O34_K34 j)
      u₀ hu₀ hv_not_K34 s₀ hs₀
  let χ_loc : (Fin N.n → ℝ) → ℝ × ℝ :=
    fun p => ((sliceLin p) 0 - (sliceLin v_pt) 0, (sliceLin p) 1 - (sliceLin v_pt) 1)
  have hCl_in_Ball : closure (V_loc ∩ N.carrier) ⊆
      B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) := by
    intro w hw
    rcases hCl_sub hw with ⟨⟨u, t⟩, ⟨⟨hu, _, hno34⟩, ht⟩, rfl⟩
    let τ : ℝ := 8 * t
    have hτ_band : τ ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
      ⟨by dsimp [τ]; linarith [ht.1], by dsimp [τ]; linarith [ht.2]⟩
    have hτ_div : τ / 8 = t := by dsimp [τ]; ring
    rcases hBridge j u hu hno34 τ (hBand_sub2 hτ_band) with ⟨hp_Sall, hBeq, _, _⟩
    rw [hτ_div] at hBeq
    exact ⟨(pbtcPushLinear (ι_fam j) u, τ), ⟨hp_Sall, hτ_band⟩, hBeq⟩
  refine ⟨χ_loc, V_loc, ?_, hOpen_Vloc, ?_, ?_, ?_, ?_, ?_⟩
  · 
    dsimp only [χ_loc]
    rw [sub_self, sub_self]
  · 
    rwa [hBall_vpt]
  · 
    exact subset_closure.trans hCl_in_Ball
  · 
    intro t ht C hC hConvC hvC hSignC
    have hw0_C : bic_fam j (u₀, s₀ / 8) ∈ C := by rwa [← hBall_vpt]
    have hSum1 : ∀ w ∈ C, ∑ i : Fin N.n, w i = 1 := fun w hw => (hC hw).2.1
    have hSign_j : ∀ ℓ ∈ Λ_of j,
        (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w) :=
      fun ℓ hℓ => hSignC ℓ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hℓ⟩)
    have hRay : ∀ w ∈ C, ∃ ε > 0, ∀ α ∈ Set.Icc (0 : ℝ) ε,
        (1 - α) • bic_fam j (u₀, s₀ / 8) + α • w ∈
          bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
      intro w hw
      let seg : ℝ → (Fin N.n → ℝ) := fun α => (1 - α) • bic_fam j (u₀, s₀ / 8) + α • w
      have hCont_seg : Continuous seg :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
      have h0_pre : (0 : ℝ) ∈ seg ⁻¹' V_loc := by
        change (1 - 0) • bic_fam j (u₀, s₀ / 8) + 0 • w ∈ V_loc
        simpa using hw0_Vloc
      obtain ⟨δ_r, hδ_r, hBall_r⟩ :=
        Metric.isOpen_iff.mp (hOpen_Vloc.preimage hCont_seg) 0 h0_pre
      refine ⟨min (δ_r / 2) 1, lt_min (half_pos hδ_r) (by norm_num), ?_⟩
      intro α hα
      have hα_le1 : α ≤ 1 := le_trans hα.2 (min_le_right _ _)
      have hseg_C : seg α ∈ C := hConvC hw0_C hw (by linarith [hα_le1]) hα.1 (by ring)
      have hseg_N : seg α ∈ N.carrier := ⟨t, ht, hC hseg_C⟩
      have hseg_V : seg α ∈ V_loc := by
        apply hBall_r
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hα.1]
        exact lt_of_le_of_lt (le_trans hα.2 (min_le_left _ _)) (half_lt_self hδ_r)
      have hseg_W : seg α ∈ V_loc ∩ N.carrier := ⟨hseg_V, hseg_N⟩
      rw [hVloc_inter] at hseg_W
      rcases hseg_W with ⟨⟨u', t'⟩, ⟨⟨hu', _⟩, ht'⟩, hEq'⟩
      refine ⟨(u', t'), ⟨hu', ?_⟩, hEq'⟩
      have hτ'_band : 8 * t' ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hτ'_2 := hBand_sub2 hτ'_band
      exact ⟨by linarith [hτ'_2.1], by linarith [hτ'_2.2]⟩
    obtain ⟨A_inv, Φ_aff, hCell_C⟩ :=
      hΛ_spec j v_S u₀ hu₀ hvS_pos hNot13 s₀ hs₀ C hConvC hw0_C hSum1 hSign_j hRay
    refine ⟨?_, ?_⟩
    · intro w hw
      have hw_cl : w ∈ closure (V_loc ∩ N.carrier) := by
        rw [hVloc_inter]
        exact (hCell_C w hw).2
      exact ⟨hw_cl, hCl_in_Ball hw_cl⟩
    · let L_xy : R3 →ₗ[ℝ] R3 :=
        { toFun := fun v => BraidClosure.mkR3 (v 0) (v 1) 0
          map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
          map_smul' := fun r x => by
            ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }
      let L_z8 : R3 →ₗ[ℝ] R3 :=
        { toFun := fun v => BraidClosure.mkR3 0 0 (8 * v 2)
          map_add' := fun x y => by
            ext i; fin_cases i
            · simp [BraidClosure.mkR3, PiLp.add_apply]
            · simp [BraidClosure.mkR3, PiLp.add_apply]
            · simp [BraidClosure.mkR3, PiLp.add_apply]; ring
          map_smul' := fun r x => by
            ext i; fin_cases i
            · simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]
            · simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]
            · simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]; ring }
      let c_shift : R3 := BraidClosure.mkR3 (-(sliceLin v_pt) 0) (-(sliceLin v_pt) 1) (-s₀)
      let A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3 :=
        (L_xy.comp sliceLin).toAffineMap.comp Φ_aff +
        L_z8.toAffineMap.comp A_inv +
        AffineMap.const ℝ (Fin N.n → ℝ) c_shift
      refine ⟨A_loc, fun w hw => ?_⟩
      rcases (hCell_C w hw).1 with ⟨u_w, hu_w, hnk_w, hΦ_w, hz_w, hw_bic⟩
      have hno34_w : pbtcPushLinear (ι_fam j) u_w ∉ O_34 :=
        fun h34 => hnk_w (hGuard_O34_K34 j u_w hu_w h34)
      let τ_w : ℝ := 8 * (A_inv w) 2
      have hτ_w_band : τ_w ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
        ⟨by dsimp [τ_w]; linarith [hz_w.1], by dsimp [τ_w]; linarith [hz_w.2]⟩
      have hτ_w_div : τ_w / 8 = (A_inv w) 2 := by dsimp [τ_w]; ring
      rcases hBridge j u_w hu_w hno34_w τ_w (hBand_sub2 hτ_w_band) with ⟨_, _, hπ_w, hτB_w⟩
      rw [hτ_w_div, ← hw_bic] at hπ_w hτB_w
      ext i
      dsimp only [A_loc, L_xy, L_z8, c_shift, χ_loc]
      simp only [AffineMap.coe_add, AffineMap.comp_apply, LinearMap.coe_toAffineMap,
        AffineMap.const_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, PiLp.add_apply, hΦ_w, hπ_w, hτB_w]
      fin_cases i
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3, τ_w]; ring
  · 
    intro w₁ hw₁ w₂ hw₂ hEq
    rcases hCl_sub hw₁.1 with ⟨⟨u₁, t₁⟩, ⟨⟨hu₁, hstar₁, hno34_1⟩, ht₁⟩, rfl⟩
    rcases hCl_sub hw₂.1 with ⟨⟨u₂, t₂⟩, ⟨⟨hu₂, hstar₂, hno34_2⟩, ht₂⟩, rfl⟩
    let p₁ := pbtcPushLinear (ι_fam j) u₁
    let p₂ := pbtcPushLinear (ι_fam j) u₂
    let τ₁ : ℝ := 8 * t₁
    let τ₂ : ℝ := 8 * t₂
    have hτ₁_band : τ₁ ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
      ⟨by dsimp [τ₁]; linarith [ht₁.1], by dsimp [τ₁]; linarith [ht₁.2]⟩
    have hτ₂_band : τ₂ ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
      ⟨by dsimp [τ₂]; linarith [ht₂.1], by dsimp [τ₂]; linarith [ht₂.2]⟩
    have hdiv₁ : τ₁ / 8 = t₁ := by dsimp [τ₁]; ring
    have hdiv₂ : τ₂ / 8 = t₂ := by dsimp [τ₂]; ring
    rcases hBridge j u₁ hu₁ hno34_1 τ₁ (hBand_sub2 hτ₁_band) with ⟨_, hB₁, hπ₁, hτB₁⟩
    rcases hBridge j u₂ hu₂ hno34_2 τ₂ (hBand_sub2 hτ₂_band) with ⟨_, hB₂, hπ₂, hτB₂⟩
    rw [hdiv₁] at hB₁ hπ₁ hτB₁
    rw [hdiv₂] at hB₂ hπ₂ hτB₂
    have hEq0 : (BraidClosure.mkR3 (χ_loc (π_surf (bic_fam j (u₁, t₁)))).1
        (χ_loc (π_surf (bic_fam j (u₁, t₁)))).2 (τ_B (bic_fam j (u₁, t₁)) - s₀)) 0 =
      (BraidClosure.mkR3 (χ_loc (π_surf (bic_fam j (u₂, t₂)))).1
        (χ_loc (π_surf (bic_fam j (u₂, t₂)))).2 (τ_B (bic_fam j (u₂, t₂)) - s₀)) 0 :=
      congrArg (fun z : R3 => z 0) hEq
    have hEq1 : (BraidClosure.mkR3 (χ_loc (π_surf (bic_fam j (u₁, t₁)))).1
        (χ_loc (π_surf (bic_fam j (u₁, t₁)))).2 (τ_B (bic_fam j (u₁, t₁)) - s₀)) 1 =
      (BraidClosure.mkR3 (χ_loc (π_surf (bic_fam j (u₂, t₂)))).1
        (χ_loc (π_surf (bic_fam j (u₂, t₂)))).2 (τ_B (bic_fam j (u₂, t₂)) - s₀)) 1 :=
      congrArg (fun z : R3 => z 1) hEq
    have hEq2 : (BraidClosure.mkR3 (χ_loc (π_surf (bic_fam j (u₁, t₁)))).1
        (χ_loc (π_surf (bic_fam j (u₁, t₁)))).2 (τ_B (bic_fam j (u₁, t₁)) - s₀)) 2 =
      (BraidClosure.mkR3 (χ_loc (π_surf (bic_fam j (u₂, t₂)))).1
        (χ_loc (π_surf (bic_fam j (u₂, t₂)))).2 (τ_B (bic_fam j (u₂, t₂)) - s₀)) 2 :=
      congrArg (fun z : R3 => z 2) hEq
    rw [hπ₁, hπ₂] at hEq0 hEq1
    rw [hτB₁, hτB₂] at hEq2
    simp [BraidClosure.mkR3, χ_loc] at hEq0 hEq1 hEq2
    have hsl0 : (sliceLin p₁) 0 = (sliceLin p₂) 0 := by linarith
    have hsl1 : (sliceLin p₁) 1 = (sliceLin p₂) 1 := by linarith
    have hτ_eq : τ₁ = τ₂ := by linarith
    have hsl2_1 : (sliceLin p₁) 2 = 0 :=
      (hZero_slice p₁ hstar₁).mpr (Set.mem_image_of_mem _ hu₁)
    have hsl2_2 : (sliceLin p₂) 2 = 0 :=
      (hZero_slice p₂ hstar₂).mpr (Set.mem_image_of_mem _ hu₂)
    have hsl_eq : sliceLin p₁ = sliceLin p₂ := by
      ext i; fin_cases i
      · exact hsl0
      · exact hsl1
      · change (sliceLin p₁) 2 = (sliceLin p₂) 2
        rw [hsl2_1, hsl2_2]
    have hp_eq : p₁ = p₂ := hInj_slice hstar₁ hstar₂ hsl_eq
    dsimp only [p₁, p₂] at hp_eq
    rw [← hB₁, ← hB₂, hp_eq, hτ_eq]
  · 
    obtain ⟨ε_sec, p_sec, hε_sec, hCont_psec, hp_sec_0, hp_sec_spec⟩ :=
      hCubeSec (ι_fam j v_S) sliceLin (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier) K_34 v_pt
        hInt_vN hInj_slice hZero_slice hv_pt_star
        (Set.mem_image_of_mem _ hu₀) hv_pt_pos hClosed_K34 hv_not_K34
    let ε₂ : ℝ := min ε_sec (1 / 2)
    have hε₂ : 0 < ε₂ := lt_min hε_sec (by norm_num)
    let Ψ₂ : R3 → (Fin N.n → ℝ) := fun u => B_all (p_sec u, s₀ + u 2)
    have hΨ₂_dom : ∀ u ∈ Metric.ball (0 : R3) ε₂,
        p_sec u ∈ S_all ∧ s₀ + u 2 ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
      intro u hu
      have hu_sec : u ∈ Metric.ball (0 : R3) ε_sec :=
        Metric.ball_subset_ball (min_le_left _ _) hu
      rcases (hp_sec_spec u hu_sec).1 with ⟨⟨u', hu', hp_eq⟩, hnot_K34⟩
      have hnot_O34 : pbtcPushLinear (ι_fam j) u' ∉ O_34 :=
        fun h34 => hnot_K34 (hp_eq ▸ hGuard_O34_K34 j u' hu' h34)
      have hp_Sall : p_sec u ∈ S_all := by
        rw [← hp_eq]
        exact (hBridge j u' hu' hnot_O34 0 ⟨by norm_num, by norm_num⟩).1
      have hu_ball : dist u 0 < ε₂ := hu
      rw [dist_zero_right] at hu_ball
      have hu_norm : ‖u‖ < 1 / 2 := lt_of_lt_of_le hu_ball (min_le_right _ _)
      have hu2_abs : |u 2| ≤ ‖u‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u 2
      rcases abs_le.mp hu2_abs with ⟨hu2_lo, hu2_hi⟩
      exact ⟨hp_Sall, ⟨by linarith, by linarith⟩⟩
    have hCont_Ψ₂ : ContinuousOn Ψ₂ (Metric.ball (0 : R3) ε₂) := by
      refine hCont_Ball.comp
        ((hCont_psec.mono (Metric.ball_subset_ball (min_le_left _ _))).prodMk
          (continuous_const.add (hCont_coord 2)).continuousOn) ?_
      intro u hu
      rcases hΨ₂_dom u hu with ⟨hp_Sall, hτ_band⟩
      exact ⟨hp_Sall, hBand_sub2 hτ_band⟩
    have hΨ₂_0 : Ψ₂ 0 = B_all (v_pt, s₀) := by
      dsimp only [Ψ₂]
      have h02 : (0 : R3) 2 = 0 := rfl
      rw [hp_sec_0, h02, add_zero]
    have hContAt_Ψ₂ : ContinuousAt Ψ₂ 0 :=
      hCont_Ψ₂.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₂))
    intro r hr
    obtain ⟨δ₁, hδ₁, hClose_Ψ₂⟩ := Metric.continuousAt_iff.mp hContAt_Ψ₂ r hr
    refine ⟨min δ₁ ε₂, lt_min hδ₁ hε₂, ?_⟩
    intro u hu
    have hu_δ₁ : dist u 0 < δ₁ := lt_of_lt_of_le hu (min_le_left _ _)
    have hu_ε₂ : u ∈ Metric.ball (0 : R3) ε₂ := Metric.ball_subset_ball (min_le_right _ _) hu
    have hu_sec : u ∈ Metric.ball (0 : R3) ε_sec :=
      Metric.ball_subset_ball (min_le_left _ _) hu_ε₂
    rcases hΨ₂_dom u hu_ε₂ with ⟨hp_Sall, hτ_band⟩
    have hτ_2 : s₀ + u 2 ∈ Set.Icc (-2 : ℝ) 2 := hBand_sub2 hτ_band
    have hΨ_ball : Ψ₂ u ∈ Metric.ball (B_all (v_pt, s₀)) r := by
      rw [Metric.mem_ball, ← hΨ₂_0]
      exact hClose_Ψ₂ hu_δ₁
    have hΨ_N : Ψ₂ u ∈ N.carrier := hMaps_Ball ⟨hp_Sall, hτ_2⟩
    have hΨ_img : Ψ₂ u ∈ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) :=
      ⟨(p_sec u, s₀ + u 2), ⟨hp_Sall, hτ_band⟩, rfl⟩
    refine ⟨Ψ₂ u, ⟨⟨hΨ_ball, hΨ_N⟩, hΨ_img⟩, ?_⟩
    rcases hColInv (p_sec u, s₀ + u 2) ⟨hp_Sall, hτ_2⟩ with ⟨hπ_u, hτB_u⟩
    change BraidClosure.mkR3 (χ_loc (π_surf (Ψ₂ u))).1 (χ_loc (π_surf (Ψ₂ u))).2
      (τ_B (Ψ₂ u) - s₀) = u
    dsimp only [Ψ₂]
    rw [hπ_u, hτB_u]
    rcases hp_sec_spec u hu_sec with ⟨_, hd0, hd1⟩
    dsimp only [χ_loc]
    rw [hd0, hd1]
    ext i; fin_cases i <;> simp [BraidClosure.mkR3]


theorem ssbccp_uca_local_collar_charts : SSBCCP3DPAEngineSpec →
    SSBCCPUcaCollarCupEngineSpec →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N : R3 → (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      IsSSBCValidPAHandle N m S_fam bic_fam u_N c_in c_out j_a E_N →
      SSBCCPPlugInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      SSBCCPBicollarEvalInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      ∃ Λ₂ : List (Fin N.n → ℝ),
        let S_all := ssbccpSAll S_fam ι_fam (ssbccpEHat S_fam bic_fam j_a E_N) j_a
        let B_all := ssbccpBAll S_fam ι_fam bic_fam (ssbccpEHat S_fam bic_fam j_a E_N)
        let π_surf := fun w => (ssbccpCollarInv S_all B_all w).1
        let τ_B := fun w => (ssbccpCollarInv S_all B_all w).2
        ∀ v_pt ∈ S_all, ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
          ∃ (χ_loc : (Fin N.n → ℝ) → ℝ × ℝ) (V_loc : Set (Fin N.n → ℝ)),
            χ_loc v_pt = (0, 0) ∧
            IsOpen V_loc ∧
            B_all (v_pt, s₀) ∈ V_loc ∧
            V_loc ∩ N.carrier ⊆ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
            (∀ t ∈ N.tets, ∀ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
              Convex ℝ C → B_all (v_pt, s₀) ∈ C →
              (∀ ℓ ∈ Λ₂, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
              C ⊆ closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
              ∃ A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3,
                ∀ w ∈ C, A_loc w =
                  BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ∧
            Set.InjOn (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀))
              (closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) ∧
            (∀ r > 0, ∃ δ > 0,
              Metric.ball (0 : R3) δ ⊆
                (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ''
                  (Metric.ball (B_all (v_pt, s₀)) r ∩ N.carrier ∩
                    B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)))) :=
by
  intro hEng hCup N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
    hStarN hSep _hHandle hPlug hBic
  have hTool : SSBCCPUcaLccPolyToolkitSpec := ssbccp_uca_lcc_poly_toolkit hCup
  let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
  let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
  let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
  let π_surf := fun w => (ssbccpCollarInv S_all B_all w).1
  let τ_B := fun w => (ssbccpCollarInv S_all B_all w).2
  obtain ⟨hPA_Ehat, hInj_Ehat, _, hMaps_Ehat_full, _, hDisj_inact, hWall_fwd, hWall_conv,
    _, _, _, _, _, _, _, _⟩ := id hPlug
  obtain ⟨hCont_Ball, _, hMaps_Ball_full, _, _, _, hColInv_eq, _, _, _, _, _, _, _, _,
    hBic_cupPlus, hBic_cupMinus, hBic_tauMem, hBic_invEval, _⟩ := id hBic
  have hMaps_Ehat : Set.MapsTo E_hat ssbcPlugBox N.carrier :=
    fun x hx => (hMaps_Ehat_full hx).1.1
  have hMaps_Ball : Set.MapsTo B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) N.carrier :=
    fun q hq => (hMaps_Ball_full hq).1.1

  have hCupPlus_sub : E_hat '' ssbccpCupPlusSet ⊆ S_all := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx_lid | ⟨hmax, hx2_lo, hx2_hi⟩
    · exact Or.inl (Or.inl (Or.inr (Set.mem_image_of_mem E_hat hx_lid)))
    · have hx_box : x ∈ ssbcPlugBox := ⟨by linarith, abs_le.mpr ⟨by linarith, hx2_hi⟩⟩
      have hx_orig : E_hat x ∈ pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier :=
        hWall_fwd x hx_box hmax
      have hx_not_del : E_hat x ∉ E_hat '' {x' ∈ ssbcPlugBox | |x' 2| < 1 / 2} := by
        rintro ⟨x', ⟨hx'_box, hx'_lt⟩, hEq⟩
        have hxx' : x' = x := hInj_Ehat hx'_box hx_box hEq
        subst hxx'
        linarith [(abs_lt.mp hx'_lt).2]
      exact Or.inl (Or.inl (Or.inl ⟨hx_orig, hx_not_del⟩))

  have hCupMinus_sub : E_hat '' ssbccpCupMinusSet ⊆ S_all := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx_lid | ⟨hmax, hx2_lo, hx2_hi⟩
    · exact Or.inl (Or.inr (Set.mem_image_of_mem E_hat hx_lid))
    · have hx_box : x ∈ ssbcPlugBox := ⟨by linarith, abs_le.mpr ⟨hx2_lo, by linarith⟩⟩
      have hx_orig : E_hat x ∈ pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier :=
        hWall_fwd x hx_box hmax
      have hx_not_del : E_hat x ∉ E_hat '' {x' ∈ ssbcPlugBox | |x' 2| < 1 / 2} := by
        rintro ⟨x', ⟨hx'_box, hx'_lt⟩, hEq⟩
        have hxx' : x' = x := hInj_Ehat hx'_box hx_box hEq
        subst hxx'
        linarith [(abs_lt.mp hx'_lt).1]
      exact Or.inl (Or.inl (Or.inl ⟨hx_orig, hx_not_del⟩))

  obtain ⟨Λ_plus, hPlus⟩ :=
    ssbccp_uca_lcc_plug_cup_charts hEng hCup hTool N E_hat S_all B_all π_surf τ_B
      hStarN hPA_Ehat hInj_Ehat hMaps_Ehat hCupPlus_sub hCont_Ball hMaps_Ball hColInv_eq
      hBic_cupPlus hBic_tauMem
      (fun y hy htau hy2 => ⟨(hBic_invEval y hy htau).1, (hBic_invEval y hy htau).2.1 hy2⟩)

  have hRefl0 : ∀ x : R3, (reflectZ x) 0 = x 0 := fun x => by simp [reflectZ]
  have hRefl1 : ∀ x : R3, (reflectZ x) 1 = x 1 := fun x => by simp [reflectZ]
  have hRefl2 : ∀ x : R3, (reflectZ x) 2 = -(x 2) := fun x => by simp [reflectZ]
  have hRefl_invol : ∀ x : R3, reflectZ (reflectZ x) = x := by
    intro x
    ext i
    fin_cases i <;> simp [reflectZ]
  have hRefl_inj : Function.Injective reflectZ :=
    Function.LeftInverse.injective hRefl_invol
  let reflectZLin : R3 →ₗ[ℝ] R3 := {
    toFun := reflectZ
    map_add' := fun x y => by ext i; fin_cases i <;> simp [reflectZ]; ring
    map_smul' := fun c x => by ext i; fin_cases i <;> simp [reflectZ]
  }
  have hCont_refl : Continuous reflectZ :=
    reflectZLin.continuous_of_finiteDimensional
  have hMaps_refl_box : Set.MapsTo reflectZ ssbcPlugBox ssbcPlugBox := by
    rintro x ⟨hxy, hz⟩
    refine ⟨?_, ?_⟩
    · rw [hRefl0, hRefl1]
      exact hxy
    · rw [hRefl2, abs_neg]
      exact hz
  have hTau_refl : ∀ x : R3, ssbcTauPlug (reflectZ x) = ssbcTauPlug x := by
    intro x
    unfold ssbcTauPlug
    rw [hRefl0, hRefl1, hRefl2, abs_neg]
  have hMaps_refl_cup : Set.MapsTo reflectZ ssbccpCupPlusSet ssbccpCupMinusSet := by
    rintro x (⟨hmax, hx2⟩ | ⟨hmax, hx2_lo, hx2_hi⟩)
    · left
      refine ⟨?_, ?_⟩
      · rw [hRefl0, hRefl1]; exact hmax
      · rw [hRefl2, hx2]
    · right
      refine ⟨?_, ?_, ?_⟩
      · rw [hRefl0, hRefl1]; exact hmax
      · rw [hRefl2]; linarith
      · rw [hRefl2]; linarith

  have hInner_mkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hBoxCell_eq : polyCellSet (ssbccpBoxCell 2 1) = ssbcPlugBox := by
    ext x
    simp only [polyCellSet, ssbccpBoxCell, ssbcPlugBox, Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · intro hx
      have h0p : x 0 ≤ 2 := by
        have h := hx (BraidClosure.mkR3 1 0 0, 2) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h0n : -(x 0) ≤ 2 := by
        have h := hx (BraidClosure.mkR3 (-1) 0 0, 2) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h1p : x 1 ≤ 2 := by
        have h := hx (BraidClosure.mkR3 0 1 0, 2) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h1n : -(x 1) ≤ 2 := by
        have h := hx (BraidClosure.mkR3 0 (-1) 0, 2) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h2p : x 2 ≤ 1 := by
        have h := hx (BraidClosure.mkR3 0 0 1, 1) (by simp)
        rw [hInner_mkR3] at h; linarith
      have h2n : -(x 2) ≤ 1 := by
        have h := hx (BraidClosure.mkR3 0 0 (-1), 1) (by simp)
        rw [hInner_mkR3] at h; linarith
      exact ⟨max_le (abs_le.mpr ⟨by linarith, h0p⟩) (abs_le.mpr ⟨by linarith, h1p⟩),
        abs_le.mpr ⟨by linarith, h2p⟩⟩
    · rintro ⟨hxy, hz⟩ p hp
      have hx0 := abs_le.mp (le_trans (le_max_left _ _) hxy)
      have hx1 := abs_le.mp (le_trans (le_max_right _ _) hxy)
      have hx2 := abs_le.mp hz
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; rw [hInner_mkR3]; linarith)

  have hBall_sub_box : Metric.ball (0 : R3) (1 / 2) ⊆ polyCellSet (ssbccpBoxCell 2 1) := by
    rw [hBoxCell_eq]
    intro x hx
    have hnorm : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hc : ∀ i : Fin 3, |x i| ≤ ‖x‖ := fun i => by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hc0 := hc 0
    have hc1 := hc 1
    have hc2 := hc 2
    exact ⟨max_le (by linarith) (by linarith), by linarith⟩
  have hInt_box_ne : (interior (polyCellSet (ssbccpBoxCell 2 1))).Nonempty :=
    ⟨0, (Metric.isOpen_ball.subset_interior_iff.mpr hBall_sub_box)
      (Metric.mem_ball_self (by norm_num))⟩
  have hPA_refl : IsPiecewiseAffineMapOn (polyCellSet (ssbccpBoxCell 2 1)) reflectZ := by
    refine ⟨hCont_refl.continuousOn, [ssbccpBoxCell 2 1], ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      exact hInt_box_ne
    · intro i j hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact False.elim (hij (Fin.ext (by omega)))
    · ext x
      simp
    · intro H _
      exact ⟨reflectZLin.toAffineMap, fun _ _ => rfl⟩
  have hPA_Ehat_refl : IsZHChartPAOn ssbcPlugBox (E_hat ∘ reflectZ) := by
    have hComp := hCup.2.1 (ssbccpBoxCell 2 1) ssbcPlugBox N.n reflectZ E_hat
      hInt_box_ne hPA_refl
      (by rw [hBoxCell_eq]; exact hMaps_refl_box)
      hPA_Ehat
    simpa only [hBoxCell_eq] using hComp

  have hInj_Ehat_refl : Set.InjOn (E_hat ∘ reflectZ) ssbcPlugBox :=
    hInj_Ehat.comp hRefl_inj.injOn hMaps_refl_box
  have hMaps_Ehat_refl : Set.MapsTo (E_hat ∘ reflectZ) ssbcPlugBox N.carrier :=
    hMaps_Ehat.comp hMaps_refl_box
  have hCup_refl_sub : (E_hat ∘ reflectZ) '' ssbccpCupPlusSet ⊆ S_all := by
    rw [Set.image_comp]
    exact (Set.image_mono hMaps_refl_cup.image_subset).trans hCupMinus_sub

  obtain ⟨Λ_minus, hMinus⟩ :=
    ssbccp_uca_lcc_plug_cup_charts hEng hCup hTool N (E_hat ∘ reflectZ) S_all B_all π_surf τ_B
      hStarN hPA_Ehat_refl hInj_Ehat_refl hMaps_Ehat_refl hCup_refl_sub
      hCont_Ball hMaps_Ball hColInv_eq
      (fun x hx τ hτ => by
        have hrx : reflectZ x ∈ ssbccpCupMinusSet := hMaps_refl_cup hx
        dsimp only [Function.comp_apply, B_all, E_hat]
        rw [hBic_cupMinus (reflectZ x) hrx τ hτ, hRefl_invol x])
      (fun y hy I hI => by
        have hry : reflectZ y ∈ ssbcPlugBox := hMaps_refl_box hy
        dsimp only [Function.comp_apply, B_all, S_all, E_hat]
        rw [hBic_tauMem (reflectZ y) hry I hI, hTau_refl y])
      (fun y hy htau hy2 => by
        have hry : reflectZ y ∈ ssbcPlugBox := hMaps_refl_box hy
        have htau_r : ssbcTauPlug (reflectZ y) ∈ Set.Icc (-2 : ℝ) 2 := by
          rwa [hTau_refl y]
        have hy2_r : (reflectZ y) 2 < 0 := by rw [hRefl2]; linarith
        dsimp only [Function.comp_apply, τ_B, π_surf, S_all, B_all, E_hat]
        refine ⟨((hBic_invEval (reflectZ y) hry htau_r).1).trans (hTau_refl y),
          ((hBic_invEval (reflectZ y) hry htau_r).2.2 hy2_r).trans (by rw [hRefl_invol y])⟩)

  obtain ⟨Λ_ext, hExt⟩ :=
    ssbccp_uca_lcc_exterior_slice_charts hEng hCup hTool N B_in B_out m S_fam ι_fam bic_fam
      U_in U_out U_pos U_neg u_N c_in c_out j_a E_N hStarN hSep hPlug hBic
  dsimp only at hExt

  refine ⟨Λ_plus ++ Λ_minus ++ Λ_ext, ?_⟩
  dsimp only
  intro v_pt hv_pt s₀ hs₀
  by_cases hCase1a : v_pt ∈ E_hat '' {x ∈ ssbccpCupPlusSet | x 2 ≤ 13 / 16}
  · rcases hCase1a with ⟨x₀, ⟨hx₀_cup, hx₀_z⟩, rfl⟩
    have hPlus_inst := hPlus x₀ hx₀_cup hx₀_z s₀ hs₀
    dsimp only [E_hat, S_all, B_all, π_surf, τ_B] at hPlus_inst
    obtain ⟨χ_loc, V_loc, h1, h2, h3, h4, h5, h6, h7⟩ := hPlus_inst
    refine ⟨χ_loc, V_loc, h1, h2, h3, h4, ?_, h6, h7⟩
    intro t ht C hC hConvC hvC hSignC
    exact h5 t ht C hC hConvC hvC (fun ℓ hℓ =>
      hSignC ℓ (List.mem_append_left _ (List.mem_append_left _ hℓ)))
  · by_cases hCase1b : v_pt ∈ E_hat '' {x ∈ ssbccpCupMinusSet | |x 2| ≤ 13 / 16}
    · rcases hCase1b with ⟨x₀, ⟨hx₀_cup, hx₀_z⟩, rfl⟩
      let x₀' : R3 := reflectZ x₀
      have hx₀'_cup : x₀' ∈ ssbccpCupPlusSet := by
        rcases hx₀_cup with ⟨hmax, hx2⟩ | ⟨hmax, hx2_lo, hx2_hi⟩
        · left
          refine ⟨?_, ?_⟩
          · dsimp only [x₀']; rw [hRefl0, hRefl1]; exact hmax
          · dsimp only [x₀']; rw [hRefl2, hx2]; ring
        · right
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [x₀']; rw [hRefl0, hRefl1]; exact hmax
          · dsimp only [x₀']; rw [hRefl2]; linarith
          · dsimp only [x₀']; rw [hRefl2]; linarith
      have hx₀'_z : x₀' 2 ≤ 13 / 16 := by
        dsimp only [x₀']
        rw [hRefl2]
        exact le_trans (neg_le_abs _) hx₀_z
      have hv_eq : ssbccpEHat S_fam bic_fam j_a E_N (reflectZ x₀') = E_hat x₀ := by
        dsimp only [E_hat, x₀']
        rw [hRefl_invol]
      have hMinus_inst := hMinus x₀' hx₀'_cup hx₀'_z s₀ hs₀
      dsimp only [Function.comp_apply, E_hat, S_all, B_all, π_surf, τ_B] at hMinus_inst
      rw [hv_eq] at hMinus_inst
      obtain ⟨χ_loc, V_loc, h1, h2, h3, h4, h5, h6, h7⟩ := hMinus_inst
      refine ⟨χ_loc, V_loc, h1, h2, h3, h4, ?_, h6, h7⟩
      intro t ht C hC hConvC hvC hSignC
      exact h5 t ht C hC hConvC hvC (fun ℓ hℓ =>
        hSignC ℓ (List.mem_append_left _ (List.mem_append_right _ hℓ)))
    · change v_pt ∈
          (((pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) \
              E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}) ∪
            E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg) ∪
          ⋃ j ∈ (Finset.univ.erase j_a), (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier) at hv_pt
      rcases hv_pt with ((hv_rem | hv_lidP) | hv_lidN) | hv_inact
      · rcases hv_rem with ⟨⟨u₀, hu₀, rfl⟩, hnot_del⟩
        have hNotPlug13 :
            pbtcPushLinear (ι_fam j_a) u₀ ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 13 / 16} := by
          rintro ⟨x, ⟨hx_box, hx_z13⟩, hEq⟩
          have hx_ge12 : 1 / 2 ≤ |x 2| := by
            by_contra hlt
            exact hnot_del ⟨x, ⟨hx_box, by linarith⟩, hEq⟩
          have hw_inter :
              pbtcPushLinear (ι_fam j_a) u₀ ∈
                (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) ∩ E_hat '' ssbcPlugBox :=
            ⟨Set.mem_image_of_mem _ hu₀, ⟨x, hx_box, hEq⟩⟩
          rcases hWall_conv _ hw_inter with ⟨x', hx'_box, hmax', hEq'⟩
          have hxx' : x' = x := hInj_Ehat hx'_box hx_box (hEq'.trans hEq.symm)
          subst hxx'
          have hx2_le1 : |x' 2| ≤ 1 := hx'_box.2
          rcases le_or_gt (0 : ℝ) (x' 2) with hx_nonneg | hx_neg
          · have habs : |x' 2| = x' 2 := abs_of_nonneg hx_nonneg
            exact hCase1a ⟨x', ⟨Or.inr ⟨hmax', by linarith, by linarith⟩, by linarith⟩, hEq⟩
          · have habs : |x' 2| = -(x' 2) := abs_of_neg hx_neg
            exact hCase1b ⟨x', ⟨Or.inr ⟨hmax', by linarith, by linarith⟩, hx_z13⟩, hEq⟩
        obtain ⟨χ_loc, V_loc, h1, h2, h3, h4, h5, h6, h7⟩ :=
          hExt j_a u₀ hu₀ hNotPlug13 s₀ hs₀
        refine ⟨χ_loc, V_loc, h1, h2, h3, h4, ?_, h6, h7⟩
        intro t ht C hC hConvC hvC hSignC
        exact h5 t ht C hC hConvC hvC (fun ℓ hℓ =>
          hSignC ℓ (List.mem_append_right _ hℓ))
      · exfalso
        rcases hv_lidP with ⟨x, hx, rfl⟩
        exact hCase1a ⟨x, ⟨Or.inl hx, by linarith [hx.2]⟩, rfl⟩
      · exfalso
        rcases hv_lidN with ⟨x, hx, rfl⟩
        have hx_abs : |x 2| ≤ 13 / 16 := by rw [hx.2]; norm_num
        exact hCase1b ⟨x, ⟨Or.inl hx, hx_abs⟩, rfl⟩
      · rcases Set.mem_iUnion₂.mp hv_inact with ⟨j, hj_mem, u₀, hu₀, rfl⟩
        have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hj_mem).1
        have hBic0_j : bic_fam j (u₀, 0) = pbtcPushLinear (ι_fam j) u₀ :=
          (hSep.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1 u₀ hu₀
        have hNotPlug13 :
            pbtcPushLinear (ι_fam j) u₀ ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 13 / 16} := by
          rintro ⟨x, ⟨hx_box, _⟩, hEq⟩
          have hmem_plug : pbtcPushLinear (ι_fam j) u₀ ∈ E_hat '' ssbcPlugBox :=
            ⟨x, hx_box, hEq⟩
          have hmem_bic :
              pbtcPushLinear (ι_fam j) u₀ ∈
                bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) :=
            ⟨(u₀, 0), ⟨hu₀, by norm_num, by norm_num⟩, hBic0_j⟩
          exact Set.disjoint_left.mp (hDisj_inact j hj_ne) hmem_plug hmem_bic
        obtain ⟨χ_loc, V_loc, h1, h2, h3, h4, h5, h6, h7⟩ :=
          hExt j u₀ hu₀ hNotPlug13 s₀ hs₀
        refine ⟨χ_loc, V_loc, h1, h2, h3, h4, ?_, h6, h7⟩
        intro t ht C hC hConvC hvC hSignC
        exact h5 t ht C hC hConvC hvC (fun ℓ hℓ =>
          hSignC ℓ (List.mem_append_right _ hℓ))


theorem ssbccp_uca_surface_triangle_prism_pa : SSBCCP3DPAEngineSpec →
    SSBCCPUcaCollarCupEngineSpec →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N : R3 → (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      IsSSBCValidPAHandle N m S_fam bic_fam u_N c_in c_out j_a E_N →
      SSBCCPPlugInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      SSBCCPBicollarEvalInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      ∃ Λ₃ : List (Fin N.n → ℝ),
        let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
        let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
        let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
        ∀ p₀ p₁ p₂ : Fin N.n → ℝ,
          (∃ t ∈ N.tets, ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
            Convex ℝ C ∧ C ⊆ S_all ∧ p₀ ∈ C ∧ p₁ ∈ C ∧ p₂ ∈ C ∧
            (∀ ℓ ∈ Λ₃, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w))) →
          IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
            (fun x => B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2)) :=
by
  intro hEng hCup N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
    hStarN hSep _hHandle hPlug hBic
  classical
  let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
  let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
  let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat

  obtain ⟨hCup_split, hCup_comp, hCup_sel, _, _, _, _, _, _, _,
    hCup_faces, hCup_maps, hCup_fwdPA, _, _, _⟩ := hCup
  obtain ⟨hPA_Ehat, hInj_Ehat, _, hMaps_Ehat, _, _, _, hWall_conv,
    _, _, _, _, _, _, _, _⟩ := hPlug
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hBall_plus, hBall_minus, _, _, hBall_surf⟩ := hBic
  have hSurf10 := hSep.2.2.2.2.2.2.2.2.2.1

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hPolyConv2 : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hPolyConv3 : ∀ (H : PolyCell3) {x₀ x₁ x₂ : R3} {c₀ c₁ c₂ : ℝ},
      x₀ ∈ polyCellSet H → x₁ ∈ polyCellSet H → x₂ ∈ polyCellSet H →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      c₀ • x₀ + c₁ • x₁ + c₂ • x₂ ∈ polyCellSet H := by
    intro H x₀ x₁ x₂ c₀ c₁ c₂ hx₀ hx₁ hx₂ hc₀ hc₁ hc₂ hsum p hp
    simp only [inner_add_right, inner_smul_right]
    calc c₀ * inner ℝ p.1 x₀ + c₁ * inner ℝ p.1 x₁ + c₂ * inner ℝ p.1 x₂
        ≤ c₀ * p.2 + c₁ * p.2 + c₂ * p.2 :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left (hx₀ p hp) hc₀)
              (mul_le_mul_of_nonneg_left (hx₁ p hp) hc₁))
            (mul_le_mul_of_nonneg_left (hx₂ p hp) hc₂)
      _ = (c₀ + c₁ + c₂) * p.2 := by ring
      _ = p.2 := by rw [hsum, one_mul]

  have hAffBary3 : ∀ {V W : Type} [AddCommGroup V] [Module ℝ V]
      [AddCommGroup W] [Module ℝ W] (A : V →ᵃ[ℝ] W) (x₀ x₁ x₂ : V) (c₀ c₁ c₂ : ℝ),
      c₀ + c₁ + c₂ = 1 →
      A (c₀ • x₀ + c₁ • x₁ + c₂ • x₂) = c₀ • A x₀ + c₁ • A x₁ + c₂ • A x₂ := by
    intro V W _ _ _ _ A x₀ x₁ x₂ c₀ c₁ c₂ hsum
    have hA0 : ∀ v : V, A v = A.linear v + A 0 := fun v => by
      simpa [vadd_eq_add] using A.map_vadd 0 v
    rw [hA0, hA0 x₀, hA0 x₁, hA0 x₂, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_add]
    have h1 : A 0 = c₀ • A 0 + c₁ • A 0 + c₂ • A 0 := by
      rw [← add_smul, ← add_smul, hsum, one_smul]
    calc (c₀ • A.linear x₀ + c₁ • A.linear x₁ + c₂ • A.linear x₂) + A 0
        = (c₀ • A.linear x₀ + c₁ • A.linear x₁ + c₂ • A.linear x₂) +
            (c₀ • A 0 + c₁ • A 0 + c₂ • A 0) :=
          congrArg ((c₀ • A.linear x₀ + c₁ • A.linear x₁ + c₂ • A.linear x₂) + ·) h1
      _ = (c₀ • A.linear x₀ + c₀ • A 0) + (c₁ • A.linear x₁ + c₁ • A 0) +
            (c₂ • A.linear x₂ + c₂ • A 0) := by abel

  let H_prism : PolyCell3 :=
    [(BraidClosure.mkR3 (-1) 0 0, 0),
     (BraidClosure.mkR3 0 (-1) 0, 0),
     (BraidClosure.mkR3 1 1 0, 1),
     (BraidClosure.mkR3 0 0 1, 2),
     (BraidClosure.mkR3 0 0 (-1), 2)]

  have hPrism_eq : polyCellSet H_prism = pecsStdTriPrism3 (-2) 2 := by
    ext x
    simp only [polyCellSet, H_prism, pecsStdTriPrism3, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [BraidClosure.mkR3, RCLike.inner_apply, conj_trivial]
    norm_num
    intro _ _ _
    exact ⟨fun ⟨ha, hb⟩ => ⟨by linarith, ha⟩, fun ⟨ha, hb⟩ => ⟨hb, by linarith⟩⟩

  have hPrism_int : (interior (polyCellSet H_prism)).Nonempty := by
    let U_p : Set R3 := {x : R3 | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 ∧ -2 < x 2 ∧ x 2 < 2}
    have hOpen_U : IsOpen U_p :=
      (isOpen_lt continuous_const (hCont_coord 0)).inter
        ((isOpen_lt continuous_const (hCont_coord 1)).inter
          ((isOpen_lt ((hCont_coord 0).add (hCont_coord 1)) continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 2)).inter
              (isOpen_lt (hCont_coord 2) continuous_const))))
    have hSub_U : U_p ⊆ polyCellSet H_prism := by
      rw [hPrism_eq]
      rintro x ⟨h0, h1, hsum, hlo, hhi⟩
      exact ⟨le_of_lt h0, le_of_lt h1, le_of_lt hsum, le_of_lt hlo, le_of_lt hhi⟩
    have hMem_c : BraidClosure.mkR3 (1 / 4) (1 / 4) 0 ∈ U_p := by
      dsimp [U_p]; simp [BraidClosure.mkR3]; norm_num
    exact ⟨BraidClosure.mkR3 (1 / 4) (1 / 4) 0, interior_maximal hSub_U hOpen_U hMem_c⟩

  have hPrism_part : IsPolyCellPartition (pecsStdTriPrism3 (-2) 2) [H_prism] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      subst hH; exact hPrism_int
    · intro i j hij
      exfalso; apply hij
      exact Fin.ext (by have := i.isLt; have := j.isLt; simp at *)
    · ext x; simp [← hPrism_eq]

  have hZHPA_congr : ∀ {X : Set R3} {F₁ F₂ : R3 → (Fin N.n → ℝ)},
      Set.EqOn F₁ F₂ X → IsZHChartPAOn X F₂ → IsZHChartPAOn X F₁ := by
    rintro X F₁ F₂ hEq ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    rcases hAff H hH with ⟨A, hA⟩
    have hSub : polyCellSet H ⊆ X := fun x hx => by
      rw [hPart.2.2]; exact ⟨H, hH, hx⟩
    exact ⟨A, (hEq.mono hSub).trans hA⟩

  let mkIneqs : (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) → ((Fin N.n → ℝ) →ᵃ[ℝ] R3) → PolyCell3 →
      List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ) :=
    fun A A_inv H_sub =>
      ((List.finRange N.n).flatMap fun i =>
        let d := (LinearMap.proj i).toAffineMap.comp (A.comp A_inv) - (LinearMap.proj i).toAffineMap
        [d, -d]) ++
      (H_sub.map fun p =>
        ((innerSL ℝ p.1).toLinearMap.toAffineMap.comp A_inv) - AffineMap.const ℝ (Fin N.n → ℝ) p.2)

  have hMkIneqs_iff : ∀ (A : R3 →ᵃ[ℝ] (Fin N.n → ℝ)) (A_inv : (Fin N.n → ℝ) →ᵃ[ℝ] R3)
      (H_sub : PolyCell3) (w : Fin N.n → ℝ),
      (∀ u ∈ mkIneqs A A_inv H_sub, u w ≤ 0) ↔
        (A (A_inv w) = w ∧ A_inv w ∈ polyCellSet H_sub) := by
    intro A A_inv H_sub w
    constructor
    · intro hAll
      refine ⟨?_, ?_⟩
      · ext i
        let d : (Fin N.n → ℝ) →ᵃ[ℝ] ℝ :=
          (LinearMap.proj i).toAffineMap.comp (A.comp A_inv) - (LinearMap.proj i).toAffineMap
        have hd_pos : d ∈ mkIneqs A A_inv H_sub := by
          apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [d]⟩
        have hd_neg : -d ∈ mkIneqs A A_inv H_sub := by
          apply List.mem_append_left
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [d]⟩
        have h1 : A (A_inv w) i - w i ≤ 0 := by simpa [d] using hAll d hd_pos
        have h2 : -(A (A_inv w) i - w i) ≤ 0 := by simpa [d] using hAll (-d) hd_neg
        linarith
      · intro p hp
        let u_p : (Fin N.n → ℝ) →ᵃ[ℝ] ℝ :=
          ((innerSL ℝ p.1).toLinearMap.toAffineMap.comp A_inv) - AffineMap.const ℝ (Fin N.n → ℝ) p.2
        have hu_p : u_p ∈ mkIneqs A A_inv H_sub :=
          List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hle : inner ℝ p.1 (A_inv w) - p.2 ≤ 0 := by simpa [u_p] using hAll u_p hu_p
        linarith
    · rintro ⟨hEq, hMem⟩ u hu
      rcases List.mem_append.mp hu with hCoord | hCell
      · rcases List.mem_flatMap.mp hCoord with ⟨i, _, hi⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · simp [hEq]
        · simp [hEq]
      · rcases List.mem_map.mp hCell with ⟨p, hp, rfl⟩
        have hle := hMem p hp
        simp only [AffineMap.coe_sub, LinearMap.coe_toAffineMap, AffineMap.comp_apply,
          AffineMap.const_apply, Pi.sub_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        linarith

  
  
  
  have ⟨_, cells₀, hPart₀, hAff₀⟩ := hPA_Ehat
  let A_of : (K : PolyCell3) → K ∈ cells₀ → R3 →ᵃ[ℝ] (Fin N.n → ℝ) :=
    fun K hK => Classical.choose (hAff₀ K hK)
  have hA_of : ∀ K (hK : K ∈ cells₀), Set.EqOn E_hat (A_of K hK) (polyCellSet K) :=
    fun K hK => Classical.choose_spec (hAff₀ K hK)

  have hLeftInv_exists : ∀ K (hK : K ∈ cells₀),
      ∃ A_inv : (Fin N.n → ℝ) →ᵃ[ℝ] R3, ∀ x : R3, A_inv (A_of K hK x) = x := by
    intro K hK
    have hSub_plug : polyCellSet K ⊆ ssbcPlugBox := fun x hx => by
      rw [hPart₀.2.2]; exact ⟨K, hK, hx⟩
    rcases hPart₀.1 K hK with ⟨x_star, hx_star⟩
    rcases Metric.isOpen_iff.mp isOpen_interior x_star hx_star with ⟨ρ, hρ_pos, hBall⟩
    have hKer : (A_of K hK).linear.ker = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hv_ne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let t : ℝ := ρ / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hρ_pos (by linarith)
      have hx_in : x_star ∈ polyCellSet K := interior_subset hx_star
      let y : R3 := t • v + x_star
      have hy_ball : y ∈ Metric.ball x_star ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
        have hcalc : ρ / (2 * ‖v‖) * ‖v‖ = ρ / 2 := by field_simp [hne]
        dsimp [t]; rw [hcalc]; linarith
      have hy_in : y ∈ polyCellSet K := interior_subset (hBall hy_ball)
      have hAy : A_of K hK y = A_of K hK x_star := by
        have hm := (A_of K hK).map_vadd x_star (t • v)
        have hlin0 : (A_of K hK).linear v = 0 := LinearMap.mem_ker.mp hv
        simpa [y, vadd_eq_add, map_smul, hlin0] using hm
      have hEy : E_hat y = E_hat x_star := by
        rw [hA_of K hK hy_in, hA_of K hK hx_in, hAy]
      have hyx : y = x_star := hInj_Ehat (hSub_plug hy_in) (hSub_plug hx_in) hEy
      have htv0 : t • v = 0 := by
        have h := congrArg (· - x_star) hyx
        simpa [y] using h
      rcases smul_eq_zero.mp htv0 with ht0 | hv0
      · linarith
      · exact hv_ne hv0
    obtain ⟨L_inv, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective (A_of K hK).linear hKer
    refine ⟨L_inv.toAffineMap + AffineMap.const ℝ (Fin N.n → ℝ) (- L_inv (A_of K hK 0)), ?_⟩
    intro x
    have hAx : A_of K hK x = (A_of K hK).linear x + A_of K hK 0 := by
      simpa [vadd_eq_add] using (A_of K hK).map_vadd 0 x
    have hLx : L_inv ((A_of K hK).linear x) = x := LinearMap.congr_fun hL_inv x
    simp [hAx, map_add, hLx]

  let Ainv_of : (K : PolyCell3) → K ∈ cells₀ → (Fin N.n → ℝ) →ᵃ[ℝ] R3 :=
    fun K hK => Classical.choose (hLeftInv_exists K hK)
  have hAinv_of : ∀ K (hK : K ∈ cells₀) (x : R3), Ainv_of K hK (A_of K hK x) = x :=
    fun K hK => Classical.choose_spec (hLeftInv_exists K hK)

  let Qs_plug : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)) :=
    cells₀.attach.map (fun ⟨K, hK⟩ => mkIneqs (A_of K hK) (Ainv_of K hK) K)
  let Qs_cup_plus : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)) :=
    ssbccpUcaCupPlusFaceCells.flatMap (fun F =>
      cells₀.attach.map (fun ⟨K, hK⟩ => mkIneqs (A_of K hK) (Ainv_of K hK) (F ++ K)))
  let Qs_cup_minus : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)) :=
    ssbccpUcaCupPlusFaceCells.flatMap (fun F =>
      cells₀.attach.map (fun ⟨K, hK⟩ => mkIneqs (A_of K hK) (Ainv_of K hK) (reflectZPolyCell F ++ K)))

  have hRefl_invol : ∀ x : R3, reflectZ (reflectZ x) = x := by
    intro x; ext i; fin_cases i <;> simp [reflectZ]

  have hRefl_inner : ∀ n_p x : R3, inner ℝ (reflectZ n_p) x = inner ℝ n_p (reflectZ x) := by
    intro n_p x
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [reflectZ]

  have hRefl_cell : ∀ (F : PolyCell3) (x : R3),
      x ∈ polyCellSet (reflectZPolyCell F) ↔ reflectZ x ∈ polyCellSet F := by
    intro F x
    simp only [polyCellSet, reflectZPolyCell, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · intro hx p hp
      rw [← hRefl_inner p.1 x]
      exact hx (reflectZ p.1, p.2) ⟨p, hp, rfl⟩
    · rintro hx _ ⟨p, hp, rfl⟩
      rw [hRefl_inner p.1 x]
      exact hx p hp

  have hPolyApp : ∀ (H₁ H₂ : PolyCell3) (x : R3),
      x ∈ polyCellSet (H₁ ++ H₂) ↔ x ∈ polyCellSet H₁ ∧ x ∈ polyCellSet H₂ := by
    intro H₁ H₂ x
    simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_append]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

  have hRefl_coord : ∀ x : R3,
      (reflectZ x) 0 = x 0 ∧ (reflectZ x) 1 = x 1 ∧ (reflectZ x) 2 = -(x 2) := by
    intro x; exact ⟨by simp [reflectZ], by simp [reflectZ], by simp [reflectZ]⟩

  have hRefl_plug : ∀ x : R3, x ∈ ssbcPlugBox → reflectZ x ∈ ssbcPlugBox := by
    rintro x ⟨hxy, hz⟩
    rcases hRefl_coord x with ⟨h0, h1, h2⟩
    exact ⟨by rw [h0, h1]; exact hxy, by rw [h2, abs_neg]; exact hz⟩

  have hCupPlus_sub_plug : ssbccpCupPlusSet ⊆ ssbcPlugBox := by
    rintro x (⟨hxy, hz⟩ | ⟨hxy, hz1, hz2⟩)
    · exact ⟨by linarith, by rw [hz]; norm_num⟩
    · exact ⟨by linarith, abs_le.mpr ⟨by linarith, hz2⟩⟩

  have hCupMinus_sub_plug : ssbccpCupMinusSet ⊆ ssbcPlugBox := by
    rintro x (⟨hxy, hz⟩ | ⟨hxy, hz1, hz2⟩)
    · exact ⟨by linarith, by rw [hz]; norm_num⟩
    · exact ⟨by linarith, abs_le.mpr ⟨hz1, by linarith⟩⟩

  have hCupMinus_to_plus : ∀ x ∈ ssbccpCupMinusSet, reflectZ x ∈ ssbccpCupPlusSet := by
    rintro x hx
    rcases hRefl_coord x with ⟨h0, h1, h2⟩
    rcases hx with ⟨hxy, hz⟩ | ⟨hxy, hz1, hz2⟩
    · left; exact ⟨by rw [h0, h1]; exact hxy, by rw [h2, hz]; norm_num⟩
    · right; exact ⟨by rw [h0, h1]; exact hxy, by linarith, by linarith⟩

  have hCupPlus_to_minus : ∀ x ∈ ssbccpCupPlusSet, reflectZ x ∈ ssbccpCupMinusSet := by
    rintro x hx
    rcases hRefl_coord x with ⟨h0, h1, h2⟩
    rcases hx with ⟨hxy, hz⟩ | ⟨hxy, hz1, hz2⟩
    · left; exact ⟨by rw [h0, h1]; exact hxy, by rw [h2, hz]⟩
    · right; exact ⟨by rw [h0, h1]; exact hxy, by linarith, by linarith⟩

  have hQs_plug_eq : E_hat '' ssbcPlugBox =
      {w : Fin N.n → ℝ | ∃ I ∈ Qs_plug, ∀ u ∈ I, u w ≤ 0} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Qs_plug, List.mem_map, List.mem_attach,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hPart₀.2.2] at hx
      rcases hx with ⟨K, hK, hxK⟩
      have hEx : E_hat x = A_of K hK x := hA_of K hK hxK
      refine ⟨_, ⟨K, hK, rfl⟩, (hMkIneqs_iff _ _ _ _).mpr ?_⟩
      rw [hEx, hAinv_of K hK x]
      exact ⟨rfl, hxK⟩
    · rintro ⟨_, ⟨K, hK, rfl⟩, hI⟩
      rcases (hMkIneqs_iff _ _ _ _).mp hI with ⟨hEq, hxK⟩
      have hx_plug : Ainv_of K hK w ∈ ssbcPlugBox := by
        rw [hPart₀.2.2]; exact ⟨K, hK, hxK⟩
      exact ⟨Ainv_of K hK w, hx_plug, (hA_of K hK hxK).trans hEq⟩

  have hQs_plus_cov : E_hat '' ssbccpCupPlusSet ⊆
      {w : Fin N.n → ℝ | ∃ I ∈ Qs_cup_plus, ∀ u ∈ I, u w ≤ 0} := by
    rintro _ ⟨x, hx_cup, rfl⟩
    have hx_plug : x ∈ ssbcPlugBox := hCupPlus_sub_plug hx_cup
    rw [hCup_faces] at hx_cup
    rcases hx_cup with ⟨F, hF, hxF⟩
    rw [hPart₀.2.2] at hx_plug
    rcases hx_plug with ⟨K, hK, hxK⟩
    have hEx : E_hat x = A_of K hK x := hA_of K hK hxK
    refine ⟨mkIneqs (A_of K hK) (Ainv_of K hK) (F ++ K), ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨F, hF, List.mem_map.mpr ⟨⟨K, hK⟩, List.mem_attach _ _, rfl⟩⟩
    · rw [hMkIneqs_iff, hEx, hAinv_of K hK x, hPolyApp]
      exact ⟨rfl, hxF, hxK⟩

  have hQs_minus_cov : E_hat '' ssbccpCupMinusSet ⊆
      {w : Fin N.n → ℝ | ∃ I ∈ Qs_cup_minus, ∀ u ∈ I, u w ≤ 0} := by
    rintro _ ⟨x, hx_cup, rfl⟩
    have hx_plug : x ∈ ssbcPlugBox := hCupMinus_sub_plug hx_cup
    have hrx_plus : reflectZ x ∈ ssbccpCupPlusSet := hCupMinus_to_plus x hx_cup
    rw [hCup_faces] at hrx_plus
    rcases hrx_plus with ⟨F, hF, hrxF⟩
    rw [hPart₀.2.2] at hx_plug
    rcases hx_plug with ⟨K, hK, hxK⟩
    have hEx : E_hat x = A_of K hK x := hA_of K hK hxK
    refine ⟨mkIneqs (A_of K hK) (Ainv_of K hK) (reflectZPolyCell F ++ K), ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨F, hF, List.mem_map.mpr ⟨⟨K, hK⟩, List.mem_attach _ _, rfl⟩⟩
    · rw [hMkIneqs_iff, hEx, hAinv_of K hK x, hPolyApp, hRefl_cell]
      exact ⟨rfl, hrxF, hxK⟩

  
  
  
  let reflectZLin : R3 →ₗ[ℝ] R3 := {
    toFun := reflectZ
    map_add' := fun x y => by ext i; fin_cases i <;> (simp [reflectZ]; try ring)
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [reflectZ]
  }

  have hPA_cup_plus : ∀ I ∈ Qs_cup_plus, ∀ p₀ p₁ p₂ : Fin N.n → ℝ,
      (∀ u ∈ I, u p₀ ≤ 0 ∧ u p₁ ≤ 0 ∧ u p₂ ≤ 0) →
      IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
        (fun x => B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2)) := by
    intro I hI p₀ p₁ p₂ hPts
    rcases List.mem_flatMap.mp hI with ⟨F, hF, hIK⟩
    rcases List.mem_map.mp hIK with ⟨⟨K, hK⟩, _, rfl⟩
    rcases (hMkIneqs_iff _ _ _ p₀).mp (fun u hu => (hPts u hu).1) with ⟨hEq0, hMem0⟩
    rcases (hMkIneqs_iff _ _ _ p₁).mp (fun u hu => (hPts u hu).2.1) with ⟨hEq1, hMem1⟩
    rcases (hMkIneqs_iff _ _ _ p₂).mp (fun u hu => (hPts u hu).2.2) with ⟨hEq2, hMem2⟩
    rcases (hPolyApp F K _).mp hMem0 with ⟨hx₀F, hx₀K⟩
    rcases (hPolyApp F K _).mp hMem1 with ⟨hx₁F, hx₁K⟩
    rcases (hPolyApp F K _).mp hMem2 with ⟨hx₂F, hx₂K⟩
    set x₀ := Ainv_of K hK p₀
    set x₁ := Ainv_of K hK p₁
    set x₂ := Ainv_of K hK p₂
    let G_plus : R3 → R3 := fun x =>
      ssbccpCupPlusFwd ((1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂) (x 2)
    have hPA_G : IsPiecewiseAffineMapOn (polyCellSet H_prism) G_plus := by
      rw [hPrism_eq]; exact hCup_fwdPA F hF x₀ hx₀F x₁ hx₁F x₂ hx₂F
    have hMaps_G : Set.MapsTo G_plus (polyCellSet H_prism) ssbcPlugBox := by
      rw [hPrism_eq]
      rintro x ⟨hx0, hx1, hsum, hlo, hhi⟩
      have hx_combF : (1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂ ∈ polyCellSet F :=
        hPolyConv3 F hx₀F hx₁F hx₂F (by linarith) hx0 hx1 (by ring)
      have hx_cup : (1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂ ∈ ssbccpCupPlusSet := by
        rw [hCup_faces]; exact ⟨F, hF, hx_combF⟩
      exact hCup_maps _ hx_cup (x 2) ⟨hlo, hhi⟩
    have hPA_comp : IsZHChartPAOn (pecsStdTriPrism3 (-2) 2) (E_hat ∘ G_plus) := by
      rw [← hPrism_eq]
      exact hCup_comp H_prism ssbcPlugBox N.n G_plus E_hat hPrism_int hPA_G hMaps_G hPA_Ehat
    refine hZHPA_congr ?_ hPA_comp
    rintro x ⟨hx0, hx1, hsum, hlo, hhi⟩
    have hx_combK : (1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂ ∈ polyCellSet K :=
      hPolyConv3 K hx₀K hx₁K hx₂K (by linarith) hx0 hx1 (by ring)
    have hx_combF : (1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂ ∈ polyCellSet F :=
      hPolyConv3 F hx₀F hx₁F hx₂F (by linarith) hx0 hx1 (by ring)
    have hx_cup : (1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂ ∈ ssbccpCupPlusSet := by
      rw [hCup_faces]; exact ⟨F, hF, hx_combF⟩
    have hE_bary : E_hat ((1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂) =
        (1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂ := by
      rw [hA_of K hK hx_combK,
        hAffBary3 (A_of K hK) x₀ x₁ x₂ (1 - x 0 - x 1) (x 0) (x 1) (by ring),
        hEq0, hEq1, hEq2]
    dsimp only [Function.comp_apply, G_plus]
    rw [← hE_bary]
    exact hBall_plus _ hx_cup (x 2) ⟨hlo, hhi⟩

  have hPA_cup_minus : ∀ I ∈ Qs_cup_minus, ∀ p₀ p₁ p₂ : Fin N.n → ℝ,
      (∀ u ∈ I, u p₀ ≤ 0 ∧ u p₁ ≤ 0 ∧ u p₂ ≤ 0) →
      IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
        (fun x => B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2)) := by
    intro I hI p₀ p₁ p₂ hPts
    rcases List.mem_flatMap.mp hI with ⟨F, hF, hIK⟩
    rcases List.mem_map.mp hIK with ⟨⟨K, hK⟩, _, rfl⟩
    rcases (hMkIneqs_iff _ _ _ p₀).mp (fun u hu => (hPts u hu).1) with ⟨hEq0, hMem0⟩
    rcases (hMkIneqs_iff _ _ _ p₁).mp (fun u hu => (hPts u hu).2.1) with ⟨hEq1, hMem1⟩
    rcases (hMkIneqs_iff _ _ _ p₂).mp (fun u hu => (hPts u hu).2.2) with ⟨hEq2, hMem2⟩
    rcases (hPolyApp (reflectZPolyCell F) K _).mp hMem0 with ⟨hx₀rF, hx₀K⟩
    rcases (hPolyApp (reflectZPolyCell F) K _).mp hMem1 with ⟨hx₁rF, hx₁K⟩
    rcases (hPolyApp (reflectZPolyCell F) K _).mp hMem2 with ⟨hx₂rF, hx₂K⟩
    set x₀ := Ainv_of K hK p₀
    set x₁ := Ainv_of K hK p₁
    set x₂ := Ainv_of K hK p₂
    let z₀ := reflectZ x₀; let z₁ := reflectZ x₁; let z₂ := reflectZ x₂
    have hz₀F : z₀ ∈ polyCellSet F := (hRefl_cell F x₀).mp hx₀rF
    have hz₁F : z₁ ∈ polyCellSet F := (hRefl_cell F x₁).mp hx₁rF
    have hz₂F : z₂ ∈ polyCellSet F := (hRefl_cell F x₂).mp hx₂rF
    let G_plus_z : R3 → R3 := fun x =>
      ssbccpCupPlusFwd ((1 - x 0 - x 1) • z₀ + x 0 • z₁ + x 1 • z₂) (x 2)
    let G_minus : R3 → R3 := fun x => reflectZLin (G_plus_z x)
    have hPA_Gpz : IsPiecewiseAffineMapOn (pecsStdTriPrism3 (-2) 2) G_plus_z :=
      hCup_fwdPA F hF z₀ hz₀F z₁ hz₁F z₂ hz₂F
    have hPA_Gm : IsPiecewiseAffineMapOn (polyCellSet H_prism) G_minus := by
      rw [hPrism_eq]
      rcases hPA_Gpz with ⟨hCont_Gpz, cells_G, hPart_G, hAff_G⟩
      refine ⟨reflectZLin.continuous_of_finiteDimensional.comp_continuousOn hCont_Gpz,
        cells_G, hPart_G, fun H hH => ?_⟩
      rcases hAff_G H hH with ⟨A_H, hEq_H⟩
      exact ⟨reflectZLin.toAffineMap.comp A_H, fun x hx => congrArg reflectZLin (hEq_H hx)⟩
    have hMaps_Gm : Set.MapsTo G_minus (polyCellSet H_prism) ssbcPlugBox := by
      rw [hPrism_eq]
      rintro x ⟨hx0, hx1, hsum, hlo, hhi⟩
      have hz_combF : (1 - x 0 - x 1) • z₀ + x 0 • z₁ + x 1 • z₂ ∈ polyCellSet F :=
        hPolyConv3 F hz₀F hz₁F hz₂F (by linarith) hx0 hx1 (by ring)
      have hz_cup : (1 - x 0 - x 1) • z₀ + x 0 • z₁ + x 1 • z₂ ∈ ssbccpCupPlusSet := by
        rw [hCup_faces]; exact ⟨F, hF, hz_combF⟩
      exact hRefl_plug _ (hCup_maps _ hz_cup (x 2) ⟨hlo, hhi⟩)
    have hPA_comp : IsZHChartPAOn (pecsStdTriPrism3 (-2) 2) (E_hat ∘ G_minus) := by
      rw [← hPrism_eq]
      exact hCup_comp H_prism ssbcPlugBox N.n G_minus E_hat hPrism_int hPA_Gm hMaps_Gm hPA_Ehat
    refine hZHPA_congr ?_ hPA_comp
    rintro x ⟨hx0, hx1, hsum, hlo, hhi⟩
    let x_comb := (1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂
    have hx_combK : x_comb ∈ polyCellSet K :=
      hPolyConv3 K hx₀K hx₁K hx₂K (by linarith) hx0 hx1 (by ring)
    have hrx_eq : reflectZ x_comb = (1 - x 0 - x 1) • z₀ + x 0 • z₁ + x 1 • z₂ := by
      change reflectZLin ((1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂) = _
      simp only [map_add, map_smul]; rfl
    have hrx_F : reflectZ x_comb ∈ polyCellSet F := by
      rw [hrx_eq]; exact hPolyConv3 F hz₀F hz₁F hz₂F (by linarith) hx0 hx1 (by ring)
    have hrx_plus : reflectZ x_comb ∈ ssbccpCupPlusSet := by
      rw [hCup_faces]; exact ⟨F, hF, hrx_F⟩
    have hx_minus : x_comb ∈ ssbccpCupMinusSet := by
      rw [← hRefl_invol x_comb]; exact hCupPlus_to_minus _ hrx_plus
    have hE_bary : E_hat x_comb = (1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂ := by
      dsimp [x_comb]
      rw [hA_of K hK hx_combK,
        hAffBary3 (A_of K hK) x₀ x₁ x₂ (1 - x 0 - x 1) (x 0) (x 1) (by ring),
        hEq0, hEq1, hEq2]
    change B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2) =
      E_hat (reflectZ (ssbccpCupPlusFwd ((1 - x 0 - x 1) • z₀ + x 0 • z₁ + x 1 • z₂) (x 2)))
    rw [← hE_bary, ← hrx_eq]
    exact hBall_minus x_comb hx_minus (x 2) ⟨hlo, hhi⟩

  
  
  
  have hSurfSlice :
      ∀ (S : PBTCCombSurf2)
        (ι_S : Fin S.n → Fin N.n)
        (bic_S : (Fin S.n → ℝ) × ℝ → (Fin N.n → ℝ))
        (O_guard : Set (Fin N.n → ℝ))
        (Qs_guard : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ))),
        IsPBTCClosedOrientSurf2 S →
        Function.Injective ι_S →
        (∀ f ∈ S.tris, IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
          (fun x => bic_S (pecsStdTriEmbed S.n f x, x 2))) →
        IsOpen O_guard →
        (pbtcPushLinear ι_S '' S.carrier) ∩ O_guard ⊆
          {w : Fin N.n → ℝ | ∃ I ∈ Qs_guard, ∀ u ∈ I, u w ≤ 0} →
        (∀ u ∈ S.carrier, pbtcPushLinear ι_S u ∉ O_guard →
          ∀ τ ∈ Set.Icc (-2 : ℝ) 2, B_all (pbtcPushLinear ι_S u, τ) = bic_S (u, τ / 8)) →
        ∃ Qs_surf : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)),
          (pbtcPushLinear ι_S '' S.carrier) \
            {w : Fin N.n → ℝ | ∃ I ∈ Qs_guard, ∀ u ∈ I, u w ≤ 0} ⊆
            {w : Fin N.n → ℝ | ∃ I ∈ Qs_surf, ∀ u ∈ I, u w ≤ 0} ∧
          (∀ I ∈ Qs_surf, ∀ p₀ p₁ p₂ : Fin N.n → ℝ,
            (∀ u ∈ I, u p₀ ≤ 0 ∧ u p₁ ≤ 0 ∧ u p₂ ≤ 0) →
            IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
              (fun x => B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2))) := by
    intro S ι_S bic_S O_guard Qs_guard hOri hInj_ι hPA_bic hOpen_guard hGuard_sub hBic_eq
    have hPush_single : ∀ a : Fin S.n,
        pbtcPushLinear ι_S (Pi.single a 1) = Pi.single (ι_S a) 1 := by
      intro a
      change (∑ i : Fin S.n,
        ((Pi.single a (1 : ℝ) : Fin S.n → ℝ) i) • (Pi.single (ι_S i) (1 : ℝ) : Fin N.n → ℝ)) = _
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Pi.single_eq_of_ne hba]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))

    have hTri_dist : ∀ f ∈ S.tris, f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2 := by
      intro f hf
      have hCard : (pbtcTriFinset f).card = 3 := hOri.2.2.1 f hf
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        have hsub : pbtcTriFinset f = {f.2.1, f.2.2} := by
          dsimp [pbtcTriFinset]; rw [hEq, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        have hle : (pbtcTriFinset f).card ≤ 2 := by
          rw [hsub]; exact le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      · intro hEq
        have hsub : pbtcTriFinset f = {f.2.1, f.2.2} := by
          dsimp [pbtcTriFinset]
          rw [hEq, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        have hle : (pbtcTriFinset f).card ≤ 2 := by
          rw [hsub]; exact le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      · intro hEq
        have hsub : pbtcTriFinset f = {f.1, f.2.2} := by
          dsimp [pbtcTriFinset]; rw [hEq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
        have hle : (pbtcTriFinset f).card ≤ 2 := by
          rw [hsub]; exact le_trans (Finset.card_insert_le _ _) (by simp)
        omega

    let Φ_lin : (Fin S.n × Fin S.n × Fin S.n) → R3 →ₗ[ℝ] (Fin N.n → ℝ) := fun f =>
      let v₀ := ι_S f.1; let v₁ := ι_S f.2.1; let v₂ := ι_S f.2.2
      { toFun := fun x => x 0 • (Pi.single v₁ (1 : ℝ) - Pi.single v₀ 1) +
                          x 1 • (Pi.single v₂ (1 : ℝ) - Pi.single v₀ 1)
        map_add' := fun x y => by
          ext i
          simp only [PiLp.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        map_smul' := fun r x => by
          ext i
          simp only [PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          ring }

    let Φ_f : (Fin S.n × Fin S.n × Fin S.n) → R3 →ᵃ[ℝ] (Fin N.n → ℝ) := fun f =>
      (Φ_lin f).toAffineMap + AffineMap.const ℝ R3 (Pi.single (ι_S f.1) (1 : ℝ) : Fin N.n → ℝ)

    have hΦ_eq : ∀ f x, Φ_f f x = pbtcPushLinear ι_S (pecsStdTriEmbed S.n f x) := by
      intro f x
      dsimp [pecsStdTriEmbed]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hPush_single, hPush_single, hPush_single]
      ext i
      simp only [Φ_f, Φ_lin, AffineMap.coe_add, LinearMap.coe_toAffineMap,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        AffineMap.const_apply]
      ring

    let β_f : (Fin S.n × Fin S.n × Fin S.n) → (Fin N.n → ℝ) →ₗ[ℝ] R3 := fun f =>
      { toFun := fun w => BraidClosure.mkR3 (w (ι_S f.2.1)) (w (ι_S f.2.2)) 0
        map_add' := fun w₁ w₂ => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
        map_smul' := fun r w => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] }

    have hβ_Φ : ∀ f ∈ S.tris, ∀ x : R3,
        β_f f (Φ_f f x) = BraidClosure.mkR3 (x 0) (x 1) 0 := by
      intro f hf x
      rcases hTri_dist f hf with ⟨hf12, hf13, hf23⟩
      have hv01 : ι_S f.1 ≠ ι_S f.2.1 := fun h => hf12 (hInj_ι h)
      have hv02 : ι_S f.1 ≠ ι_S f.2.2 := fun h => hf13 (hInj_ι h)
      have hv12 : ι_S f.2.1 ≠ ι_S f.2.2 := fun h => hf23 (hInj_ι h)
      have hval1 : Φ_f f x (ι_S f.2.1) = x 0 := by
        simp only [Φ_f, Φ_lin, AffineMap.coe_add, LinearMap.coe_toAffineMap, AffineMap.const_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hv01.symm, Pi.single_eq_of_ne hv12]
        ring
      have hval2 : Φ_f f x (ι_S f.2.2) = x 1 := by
        simp only [Φ_f, Φ_lin, AffineMap.coe_add, LinearMap.coe_toAffineMap, AffineMap.const_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hv02.symm, Pi.single_eq_of_ne hv12.symm]
        ring
      change BraidClosure.mkR3 (Φ_f f x (ι_S f.2.1)) (Φ_f f x (ι_S f.2.2)) 0 = _
      rw [hval1, hval2]

    let pullPlane_f : (Fin S.n × Fin S.n × Fin S.n) → ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ) → R3 × ℝ :=
      fun f u =>
        let v₀ := ι_S f.1; let v₁ := ι_S f.2.1; let v₂ := ι_S f.2.2
        (BraidClosure.mkR3 (u (Pi.single v₁ 1) - u (Pi.single v₀ 1))
                           (u (Pi.single v₂ 1) - u (Pi.single v₀ 1)) 0,
         - u (Pi.single v₀ 1))

    have hPull_eval : ∀ f u x,
        inner ℝ (pullPlane_f f u).1 x - (pullPlane_f f u).2 = u (Φ_f f x) := by
      intro f u x
      have hu0 : ∀ w : Fin N.n → ℝ, u w = u.linear w + u 0 := fun w => by
        simpa [vadd_eq_add] using u.map_vadd 0 w
      have hΦ_exp : Φ_f f x =
          x 0 • (Pi.single (ι_S f.2.1) (1 : ℝ) - Pi.single (ι_S f.1) 1) +
          x 1 • (Pi.single (ι_S f.2.2) (1 : ℝ) - Pi.single (ι_S f.1) 1) +
          Pi.single (ι_S f.1) 1 := by
        simp [Φ_f, Φ_lin]
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [pullPlane_f, BraidClosure.mkR3, RCLike.inner_apply]
      rw [hΦ_exp, hu0 (x 0 • _ + x 1 • _ + _),
        hu0 (Pi.single (ι_S f.1) 1), hu0 (Pi.single (ι_S f.2.1) 1),
        hu0 (Pi.single (ι_S f.2.2) 1)]
      simp only [map_add, map_sub, map_smul, smul_eq_mul]
      ring

    have hEmbed_mem : ∀ f ∈ S.tris, ∀ x ∈ pecsStdTriPrism3 (-2) 2,
        pecsStdTriEmbed S.n f x ∈ S.carrier := by
      rintro f hf x ⟨hx0, hx1, hsum, _, _⟩
      have hSum_single : ∀ a : Fin S.n,
          ∑ i : Fin S.n, (Pi.single a (1 : ℝ) : Fin S.n → ℝ) i = 1 := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; exact Pi.single_eq_of_ne hba _
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      refine ⟨f, hf, ?_, ?_, ?_⟩
      · intro i
        dsimp [pecsStdTriEmbed]
        have h10 : 0 ≤ 1 - x 0 - x 1 := by linarith
        have hs1 : 0 ≤ (Pi.single f.1 (1 : ℝ) : Fin S.n → ℝ) i := by
          by_cases h : i = f.1 <;> simp [h]
        have hs2 : 0 ≤ (Pi.single f.2.1 (1 : ℝ) : Fin S.n → ℝ) i := by
          by_cases h : i = f.2.1 <;> simp [h]
        have hs3 : 0 ≤ (Pi.single f.2.2 (1 : ℝ) : Fin S.n → ℝ) i := by
          by_cases h : i = f.2.2 <;> simp [h]
        exact add_nonneg (add_nonneg (mul_nonneg h10 hs1) (mul_nonneg hx0 hs2)) (mul_nonneg hx1 hs3)
      · dsimp [pecsStdTriEmbed]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSum_single, mul_one]
        ring
      · intro i hi
        have h1 : i ≠ f.1 := fun h => hi (by simp [pbtcTriFinset, h])
        have h2 : i ≠ f.2.1 := fun h => hi (by simp [pbtcTriFinset, h])
        have h3 : i ≠ f.2.2 := fun h => hi (by simp [pbtcTriFinset, h])
        simp [pecsStdTriEmbed, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]

    let planes_f : (Fin S.n × Fin S.n × Fin S.n) → List (R3 × ℝ) := fun f =>
      (Qs_guard.flatMap id).map (pullPlane_f f)
    let splitCells_f : (Fin S.n × Fin S.n × Fin S.n) → List PolyCell3 := fun f =>
      ocSplitPolyCellsMany (planes_f f) [H_prism]
    let activeCells_f : (Fin S.n × Fin S.n × Fin S.n) → List PolyCell3 := fun f =>
      (splitCells_f f).filter (fun H =>
        decide (∀ I ∈ Qs_guard, ¬ (∀ x ∈ polyCellSet H, ∀ u ∈ I, u (Φ_f f x) ≤ 0)))

    have hAvoid_guard : ∀ f ∈ S.tris, ∀ H ∈ activeCells_f f, ∀ x ∈ polyCellSet H,
        Φ_f f x ∉ O_guard := by
      intro f hf H hH_act x hxH hIn_guard
      have hH_filt := List.mem_filter.mp hH_act
      have hH_split : H ∈ splitCells_f f := hH_filt.1
      have hNotAll : ∀ I ∈ Qs_guard, ¬ (∀ x' ∈ polyCellSet H, ∀ u ∈ I, u (Φ_f f x') ≤ 0) :=
        of_decide_eq_true hH_filt.2
      obtain ⟨hPart_sp, hSub_sp, hSign_sp⟩ :=
        hCup_split (pecsStdTriPrism3 (-2) 2) (planes_f f) [H_prism] hPrism_part
      have hH_sub_prism : polyCellSet H ⊆ pecsStdTriPrism3 (-2) 2 := by
        rcases hSub_sp H hH_split with ⟨H₀, hH₀, hSub₀⟩
        simp only [List.mem_singleton] at hH₀
        subst hH₀; rwa [hPrism_eq] at hSub₀
      rcases hPart_sp.1 H hH_split with ⟨z_star, hz_star⟩
      rcases Metric.isOpen_iff.mp isOpen_interior z_star hz_star with ⟨ρ_H, hρ_pos, hBall_z⟩
      let γ : ℝ → (Fin N.n → ℝ) := fun t => Φ_f f ((1 - t) • x + t • z_star)
      have hCont_γ : Continuous γ := by
        refine (Φ_f f).continuous_of_finiteDimensional.comp ?_
        exact (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
      have hOpen_pre : IsOpen (γ ⁻¹' O_guard) := hOpen_guard.preimage hCont_γ
      have h0_mem : (0 : ℝ) ∈ γ ⁻¹' O_guard := by simpa [γ] using hIn_guard
      rcases Metric.isOpen_iff.mp hOpen_pre 0 h0_mem with ⟨δ_t, hδt_pos, hBall_t⟩
      let t₀ : ℝ := min (1 / 2) (δ_t / 2)
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by linarith)
      have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
      have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ_t := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        have : t₀ ≤ δ_t / 2 := min_le_right _ _
        linarith
      let x_int : R3 := (1 - t₀) • x + t₀ • z_star
      have hx_int_guard : Φ_f f x_int ∈ O_guard := hBall_t ht₀_ball
      have hBall_xint : Metric.ball x_int (t₀ * ρ_H) ⊆ polyCellSet H := by
        intro q hq
        rw [Metric.mem_ball, dist_eq_norm] at hq
        let y : R3 := z_star + t₀⁻¹ • (q - x_int)
        have hy_ball : y ∈ Metric.ball z_star ρ_H := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht₀_pos))]
          have ht₀_ne : t₀ ≠ 0 := ne_of_gt ht₀_pos
          calc t₀⁻¹ * ‖q - x_int‖ < t₀⁻¹ * (t₀ * ρ_H) :=
                mul_lt_mul_of_pos_left hq (inv_pos.mpr ht₀_pos)
            _ = ρ_H := inv_mul_cancel_left₀ ht₀_ne ρ_H
        have hy_H : y ∈ polyCellSet H := interior_subset (hBall_z hy_ball)
        have hq_eq : (1 - t₀) • x + t₀ • y = q := by
          dsimp [y, x_int]
          have ht₀_ne : t₀ ≠ 0 := ne_of_gt ht₀_pos
          rw [smul_add, smul_inv_smul₀ ht₀_ne]
          abel
        rw [← hq_eq]
        exact hPolyConv2 H hxH hy_H (by linarith) (le_of_lt ht₀_pos) (by ring)
      have hx_int_H : x_int ∈ polyCellSet H :=
        hBall_xint (Metric.mem_ball_self (mul_pos ht₀_pos hρ_pos))
      have hx_int_prism : x_int ∈ pecsStdTriPrism3 (-2) 2 := hH_sub_prism hx_int_H
      have hx_int_surf : Φ_f f x_int ∈ pbtcPushLinear ι_S '' S.carrier := by
        rw [hΦ_eq]
        exact Set.mem_image_of_mem _ (hEmbed_mem f hf x_int hx_int_prism)
      rcases hGuard_sub ⟨hx_int_surf, hx_int_guard⟩ with ⟨I_star, hI_star, hI_eval⟩
      apply hNotAll I_star hI_star
      intro x' hx' u hu
      let p_u := pullPlane_f f u
      have hp_mem : p_u ∈ planes_f f := by
        refine List.mem_map.mpr ⟨u, ?_, rfl⟩
        exact List.mem_flatMap.mpr ⟨I_star, hI_star, hu⟩
      have hu_xint : inner ℝ p_u.1 x_int ≤ p_u.2 := by
        have h1 := hI_eval u hu
        rw [← hPull_eval f u x_int] at h1
        linarith
      rw [← hPull_eval f u x']
      rcases hSign_sp H hH_split p_u hp_mem with hLe | hGe
      · linarith [hLe x' hx']
      · by_cases hp0 : p_u.1 = 0
        · have h0_le : 0 ≤ p_u.2 := by simpa [hp0] using hu_xint
          have hx'_0 : inner ℝ p_u.1 x' = 0 := by simp [hp0]
          linarith
        · exfalso
          have hn_pos : 0 < ‖p_u.1‖ := norm_pos_iff.mpr hp0
          let r_rad : ℝ := t₀ * ρ_H
          have hr_pos : 0 < r_rad := mul_pos ht₀_pos hρ_pos
          let s : ℝ := r_rad / (2 * ‖p_u.1‖)
          have hs_pos : 0 < s := div_pos hr_pos (by linarith)
          let z_minus : R3 := x_int - s • p_u.1
          have hz_ball : z_minus ∈ Metric.ball x_int r_rad := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : z_minus - x_int = -(s • p_u.1) := by dsimp [z_minus]; abel
            rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            have hne : ‖p_u.1‖ ≠ 0 := ne_of_gt hn_pos
            have hcalc : r_rad / (2 * ‖p_u.1‖) * ‖p_u.1‖ = r_rad / 2 := by field_simp [hne]
            dsimp [s]; rw [hcalc]; linarith
          have hz_H : z_minus ∈ polyCellSet H := hBall_xint hz_ball
          have hGe_z := hGe z_minus hz_H
          rw [show z_minus = x_int - s • p_u.1 from rfl, inner_sub_right, inner_smul_right,
            real_inner_self_eq_norm_sq] at hGe_z
          have hpos_prod : 0 < s * ‖p_u.1‖ ^ 2 := mul_pos hs_pos (pow_pos hn_pos 2)
          linarith

    let surfCellIneqs : (Fin S.n × Fin S.n × Fin S.n) → PolyCell3 →
        List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ) := fun f H =>
      mkIneqs (Φ_f f) (β_f f).toAffineMap H
    let Qs_surf : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)) :=
      S.tris.flatMap (fun f => (activeCells_f f).map (surfCellIneqs f))

    refine ⟨Qs_surf, ?_, ?_⟩
    · rintro w ⟨⟨u, ⟨f, hf, hu_simp⟩, rfl⟩, hw_not_guard⟩
      rcases hu_simp with ⟨hu_nonneg, hu_sum1, hu_supp⟩
      rcases hTri_dist f hf with ⟨hf12, hf13, hf23⟩
      have hu_tri_sum : u f.1 + u f.2.1 + u f.2.2 = 1 := by
        have hsub : ∑ i ∈ pbtcTriFinset f, u i = ∑ i : Fin S.n, u i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu_supp i hi)
        rw [hu_sum1] at hsub
        have hnot1 : f.1 ∉ ({f.2.1, f.2.2} : Finset (Fin S.n)) := by
          simp [hf12, hf13]
        have hnot2 : f.2.1 ∉ ({f.2.2} : Finset (Fin S.n)) := by
          simp [hf23]
        dsimp [pbtcTriFinset] at hsub
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2,
          Finset.sum_singleton] at hsub
        linarith
      let x_u : R3 := BraidClosure.mkR3 (u f.2.1) (u f.2.2) 0
      have hxu_coord : x_u 0 = u f.2.1 ∧ x_u 1 = u f.2.2 ∧ x_u 2 = 0 :=
        ⟨by simp [x_u, BraidClosure.mkR3], by simp [x_u, BraidClosure.mkR3],
          by simp [x_u, BraidClosure.mkR3]⟩
      have hxu_prism : x_u ∈ pecsStdTriPrism3 (-2) 2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hxu_coord.1]; exact hu_nonneg f.2.1
        · rw [hxu_coord.2.1]; exact hu_nonneg f.2.2
        · rw [hxu_coord.1, hxu_coord.2.1]; linarith [hu_nonneg f.1]
        · rw [hxu_coord.2.2]; norm_num
        · rw [hxu_coord.2.2]; norm_num
      have hEmbed_xu : pecsStdTriEmbed S.n f x_u = u := by
        ext i
        dsimp [pecsStdTriEmbed]
        rw [hxu_coord.1, hxu_coord.2.1, show 1 - u f.2.1 - u f.2.2 = u f.1 by linarith]
        by_cases hi1 : i = f.1
        · subst hi1
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hf12, Pi.single_eq_of_ne hf13]
        · by_cases hi2 : i = f.2.1
          · subst hi2
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hf12.symm, Pi.single_eq_of_ne hf23]
          · by_cases hi3 : i = f.2.2
            · subst hi3
              simp [Pi.single_eq_same, Pi.single_eq_of_ne hf13.symm, Pi.single_eq_of_ne hf23.symm]
            · have hnot : i ∉ pbtcTriFinset f := by simp [pbtcTriFinset, hi1, hi2, hi3]
              simp [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3,
                hu_supp i hnot]
      have hΦ_xu : Φ_f f x_u = pbtcPushLinear ι_S u := by
        rw [hΦ_eq, hEmbed_xu]
      have hβ_w : β_f f (pbtcPushLinear ι_S u) = x_u := by
        rw [← hΦ_xu, hβ_Φ f hf x_u]
        ext i; fin_cases i <;> simp [x_u, BraidClosure.mkR3]
      obtain ⟨hPart_sp, _, _⟩ :=
        hCup_split (pecsStdTriPrism3 (-2) 2) (planes_f f) [H_prism] hPrism_part
      have hxu_in : x_u ∈ {x : R3 | ∃ H ∈ splitCells_f f, x ∈ polyCellSet H} := by
        rwa [← hPart_sp.2.2]
      rcases hxu_in with ⟨H, hH_sp, hxu_H⟩
      have hH_act : H ∈ activeCells_f f := by
        refine List.mem_filter.mpr ⟨hH_sp, decide_eq_true ?_⟩
        intro I hI hAll_H
        apply hw_not_guard
        refine ⟨I, hI, fun u' hu' => ?_⟩
        rw [← hΦ_xu]
        exact hAll_H x_u hxu_H u' hu'
      refine ⟨surfCellIneqs f H, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨H, hH_act, rfl⟩⟩
      · rw [hMkIneqs_iff]
        change Φ_f f (β_f f (pbtcPushLinear ι_S u)) = pbtcPushLinear ι_S u ∧
          β_f f (pbtcPushLinear ι_S u) ∈ polyCellSet H
        rw [hβ_w, hΦ_xu]
        exact ⟨rfl, hxu_H⟩
    · intro I hI p₀ p₁ p₂ hPts
      rcases List.mem_flatMap.mp hI with ⟨f, hf, hImap⟩
      rcases List.mem_map.mp hImap with ⟨H, hH_act, rfl⟩
      rcases (hMkIneqs_iff _ _ _ p₀).mp (fun u hu => (hPts u hu).1) with ⟨hEq0, hMem0⟩
      rcases (hMkIneqs_iff _ _ _ p₁).mp (fun u hu => (hPts u hu).2.1) with ⟨hEq1, hMem1⟩
      rcases (hMkIneqs_iff _ _ _ p₂).mp (fun u hu => (hPts u hu).2.2) with ⟨hEq2, hMem2⟩
      set b₀ : R3 := β_f f p₀
      set b₁ : R3 := β_f f p₁
      set b₂ : R3 := β_f f p₂
      have hH_split : H ∈ splitCells_f f := (List.mem_filter.mp hH_act).1
      obtain ⟨_, hSub_sp, _⟩ :=
        hCup_split (pecsStdTriPrism3 (-2) 2) (planes_f f) [H_prism] hPrism_part
      have hH_sub_prism : polyCellSet H ⊆ pecsStdTriPrism3 (-2) 2 := by
        rcases hSub_sp H hH_split with ⟨H₀, hH₀, hSub₀⟩
        simp only [List.mem_singleton] at hH₀
        subst hH₀; rwa [hPrism_eq] at hSub₀
      let M_lin : R3 →ₗ[ℝ] R3 :=
        { toFun := fun x => BraidClosure.mkR3
            (x 0 * (b₁ 0 - b₀ 0) + x 1 * (b₂ 0 - b₀ 0))
            (x 0 * (b₁ 1 - b₀ 1) + x 1 * (b₂ 1 - b₀ 1))
            (x 2 / 8)
          map_add' := fun x y => by
            ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; ring)
          map_smul' := fun r x => by
            ext i; fin_cases i <;> (simp [BraidClosure.mkR3]; ring) }
      let M_aff : R3 →ᵃ[ℝ] R3 :=
        M_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 (b₀ 0) (b₀ 1) 0)
      have hM_coord : ∀ x : R3,
          M_aff x 0 = (1 - x 0 - x 1) * b₀ 0 + x 0 * b₁ 0 + x 1 * b₂ 0 ∧
          M_aff x 1 = (1 - x 0 - x 1) * b₀ 1 + x 0 * b₁ 1 + x 1 * b₂ 1 ∧
          M_aff x 2 = x 2 / 8 := by
        intro x
        refine ⟨?_, ?_, ?_⟩ <;> (simp [M_aff, M_lin, BraidClosure.mkR3]; try ring)
      have hPA_M : IsPiecewiseAffineMapOn (polyCellSet H_prism) M_aff := by
        refine ⟨M_aff.continuous_of_finiteDimensional.continuousOn, [H_prism], ?_, ?_⟩
        · rwa [hPrism_eq]
        · intro H' hH'
          exact ⟨M_aff, fun _ _ => rfl⟩
      have hMaps_M : Set.MapsTo M_aff (polyCellSet H_prism) (pecsStdTriPrism3 (-2) 2) := by
        rw [hPrism_eq]
        rintro x ⟨hx0, hx1, hsum, hlo, hhi⟩
        let b_til : R3 := (1 - x 0 - x 1) • b₀ + x 0 • b₁ + x 1 • b₂
        have hb_H : b_til ∈ polyCellSet H :=
          hPolyConv3 H hMem0 hMem1 hMem2 (by linarith) hx0 hx1 (by ring)
        rcases hH_sub_prism hb_H with ⟨hb0, hb1, hbsum, _, _⟩
        have hb_c0 : b_til 0 = (1 - x 0 - x 1) * b₀ 0 + x 0 * b₁ 0 + x 1 * b₂ 0 := by
          simp [b_til]
        have hb_c1 : b_til 1 = (1 - x 0 - x 1) * b₀ 1 + x 0 * b₁ 1 + x 1 * b₂ 1 := by
          simp [b_til]
        rcases hM_coord x with ⟨hm0, hm1, hm2⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      let ψ_f : R3 → (Fin N.n → ℝ) := fun y => bic_S (pecsStdTriEmbed S.n f y, y 2)
      have hPA_comp : IsZHChartPAOn (pecsStdTriPrism3 (-2) 2) (ψ_f ∘ M_aff) := by
        rw [← hPrism_eq]
        exact hCup_comp H_prism (pecsStdTriPrism3 (-2) 2) N.n M_aff ψ_f
          hPrism_int hPA_M hMaps_M (hPA_bic f hf)
      refine hZHPA_congr ?_ hPA_comp
      rintro x ⟨hx0, hx1, hsum, hlo, hhi⟩
      let b_til : R3 := (1 - x 0 - x 1) • b₀ + x 0 • b₁ + x 1 • b₂
      have hb_H : b_til ∈ polyCellSet H :=
        hPolyConv3 H hMem0 hMem1 hMem2 (by linarith) hx0 hx1 (by ring)
      have hNotGuard : Φ_f f b_til ∉ O_guard := hAvoid_guard f hf H hH_act b_til hb_H
      have hΦ_btil : Φ_f f b_til = (1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂ := by
        dsimp [b_til]
        rw [hAffBary3 (Φ_f f) b₀ b₁ b₂ (1 - x 0 - x 1) (x 0) (x 1) (by ring)]
        change (1 - x 0 - x 1) • Φ_f f ((β_f f).toAffineMap p₀) +
               x 0 • Φ_f f ((β_f f).toAffineMap p₁) +
               x 1 • Φ_f f ((β_f f).toAffineMap p₂) = _
        rw [hEq0, hEq1, hEq2]
      have hΦ_Mx : Φ_f f (M_aff x) = Φ_f f b_til := by
        rcases hM_coord x with ⟨hm0, hm1, _⟩
        have hb0_eq : b_til 0 = M_aff x 0 := by rw [hm0]; simp [b_til]
        have hb1_eq : b_til 1 = M_aff x 1 := by rw [hm1]; simp [b_til]
        ext i
        simp only [Φ_f, Φ_lin, AffineMap.coe_add, LinearMap.coe_toAffineMap, AffineMap.const_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply]
        rw [hb0_eq, hb1_eq]
      have hMx_prism : M_aff x ∈ pecsStdTriPrism3 (-2) 2 := by
        apply hMaps_M; rw [hPrism_eq]; exact ⟨hx0, hx1, hsum, hlo, hhi⟩
      let u_x := pecsStdTriEmbed S.n f (M_aff x)
      have hux_mem : u_x ∈ S.carrier := hEmbed_mem f hf (M_aff x) hMx_prism
      have hPush_ux : pbtcPushLinear ι_S u_x = (1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂ := by
        dsimp [u_x]; rw [← hΦ_eq, hΦ_Mx, hΦ_btil]
      have hux_not_guard : pbtcPushLinear ι_S u_x ∉ O_guard := by
        rwa [hPush_ux, ← hΦ_btil]
      dsimp only [Function.comp_apply, ψ_f]
      rw [← hPush_ux, hBic_eq u_x hux_mem hux_not_guard (x 2) ⟨hlo, hhi⟩, (hM_coord x).2.2]

  
  
  
  have hBoxCell_eq : polyCellSet (ssbccpBoxCell 2 1) = ssbcPlugBox := by
    ext y
    simp only [polyCellSet, ssbccpBoxCell, ssbcPlugBox, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [BraidClosure.mkR3, RCLike.inner_apply, conj_trivial]
    norm_num
    constructor
    · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
      exact ⟨⟨abs_le.mpr ⟨by linarith, h0a⟩, abs_le.mpr ⟨by linarith, h1a⟩⟩,
        abs_le.mpr ⟨by linarith, h2a⟩⟩
    · rintro ⟨⟨hxy0, hxy1⟩, hz⟩
      rcases abs_le.mp hxy0 with ⟨h0a, h0b⟩
      rcases abs_le.mp hxy1 with ⟨h1a, h1b⟩
      rcases abs_le.mp hz with ⟨h2a, h2b⟩
      exact ⟨h0b, by linarith, h1b, by linarith, h2b, by linarith⟩

  let O_78 : Set R3 := {y : R3 | |y 0| < 2 ∧ |y 1| < 2 ∧ |y 2| < 7 / 8}
  have hOpen_O78 : IsOpen O_78 :=
    (isOpen_lt (hCont_coord 0).abs continuous_const).inter
      ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const))
  have hO78_sub_plug : O_78 ⊆ ssbcPlugBox := by
    rintro y ⟨hy0, hy1, hy2⟩
    exact ⟨max_le (le_of_lt hy0) (le_of_lt hy1), by linarith⟩
  have hO78_sub_int : O_78 ⊆ interior (polyCellSet (ssbccpBoxCell 2 1)) := by
    rw [hBoxCell_eq]
    exact interior_maximal hO78_sub_plug hOpen_O78
  have hPlug_int : (interior (polyCellSet (ssbccpBoxCell 2 1))).Nonempty := by
    refine ⟨0, hO78_sub_int ?_⟩
    dsimp [O_78]; simp only [abs_zero]; norm_num
  have hMaps_Ehat_carr : Set.MapsTo E_hat (polyCellSet (ssbccpBoxCell 2 1)) N.carrier := by
    rw [hBoxCell_eq]
    exact fun x hx => (hMaps_Ehat hx).1.1
  have hPA_Ehat_box : IsZHChartPAOn (polyCellSet (ssbccpBoxCell 2 1)) E_hat := by
    rwa [hBoxCell_eq]
  have hInj_Ehat_box : Set.InjOn E_hat (polyCellSet (ssbccpBoxCell 2 1)) := by
    rwa [hBoxCell_eq]

  obtain ⟨O_amb, hOpen_amb, hAmb_eq⟩ :=
    hEng.2.2.2 N (ssbccpBoxCell 2 1) E_hat hStarN hPlug_int
      hPA_Ehat_box hInj_Ehat_box hMaps_Ehat_carr O_78 hOpen_O78 hO78_sub_int

  
  obtain ⟨hOri_a, _, hInj_ιa, _, _, _, hMaps_bica, hBic0_a, _, _, hPA_bica, _⟩ := hSurf10 j_a
  have hAct_guard_sub :
      (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) ∩ O_amb ⊆
        {w : Fin N.n → ℝ | ∃ I ∈ Qs_plug, ∀ u ∈ I, u w ≤ 0} := by
    rintro w ⟨⟨u, hu, rfl⟩, hw_amb⟩
    have hw_carr : pbtcPushLinear (ι_fam j_a) u ∈ N.carrier := by
      rw [← hBic0_a u hu]
      exact (hMaps_bica ⟨hu, by norm_num, by norm_num⟩).1
    have hw_img : pbtcPushLinear (ι_fam j_a) u ∈ E_hat '' O_78 := by
      rw [← hAmb_eq]; exact ⟨hw_amb, hw_carr⟩
    rw [← hQs_plug_eq]
    exact Set.image_mono hO78_sub_plug hw_img

  have hAct_bic_eq : ∀ u ∈ (S_fam j_a).carrier,
      pbtcPushLinear (ι_fam j_a) u ∉ O_amb →
      ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
        B_all (pbtcPushLinear (ι_fam j_a) u, τ) = bic_fam j_a (u, τ / 8) := by
    intro u hu hnot_amb τ hτ
    refine (hBall_surf j_a u hu τ hτ (Or.inr ?_)).1
    rintro ⟨y, ⟨hy_plug, hy_z⟩, hEy⟩
    apply hnot_amb
    have hw_mem : pbtcPushLinear (ι_fam j_a) u ∈
        (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) ∩ E_hat '' ssbcPlugBox :=
      ⟨Set.mem_image_of_mem _ hu, ⟨y, hy_plug, hEy⟩⟩
    rcases hWall_conv _ hw_mem with ⟨x, hx_plug, hx_max, hEx⟩
    have hxy : x = y := hInj_Ehat hx_plug hy_plug (hEx.trans hEy.symm)
    subst hxy
    have hx0_lt : |x 0| < 2 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
    have hx1_lt : |x 1| < 2 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
    have hx_O78 : x ∈ O_78 := ⟨hx0_lt, hx1_lt, by linarith⟩
    have hw_in : pbtcPushLinear (ι_fam j_a) u ∈ E_hat '' O_78 := ⟨x, hx_O78, hEy⟩
    rw [← hAmb_eq] at hw_in
    exact hw_in.1

  obtain ⟨Qs_act, hQs_act_cov, hPA_act⟩ :=
    hSurfSlice (S_fam j_a) (ι_fam j_a) (bic_fam j_a) O_amb Qs_plug
      hOri_a hInj_ιa hPA_bica hOpen_amb hAct_guard_sub hAct_bic_eq

  
  have hInact_ex : ∀ j : Fin m, j ≠ j_a →
      ∃ Qs_j : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)),
        pbtcPushLinear (ι_fam j) '' (S_fam j).carrier ⊆
          {w : Fin N.n → ℝ | ∃ I ∈ Qs_j, ∀ u ∈ I, u w ≤ 0} ∧
        (∀ I ∈ Qs_j, ∀ p₀ p₁ p₂ : Fin N.n → ℝ,
          (∀ u ∈ I, u p₀ ≤ 0 ∧ u p₁ ≤ 0 ∧ u p₂ ≤ 0) →
          IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
            (fun x => B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2))) := by
    intro j hj
    obtain ⟨hOri_j, _, hInj_ιj, _, _, _, _, _, _, _, hPA_bicj, _⟩ := hSurf10 j
    obtain ⟨Qs_j, hCov_j, hPA_j⟩ :=
      hSurfSlice (S_fam j) (ι_fam j) (bic_fam j) ∅ []
        hOri_j hInj_ιj hPA_bicj isOpen_empty
        (by intro w hw; exact False.elim hw.2)
        (fun u hu _ τ hτ => (hBall_surf j u hu τ hτ (Or.inl hj)).1)
    refine ⟨Qs_j, ?_, hPA_j⟩
    intro w hw
    exact hCov_j ⟨hw, by simp⟩

  let Qs_inact : Fin m → List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)) :=
    fun j => if hj : j ≠ j_a then Classical.choose (hInact_ex j hj) else []

  let Qs_all : List (List ((Fin N.n → ℝ) →ᵃ[ℝ] ℝ)) :=
    Qs_cup_plus ++ Qs_cup_minus ++ Qs_act ++
      ((List.finRange m).filter (fun j => decide (j ≠ j_a))).flatMap Qs_inact

  let Λ₃ : List (Fin N.n → ℝ) :=
    (Qs_all.flatMap id).map (fun u => fun i : Fin N.n => u (Pi.single i 1))

  have hSall_cov : ∀ w ∈ S_all, ∃ I ∈ Qs_all, ∀ u ∈ I, u w ≤ 0 := by
    intro w hw
    dsimp [S_all, ssbccpSAll, ssbccpX0] at hw
    rcases hw with ((hw_rem | hw_lidP) | hw_lidN) | hw_inact
    · by_cases hw_plug : w ∈ {z : Fin N.n → ℝ | ∃ I ∈ Qs_plug, ∀ u ∈ I, u z ≤ 0}
      · have hw_plug' : w ∈ E_hat '' ssbcPlugBox := by rwa [hQs_plug_eq]
        rcases hWall_conv w ⟨hw_rem.1, hw_plug'⟩ with ⟨y, hy_plug, hy_max, rfl⟩
        have hy_ge : 1 / 2 ≤ |y 2| := by
          by_contra hlt
          exact hw_rem.2 ⟨y, ⟨hy_plug, by linarith⟩, rfl⟩
        rcases abs_le.mp hy_plug.2 with ⟨hy_lo, hy_hi⟩
        by_cases hy0 : 0 ≤ y 2
        · have hy_cup : y ∈ ssbccpCupPlusSet :=
            Or.inr ⟨hy_max, by rwa [abs_of_nonneg hy0] at hy_ge, hy_hi⟩
          rcases hQs_plus_cov ⟨y, hy_cup, rfl⟩ with ⟨I, hI, hIw⟩
          exact ⟨I, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hI)), hIw⟩
        · have hy_cup : y ∈ ssbccpCupMinusSet := by
            refine Or.inr ⟨hy_max, hy_lo, ?_⟩
            rw [abs_of_neg (lt_of_not_ge hy0)] at hy_ge
            linarith
          rcases hQs_minus_cov ⟨y, hy_cup, rfl⟩ with ⟨I, hI, hIw⟩
          exact ⟨I, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hI)), hIw⟩
      · rcases hQs_act_cov ⟨hw_rem.1, hw_plug⟩ with ⟨I, hI, hIw⟩
        exact ⟨I, List.mem_append_left _ (List.mem_append_right _ hI), hIw⟩
    · rcases hw_lidP with ⟨y, hy, rfl⟩
      rcases hQs_plus_cov ⟨y, Or.inl hy, rfl⟩ with ⟨I, hI, hIw⟩
      exact ⟨I, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hI)), hIw⟩
    · rcases hw_lidN with ⟨y, hy, rfl⟩
      rcases hQs_minus_cov ⟨y, Or.inl hy, rfl⟩ with ⟨I, hI, hIw⟩
      exact ⟨I, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hI)), hIw⟩
    · rcases Set.mem_iUnion₂.mp hw_inact with ⟨j, hj_er, hw_j⟩
      have hj : j ≠ j_a := (Finset.mem_erase.mp hj_er).1
      have hSpec := Classical.choose_spec (hInact_ex j hj)
      rcases hSpec.1 hw_j with ⟨I, hI, hIw⟩
      have hI_inact : I ∈ Qs_inact j := by simpa [Qs_inact, hj] using hI
      have hj_filt : j ∈ (List.finRange m).filter (fun j => decide (j ≠ j_a)) :=
        List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩
      exact ⟨I, List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, hj_filt, hI_inact⟩), hIw⟩

  have hLin_aff : ∀ (u : (Fin N.n → ℝ) →ᵃ[ℝ] ℝ) (w : Fin N.n → ℝ),
      ∑ i : Fin N.n, w i = 1 →
      pecsLinEval (fun i => u (Pi.single i 1)) w = u w := by
    intro u w hw_sum
    have hu0 : ∀ z : Fin N.n → ℝ, u z = u.linear z + u 0 := fun z => by
      simpa [vadd_eq_add] using u.map_vadd 0 z
    have hw_eq : ∑ i : Fin N.n, w i • (Pi.single i (1 : ℝ) : Fin N.n → ℝ) = w := by
      ext j
      simp [Pi.single_apply]
    dsimp [pecsLinEval]
    calc ∑ i : Fin N.n, u (Pi.single i 1) * w i
        = ∑ i : Fin N.n, (u.linear (Pi.single i 1) + u 0) * w i := by
            refine Finset.sum_congr rfl fun i _ => by rw [hu0]
      _ = (∑ i : Fin N.n, w i • u.linear (Pi.single i 1)) +
            (∑ i : Fin N.n, w i) * u 0 := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [smul_eq_mul]; ring
      _ = u.linear (∑ i : Fin N.n, w i • Pi.single i 1) + u 0 := by
            rw [hw_sum, one_mul, map_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ => (u.linear.map_smul (w i) (Pi.single i 1)).symm
      _ = u w := by rw [hw_eq, ← hu0]

  refine ⟨Λ₃, ?_⟩
  dsimp only
  rintro p₀ p₁ p₂ ⟨t, _ht, C, hC_sub, hConvC, hC_Sall, hp₀, hp₁, hp₂, hSignC⟩
  have hC_ne : C.Nonempty := ⟨p₀, hp₀⟩
  have hC_cov : ∀ w ∈ C, ∃ I ∈ Qs_all, ∀ u ∈ I, u w ≤ 0 :=
    fun w hw => hSall_cov w (hC_Sall hw)
  have hC_semi : ∀ I ∈ Qs_all, ∀ u ∈ I, (∀ w ∈ C, u w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ u w) := by
    intro I hI u hu
    let ℓ_u : Fin N.n → ℝ := fun i => u (Pi.single i 1)
    have hℓ_mem : ℓ_u ∈ Λ₃ :=
      List.mem_map.mpr ⟨u, List.mem_flatMap.mpr ⟨I, hI, hu⟩, rfl⟩
    rcases hSignC ℓ_u hℓ_mem with hLe | hGe
    · left; intro w hw
      rw [← hLin_aff u w (hC_sub hw).2.1]
      exact hLe w hw
    · right; intro w hw
      rw [← hLin_aff u w (hC_sub hw).2.1]
      exact hGe w hw
  obtain ⟨I_star, hI_star, hI_all⟩ := hCup_sel N.n C Qs_all hConvC hC_ne hC_cov hC_semi
  have hPts : ∀ u ∈ I_star, u p₀ ≤ 0 ∧ u p₁ ≤ 0 ∧ u p₂ ≤ 0 :=
    fun u hu => ⟨hI_all p₀ hp₀ u hu, hI_all p₁ hp₁ u hu, hI_all p₂ hp₂ u hu⟩
  rcases List.mem_append.mp hI_star with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hPA_cup_plus I_star h1 p₀ p₁ p₂ hPts
      · exact hPA_cup_minus I_star h2 p₀ p₁ p₂ hPts
    · exact hPA_act I_star h3 p₀ p₁ p₂ hPts
  · rcases List.mem_flatMap.mp h4 with ⟨j, hj_filt, hIj⟩
    have hj : j ≠ j_a := of_decide_eq_true (List.mem_filter.mp hj_filt).2
    have hIj' : I_star ∈ Classical.choose (hInact_ex j hj) := by
      simpa [Qs_inact, hj] using hIj
    exact (Classical.choose_spec (hInact_ex j hj)).2 I_star hIj' p₀ p₁ p₂ hPts


theorem ssbccp_unfolded_charts_and_arrangement_lambda : SSBCCP3DPAEngineSpec →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N : R3 → (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      ((U_pos = U_out ∧ U_neg = U_in) ∨ (U_pos = U_in ∧ U_neg = U_out)) →
      IsSSBCValidPAHandle N m S_fam bic_fam u_N c_in c_out j_a E_N →
      SSBCCPPlugInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      SSBCCPBicollarEvalInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      ∃ Λ : List (Fin N.n → ℝ),
        let S_orig : Fin m → Set (Fin N.n → ℝ) :=
          fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
        let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
        let X_rem := S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
        let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
        let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
        let π_surf := fun w => (ssbccpCollarInv S_all B_all w).1
        let τ_B := fun w => (ssbccpCollarInv S_all B_all w).2
        (∀ t ∈ N.tets, ∀ P ⊆ zhSimplexCarrier N.n (zhTetFinset t),
          Convex ℝ P →
          (∀ ℓ ∈ Λ, (∀ w ∈ P, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P, pecsLinEval ℓ w = 0) ∨
            (∀ w ∈ P, 0 < pecsLinEval ℓ w)) →
          ((∀ S₀ ∈ ({S_all, S_orig j_a, X_rem, E_hat '' ssbcMidWall, E_hat '' ssbcLidPos,
                E_hat '' ssbcLidNeg,
                B_all '' (S_all ×ˢ {(-2 : ℝ)}), B_all '' (S_all ×ˢ {(-1 : ℝ)}),
                B_all '' (S_all ×ˢ {(1 : ℝ)}), B_all '' (S_all ×ˢ {(2 : ℝ)}),
                B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) (-1)),
                B_all '' (S_all ×ˢ Set.Icc (-1 : ℝ) 0),
                B_all '' (S_all ×ˢ Set.Icc (0 : ℝ) 1),
                B_all '' (S_all ×ˢ Set.Icc (1 : ℝ) 2)} : Set (Set (Fin N.n → ℝ))),
              P ⊆ S₀ ∨ Disjoint P S₀) ∧
           (∀ j : Fin m, ∀ f ∈ (S_fam j).tris,
              P ⊆ pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) ∨
              Disjoint P (pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f))) ∧
           (∀ k : Fin 2, ∀ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
              let wallFace := {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}
              P ⊆ E_hat '' wallFace ∨ Disjoint P (E_hat '' wallFace)) ∧
           ((interior ((zhStdTetEmbed N.n t) ⁻¹' P)).Nonempty →
              Disjoint P (B_all '' (S_all ×ˢ ({-2, -1, 0, 1, 2} : Set ℝ))) ∧
              Disjoint P (S_orig j_a)))) ∧
        (∀ v_pt ∈ S_all, ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
          ∃ (χ_loc : (Fin N.n → ℝ) → ℝ × ℝ) (V_loc : Set (Fin N.n → ℝ)),
            χ_loc v_pt = (0, 0) ∧
            IsOpen V_loc ∧
            B_all (v_pt, s₀) ∈ V_loc ∧
            V_loc ∩ N.carrier ⊆ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
            (∀ t ∈ N.tets, ∀ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
              Convex ℝ C → B_all (v_pt, s₀) ∈ C →
              (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
              C ⊆ closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
              ∃ A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3,
                ∀ w ∈ C, A_loc w =
                  BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ∧
            Set.InjOn (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀))
              (closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) ∧
            (∀ r > 0, ∃ δ > 0,
              Metric.ball (0 : R3) δ ⊆
                (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ''
                  (Metric.ball (B_all (v_pt, s₀)) r ∩ N.carrier ∩
                    B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))))) ∧
        (∀ p₀ p₁ p₂ : Fin N.n → ℝ,
          (∃ t ∈ N.tets, ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
            Convex ℝ C ∧ C ⊆ S_all ∧ p₀ ∈ C ∧ p₁ ∈ C ∧ p₂ ∈ C ∧
            (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w))) →
          IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
            (fun x => B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2))) ∧
        (∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
          (∃ t ∈ N.tets, ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
            Convex ℝ C ∧ E_hat x₁ ∈ C ∧ E_hat x₂ ∈ C ∧
            (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w))) →
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂) :=
by
  intro hEng N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
    hStarN hSep _hU_pair hHandle hPlug hBic
  have hCup : SSBCCPUcaCollarCupEngineSpec := ssbccp_uca_collar_boxes_cup_pa_comp hEng
  obtain ⟨Λ₁, h30_1, h33_1⟩ :=
    ssbccp_uca_strict_dichotomy_and_plug_chords hEng hCup N B_in B_out m S_fam ι_fam bic_fam
      U_in U_out U_pos U_neg u_N c_in c_out j_a E_N hStarN hSep hHandle hPlug hBic
  obtain ⟨Λ₂, h31_2⟩ :=
    ssbccp_uca_local_collar_charts hEng hCup N B_in B_out m S_fam ι_fam bic_fam
      U_in U_out U_pos U_neg u_N c_in c_out j_a E_N hStarN hSep hHandle hPlug hBic
  obtain ⟨Λ₃, h32_3⟩ :=
    ssbccp_uca_surface_triangle_prism_pa hEng hCup N B_in B_out m S_fam ι_fam bic_fam
      U_in U_out U_pos U_neg u_N c_in c_out j_a E_N hStarN hSep hHandle hPlug hBic
  refine ⟨Λ₁ ++ Λ₂ ++ Λ₃, ?_, ?_, ?_, ?_⟩
  · intro t ht P hP hConvP hSignP
    exact h30_1 t ht P hP hConvP (fun ℓ hℓ =>
      hSignP ℓ (List.mem_append_left _ (List.mem_append_left _ hℓ)))
  · intro v_pt hv_pt s₀ hs₀
    obtain ⟨χ_loc, V_loc, h31a, h31b, h31c, h31d, h31e, h31f, h31g⟩ := h31_2 v_pt hv_pt s₀ hs₀
    refine ⟨χ_loc, V_loc, h31a, h31b, h31c, h31d, ?_, h31f, h31g⟩
    intro t ht C hC hConvC hvC hSignC
    exact h31e t ht C hC hConvC hvC (fun ℓ hℓ =>
      hSignC ℓ (List.mem_append_left _ (List.mem_append_right _ hℓ)))
  · rintro p₀ p₁ p₂ ⟨t, ht, C, hC, hConvC, hCS, hp₀, hp₁, hp₂, hSignC⟩
    exact h32_3 p₀ p₁ p₂ ⟨t, ht, C, hC, hConvC, hCS, hp₀, hp₁, hp₂, fun ℓ hℓ =>
      hSignC ℓ (List.mem_append_right _ hℓ)⟩
  · rintro x₁ hx₁ x₂ hx₂ ⟨t, ht, C, hC, hConvC, hx₁C, hx₂C, hSignC⟩
    exact h33_1 x₁ hx₁ x₂ hx₂ ⟨t, ht, C, hC, hConvC, hx₁C, hx₂C, fun ℓ hℓ =>
      hSignC ℓ (List.mem_append_left _ (List.mem_append_left _ hℓ))⟩


theorem ssbc_cup_plug_bicollar_and_rescaled_separation : ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N : R3 → (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      (∀ j : Fin m, ∀ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
        pecsLinEval u_N (bic_fam j q) ∈ Set.Ioo c_in c_out) →
      ((U_pos = U_out ∧ U_neg = U_in) ∨ (U_pos = U_in ∧ U_neg = U_out)) →
      (∀ u ∈ (S_fam j_a).carrier,
        (∀ s ∈ Set.Ico (-2 : ℝ) 0, bic_fam j_a (u, s) ∈ U_neg) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 2, bic_fam j_a (u, s) ∈ U_pos)) →
      IsSSBCValidPAHandle N m S_fam bic_fam u_N c_in c_out j_a E_N →
      ∃ (E_hat : R3 → (Fin N.n → ℝ))
        (X_0 S_all U_pos_new U_neg_new : Set (Fin N.n → ℝ))
        (B_all : (Fin N.n → ℝ) × ℝ → (Fin N.n → ℝ))
        (π_surf : (Fin N.n → ℝ) → (Fin N.n → ℝ))
        (τ_B : (Fin N.n → ℝ) → ℝ)
        (Λ : List (Fin N.n → ℝ)),
        IsSSBCRescaledSurgeredCollarSys N B_in B_out m S_fam ι_fam bic_fam U_pos U_neg
          u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ :=
by
  intro N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
    hStarN hSep hBic_u hU_pair hSides_ja hHandle
  have hEng : SSBCCP3DPAEngineSpec := ssbccp_poly_cover_pa_and_inj_open_map
  have hPlug : SSBCCPPlugInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N :=
    ssbccp_trapezoid_rim_plug_and_lid_paths hEng N B_in B_out m S_fam ι_fam bic_fam
      U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
      hStarN hSep hBic_u hU_pair hSides_ja hHandle
  have hBic :
      SSBCCPBicollarEvalInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N :=
    ssbccp_mitered_cup_bicollar_and_separation hEng N B_in B_out m S_fam ι_fam bic_fam
      U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
      hStarN hSep hBic_u hU_pair hSides_ja hHandle hPlug
  obtain ⟨Λ, h30, h31, h32, h33⟩ :=
    ssbccp_unfolded_charts_and_arrangement_lambda hEng N B_in B_out m S_fam ι_fam bic_fam
      U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
      hStarN hSep hU_pair hHandle hPlug hBic
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _⟩ := hPlug
  obtain ⟨h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    _, _, _, _, _⟩ := hBic
  let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
  let X_0 := ssbccpX0 S_fam ι_fam E_hat j_a
  let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
  let U_pos_new := ssbccpUPosNew U_pos E_hat
  let U_neg_new := ssbccpUNegNew U_neg E_hat
  let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
  let π_surf := fun w => (ssbccpCollarInv S_all B_all w).1
  let τ_B := fun w => (ssbccpCollarInv S_all B_all w).2
  exact ⟨E_hat, X_0, S_all, U_pos_new, U_neg_new, B_all, π_surf, τ_B, Λ,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33⟩

