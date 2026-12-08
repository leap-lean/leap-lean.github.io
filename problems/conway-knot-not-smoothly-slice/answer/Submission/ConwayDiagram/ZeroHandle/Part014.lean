import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part06
import Submission.ConwayDiagram.SharedPL.Part09
import Submission.ConwayDiagram.SharedPL.Part10

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_zmod2_cover_bary_and_deck_openness : PAOpenAndSubPartitionProp →
    ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (V V_tilde : ZHLoopMan3 N_base)
      (p_cov : Fin V_tilde.n → Fin V.n)
      (τ_cov : Fin V_tilde.n → Fin V_tilde.n)
      (cells_til : List PolyCell3)
      (B_til : R3 → (Fin V_tilde.n → ℝ)),
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsValidZHLoopMan3 M_carr M_bdry V_tilde →
      IsZHZMod2DoubleCover V V_tilde p_cov τ_cov →
      ContinuousOn B_til (closedCube3 1) →
      Set.InjOn B_til (closedCube3 1) →
      Set.MapsTo B_til (closedCube3 1) V_tilde.carrier →
      IsPolyCellPartition (closedCube3 1) cells_til →
      (∀ H ∈ cells_til,
        (∃ A : R3 →ᵃ[ℝ] (Fin V_tilde.n → ℝ), Set.EqOn B_til A (polyCellSet H)) ∧
        (∃ t ∈ V_tilde.tets, B_til '' (polyCellSet H) ⊆ simplexCarrier V_tilde.n (tetFinset t))) →
      (∀ x ∈ closedCube3 1, B_til x ∈ V_tilde.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) →
      Set.MapsTo (pushBary p_cov) V_tilde.carrier V.carrier ∧
      Set.MapsTo (pushBary τ_cov) V_tilde.carrier V_tilde.carrier ∧
      (∀ z : Fin V_tilde.n → ℝ,
        pushBary τ_cov (pushBary τ_cov z) = z ∧
        pushBary p_cov (pushBary τ_cov z) = pushBary p_cov z ∧
        V.baseMap (pushBary p_cov z) = V_tilde.baseMap z) ∧
      (∀ z₁ ∈ V_tilde.carrier, ∀ z₂ ∈ V_tilde.carrier,
        pushBary p_cov z₁ = pushBary p_cov z₂ ↔ (z₁ = z₂ ∨ z₂ = pushBary τ_cov z₁)) ∧
      (∀ z ∈ V_tilde.carrier,
        (pushBary p_cov z ∈ V.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier) ∧
        (pushBary p_cov z ∈ V.newBdryCarrier ↔ z ∈ V_tilde.newBdryCarrier)) ∧
      (∀ t_til ∈ V_tilde.tets, ∃ t_V ∈ V.tets,
        (pushBary p_cov) '' (simplexCarrier V_tilde.n (tetFinset t_til)) ⊆
          simplexCarrier V.n (tetFinset t_V)) ∧
      ∃ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
        (deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))),
        IsValidDeckInvolutionData d₀ D_til Θ deckPieces ∧
        (∀ x ∈ closedCube3 1, x ∈ D_til ↔ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1) ∧
        (∀ x ∈ D_til, B_til (Θ x) = pushBary τ_cov (B_til x)) :=
by
  intro hPAOpen N_base M_carr M_bdry V V_tilde p_cov τ_cov cells_til B_til
    hValid_V hValid_til hCov hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B

  have hPart1 :
      Set.MapsTo (pushBary p_cov) V_tilde.carrier V.carrier ∧
      Set.MapsTo (pushBary τ_cov) V_tilde.carrier V_tilde.carrier ∧
      (∀ z : Fin V_tilde.n → ℝ,
        pushBary τ_cov (pushBary τ_cov z) = z ∧
        pushBary p_cov (pushBary τ_cov z) = pushBary p_cov z ∧
        V.baseMap (pushBary p_cov z) = V_tilde.baseMap z) ∧
      (∀ z ∈ V_tilde.carrier, pushBary τ_cov z ≠ z) ∧
      (∀ z₁ ∈ V_tilde.carrier, ∀ z₂ ∈ V_tilde.carrier,
        pushBary p_cov z₁ = pushBary p_cov z₂ ↔ (z₁ = z₂ ∨ z₂ = pushBary τ_cov z₁)) ∧
      (∀ z ∈ V_tilde.carrier,
        (pushBary p_cov z ∈ V.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier) ∧
        (pushBary p_cov z ∈ V.newBdryCarrier ↔ z ∈ V_tilde.newBdryCarrier)) ∧
      (∀ t_til ∈ V_tilde.tets, ∃ t_V ∈ V.tets,
        (pushBary p_cov) '' (simplexCarrier V_tilde.n (tetFinset t_til)) ⊆
          simplexCarrier V.n (tetFinset t_V)) := by
    have hPushTau : ∀ (z : Fin V_tilde.n → ℝ) (j : Fin V_tilde.n),
        pushBary τ_cov z j = z (τ_cov j) := by
      intro z j
      have hSet : Finset.univ.filter (fun i => τ_cov i = j) = {τ_cov j} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; rw [← h, (hCov.1 i).1]
        · rintro rfl; exact (hCov.1 j).1
      dsimp only [pushBary]
      rw [hSet, Finset.sum_singleton]
    have hPushInvol : ∀ z : Fin V_tilde.n → ℝ, pushBary τ_cov (pushBary τ_cov z) = z := by
      intro z; ext j; rw [hPushTau, hPushTau, (hCov.1 j).1]
    have hPushComp : ∀ {n₁ n₂ n₃ : ℕ} (φ : Fin n₂ → Fin n₃) (ψ : Fin n₁ → Fin n₂) (z : Fin n₁ → ℝ),
        pushBary φ (pushBary ψ z) = pushBary (fun i => φ (ψ i)) z := by
      intro n₁ n₂ n₃ φ ψ z
      ext k
      dsimp only [pushBary]
      have hFib := @Finset.sum_fiberwise_of_maps_to _ _ ℝ _
        (Finset.univ.filter (fun i : Fin n₁ => φ (ψ i) = k))
        (Finset.univ.filter (fun j : Fin n₂ => φ j = k)) _ ψ
        (fun i hi => by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩) z
      rw [← hFib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : φ j = k := (Finset.mem_filter.mp hj).2
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨by rw [h, hj'], h⟩
      · exact fun h => h.2
    have hPushPTau : ∀ z : Fin V_tilde.n → ℝ, pushBary p_cov (pushBary τ_cov z) = pushBary p_cov z := by
      intro z
      rw [hPushComp]
      have hEq : (fun i => p_cov (τ_cov i)) = p_cov := funext (fun i => (hCov.1 i).2.2)
      rw [hEq]
    have hBaseMap : ∀ z : Fin V_tilde.n → ℝ, V.baseMap (pushBary p_cov z) = V_tilde.baseMap z := by
      intro z
      dsimp only [ZHLoopMan3.baseMap, pushBary]
      have hStep : ∑ u : Fin V.n, (∑ i ∈ Finset.univ.filter (fun i => p_cov i = u), z i) • V.baseVert u =
          ∑ u : Fin V.n, ∑ i ∈ Finset.univ.filter (fun i => p_cov i = u), (z i) • V_tilde.baseVert i := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : p_cov i = u := (Finset.mem_filter.mp hi).2
        rw [← hi', hCov.2.2.1 i]
      rw [hStep]
      exact Finset.sum_fiberwise Finset.univ p_cov (fun i => (z i) • V_tilde.baseVert i)
    have hExistsPos : ∀ {n : ℕ} {s : Finset (Fin n)} {z : Fin n → ℝ},
        z ∈ simplexCarrier n s → ∃ i ∈ s, 0 < z i := by
      intro n s z hz
      by_contra hno
      push_neg at hno
      have hall0 : ∀ i : Fin n, z i = 0 := by
        intro i
        by_cases his : i ∈ s
        · exact le_antisymm (hno i his) (hz.1 i)
        · exact hz.2.2 i his
      have hsum0 : ∑ i : Fin n, z i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith [hz.2.1]
    have hPosInSupp : ∀ {n : ℕ} {s : Finset (Fin n)} {z : Fin n → ℝ},
        z ∈ simplexCarrier n s → ∀ i : Fin n, 0 < z i → i ∈ s := by
      intro n s z hz i hpos
      by_contra his
      linarith [hz.2.2 i his]
    have hPushPosIff : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) {z : Fin n₁ → ℝ},
        (∀ i : Fin n₁, 0 ≤ z i) →
        ∀ j : Fin n₂, 0 < pushBary φ z j ↔ ∃ i : Fin n₁, φ i = j ∧ 0 < z i := by
      intro n₁ n₂ φ z hnn j
      constructor
      · intro hpos
        by_contra hno
        push_neg at hno
        have h0 : pushBary φ z j = 0 := by
          dsimp only [pushBary]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : φ i = j := (Finset.mem_filter.mp hi).2
          exact le_antisymm (hno i hi') (hnn i)
        linarith
      · rintro ⟨i, hφi, hzi⟩
        have hle : z i ≤ pushBary φ z j := by
          dsimp only [pushBary]
          exact Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hφi⟩)
        linarith
    have hPushSimp : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) {s : Finset (Fin n₁)} {z : Fin n₁ → ℝ},
        z ∈ simplexCarrier n₁ s → pushBary φ z ∈ simplexCarrier n₂ (s.image φ) := by
      intro n₁ n₂ φ s z hz
      refine ⟨?_, ?_, ?_⟩
      · intro j
        dsimp only [pushBary]
        exact Finset.sum_nonneg (fun i _ => hz.1 i)
      · dsimp only [pushBary]
        rw [Finset.sum_fiberwise Finset.univ φ z]
        exact hz.2.1
      · intro j hj
        dsimp only [pushBary]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hφi : φ i = j := (Finset.mem_filter.mp hi).2
        refine hz.2.2 i (fun his => hj ?_)
        rw [← hφi]
        exact Finset.mem_image_of_mem φ his
    have hTetImage : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
        (tetFinset t).image φ = tetFinset (φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2) := by
      intro n₁ n₂ φ t
      ext u
      simp [tetFinset]
    have hSimp_p : ∀ t_til ∈ V_tilde.tets, ∃ t_V ∈ V.tets,
        (pushBary p_cov) '' (simplexCarrier V_tilde.n (tetFinset t_til)) ⊆
          simplexCarrier V.n (tetFinset t_V) := by
      intro t_til ht_til
      refine ⟨(p_cov t_til.1, p_cov t_til.2.1, p_cov t_til.2.2.1, p_cov t_til.2.2.2),
        (hCov.2.2.2.2.1 t_til ht_til).1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [← hTetImage p_cov t_til]
      exact hPushSimp p_cov hz
    have hMaps_p : Set.MapsTo (pushBary p_cov) V_tilde.carrier V.carrier := by
      rintro z ⟨t_til, ht_til, hz⟩
      refine ⟨(p_cov t_til.1, p_cov t_til.2.1, p_cov t_til.2.2.1, p_cov t_til.2.2.2),
        (hCov.2.2.2.2.1 t_til ht_til).1, ?_⟩
      rw [← hTetImage p_cov t_til]
      exact hPushSimp p_cov hz
    have hMaps_τ : Set.MapsTo (pushBary τ_cov) V_tilde.carrier V_tilde.carrier := by
      rintro z ⟨t_til, ht_til, hz⟩
      refine ⟨(τ_cov t_til.1, τ_cov t_til.2.1, τ_cov t_til.2.2.1, τ_cov t_til.2.2.2),
        (hCov.2.2.2.2.1 t_til ht_til).2, ?_⟩
      rw [← hTetImage τ_cov t_til]
      exact hPushSimp τ_cov hz
    let starVerts : Fin V_tilde.n → Set (Fin V_tilde.n) :=
      fun w₀ => {w : Fin V_tilde.n | ∃ t ∈ V_tilde.tets, w₀ ∈ tetFinset t ∧ w ∈ tetFinset t}
    let deltaVec : ∀ {n : ℕ}, Fin n → (Fin n → ℝ) :=
      fun w i => if i = w then 1 else 0
    have hDeltaSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n},
        w ∈ s → deltaVec w ∈ simplexCarrier n s := by
      intro n s w hw
      refine ⟨fun i => by dsimp [deltaVec]; split_ifs <;> norm_num,
        Fintype.sum_ite_eq' w (fun _ : Fin n => (1 : ℝ)), ?_⟩
      intro i hi
      dsimp [deltaVec]
      rw [if_neg]
      rintro rfl
      exact hi hw
    have hPushDelta : ∀ w : Fin V_tilde.n,
        pushBary p_cov (deltaVec w) = deltaVec (p_cov w) := by
      intro w
      ext j
      dsimp only [pushBary, deltaVec]
      rw [Finset.sum_ite_eq' (Finset.univ.filter (fun i => p_cov i = j)) w (fun _ => (1 : ℝ))]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : j = p_cov w
      · subst h; simp
      · have h' : p_cov w ≠ j := Ne.symm h
        simp [h, h']
    have hStarInj : ∀ w₀ : Fin V_tilde.n, Set.InjOn p_cov (starVerts w₀) := by
      intro w₀ w₁ hw₁ w₂ hw₂ hEq
      rcases hw₁ with ⟨t₁, ht₁, hw₀₁, hw₁_in⟩
      rcases hw₂ with ⟨t₂, ht₂, hw₀₂, hw₂_in⟩
      have hd₁ : deltaVec w₁ ∈ V_tilde.closedStar w₀ := ⟨t₁, ht₁, hw₀₁, hDeltaSimp hw₁_in⟩
      have hd₂ : deltaVec w₂ ∈ V_tilde.closedStar w₀ := ⟨t₂, ht₂, hw₀₂, hDeltaSimp hw₂_in⟩
      have hPushEq : pushBary p_cov (deltaVec w₁) = pushBary p_cov (deltaVec w₂) := by
        rw [hPushDelta, hPushDelta, hEq]
      have hdEq : deltaVec w₁ = deltaVec w₂ := (hCov.2.2.2.2.2.2.1 w₀).injOn hd₁ hd₂ hPushEq
      have hEval := congrFun hdEq w₁
      dsimp [deltaVec] at hEval
      simp only [↓reduceIte] at hEval
      split_ifs at hEval with h12
      · exact h12
      · norm_num at hEval
    have hFixFree : ∀ z ∈ V_tilde.carrier, pushBary τ_cov z ≠ z := by
      rintro z ⟨t, ht, hz⟩ hFix
      obtain ⟨w₁, hw₁_in, hw₁_pos⟩ := hExistsPos hz
      have hτ_val : z (τ_cov w₁) = z w₁ := by
        rw [← hPushTau z w₁, hFix]
      have hτ_in : τ_cov w₁ ∈ tetFinset t :=
        hPosInSupp hz (τ_cov w₁) (by linarith)
      have h1 : w₁ ∈ starVerts w₁ := ⟨t, ht, hw₁_in, hw₁_in⟩
      have h2 : τ_cov w₁ ∈ starVerts w₁ := ⟨t, ht, hw₁_in, hτ_in⟩
      have hEqW : τ_cov w₁ = w₁ := hStarInj w₁ h2 h1 (hCov.1 w₁).2.2
      exact (hCov.1 w₁).2.1 hEqW
    have hFiber2 : ∀ z₁ ∈ V_tilde.carrier, ∀ z₂ ∈ V_tilde.carrier,
        pushBary p_cov z₁ = pushBary p_cov z₂ ↔ (z₁ = z₂ ∨ z₂ = pushBary τ_cov z₁) := by
      intro z₁ hz₁_carr z₂ hz₂_carr
      constructor
      · intro hEqP
        rcases hz₁_carr with ⟨t₁, ht₁, hz₁⟩
        rcases hz₂_carr with ⟨t₂, ht₂, hz₂⟩
        obtain ⟨w₁, hw₁_in, hw₁_pos⟩ := hExistsPos hz₁
        have hp_pos₁ : 0 < pushBary p_cov z₁ (p_cov w₁) :=
          (hPushPosIff p_cov hz₁.1 (p_cov w₁)).mpr ⟨w₁, rfl, hw₁_pos⟩
        have hp_pos₂ : 0 < pushBary p_cov z₂ (p_cov w₁) := hEqP ▸ hp_pos₁
        obtain ⟨w₂, hp_w₂, hw₂_pos⟩ := (hPushPosIff p_cov hz₂.1 (p_cov w₁)).mp hp_pos₂
        have hw₂_in : w₂ ∈ tetFinset t₂ := hPosInSupp hz₂ w₂ hw₂_pos
        obtain ⟨w_s, hpw_s, hFib_w⟩ := hCov.2.1 (p_cov w₁)
        have hw₁_cases : w₁ = w_s ∨ w₁ = τ_cov w_s := (hFib_w w₁).mp rfl
        have hw₂_cases : w₂ = w_s ∨ w₂ = τ_cov w_s := (hFib_w w₂).mp hp_w₂
        have hw₂_rel : w₂ = w₁ ∨ w₂ = τ_cov w₁ := by
          rcases hw₁_cases with rfl | rfl <;> rcases hw₂_cases with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr ((hCov.1 w₂).1).symm
          · exact Or.inl rfl
        rcases hw₂_rel with rfl | hτw
        · left
          exact (hCov.2.2.2.2.2.2.1 w₂).injOn ⟨t₁, ht₁, hw₁_in, hz₁⟩ ⟨t₂, ht₂, hw₂_in, hz₂⟩ hEqP
        · right
          subst hτw
          let t₁_τ := (τ_cov t₁.1, τ_cov t₁.2.1, τ_cov t₁.2.2.1, τ_cov t₁.2.2.2)
          have ht₁_τ : t₁_τ ∈ V_tilde.tets := (hCov.2.2.2.2.1 t₁ ht₁).2
          have hτw₁_in : τ_cov w₁ ∈ tetFinset t₁_τ := by
            rw [← hTetImage τ_cov t₁]
            exact Finset.mem_image_of_mem τ_cov hw₁_in
          have hz₁_τ_simp : pushBary τ_cov z₁ ∈ simplexCarrier V_tilde.n (tetFinset t₁_τ) := by
            rw [← hTetImage τ_cov t₁]
            exact hPushSimp τ_cov hz₁
          have hEqP' : pushBary p_cov z₂ = pushBary p_cov (pushBary τ_cov z₁) := by
            rw [hPushPTau, hEqP]
          exact (hCov.2.2.2.2.2.2.1 (τ_cov w₁)).injOn
            ⟨t₂, ht₂, hw₂_in, hz₂⟩ ⟨t₁_τ, ht₁_τ, hτw₁_in, hz₁_τ_simp⟩ hEqP'
      · rintro (rfl | rfl)
        · rfl
        · exact (hPushPTau z₁).symm
    have hTetInj : ∀ {n : ℕ} {L : List (Fin n × Fin n × Fin n × Fin n)},
        (L.map tetFinset).Nodup → ∀ t₁ ∈ L, ∀ t₂ ∈ L, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
      intro n L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        intro hNodup t₁ ht₁ t₂ ht₂ hEq
        rcases List.nodup_cons.mp hNodup with ⟨hNotMem, hTl⟩
        rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
        · rfl
        · exfalso; exact hNotMem (hEq ▸ List.mem_map_of_mem ht₂_tl)
        · exfalso; exact hNotMem (hEq.symm ▸ List.mem_map_of_mem ht₁_tl)
        · exact ih hTl t₁ ht₁_tl t₂ ht₂_tl hEq
    have hFilterLen1 : ∀ {α : Type} {L : List α} (P : α → Bool),
        L.Nodup →
        ((L.filter P).length = 1 ↔ ∃ a ∈ L, P a = true ∧ ∀ b ∈ L, P b = true → b = a) := by
      intro α L P hNodup
      constructor
      · intro hlen
        obtain ⟨a, ha_eq⟩ := List.length_eq_one_iff.mp hlen
        have ha_mem : a ∈ L.filter P := ha_eq ▸ List.mem_singleton_self a
        rcases List.mem_filter.mp ha_mem with ⟨ha_L, hPa⟩
        refine ⟨a, ha_L, hPa, fun b hb_L hPb => ?_⟩
        have hb_mem : b ∈ L.filter P := List.mem_filter.mpr ⟨hb_L, hPb⟩
        rw [ha_eq] at hb_mem
        exact List.mem_singleton.mp hb_mem
      · rintro ⟨a, ha_L, hPa, hUniq⟩
        have hNodupF : (L.filter P).Nodup := hNodup.filter P
        have ha_mem : a ∈ L.filter P := List.mem_filter.mpr ⟨ha_L, hPa⟩
        cases hF : L.filter P with
        | nil => rw [hF] at ha_mem; cases ha_mem
        | cons x xs =>
          have hx_mem : x ∈ L.filter P := hF ▸ List.mem_cons_self
          rcases List.mem_filter.mp hx_mem with ⟨hx_L, hPx⟩
          have hxa : x = a := hUniq x hx_L hPx
          cases xs with
          | nil => rfl
          | cons y ys =>
            exfalso
            have hy_mem : y ∈ L.filter P := hF ▸ List.mem_cons_of_mem x List.mem_cons_self
            rcases List.mem_filter.mp hy_mem with ⟨hy_L, hPy⟩
            have hya : y = a := hUniq y hy_L hPy
            rw [hF] at hNodupF
            exact (List.nodup_cons.mp hNodupF).1 (by rw [hxa, ← hya]; exact List.mem_cons_self)
    have hNodup_V : V.tets.Nodup := List.Nodup.of_map tetFinset hValid_V.2.1
    have hNodup_til : V_tilde.tets.Nodup := List.Nodup.of_map tetFinset hValid_til.2.1
    have hLiftStarTet : ∀ (w₀ : Fin V_tilde.n) (t_V : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
        t_V ∈ V.tets → p_cov w₀ ∈ tetFinset t_V →
        ∃ t_til ∈ V_tilde.tets, w₀ ∈ tetFinset t_til ∧ (tetFinset t_til).image p_cov = tetFinset t_V := by
      intro w₀ t_V ht_V hpw₀
      let b_V : Fin V.n → ℝ := fun u => if u ∈ tetFinset t_V then (1 / 4 : ℝ) else 0
      have hb_simp : b_V ∈ simplexCarrier V.n (tetFinset t_V) := by
        refine ⟨fun u => by dsimp [b_V]; split_ifs <;> norm_num, ?_, ?_⟩
        · dsimp [b_V]
          rw [Fintype.sum_ite_mem (tetFinset t_V) (fun _ => (1 / 4 : ℝ)),
            Finset.sum_const, hValid_V.2.2.1 t_V ht_V]
          norm_num
        · intro u hu; dsimp [b_V]; exact if_neg hu
      have hb_star : b_V ∈ V.closedStar (p_cov w₀) := ⟨t_V, ht_V, hpw₀, hb_simp⟩
      obtain ⟨z_b, ⟨t_til, ht_til, hw₀_in, hz_b⟩, hz_b_eq⟩ := (hCov.2.2.2.2.2.2.1 w₀).surjOn hb_star
      refine ⟨t_til, ht_til, hw₀_in, ?_⟩
      have hSub : tetFinset t_V ⊆ (tetFinset t_til).image p_cov := by
        intro u hu
        have hbu_pos : 0 < pushBary p_cov z_b u := by
          rw [hz_b_eq]; dsimp [b_V]; rw [if_pos hu]; norm_num
        obtain ⟨i, hpi, hi_pos⟩ := (hPushPosIff p_cov hz_b.1 u).mp hbu_pos
        rw [← hpi]
        exact Finset.mem_image_of_mem p_cov (hPosInSupp hz_b i hi_pos)
      have hCardLe : ((tetFinset t_til).image p_cov).card ≤ (tetFinset t_V).card := by
        calc ((tetFinset t_til).image p_cov).card
            ≤ (tetFinset t_til).card := Finset.card_image_le
          _ = 4 := hValid_til.2.2.1 t_til ht_til
          _ = (tetFinset t_V).card := (hValid_V.2.2.1 t_V ht_V).symm
      exact (Finset.eq_of_subset_of_card_le hSub hCardLe).symm
    have hBdryFwd : ∀ (w₀ : Fin V_tilde.n) (f_til : Finset (Fin V_tilde.n)),
        w₀ ∈ f_til → V_tilde.isBdryFace f_til → V.isBdryFace (f_til.image p_cov) := by
      intro w₀ f_til hw₀_f hBdry_til
      rcases hBdry_til with ⟨hcard3, hlen1⟩
      obtain ⟨t_til₀, ht_til₀, hSub₀_b, hUniq₀⟩ :=
        (hFilterLen1 (fun t => decide (f_til ⊆ tetFinset t)) hNodup_til).mp hlen1
      have hSub₀ : f_til ⊆ tetFinset t_til₀ := of_decide_eq_true hSub₀_b
      have hf_star : (f_til : Set (Fin V_tilde.n)) ⊆ starVerts w₀ := by
        intro w hw
        exact ⟨t_til₀, ht_til₀, hSub₀ hw₀_f, hSub₀ hw⟩
      have hInj_f : Set.InjOn p_cov (f_til : Set (Fin V_tilde.n)) :=
        (hStarInj w₀).mono hf_star
      refine ⟨(Finset.card_image_of_injOn hInj_f).trans hcard3, ?_⟩
      rw [hFilterLen1 (fun t => decide (f_til.image p_cov ⊆ tetFinset t)) hNodup_V]
      let t_V₀ := (p_cov t_til₀.1, p_cov t_til₀.2.1, p_cov t_til₀.2.2.1, p_cov t_til₀.2.2.2)
      have ht_V₀ : t_V₀ ∈ V.tets := (hCov.2.2.2.2.1 t_til₀ ht_til₀).1
      have hSub_V₀ : f_til.image p_cov ⊆ tetFinset t_V₀ := by
        rw [← hTetImage p_cov t_til₀]
        exact Finset.image_subset_image hSub₀
      refine ⟨t_V₀, ht_V₀, decide_eq_true hSub_V₀, fun t_V ht_V hSub_b => ?_⟩
      have hSub_V : f_til.image p_cov ⊆ tetFinset t_V := of_decide_eq_true hSub_b
      have hpw₀_in : p_cov w₀ ∈ tetFinset t_V := hSub_V (Finset.mem_image_of_mem p_cov hw₀_f)
      obtain ⟨t_til', ht_til', hw₀_in', hImgEq'⟩ := hLiftStarTet w₀ t_V ht_V hpw₀_in
      have hSub_til' : f_til ⊆ tetFinset t_til' := by
        intro x hx
        have hpx : p_cov x ∈ (tetFinset t_til').image p_cov := by
          rw [hImgEq']
          exact hSub_V (Finset.mem_image_of_mem p_cov hx)
        rcases Finset.mem_image.mp hpx with ⟨x', hx'_in, hpx'⟩
        have hx_star : x ∈ starVerts w₀ := hf_star hx
        have hx'_star : x' ∈ starVerts w₀ := ⟨t_til', ht_til', hw₀_in', hx'_in⟩
        have hxx' : x' = x := hStarInj w₀ hx'_star hx_star hpx'
        rwa [← hxx']
      have ht_eq : t_til' = t_til₀ := hUniq₀ t_til' ht_til' (decide_eq_true hSub_til')
      have hTetEq_V : tetFinset t_V = tetFinset t_V₀ := by
        rw [← hImgEq', ht_eq, hTetImage p_cov t_til₀]
      exact hTetInj hValid_V.2.1 t_V ht_V t_V₀ ht_V₀ hTetEq_V
    have hBdryBack : ∀ {z : Fin V_tilde.n → ℝ}, z ∈ V_tilde.carrier →
        ∀ (f_V : Finset (Fin V.n)), V.isBdryFace f_V →
        pushBary p_cov z ∈ simplexCarrier V.n f_V →
        ∃ f_til : Finset (Fin V_tilde.n),
          V_tilde.isBdryFace f_til ∧ f_til.image p_cov = f_V ∧ z ∈ simplexCarrier V_tilde.n f_til := by
      rintro z ⟨t_z, ht_z, hz⟩ f_V ⟨hcard3_V, hlen1_V⟩ hz_fV
      obtain ⟨w₀, hw₀_tz, hw₀_pos⟩ := hExistsPos hz
      have hpw₀_pos : 0 < pushBary p_cov z (p_cov w₀) :=
        (hPushPosIff p_cov hz.1 (p_cov w₀)).mpr ⟨w₀, rfl, hw₀_pos⟩
      have hpw₀_fV : p_cov w₀ ∈ f_V := hPosInSupp hz_fV (p_cov w₀) hpw₀_pos
      obtain ⟨t_V₀, ht_V₀, hSub_V₀_b, hUniq_V₀⟩ :=
        (hFilterLen1 (fun t => decide (f_V ⊆ tetFinset t)) hNodup_V).mp hlen1_V
      have hSub_V₀ : f_V ⊆ tetFinset t_V₀ := of_decide_eq_true hSub_V₀_b
      obtain ⟨t_til₀, ht_til₀, hw₀_til₀, hImg_til₀⟩ :=
        hLiftStarTet w₀ t_V₀ ht_V₀ (hSub_V₀ hpw₀_fV)
      let f_til : Finset (Fin V_tilde.n) := (tetFinset t_til₀).filter (fun w => p_cov w ∈ f_V)
      have hf_img : f_til.image p_cov = f_V := by
        ext u
        simp only [f_til, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨w, ⟨_, hpw⟩, rfl⟩; exact hpw
        · intro hu
          have hu_img : u ∈ (tetFinset t_til₀).image p_cov := by
            rw [hImg_til₀]; exact hSub_V₀ hu
          rcases Finset.mem_image.mp hu_img with ⟨w, hw_in, rfl⟩
          exact ⟨w, ⟨hw_in, hu⟩, rfl⟩
      have hf_star : (f_til : Set (Fin V_tilde.n)) ⊆ starVerts w₀ := by
        intro w hw
        exact ⟨t_til₀, ht_til₀, hw₀_til₀, (Finset.mem_filter.mp hw).1⟩
      have hcard3_til : f_til.card = 3 := by
        have hInj_f : Set.InjOn p_cov (f_til : Set (Fin V_tilde.n)) := (hStarInj w₀).mono hf_star
        rw [← Finset.card_image_of_injOn hInj_f, hf_img, hcard3_V]
      have hw₀_ftil : w₀ ∈ f_til := Finset.mem_filter.mpr ⟨hw₀_til₀, hpw₀_fV⟩
      have hBdry_ftil : V_tilde.isBdryFace f_til := by
        refine ⟨hcard3_til, ?_⟩
        rw [hFilterLen1 (fun t => decide (f_til ⊆ tetFinset t)) hNodup_til]
        refine ⟨t_til₀, ht_til₀, decide_eq_true (Finset.filter_subset _ _), fun t_til ht_til hSub_b => ?_⟩
        have hSub_til : f_til ⊆ tetFinset t_til := of_decide_eq_true hSub_b
        have hw₀_ttil : w₀ ∈ tetFinset t_til := hSub_til hw₀_ftil
        let t_V := (p_cov t_til.1, p_cov t_til.2.1, p_cov t_til.2.2.1, p_cov t_til.2.2.2)
        have ht_V : t_V ∈ V.tets := (hCov.2.2.2.2.1 t_til ht_til).1
        have hSub_tV : f_V ⊆ tetFinset t_V := by
          rw [← hf_img, ← hTetImage p_cov t_til]
          exact Finset.image_subset_image hSub_til
        have htV_eq : t_V = t_V₀ := hUniq_V₀ t_V ht_V (decide_eq_true hSub_tV)
        have hImgEq_til : (tetFinset t_til).image p_cov = (tetFinset t_til₀).image p_cov := by
          rw [hTetImage p_cov t_til]
          change tetFinset t_V = (tetFinset t_til₀).image p_cov
          rw [htV_eq, hImg_til₀]
        have hTetEq_til : tetFinset t_til = tetFinset t_til₀ := by
          ext x
          constructor
          · intro hx
            have hpx : p_cov x ∈ (tetFinset t_til₀).image p_cov :=
              hImgEq_til ▸ Finset.mem_image_of_mem p_cov hx
            rcases Finset.mem_image.mp hpx with ⟨x', hx', hpx'⟩
            have hxx' : x = x' := hStarInj w₀
              ⟨t_til, ht_til, hw₀_ttil, hx⟩ ⟨t_til₀, ht_til₀, hw₀_til₀, hx'⟩ hpx'.symm
            rwa [hxx']
          · intro hx
            have hpx : p_cov x ∈ (tetFinset t_til).image p_cov :=
              hImgEq_til.symm ▸ Finset.mem_image_of_mem p_cov hx
            rcases Finset.mem_image.mp hpx with ⟨x', hx', hpx'⟩
            have hxx' : x = x' := hStarInj w₀
              ⟨t_til₀, ht_til₀, hw₀_til₀, hx⟩ ⟨t_til, ht_til, hw₀_ttil, hx'⟩ hpx'.symm
            rwa [hxx']
        exact hTetInj hValid_til.2.1 t_til ht_til t_til₀ ht_til₀ hTetEq_til
      refine ⟨f_til, hBdry_ftil, hf_img, hz.1, hz.2.1, ?_⟩
      intro w hw_not
      by_contra hzw_ne
      have hzw_pos : 0 < z w := lt_of_le_of_ne (hz.1 w) (Ne.symm hzw_ne)
      have hw_tz : w ∈ tetFinset t_z := hPosInSupp hz w hzw_pos
      have hpw_pos : 0 < pushBary p_cov z (p_cov w) :=
        (hPushPosIff p_cov hz.1 (p_cov w)).mpr ⟨w, rfl, hzw_pos⟩
      have hpw_fV : p_cov w ∈ f_V := hPosInSupp hz_fV (p_cov w) hpw_pos
      have hpw_img : p_cov w ∈ (tetFinset t_til₀).image p_cov :=
        hImg_til₀.symm ▸ hSub_V₀ hpw_fV
      rcases Finset.mem_image.mp hpw_img with ⟨w', hw'_til₀, hpw'⟩
      have hww' : w = w' := hStarInj w₀
        ⟨t_z, ht_z, hw₀_tz, hw_tz⟩ ⟨t_til₀, ht_til₀, hw₀_til₀, hw'_til₀⟩ hpw'.symm
      exact hw_not (Finset.mem_filter.mpr ⟨hww' ▸ hw'_til₀, hpw_fV⟩)
    have hBdryRefl : ∀ z ∈ V_tilde.carrier,
        (pushBary p_cov z ∈ V.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier) ∧
        (pushBary p_cov z ∈ V.newBdryCarrier ↔ z ∈ V_tilde.newBdryCarrier) := by
      intro z hz_carr
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rintro ⟨f_V, hBdry_V, hz_fV⟩
        obtain ⟨f_til, hBdry_til, _, hz_ftil⟩ := hBdryBack hz_carr f_V hBdry_V hz_fV
        exact ⟨f_til, hBdry_til, hz_ftil⟩
      · rintro ⟨f_til, hBdry_til, hz_ftil⟩
        obtain ⟨w₀, hw₀_in, _⟩ := hExistsPos hz_ftil
        exact ⟨f_til.image p_cov, hBdryFwd w₀ f_til hw₀_in hBdry_til, hPushSimp p_cov hz_ftil⟩
      · rintro ⟨f_V, hBdry_V, hNotOld_V, hz_fV⟩
        obtain ⟨f_til, hBdry_til, hf_img, hz_ftil⟩ := hBdryBack hz_carr f_V hBdry_V hz_fV
        refine ⟨f_til, hBdry_til, ?_, hz_ftil⟩
        intro hOld_til
        exact hNotOld_V (hf_img ▸ ((hCov.2.2.2.2.2.2.2 f_til).mp hOld_til).2)
      · rintro ⟨f_til, hBdry_til, hNotOld_til, hz_ftil⟩
        obtain ⟨w₀, hw₀_in, _⟩ := hExistsPos hz_ftil
        refine ⟨f_til.image p_cov, hBdryFwd w₀ f_til hw₀_in hBdry_til, ?_, hPushSimp p_cov hz_ftil⟩
        intro hOld_V
        exact hNotOld_til ((hCov.2.2.2.2.2.2.2 f_til).mpr ⟨hBdry_til, hOld_V⟩)
    exact ⟨hMaps_p, hMaps_τ, fun z => ⟨hPushInvol z, hPushPTau z, hBaseMap z⟩,
      hFixFree, hFiber2, hBdryRefl, hSimp_p⟩

  obtain ⟨hMaps_p, hMaps_τ, hBaryId, hFixFree, hFiber2, hBdryRefl, hSimp_p⟩ := hPart1
  have hτ_invol : ∀ z : Fin V_tilde.n → ℝ, pushBary τ_cov (pushBary τ_cov z) = z :=
    fun z => (hBaryId z).1
  have hτ_tets : ∀ t_til ∈ V_tilde.tets,
      (τ_cov t_til.1, τ_cov t_til.2.1, τ_cov t_til.2.2.1, τ_cov t_til.2.2.2) ∈ V_tilde.tets :=
    fun t_til ht => (hCov.2.2.2.2.1 t_til ht).2
  have hτ_bdry : ∀ z ∈ V_tilde.carrier,
      pushBary τ_cov z ∈ V_tilde.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier := by
    intro z hz
    rw [← (hBdryRefl (pushBary τ_cov z) (hMaps_τ hz)).1, (hBaryId z).2.1, (hBdryRefl z hz).1]

  have hPart2 :
      ∃ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
        (deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))),
        0 < d₀ ∧ d₀ < 1 / 2 ∧
        IsCompact D_til ∧
        D_til ⊆ closedCube3 1 ∧
        D_til = {x : R3 | ∃ P ∈ deckPieces, x ∈ polyCellSet P.1} ∧
        (∀ P ∈ deckPieces,
          polyCellSet P.1 ⊆ closedCube3 1 ∧
          Function.Bijective P.2 ∧
          Set.EqOn Θ P.2 (polyCellSet P.1)) ∧
        ContinuousOn Θ D_til ∧
        Set.MapsTo Θ D_til D_til ∧
        (∀ x ∈ D_til, Θ (Θ x) = x ∧ ∃ i : Fin 3, d₀ ≤ |Θ x i - x i|) ∧
        (∀ x ∈ D_til, max (|Θ x 0|) (|Θ x 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1) ∧
        (∀ x ∈ closedCube3 1, x ∈ D_til ↔ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1) ∧
        (∀ x ∈ D_til, B_til (Θ x) = pushBary τ_cov (B_til x)) := by
    let D_til : Set R3 :=
      {x : R3 | x ∈ closedCube3 1 ∧ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1}
    let Θ : R3 → R3 := fun x =>
      @dite R3 (∃ y ∈ closedCube3 1, B_til y = pushBary τ_cov (B_til x))
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => x)
    have hSub_D : D_til ⊆ closedCube3 1 := fun _ hx => hx.1
    have hMem_D : ∀ x ∈ closedCube3 1, x ∈ D_til ↔ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1 :=
      fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    have hΘ_spec : ∀ x ∈ D_til, Θ x ∈ closedCube3 1 ∧ B_til (Θ x) = pushBary τ_cov (B_til x) := by
      intro x hx
      have hex : ∃ y ∈ closedCube3 1, B_til y = pushBary τ_cov (B_til x) := hx.2
      have hΘ_eq : Θ x = Classical.choose hex := dif_pos hex
      rw [hΘ_eq]
      exact Classical.choose_spec hex
    have hEq_Θ : ∀ x ∈ D_til, B_til (Θ x) = pushBary τ_cov (B_til x) :=
      fun x hx => (hΘ_spec x hx).2
    have hUniq_Θ : ∀ {x y : R3}, x ∈ closedCube3 1 → y ∈ closedCube3 1 →
        B_til y = pushBary τ_cov (B_til x) → x ∈ D_til ∧ Θ x = y := by
      intro x y hx hy hBy
      have hxD : x ∈ D_til := ⟨hx, ⟨y, hy, hBy⟩⟩
      obtain ⟨hΘ_cube, hBΘ⟩ := hΘ_spec x hxD
      exact ⟨hxD, hInj_B hΘ_cube hy (hBΘ.trans hBy.symm)⟩
    have hMaps_Θ : Set.MapsTo Θ D_til D_til := by
      intro x hx
      obtain ⟨hΘ_cube, hBΘ⟩ := hΘ_spec x hx
      have hInvB : B_til x = pushBary τ_cov (B_til (Θ x)) := by
        rw [hBΘ, hτ_invol]
      exact (hUniq_Θ hΘ_cube hx.1 hInvB).1
    have hInvol_Θ : ∀ x ∈ D_til, Θ (Θ x) = x := by
      intro x hx
      obtain ⟨hΘ_cube, hBΘ⟩ := hΘ_spec x hx
      have hInvB : B_til x = pushBary τ_cov (B_til (Θ x)) := by
        rw [hBΘ, hτ_invol]
      exact (hUniq_Θ hΘ_cube hx.1 hInvB).2
    have hNe_Θ : ∀ x ∈ D_til, Θ x ≠ x := by
      intro x hx hEq
      have hB : B_til (Θ x) = pushBary τ_cov (B_til x) := hEq_Θ x hx
      rw [hEq] at hB
      exact hFixFree (B_til x) (hMaps_B hx.1) hB.symm
    have hLat_Θ : ∀ x ∈ D_til, max (|Θ x 0|) (|Θ x 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1 := by
      intro x hx
      obtain ⟨hΘ_cube, hBΘ⟩ := hΘ_spec x hx
      rw [← hProp_B (Θ x) hΘ_cube, hBΘ, hτ_bdry (B_til x) (hMaps_B hx.1), hProp_B x hx.1]
    have hAffInvGen : ∀ {S : Set R3} (G : R3 →ᵃ[ℝ] R3),
        (interior S).Nonempty → Set.InjOn G S →
        ∃ G_inv : R3 →ᵃ[ℝ] R3, (∀ x : R3, G_inv (G x) = x) ∧ (∀ y : R3, G (G_inv y) = y) := by
      intro S G ⟨x₀, hx₀⟩ hInj
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
      have hInjLin : Function.Injective G.linear := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        change G.linear v = 0 at hv
        by_contra hv_ne
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let t : ℝ := ε / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hε (by linarith)
        let x₁ : R3 := t • v + x₀
        have hx₁_ball : x₁ ∈ Metric.ball x₀ ε := by
          rw [Metric.mem_ball, dist_eq_norm, show x₁ - x₀ = t • v from add_sub_cancel_right _ _,
            norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          dsimp [t]
          have h2v_ne : 2 * ‖v‖ ≠ 0 := ne_of_gt (by linarith)
          calc (ε / (2 * ‖v‖)) * ‖v‖ = ε / 2 := by field_simp [h2v_ne]
            _ < ε := by linarith
        have hx₀_S : x₀ ∈ S := interior_subset hx₀
        have hx₁_S : x₁ ∈ S := interior_subset (hBall hx₁_ball)
        have hGx₁ : G x₁ = G x₀ := by
          change G (t • v +ᵥ x₀) = G x₀
          rw [AffineMap.map_vadd, map_smul, hv, smul_zero, zero_vadd]
        have hx_eq : x₁ = x₀ := hInj hx₁_S hx₀_S hGx₁
        have htv0 : t • v = 0 := by
          calc t • v = x₁ - x₀ := (add_sub_cancel_right (t • v) x₀).symm
            _ = x₀ - x₀ := by rw [hx_eq]
            _ = 0 := sub_self x₀
        exact hv_ne ((smul_eq_zero.mp htv0).resolve_left (ne_of_gt ht_pos))
      have hSurjLin : Function.Surjective G.linear := LinearMap.injective_iff_surjective.mp hInjLin
      let E : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofBijective G.linear ⟨hInjLin, hSurjLin⟩
      let G_inv : R3 →ᵃ[ℝ] R3 := E.symm.toAffineMap + AffineMap.const ℝ R3 (- E.symm (G 0))
      have hG_decomp : ∀ x : R3, G x = G.linear x + G 0 := by
        intro x
        calc G x = G (x +ᵥ (0 : R3)) := by rw [vadd_eq_add, add_zero]
          _ = G.linear x + G 0 := AffineMap.map_vadd G (0 : R3) x
      have hGinv_apply : ∀ y : R3, G_inv y = E.symm (y - G 0) := by
        intro y; change E.symm y + (- E.symm (G 0)) = E.symm (y - G 0); rw [map_sub]; abel
      refine ⟨G_inv, fun x => ?_, fun y => ?_⟩
      · rw [hGinv_apply, hG_decomp, add_sub_cancel_right]
        exact E.symm_apply_apply x
      · rw [hG_decomp, hGinv_apply]
        change E (E.symm (y - G 0)) + G 0 = y
        rw [E.apply_symm_apply, sub_add_cancel]
    have hPullCell : ∀ (H₁ H₂ : PolyCell3) (M : R3 →ᵃ[ℝ] R3) (x : R3),
        x ∈ polyCellSet (H₁ ++ H₂.map (pullbackPlane3 M)) ↔
          x ∈ polyCellSet H₁ ∧ M x ∈ polyCellSet H₂ := by
      intro H₁ H₂ M x
      have hMx : M x = M.linear x + M 0 := by
        calc M x = M (x +ᵥ (0 : R3)) := by rw [vadd_eq_add, add_zero]
          _ = M.linear x + M 0 := AffineMap.map_vadd M (0 : R3) x
      have hPlane : ∀ p : R3 × ℝ,
          inner ℝ (pullbackPlane3 M p).1 x ≤ (pullbackPlane3 M p).2 ↔
            inner ℝ p.1 (M x) ≤ p.2 := by
        intro p
        dsimp only [pullbackPlane3]
        rw [LinearMap.adjoint_inner_left, hMx, inner_add_right]
        constructor <;> intro h <;> linarith
      simp only [polyCellSet, Set.mem_setOf_eq, List.mem_append, List.mem_map]
      constructor
      · intro h
        refine ⟨fun p hp => h p (Or.inl hp), fun p hp => ?_⟩
        exact (hPlane p).mp (h _ (Or.inr ⟨p, hp, rfl⟩))
      · rintro ⟨h1, h2⟩ q (hq1 | ⟨p, hp2, rfl⟩)
        · exact h1 q hq1
        · exact (hPlane p).mpr (h2 p hp2)
    have hPushSimp_τ : ∀ {s : Finset (Fin V_tilde.n)} {z : Fin V_tilde.n → ℝ},
        z ∈ simplexCarrier V_tilde.n s →
        pushBary τ_cov z ∈ simplexCarrier V_tilde.n (s.image τ_cov) := by
      intro s z hz
      refine ⟨fun j => Finset.sum_nonneg (fun i _ => hz.1 i), ?_, ?_⟩
      · dsimp only [pushBary]
        rw [Finset.sum_fiberwise Finset.univ τ_cov z]
        exact hz.2.1
      · intro j hj
        dsimp only [pushBary]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hτi : τ_cov i = j := (Finset.mem_filter.mp hi).2
        exact hz.2.2 i (fun his => hj (hτi ▸ Finset.mem_image_of_mem τ_cov his))
    have hExistsPos : ∀ {s : Finset (Fin V_tilde.n)} {z : Fin V_tilde.n → ℝ},
        z ∈ simplexCarrier V_tilde.n s → ∃ i ∈ s, 0 < z i := by
      intro s z hz
      by_contra hno
      push_neg at hno
      have hall0 : ∀ i : Fin V_tilde.n, z i = 0 := fun i =>
        if his : i ∈ s then le_antisymm (hno i his) (hz.1 i) else hz.2.2 i his
      have hsum0 : ∑ i : Fin V_tilde.n, z i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith [hz.2.1]
    let mapTet_τ : (Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n) →
        (Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n) :=
      fun t => (τ_cov t.1, τ_cov t.2.1, τ_cov t.2.2.1, τ_cov t.2.2.2)
    have hTetImg_τ : ∀ t, (tetFinset t).image τ_cov = tetFinset (mapTet_τ t) := by
      intro t; ext u; simp [tetFinset, mapTet_τ]
    let L_star : Fin V_tilde.n → ((Fin V_tilde.n → ℝ) →ₗ[ℝ] R3) := fun w =>
      { toFun := V_tilde.starGeom w
        map_add' := fun z₁ z₂ => by
          simp only [ZHLoopMan3.starGeom, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          simp only [ZHLoopMan3.starGeom, Pi.smul_apply, smul_eq_mul, mul_smul,
            RingHom.id_apply, Finset.smul_sum] }
    let L_τ : (Fin V_tilde.n → ℝ) →ₗ[ℝ] (Fin V_tilde.n → ℝ) :=
      { toFun := pushBary τ_cov
        map_add' := fun z₁ z₂ => by
          ext j; simp only [pushBary, Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          ext j; simp only [pushBary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
    let UCell := {H : PolyCell3 // H ∈ cells_til}
    have hCellSubCube : ∀ u : UCell, polyCellSet u.1 ⊆ closedCube3 1 := by
      intro u x hx; rw [hPart_B.2.2]; exact ⟨u.1, u.2, hx⟩
    let A_of : UCell → (R3 →ᵃ[ℝ] (Fin V_tilde.n → ℝ)) :=
      fun u => Classical.choose (hAff_B u.1 u.2).1
    have hA_eq : ∀ u : UCell, Set.EqOn B_til (A_of u) (polyCellSet u.1) :=
      fun u => Classical.choose_spec (hAff_B u.1 u.2).1
    let t_of : UCell → (Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n) :=
      fun u => Classical.choose (hAff_B u.1 u.2).2
    have ht_mem : ∀ u : UCell, t_of u ∈ V_tilde.tets :=
      fun u => (Classical.choose_spec (hAff_B u.1 u.2).2).1
    have ht_img : ∀ u : UCell,
        B_til '' (polyCellSet u.1) ⊆ simplexCarrier V_tilde.n (tetFinset (t_of u)) :=
      fun u => (Classical.choose_spec (hAff_B u.1 u.2).2).2
    let G₁_of (u₁ : UCell) (w_s : Fin V_tilde.n) : R3 →ᵃ[ℝ] R3 :=
      (L_star w_s).toAffineMap.comp (L_τ.toAffineMap.comp (A_of u₁))
    let G₂_of (u₂ : UCell) (w_s : Fin V_tilde.n) : R3 →ᵃ[ℝ] R3 :=
      (L_star w_s).toAffineMap.comp (A_of u₂)
    have hG₁_star : ∀ (u₁ : UCell) {w_s : Fin V_tilde.n},
        w_s ∈ tetFinset (mapTet_τ (t_of u₁)) →
        (∀ x ∈ polyCellSet u₁.1,
          pushBary τ_cov (B_til x) ∈ V_tilde.closedStar w_s ∧
          G₁_of u₁ w_s x = V_tilde.starGeom w_s (pushBary τ_cov (B_til x))) ∧
        Set.InjOn (G₁_of u₁ w_s) (polyCellSet u₁.1) := by
      intro u₁ w_s hw_s
      have hPoint : ∀ x ∈ polyCellSet u₁.1,
          pushBary τ_cov (B_til x) ∈ V_tilde.closedStar w_s ∧
          G₁_of u₁ w_s x = V_tilde.starGeom w_s (pushBary τ_cov (B_til x)) := by
        intro x hx
        have hBx : B_til x ∈ simplexCarrier V_tilde.n (tetFinset (t_of u₁)) :=
          ht_img u₁ ⟨x, hx, rfl⟩
        have hτBx : pushBary τ_cov (B_til x) ∈ simplexCarrier V_tilde.n (tetFinset (mapTet_τ (t_of u₁))) := by
          rw [← hTetImg_τ (t_of u₁)]
          exact hPushSimp_τ hBx
        refine ⟨⟨mapTet_τ (t_of u₁), hτ_tets (t_of u₁) (ht_mem u₁), hw_s, hτBx⟩, ?_⟩
        change V_tilde.starGeom w_s (pushBary τ_cov (A_of u₁ x)) =
          V_tilde.starGeom w_s (pushBary τ_cov (B_til x))
        rw [← hA_eq u₁ hx]
      refine ⟨hPoint, ?_⟩
      intro x₁ hx₁ x₂ hx₂ hEqG
      have hp₁ := hPoint x₁ hx₁
      have hp₂ := hPoint x₂ hx₂
      rw [hp₁.2, hp₂.2] at hEqG
      have hτEq : pushBary τ_cov (B_til x₁) = pushBary τ_cov (B_til x₂) :=
        (hValid_til.2.2.2.2.2.1 w_s).2 hp₁.1 hp₂.1 hEqG
      have hBEq : B_til x₁ = B_til x₂ := by
        rw [← hτ_invol (B_til x₁), hτEq, hτ_invol (B_til x₂)]
      exact hInj_B (hCellSubCube u₁ hx₁) (hCellSubCube u₁ hx₂) hBEq
    have hG₂_star : ∀ (u₂ : UCell) {w_s : Fin V_tilde.n},
        w_s ∈ tetFinset (t_of u₂) →
        (∀ y ∈ polyCellSet u₂.1,
          B_til y ∈ V_tilde.closedStar w_s ∧
          G₂_of u₂ w_s y = V_tilde.starGeom w_s (B_til y)) ∧
        Set.InjOn (G₂_of u₂ w_s) (polyCellSet u₂.1) := by
      intro u₂ w_s hw_s
      have hPoint : ∀ y ∈ polyCellSet u₂.1,
          B_til y ∈ V_tilde.closedStar w_s ∧
          G₂_of u₂ w_s y = V_tilde.starGeom w_s (B_til y) := by
        intro y hy
        refine ⟨⟨t_of u₂, ht_mem u₂, hw_s, ht_img u₂ ⟨y, hy, rfl⟩⟩, ?_⟩
        change V_tilde.starGeom w_s (A_of u₂ y) = V_tilde.starGeom w_s (B_til y)
        rw [← hA_eq u₂ hy]
      refine ⟨hPoint, ?_⟩
      intro y₁ hy₁ y₂ hy₂ hEqG
      have hp₁ := hPoint y₁ hy₁
      have hp₂ := hPoint y₂ hy₂
      rw [hp₁.2, hp₂.2] at hEqG
      have hBEq : B_til y₁ = B_til y₂ := (hValid_til.2.2.2.2.2.1 w_s).2 hp₁.1 hp₂.1 hEqG
      exact hInj_B (hCellSubCube u₂ hy₁) (hCellSubCube u₂ hy₂) hBEq
    let mkPiece (u₁ u₂ : UCell)
        (hw : {w_s : Fin V_tilde.n //
          w_s ∈ (tetFinset (mapTet_τ (t_of u₁)) ∩ tetFinset (t_of u₂)).toList}) :
        PolyCell3 × (R3 →ᵃ[ℝ] R3) :=
      let w_s := hw.1
      have hw_mem : w_s ∈ tetFinset (mapTet_τ (t_of u₁)) ∩ tetFinset (t_of u₂) :=
        Finset.mem_toList.mp hw.2
      have hEx₂ := hAffInvGen (G₂_of u₂ w_s) (hPart_B.1 u₂.1 u₂.2)
        (hG₂_star u₂ (Finset.mem_inter.mp hw_mem).2).2
      let G₂_inv := Classical.choose hEx₂
      let M := G₂_inv.comp (G₁_of u₁ w_s)
      let K := u₁.1 ++ u₂.1.map (pullbackPlane3 M)
      (K, M)
    let deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)) :=
      cells_til.attach.flatMap (fun u₁ =>
        cells_til.attach.flatMap (fun u₂ =>
          ((tetFinset (mapTet_τ (t_of u₁)) ∩ tetFinset (t_of u₂)).toList).attach.map
            (fun hw => mkPiece u₁ u₂ hw)))
    have hPieceProps : ∀ P ∈ deckPieces,
        polyCellSet P.1 ⊆ D_til ∧
        Function.Bijective P.2 ∧
        Set.EqOn Θ P.2 (polyCellSet P.1) := by
      intro P hP
      simp only [deckPieces, List.mem_flatMap, List.mem_map] at hP
      rcases hP with ⟨u₁, _, u₂, _, hw, _, rfl⟩
      dsimp only [mkPiece]
      set w_s := hw.1
      have hw_mem : w_s ∈ tetFinset (mapTet_τ (t_of u₁)) ∩ tetFinset (t_of u₂) :=
        Finset.mem_toList.mp hw.2
      obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw_mem
      have hEx₁ := hAffInvGen (G₁_of u₁ w_s) (hPart_B.1 u₁.1 u₁.2) (hG₁_star u₁ hw₁).2
      have hEx₂ := hAffInvGen (G₂_of u₂ w_s) (hPart_B.1 u₂.1 u₂.2) (hG₂_star u₂ hw₂).2
      set G₁_inv := Classical.choose hEx₁
      obtain ⟨hG₁_left, hG₁_right⟩ := Classical.choose_spec hEx₁
      set G₂_inv := Classical.choose hEx₂
      obtain ⟨hG₂_left, hG₂_right⟩ := Classical.choose_spec hEx₂
      set M := G₂_inv.comp (G₁_of u₁ w_s)
      have hBij_M : Function.Bijective M := by
        refine Function.bijective_iff_has_inverse.mpr ⟨G₁_inv.comp (G₂_of u₂ w_s), ?_, ?_⟩
        · intro x; change G₁_inv (G₂_of u₂ w_s (G₂_inv (G₁_of u₁ w_s x))) = x
          rw [hG₂_right, hG₁_left]
        · intro y; change G₂_inv (G₁_of u₁ w_s (G₁_inv (G₂_of u₂ w_s y))) = y
          rw [hG₁_right, hG₂_left]
      have hInD_and_Eq : ∀ x ∈ polyCellSet (u₁.1 ++ u₂.1.map (pullbackPlane3 M)),
          x ∈ D_til ∧ Θ x = M x := by
        intro x hx
        obtain ⟨hx₁, hx₂⟩ := (hPullCell u₁.1 u₂.1 M x).mp hx
        obtain ⟨hτBx_star, hG₁_x⟩ := (hG₁_star u₁ hw₁).1 x hx₁
        obtain ⟨hBMx_star, hG₂_Mx⟩ := (hG₂_star u₂ hw₂).1 (M x) hx₂
        have hStarEq : V_tilde.starGeom w_s (B_til (M x)) =
            V_tilde.starGeom w_s (pushBary τ_cov (B_til x)) := by
          rw [← hG₂_Mx, ← hG₁_x]
          exact hG₂_right (G₁_of u₁ w_s x)
        have hBEq : B_til (M x) = pushBary τ_cov (B_til x) :=
          (hValid_til.2.2.2.2.2.1 w_s).2 hBMx_star hτBx_star hStarEq
        exact hUniq_Θ (hCellSubCube u₁ hx₁) (hCellSubCube u₂ hx₂) hBEq
      exact ⟨fun x hx => (hInD_and_Eq x hx).1, hBij_M, fun x hx => (hInD_and_Eq x hx).2⟩
    have hDeckEq : D_til = {x : R3 | ∃ P ∈ deckPieces, x ∈ polyCellSet P.1} := by
      ext x
      simp only [Set.mem_setOf_eq]
      constructor
      · intro hxD
        obtain ⟨hy_cube, hBy⟩ := hΘ_spec x hxD
        have hx_part : x ∈ {z : R3 | ∃ H ∈ cells_til, z ∈ polyCellSet H} := hPart_B.2.2 ▸ hxD.1
        have hy_part : Θ x ∈ {z : R3 | ∃ H ∈ cells_til, z ∈ polyCellSet H} := hPart_B.2.2 ▸ hy_cube
        rcases hx_part with ⟨H₁, hH₁, hx_H₁⟩
        rcases hy_part with ⟨H₂, hH₂, hy_H₂⟩
        let u₁ : UCell := ⟨H₁, hH₁⟩
        let u₂ : UCell := ⟨H₂, hH₂⟩
        have hBy_simp : B_til (Θ x) ∈ simplexCarrier V_tilde.n (tetFinset (t_of u₂)) :=
          ht_img u₂ ⟨Θ x, hy_H₂, rfl⟩
        obtain ⟨w_s, hw_s_u₂, _⟩ := hExistsPos hBy_simp
        have hBx_simp : B_til x ∈ simplexCarrier V_tilde.n (tetFinset (t_of u₁)) :=
          ht_img u₁ ⟨x, hx_H₁, rfl⟩
        have hτBx_simp : pushBary τ_cov (B_til x) ∈
            simplexCarrier V_tilde.n (tetFinset (mapTet_τ (t_of u₁))) := by
          rw [← hTetImg_τ (t_of u₁)]
          exact hPushSimp_τ hBx_simp
        have hw_s_u₁ : w_s ∈ tetFinset (mapTet_τ (t_of u₁)) := by
          by_contra hnot
          have h0 := hτBx_simp.2.2 w_s hnot
          rw [← hBy] at h0
          linarith [‹0 < B_til (Θ x) w_s›]
        have hw_list : w_s ∈ (tetFinset (mapTet_τ (t_of u₁)) ∩ tetFinset (t_of u₂)).toList :=
          Finset.mem_toList.mpr (Finset.mem_inter.mpr ⟨hw_s_u₁, hw_s_u₂⟩)
        let hw_sub : {w : Fin V_tilde.n //
          w ∈ (tetFinset (mapTet_τ (t_of u₁)) ∩ tetFinset (t_of u₂)).toList} := ⟨w_s, hw_list⟩
        have hPiece_mem : mkPiece u₁ u₂ hw_sub ∈ deckPieces := by
          simp only [deckPieces, List.mem_flatMap, List.mem_map]
          exact ⟨u₁, List.mem_attach _ _, u₂, List.mem_attach _ _, hw_sub, List.mem_attach _ _, rfl⟩
        refine ⟨mkPiece u₁ u₂ hw_sub, hPiece_mem, ?_⟩
        dsimp only [mkPiece]
        have hEx₂ := hAffInvGen (G₂_of u₂ w_s) (hPart_B.1 u₂.1 u₂.2) (hG₂_star u₂ hw_s_u₂).2
        set G₂_inv := Classical.choose hEx₂
        obtain ⟨hG₂_left, _⟩ := Classical.choose_spec hEx₂
        rw [hPullCell]
        refine ⟨hx_H₁, ?_⟩
        have hG₁_eq_G₂ : G₁_of u₁ w_s x = G₂_of u₂ w_s (Θ x) := by
          rw [(hG₁_star u₁ hw_s_u₁).1 x hx_H₁ |>.2, (hG₂_star u₂ hw_s_u₂).1 (Θ x) hy_H₂ |>.2, hBy]
        change G₂_inv (G₁_of u₁ w_s x) ∈ polyCellSet u₂.1
        rw [hG₁_eq_G₂, hG₂_left]
        exact hy_H₂
      · rintro ⟨P, hP, hxP⟩
        exact (hPieceProps P hP).1 hxP
    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have hUniv : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hUniv]; exact isClosed_univ
      | cons p ps ih =>
        have hInter : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
          ext x; simp [polyCellSet]
        rw [hInter]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hClosedAndCont : ∀ L : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)),
        (∀ P ∈ L, Set.EqOn Θ P.2 (polyCellSet P.1)) →
        IsClosed {x : R3 | ∃ P ∈ L, x ∈ polyCellSet P.1} ∧
        ContinuousOn Θ {x : R3 | ∃ P ∈ L, x ∈ polyCellSet P.1} := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEmpty : {x : R3 | ∃ P ∈ ([] : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))), x ∈ polyCellSet P.1} = ∅ := by
          ext x; simp
        rw [hEmpty]
        exact ⟨isClosed_empty, continuousOn_empty Θ⟩
      | cons P Ps ih =>
        intro hEqL
        obtain ⟨hCl_Ps, hCont_Ps⟩ := ih (fun Q hQ => hEqL Q (List.mem_cons_of_mem P hQ))
        have hUnion : {x : R3 | ∃ Q ∈ P :: Ps, x ∈ polyCellSet Q.1} =
            polyCellSet P.1 ∪ {x : R3 | ∃ Q ∈ Ps, x ∈ polyCellSet Q.1} := by
          ext x; simp [List.mem_cons, or_and_right, exists_or]
        rw [hUnion]
        have hCl_P : IsClosed (polyCellSet P.1) := hClosedCell P.1
        have hCont_P : ContinuousOn Θ (polyCellSet P.1) :=
          P.2.continuous_of_finiteDimensional.continuousOn.congr (hEqL P List.mem_cons_self)
        exact ⟨hCl_P.union hCl_Ps, hCont_P.union_of_isClosed hCont_Ps hCl_P hCl_Ps⟩
    obtain ⟨hClosed_D, hCont_Θ⟩ := hClosedAndCont deckPieces (fun P hP => (hPieceProps P hP).2.2)
    rw [← hDeckEq] at hClosed_D hCont_Θ
    have hComp_D : IsCompact D_til := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_D ?_
      intro x hxD
      have hx := hSub_D hxD
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
        intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    have hExists_d₀ : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < 1 / 2 ∧
        ∀ x ∈ D_til, ∃ i : Fin 3, d₀ ≤ |Θ x i - x i| := by
      by_cases hNe : D_til.Nonempty
      · let sup3 : R3 → ℝ := fun v => max (max (|v 0|) (|v 1|)) (|v 2|)
        let sep : R3 → ℝ := fun x => max (max (|Θ x 0 - x 0|) (|Θ x 1 - x 1|)) (|Θ x 2 - x 2|)
        have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
          fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
        have hCont_sup3 : Continuous sup3 :=
          (((hCont_coord 0).abs.max (hCont_coord 1).abs).max (hCont_coord 2).abs)
        have hContOn_sep : ContinuousOn sep D_til := by
          have hEqSep : sep = fun x => sup3 (Θ x - x) := by
            funext x; rfl
          rw [hEqSep]
          exact hCont_sup3.comp_continuousOn (hCont_Θ.sub continuousOn_id)
        obtain ⟨x_min, hx_min, hMin⟩ := hComp_D.exists_isMinOn hNe hContOn_sep
        have hMin' : ∀ x ∈ D_til, sep x_min ≤ sep x := isMinOn_iff.mp hMin
        have hSepPos : 0 < sep x_min := by
          by_contra hle
          push_neg at hle
          have h0_le : |Θ x_min 0 - x_min 0| ≤ 0 :=
            le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle
          have h1_le : |Θ x_min 1 - x_min 1| ≤ 0 :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle
          have h2_le : |Θ x_min 2 - x_min 2| ≤ 0 :=
            le_trans (le_max_right _ _) hle
          have hEq_xmin : Θ x_min = x_min := by
            ext i
            fin_cases i
            · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0_le (abs_nonneg _)))
            · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1_le (abs_nonneg _)))
            · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h2_le (abs_nonneg _)))
          exact hNe_Θ x_min hx_min hEq_xmin
        let d₀ : ℝ := min (1 / 4) (sep x_min / 2)
        refine ⟨d₀, lt_min (by norm_num) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
        intro x hx
        have hd_le : d₀ ≤ sep x :=
          le_trans (min_le_right _ _) (le_trans (by linarith) (hMin' x hx))
        rcases le_max_iff.mp hd_le with h01 | h2
        · rcases le_max_iff.mp h01 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      · refine ⟨1 / 4, by norm_num, by norm_num, fun x hx => False.elim (hNe ⟨x, hx⟩)⟩
    obtain ⟨d₀, hd₀_pos, hd₀_lt, hd₀_sep⟩ := hExists_d₀
    exact ⟨d₀, D_til, Θ, deckPieces, hd₀_pos, hd₀_lt, hComp_D, hSub_D, hDeckEq,
      fun P hP => ⟨fun x hx => hSub_D ((hPieceProps P hP).1 hx),
        (hPieceProps P hP).2.1, (hPieceProps P hP).2.2⟩,
      hCont_Θ, hMaps_Θ, fun x hx => ⟨hInvol_Θ x hx, hd₀_sep x hx⟩,
      hLat_Θ, hMem_D, hEq_Θ⟩

  obtain ⟨d₀, D_til, Θ, deckPieces, hd₀_pos, hd₀_lt, hComp_D, hSub_D, hDeckEq,
    hDeckPieces, hCont_Θ, hMaps_Θ, hInvSep_Θ, hLat_Θ, hMem_D, hEq_Θ⟩ := hPart2

  have hLocSurj : ∀ y₁ ∈ closedCube3 1, |y₁ 2| < 1 → ∀ r : ℝ, 0 < r →
      ∃ η : ℝ, 0 < η ∧ ∀ w ∈ V_tilde.carrier,
        (∀ v : Fin V_tilde.n, |w v - B_til y₁ v| < η) →
        ∃ x ∈ closedCube3 1, B_til x = w ∧ ‖x - y₁‖ < r := by
    intro y₁ hy₁_cube hy₁_z r hr
    let AdjIn (S : Finset (Fin V_tilde.n))
        (t_a t_b : Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n) : Prop :=
      t_a ∈ V_tilde.tets ∧ t_b ∈ V_tilde.tets ∧
      S ⊆ tetFinset t_a ∧ S ⊆ tetFinset t_b ∧
      (tetFinset t_a ∩ tetFinset t_b).card = 3
    have hAdjMono : ∀ {S' S : Finset (Fin V_tilde.n)} {t₁ t₂},
        S' ⊆ S → Relation.ReflTransGen (AdjIn S) t₁ t₂ → Relation.ReflTransGen (AdjIn S') t₁ t₂ := by
      intro S' S t₁ t₂ hSub hRel
      induction hRel using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hstep _ ih =>
        exact Relation.ReflTransGen.head
          ⟨hstep.1, hstep.2.1, hSub.trans hstep.2.2.1, hSub.trans hstep.2.2.2.1, hstep.2.2.2.2⟩ ih
    have hTetInj : ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
        tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
      have hGen : ∀ (L : List (Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n)),
          (L.map tetFinset).Nodup → ∀ t₁ ∈ L, ∀ t₂ ∈ L, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
        intro L; induction L with
        | nil => simp
        | cons hd tl ih =>
          intro hNodup t₁ ht₁ t₂ ht₂ hEq
          rcases List.nodup_cons.mp hNodup with ⟨hNotMem, hTl⟩
          rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
            rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
          · rfl
          · exact False.elim (hNotMem (hEq ▸ List.mem_map_of_mem ht₂_tl))
          · exact False.elim (hNotMem (hEq.symm ▸ List.mem_map_of_mem ht₁_tl))
          · exact ih hTl t₁ ht₁_tl t₂ ht₂_tl hEq
      exact hGen V_tilde.tets hValid_til.2.1
    have hStage4 : ∀ (S : Finset (Fin V_tilde.n)), S.card = 4 →
        ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
          S ⊆ tetFinset t₁ → S ⊆ tetFinset t₂ → Relation.ReflTransGen (AdjIn S) t₁ t₂ := by
      intro S hS4 t₁ ht₁ t₂ ht₂ hS1 hS2
      have hEq1 : S = tetFinset t₁ :=
        Finset.eq_of_subset_of_card_le hS1 (by rw [hValid_til.2.2.1 t₁ ht₁, hS4])
      have hEq2 : S = tetFinset t₂ :=
        Finset.eq_of_subset_of_card_le hS2 (by rw [hValid_til.2.2.1 t₂ ht₂, hS4])
      have ht12 : t₁ = t₂ := hTetInj t₁ ht₁ t₂ ht₂ (hEq1.symm.trans hEq2)
      subst ht12
      exact Relation.ReflTransGen.refl
    have hStage3 : ∀ (S : Finset (Fin V_tilde.n)), S.card = 3 →
        ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
          S ⊆ tetFinset t₁ → S ⊆ tetFinset t₂ → Relation.ReflTransGen (AdjIn S) t₁ t₂ := by
      intro S hS3 t₁ ht₁ t₂ ht₂ hS1 hS2
      by_cases hEq : t₁ = t₂
      · subst hEq; exact Relation.ReflTransGen.refl
      · have hTetNe : tetFinset t₁ ≠ tetFinset t₂ := fun h => hEq (hTetInj t₁ ht₁ t₂ ht₂ h)
        have hSsub : tetFinset t₁ ∩ tetFinset t₂ ⊂ tetFinset t₁ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun hIntEq => hTetNe ?_⟩
          have hSub12 : tetFinset t₁ ⊆ tetFinset t₂ := Finset.inter_eq_left.mp hIntEq
          exact Finset.eq_of_subset_of_card_le hSub12
            (by rw [hValid_til.2.2.1 t₁ ht₁, hValid_til.2.2.1 t₂ ht₂])
        have hLt4 : (tetFinset t₁ ∩ tetFinset t₂).card < 4 := by
          simpa only [hValid_til.2.2.1 t₁ ht₁] using Finset.card_lt_card hSsub
        have hGe3 : 3 ≤ (tetFinset t₁ ∩ tetFinset t₂).card := by
          rw [← hS3]
          exact Finset.card_le_card (Finset.subset_inter hS1 hS2)
        exact Relation.ReflTransGen.single ⟨ht₁, ht₂, hS1, hS2, by omega⟩
    have hStage2 : ∀ (e : Finset (Fin V_tilde.n)), e.card = 2 →
        ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
          e ⊆ tetFinset t₁ → e ⊆ tetFinset t₂ → Relation.ReflTransGen (AdjIn e) t₁ t₂ := by
      intro e he2 t₁ ht₁ t₂ ht₂ he1 he2_sub
      have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
      let lkEdges := (V_tilde.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
        (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      have hConnE : IsSimpleGraphConn lkVerts lkEdges :=
        (hValid_til.2.2.2.2.2.2.2.1 e he2 ⟨he_ne, t₁, ht₁, he1⟩).1
      have hCardDiff1 : (tetFinset t₁ \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset he1, hValid_til.2.2.1 t₁ ht₁, he2]
      have hCardDiff2 : (tetFinset t₂ \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset he2_sub, hValid_til.2.2.1 t₂ ht₂, he2]
      obtain ⟨u₁, hu₁_diff⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t₁ \ e).card)
      obtain ⟨u₂, hu₂_diff⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t₂ \ e).card)
      have hu₁_lk : u₁ ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t₁ \ e, ?_, hu₁_diff⟩
        exact List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true he1⟩, rfl⟩
      have hu₂_lk : u₂ ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t₂ \ e, ?_, hu₂_diff⟩
        exact List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true he2_sub⟩, rfl⟩
      have hWalk : ∀ {a b : Fin V_tilde.n},
          Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
          ∀ t_a ∈ V_tilde.tets, e ⊆ tetFinset t_a → a ∈ tetFinset t_a \ e →
          ∀ t_b ∈ V_tilde.tets, e ⊆ tetFinset t_b → b ∈ tetFinset t_b \ e →
          Relation.ReflTransGen (AdjIn e) t_a t_b := by
        intro a b hp
        induction hp using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro t_a ht_a he_a ha_a t_b ht_b he_b ha_b
          have ha_not : b ∉ e := (Finset.mem_sdiff.mp ha_a).2
          have hf_card : (insert b e).card = 3 := by
            rw [Finset.card_insert_of_notMem ha_not, he2]
          have hf_a : insert b e ⊆ tetFinset t_a :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_a).1, he_a⟩
          have hf_b : insert b e ⊆ tetFinset t_b :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_b).1, he_b⟩
          exact hAdjMono (Finset.subset_insert b e)
            (hStage3 (insert b e) hf_card t_a ht_a t_b ht_b hf_a hf_b)
        | @head a c hstep _ ih =>
          intro t_a ht_a he_a ha_a t_b ht_b he_b hb_b
          rcases hstep with ⟨s, hs_mem, ha_s, hc_s⟩
          rcases List.mem_map.mp hs_mem with ⟨t_mid, ht_mid_f, rfl⟩
          rcases List.mem_filter.mp ht_mid_f with ⟨ht_mid, he_mid_b⟩
          have he_mid : e ⊆ tetFinset t_mid := of_decide_eq_true he_mid_b
          have ha_not : a ∉ e := (Finset.mem_sdiff.mp ha_a).2
          have hf_card : (insert a e).card = 3 := by
            rw [Finset.card_insert_of_notMem ha_not, he2]
          have hf_a : insert a e ⊆ tetFinset t_a :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_a).1, he_a⟩
          have hf_mid : insert a e ⊆ tetFinset t_mid :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_s).1, he_mid⟩
          exact Relation.ReflTransGen.trans
            (hAdjMono (Finset.subset_insert a e)
              (hStage3 (insert a e) hf_card t_a ht_a t_mid ht_mid hf_a hf_mid))
            (ih t_mid ht_mid he_mid hc_s t_b ht_b he_b hb_b)
      exact hWalk (hConnE.2 u₁ hu₁_lk u₂ hu₂_lk) t₁ ht₁ he1 hu₁_diff t₂ ht₂ he2_sub hu₂_diff
    have hStage1 : ∀ (S : Finset (Fin V_tilde.n)), S.card = 1 →
        ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
          S ⊆ tetFinset t₁ → S ⊆ tetFinset t₂ → Relation.ReflTransGen (AdjIn S) t₁ t₂ := by
      intro S hS1_card t₁ ht₁ t₂ ht₂ hS1 hS2
      obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hS1_card
      let lkTris := (V_tilde.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map
        (fun t => tetFinset t \ {v₀})
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      have hConnV : IsSimpleGraphConn lkVerts lkTris := (hValid_til.2.2.2.2.2.2.2.2.1 v₀).1
      have hv₀_1 : v₀ ∈ tetFinset t₁ := Finset.singleton_subset_iff.mp hS1
      have hv₀_2 : v₀ ∈ tetFinset t₂ := Finset.singleton_subset_iff.mp hS2
      have hCardDiff1 : (tetFinset t₁ \ {v₀}).card = 3 := by
        rw [Finset.card_sdiff_of_subset hS1, hValid_til.2.2.1 t₁ ht₁]; rfl
      have hCardDiff2 : (tetFinset t₂ \ {v₀}).card = 3 := by
        rw [Finset.card_sdiff_of_subset hS2, hValid_til.2.2.1 t₂ ht₂]; rfl
      obtain ⟨u₁, hu₁_diff⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t₁ \ {v₀}).card)
      obtain ⟨u₂, hu₂_diff⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t₂ \ {v₀}).card)
      have hu₁_lk : u₁ ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t₁ \ {v₀}, ?_, hu₁_diff⟩
        exact List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hv₀_1⟩, rfl⟩
      have hu₂_lk : u₂ ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t₂ \ {v₀}, ?_, hu₂_diff⟩
        exact List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true hv₀_2⟩, rfl⟩
      have hWalk : ∀ {a b : Fin V_tilde.n},
          Relation.ReflTransGen (fun x y => ∃ f ∈ lkTris, x ∈ f ∧ y ∈ f) a b →
          ∀ t_a ∈ V_tilde.tets, ({v₀} : Finset (Fin V_tilde.n)) ⊆ tetFinset t_a → a ∈ tetFinset t_a \ {v₀} →
          ∀ t_b ∈ V_tilde.tets, ({v₀} : Finset (Fin V_tilde.n)) ⊆ tetFinset t_b → b ∈ tetFinset t_b \ {v₀} →
          Relation.ReflTransGen (AdjIn {v₀}) t_a t_b := by
        intro a b hp
        induction hp using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro t_a ht_a hv_a ha_a t_b ht_b hv_b ha_b
          have ha_not : b ∉ ({v₀} : Finset (Fin V_tilde.n)) := (Finset.mem_sdiff.mp ha_a).2
          have he_card : (insert b ({v₀} : Finset (Fin V_tilde.n))).card = 2 := by
            rw [Finset.card_insert_of_notMem ha_not]; rfl
          have he_a : insert b {v₀} ⊆ tetFinset t_a :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_a).1, hv_a⟩
          have he_b : insert b {v₀} ⊆ tetFinset t_b :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_b).1, hv_b⟩
          exact hAdjMono (Finset.subset_insert b {v₀})
            (hStage2 (insert b {v₀}) he_card t_a ht_a t_b ht_b he_a he_b)
        | @head a c hstep _ ih =>
          intro t_a ht_a hv_a ha_a t_b ht_b hv_b hb_b
          rcases hstep with ⟨f, hf_mem, ha_f, hc_f⟩
          rcases List.mem_map.mp hf_mem with ⟨t_mid, ht_mid_f, rfl⟩
          rcases List.mem_filter.mp ht_mid_f with ⟨ht_mid, hv_mid_b⟩
          have hv_mid : ({v₀} : Finset (Fin V_tilde.n)) ⊆ tetFinset t_mid :=
            Finset.singleton_subset_iff.mpr (of_decide_eq_true hv_mid_b)
          have ha_not : a ∉ ({v₀} : Finset (Fin V_tilde.n)) := (Finset.mem_sdiff.mp ha_a).2
          have he_card : (insert a ({v₀} : Finset (Fin V_tilde.n))).card = 2 := by
            rw [Finset.card_insert_of_notMem ha_not]; rfl
          have he_a : insert a {v₀} ⊆ tetFinset t_a :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_a).1, hv_a⟩
          have he_mid : insert a {v₀} ⊆ tetFinset t_mid :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_f).1, hv_mid⟩
          exact Relation.ReflTransGen.trans
            (hAdjMono (Finset.subset_insert a {v₀})
              (hStage2 (insert a {v₀}) he_card t_a ht_a t_mid ht_mid he_a he_mid))
            (ih t_mid ht_mid hv_mid hc_f t_b ht_b hv_b hb_b)
      exact hWalk (hConnV.2 u₁ hu₁_lk u₂ hu₂_lk) t₁ ht₁ hS1 hu₁_diff t₂ ht₂ hS2 hu₂_diff
    have hConn : ∀ (S : Finset (Fin V_tilde.n)), S.Nonempty →
        ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
          S ⊆ tetFinset t₁ → S ⊆ tetFinset t₂ → Relation.ReflTransGen (AdjIn S) t₁ t₂ := by
      intro S hSne t₁ ht₁ t₂ ht₂ hS1 hS2
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne
      have hle4 : S.card ≤ 4 := by
        simpa only [hValid_til.2.2.1 t₁ ht₁] using Finset.card_le_card hS1
      rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with h1 | h2 | h3 | h4
      · exact hStage1 S h1 t₁ ht₁ t₂ ht₂ hS1 hS2
      · exact hStage2 S h2 t₁ ht₁ t₂ ht₂ hS1 hS2
      · exact hStage3 S h3 t₁ ht₁ t₂ ht₂ hS1 hS2
      · exact hStage4 S h4 t₁ ht₁ t₂ ht₂ hS1 hS2

    let z₁ : Fin V_tilde.n → ℝ := B_til y₁
    have hz₁_carr : z₁ ∈ V_tilde.carrier := hMaps_B hy₁_cube
    rcases hz₁_carr with ⟨t_y₁, ht_y₁, hz₁_simp⟩
    let S₁ : Finset (Fin V_tilde.n) :=
      @Finset.filter (Fin V_tilde.n) (fun v => 0 < z₁ v) (Classical.decPred _) Finset.univ
    have hMemS₁ : ∀ v : Fin V_tilde.n, v ∈ S₁ ↔ 0 < z₁ v := by
      intro v; simp [S₁]
    have hS₁_ne : S₁.Nonempty := by
      by_contra hEmpty
      have hall0 : ∀ v : Fin V_tilde.n, z₁ v = 0 := by
        intro v
        have hnot : ¬ (0 < z₁ v) := fun hp => hEmpty ⟨v, (hMemS₁ v).mpr hp⟩
        exact le_antisymm (not_lt.mp hnot) (hz₁_simp.1 v)
      have hsum0 : ∑ v : Fin V_tilde.n, z₁ v = 0 := Finset.sum_eq_zero (fun v _ => hall0 v)
      linarith [hz₁_simp.2.1]
    have hz₁_in_S₁ : z₁ ∈ simplexCarrier V_tilde.n S₁ := by
      refine ⟨hz₁_simp.1, hz₁_simp.2.1, fun v hv => ?_⟩
      have hnot : ¬ (0 < z₁ v) := fun hp => hv ((hMemS₁ v).mpr hp)
      exact le_antisymm (not_lt.mp hnot) (hz₁_simp.1 v)
    have ⟨v₀, hv₀_S₁⟩ := hS₁_ne
    let μ₁ : ℝ := S₁.inf' hS₁_ne z₁
    have hμ₁_pos : 0 < μ₁ := (Finset.lt_inf'_iff hS₁_ne).mpr (fun v hv => (hMemS₁ v).mp hv)
    have hNearSupp : ∀ {s : Finset (Fin V_tilde.n)} {w : Fin V_tilde.n → ℝ},
        w ∈ simplexCarrier V_tilde.n s →
        (∀ v : Fin V_tilde.n, |w v - z₁ v| < μ₁ / 2) →
        S₁ ⊆ s := by
      intro s w hw hclose v hv
      have hz_ge : μ₁ ≤ z₁ v := Finset.inf'_le z₁ hv
      have hw_gt : 0 < w v := by linarith [(abs_lt.mp (hclose v)).1]
      by_contra hvs
      linarith [hw.2.2 v hvs]
    obtain ⟨r_c, hr_c_pos, hr_c_spec⟩ :=
      Metric.continuousOn_iff.mp hCont_B y₁ hy₁_cube (μ₁ / 2) (by linarith)
    have hCubeStar : ∀ x ∈ closedCube3 1, ‖x - y₁‖ < r_c →
        B_til x ∈ V_tilde.closedStar v₀ ∧
        (∀ v : Fin V_tilde.n, |B_til x v - z₁ v| < μ₁ / 2) := by
      intro x hx hnorm
      have hdist_B : dist (B_til x) z₁ < μ₁ / 2 := hr_c_spec x hx (by rwa [dist_eq_norm])
      have hcoord : ∀ v : Fin V_tilde.n, |B_til x v - z₁ v| < μ₁ / 2 := by
        intro v
        have hle : ‖(B_til x - z₁) v‖ ≤ ‖B_til x - z₁‖ := norm_le_pi_norm (B_til x - z₁) v
        rw [Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle
        exact lt_of_le_of_lt hle hdist_B
      rcases hMaps_B hx with ⟨t_x, ht_x, hBx_simp⟩
      have hS₁_sub : S₁ ⊆ tetFinset t_x := hNearSupp hBx_simp hcoord
      exact ⟨⟨t_x, ht_x, hS₁_sub hv₀_S₁, hBx_simp⟩, hcoord⟩

    let r_bound : ℝ := min r r_c
    have hr_bound_pos : 0 < r_bound := lt_min hr hr_c_pos
    let r₁ : ℝ := min (r_bound / 4) ((1 - |y₁ 2|) / 2)
    have hr₁_pos : 0 < r₁ := lt_min (by linarith) (by linarith)
    have hr₁_le_rb : r₁ ≤ r_bound / 4 := min_le_left _ _
    have hr₁_le_z : r₁ ≤ (1 - |y₁ 2|) / 2 := min_le_right _ _
    let a : R3 := BraidClosure.mkR3
      (max (-1) (y₁ 0 - r₁)) (max (-1) (y₁ 1 - r₁)) (max (-1) (y₁ 2 - r₁))
    let b : R3 := BraidClosure.mkR3
      (min 1 (y₁ 0 + r₁)) (min 1 (y₁ 1 + r₁)) (min 1 (y₁ 2 + r₁))
    have ha_apply : ∀ i : Fin 3, a i = max (-1) (y₁ i - r₁) := by
      intro i; fin_cases i <;> rfl
    have hb_apply : ∀ i : Fin 3, b i = min 1 (y₁ i + r₁) := by
      intro i; fin_cases i <;> rfl
    have hab_lt : ∀ i : Fin 3, a i < b i := by
      intro i
      rw [ha_apply, hb_apply]
      rcases abs_le.mp (hy₁_cube i) with ⟨hlo, hhi⟩
      exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
    have ha2_eq : a 2 = y₁ 2 - r₁ := by
      rw [ha_apply]
      have hge : -1 ≤ y₁ 2 - r₁ := by linarith [hr₁_le_z, neg_le_abs (y₁ 2), hy₁_z]
      exact max_eq_right hge
    have hb2_eq : b 2 = y₁ 2 + r₁ := by
      rw [hb_apply]
      have hle : y₁ 2 + r₁ ≤ 1 := by linarith [hr₁_le_z, le_abs_self (y₁ 2), hy₁_z]
      exact min_eq_right hle
    let K_loc : Set R3 := polyCellSet (boxPolyCell a b)
    have hKloc_eq : K_loc = closedBox3 a b := by
      ext x
      simp only [K_loc, polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq]
      have hInner : ∀ (c₀ c₁ c₂ : ℝ),
          inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
        intro c₀ c₁ c₂
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
        ring
      simp only [hInner]
      constructor
      · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
        fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩
      · intro h
        have h0 := h 0; have h1 := h 1; have h2 := h 2
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
      intro u B hB hle
      have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
        intro i; have hi := hle i; have h0 := abs_nonneg (u i); nlinarith
      have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg u
      nlinarith
    have hOpenBox : IsOpen (openBox3 a b) := by
      have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
        ext x; simp [openBox3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hCont_coord i)).inter
          (isOpen_lt (hCont_coord i) continuous_const)
    have hOpenSubInt : openBox3 a b ⊆ interior K_loc := by
      refine interior_maximal ?_ hOpenBox
      rw [hKloc_eq]
      exact fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    let m_box : R3 := (1 / 2 : ℝ) • (a + b)
    have hm_box_open : m_box ∈ openBox3 a b := by
      intro i
      have hi := hab_lt i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
    have hy₁_Kloc : y₁ ∈ K_loc := by
      rw [hKloc_eq]
      intro i
      rw [ha_apply, hb_apply]
      rcases abs_le.mp (hy₁_cube i) with ⟨hlo, hhi⟩
      exact ⟨max_le hlo (by linarith), le_min hhi (by linarith)⟩
    have hKloc_props : ∀ x ∈ K_loc,
        x ∈ closedCube3 1 ∧ (∀ i : Fin 3, |x i - y₁ i| ≤ r₁) ∧ ‖x - y₁‖ < r_bound := by
      intro x hx
      rw [hKloc_eq] at hx
      have hCube : x ∈ closedCube3 1 := by
        intro i
        have hi := hx i
        rw [ha_apply, hb_apply] at hi
        exact abs_le.mpr ⟨le_trans (le_max_left _ _) hi.1, le_trans hi.2 (min_le_left _ _)⟩
      have hDiff : ∀ i : Fin 3, |x i - y₁ i| ≤ r₁ := by
        intro i
        have hi := hx i
        rw [ha_apply, hb_apply] at hi
        have h1 : y₁ i - r₁ ≤ x i := le_trans (le_max_right _ _) hi.1
        have h2 : x i ≤ y₁ i + r₁ := le_trans hi.2 (min_le_right _ _)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hNormLe : ‖x - y₁‖ ≤ 2 * r₁ :=
        hNorm_le_two_sup (x - y₁) r₁ (le_of_lt hr₁_pos) hDiff
      exact ⟨hCube, hDiff, by linarith⟩
    have hClosed_Kloc : IsClosed K_loc := by
      rw [hKloc_eq]
      have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
        ext x; simp [closedBox3]
      rw [hEq]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (hCont_coord i)).inter
          (isClosed_le (hCont_coord i) continuous_const)
    have hCompact_Kloc : IsCompact K_loc := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_Kloc ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [mul_one] using hNorm_le_two_sup x 1 (by norm_num) (hKloc_props x hx).1
    have hPart_Kloc : IsPolyCellPartition K_loc [boxPolyCell a b] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rw [List.mem_singleton.mp hH]
        exact ⟨m_box, hOpenSubInt hm_box_open⟩
      · intro i j hij
        exfalso
        have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact hij (Fin.ext (hi0.trans hj0.symm))
      · ext x; simp [K_loc]

    let L_star : (Fin V_tilde.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := V_tilde.starGeom v₀
        map_add' := fun u v => by
          simp only [ZHLoopMan3.starGeom, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          simp only [ZHLoopMan3.starGeom, Pi.smul_apply, smul_eq_mul, mul_smul,
            RingHom.id_apply, Finset.smul_sum] }
    let g : R3 → R3 := fun x => V_tilde.starGeom v₀ (B_til x)
    have hCont_Lstar : Continuous L_star := L_star.continuous_of_finiteDimensional
    have hCont_g_cube : ContinuousOn g (closedCube3 1) :=
      hCont_Lstar.comp_continuousOn hCont_B
    have hPA_g_cube : IsPiecewiseAffineMapOn (closedCube3 1) g := by
      refine ⟨hCont_g_cube, cells_til, hPart_B, fun H hH => ?_⟩
      obtain ⟨A, hA⟩ := (hAff_B H hH).1
      exact ⟨L_star.toAffineMap.comp A, fun x hx => congrArg (V_tilde.starGeom v₀) (hA hx)⟩
    have hPA_g_Kloc : IsPiecewiseAffineMapOn K_loc g :=
      hPAOpen.2.2.1 (closedCube3 1) K_loc [boxPolyCell a b] g
        hPA_g_cube (fun x hx => (hKloc_props x hx).1) hPart_Kloc
    have hKloc_star : ∀ x ∈ K_loc, B_til x ∈ V_tilde.closedStar v₀ ∧
        (∀ v : Fin V_tilde.n, |B_til x v - z₁ v| < μ₁ / 2) := by
      intro x hx
      obtain ⟨hx_cube, _, hx_norm⟩ := hKloc_props x hx
      exact hCubeStar x hx_cube (lt_of_lt_of_le hx_norm (min_le_right r r_c))
    have hInj_g_Kloc : Set.InjOn g K_loc := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hB_eq : B_til x₁ = B_til x₂ :=
        (hValid_til.2.2.2.2.2.1 v₀).2 (hKloc_star x₁ hx₁).1 (hKloc_star x₂ hx₂).1 hEq
      exact hInj_B (hKloc_props x₁ hx₁).1 (hKloc_props x₂ hx₂).1 hB_eq
    let U_int : Set R3 := g '' interior K_loc
    let K_img : Set R3 := g '' K_loc
    have hOpen_Uint : IsOpen U_int :=
      (hPAOpen.1 K_loc g hCompact_Kloc hPA_g_Kloc hInj_g_Kloc).1
    have hCompact_Kimg : IsCompact K_img :=
      hCompact_Kloc.image_of_continuousOn hPA_g_Kloc.1
    have hOpen_Kimg_c : IsOpen K_imgᶜ := isOpen_compl_iff.mpr hCompact_Kimg.isClosed
    have hDisj_UK : Disjoint U_int K_imgᶜ := by
      rw [Set.disjoint_left]
      intro u hu hu_c
      exact hu_c (Set.image_mono interior_subset hu)

    let R_rim : Set R3 := {x : R3 | x ∈ K_loc ∧ ∃ i : Fin 3, |x i - y₁ i| = r₁}
    have hClosed_Rrim : IsClosed R_rim := by
      have hEq : R_rim = K_loc ∩ (({x : R3 | |x 0 - y₁ 0| = r₁} ∪ {x : R3 | |x 1 - y₁ 1| = r₁}) ∪
          {x : R3 | |x 2 - y₁ 2| = r₁}) := by
        ext x
        simp only [R_rim, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i
          · exact Or.inl (Or.inl hi)
          · exact Or.inl (Or.inr hi)
          · exact Or.inr hi
        · rintro ((h0 | h1) | h2)
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
      rw [hEq]
      have hCl_i : ∀ i : Fin 3, IsClosed {x : R3 | |x i - y₁ i| = r₁} :=
        fun i => isClosed_eq ((hCont_coord i).sub continuous_const).abs continuous_const
      exact hClosed_Kloc.inter (((hCl_i 0).union (hCl_i 1)).union (hCl_i 2))
    have hCompact_Rrim : IsCompact R_rim :=
      IsCompact.of_isClosed_subset hCompact_Kloc hClosed_Rrim (fun _ hx => hx.1)
    let x_top : R3 := BraidClosure.mkR3 (y₁ 0) (y₁ 1) (y₁ 2 + r₁)
    have hx_top_mem : x_top ∈ R_rim := by
      refine ⟨?_, ⟨2, ?_⟩⟩
      · rw [hKloc_eq]
        intro i
        fin_cases i
        · change a 0 ≤ y₁ 0 ∧ y₁ 0 ≤ b 0
          exact (hKloc_eq ▸ hy₁_Kloc) 0
        · change a 1 ≤ y₁ 1 ∧ y₁ 1 ≤ b 1
          exact (hKloc_eq ▸ hy₁_Kloc) 1
        · change a 2 ≤ y₁ 2 + r₁ ∧ y₁ 2 + r₁ ≤ b 2
          rw [ha2_eq, hb2_eq]
          exact ⟨by linarith, le_rfl⟩
      · change |(y₁ 2 + r₁) - y₁ 2| = r₁
        rw [add_sub_cancel_left, abs_of_pos hr₁_pos]
    obtain ⟨x_rim, hx_rim, hMin_rim⟩ :=
      hCompact_Rrim.exists_isMinOn ⟨x_top, hx_top_mem⟩
        ((hPA_g_Kloc.1.mono (fun _ hx => hx.1)).sub continuousOn_const).norm
    have hMin_rim' : ∀ x ∈ R_rim, ‖g x_rim - g y₁‖ ≤ ‖g x - g y₁‖ := isMinOn_iff.mp hMin_rim
    let ρ₀ : ℝ := ‖g x_rim - g y₁‖
    have hρ₀_pos : 0 < ρ₀ := by
      have hx_ne : x_rim ≠ y₁ := by
        intro hEq
        rcases hx_rim.2 with ⟨i, hi⟩
        rw [hEq, sub_self, abs_zero] at hi
        linarith
      exact norm_sub_pos_iff.mpr (fun hEqG => hx_ne (hInj_g_Kloc hx_rim.1 hy₁_Kloc hEqG))
    have hRimDichotomy : ∀ x ∈ K_loc, g x ∈ Metric.ball (g y₁) ρ₀ →
        max (|x 0|) (|x 1|) ≠ 1 → g x ∈ U_int := by
      intro x hx hball hmax_ne
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have hx_not_rim : x ∉ R_rim := fun hxr => not_le_of_gt hball (hMin_rim' x hxr)
      have hlt_r₁ : ∀ i : Fin 3, |x i - y₁ i| < r₁ := by
        intro i
        have hle := (hKloc_props x hx).2.1 i
        exact lt_of_le_of_ne hle (fun heq => hx_not_rim ⟨hx, ⟨i, heq⟩⟩)
      have hx_cube := (hKloc_props x hx).1
      have hmax_le : max (|x 0|) (|x 1|) ≤ 1 := max_le (hx_cube 0) (hx_cube 1)
      have hmax_lt : max (|x 0|) (|x 1|) < 1 := lt_of_le_of_ne hmax_le hmax_ne
      have hx0_lt : |x 0| < 1 := lt_of_le_of_lt (le_max_left _ _) hmax_lt
      have hx1_lt : |x 1| < 1 := lt_of_le_of_lt (le_max_right _ _) hmax_lt
      have hx_open : x ∈ openBox3 a b := by
        intro i
        rcases abs_lt.mp (hlt_r₁ i) with ⟨hd_lo, hd_hi⟩
        fin_cases i <;> dsimp only at hd_lo hd_hi ⊢
        · rw [ha_apply, hb_apply]
          rcases abs_lt.mp hx0_lt with ⟨hc_lo, hc_hi⟩
          exact ⟨max_lt hc_lo (by linarith), lt_min hc_hi (by linarith)⟩
        · rw [ha_apply, hb_apply]
          rcases abs_lt.mp hx1_lt with ⟨hc_lo, hc_hi⟩
          exact ⟨max_lt hc_lo (by linarith), lt_min hc_hi (by linarith)⟩
        · change -r₁ < x 2 - y₁ 2 at hd_lo
          change x 2 - y₁ 2 < r₁ at hd_hi
          change a 2 < x 2 ∧ x 2 < b 2
          rw [ha2_eq, hb2_eq]
          exact ⟨by linarith, by linarith⟩
      exact Set.mem_image_of_mem g (hOpenSubInt hx_open)

    let B_bdry : Set R3 := (V_tilde.starGeom v₀) '' (V_tilde.bdryCarrier ∩ V_tilde.closedStar v₀)
    let W_open : Set R3 := Metric.ball (g y₁) ρ₀ \ B_bdry
    have hW_sub_union : W_open ⊆ U_int ∪ K_imgᶜ := by
      intro u ⟨hu_ball, hu_nbdry⟩
      by_cases hu_K : u ∈ K_img
      · left
        rcases hu_K with ⟨x, hx_Kloc, rfl⟩
        have hmax_ne : max (|x 0|) (|x 1|) ≠ 1 := by
          intro hmax1
          have hBx_bdry : B_til x ∈ V_tilde.bdryCarrier :=
            (hProp_B x (hKloc_props x hx_Kloc).1).mpr hmax1
          exact hu_nbdry ⟨B_til x, ⟨hBx_bdry, (hKloc_star x hx_Kloc).1⟩, rfl⟩
        exact hRimDichotomy x hx_Kloc hu_ball hmax_ne
      · exact Or.inr hu_K

    let relintSimplex (s : Finset (Fin V_tilde.n)) : Set (Fin V_tilde.n → ℝ) :=
      {z : Fin V_tilde.n → ℝ | (∀ i : Fin V_tilde.n, 0 ≤ z i) ∧
        (∑ i : Fin V_tilde.n, z i = 1) ∧
        (∀ i : Fin V_tilde.n, i ∈ s ↔ 0 < z i)}
    let relintGeom (s : Finset (Fin V_tilde.n)) : Set R3 :=
      (V_tilde.starGeom v₀) '' relintSimplex s
    let Ω (t : Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n) : Set R3 :=
      relintGeom (tetFinset t) ∩ Metric.ball (g y₁) ρ₀
    have hRelintSubSimp : ∀ {s : Finset (Fin V_tilde.n)},
        relintSimplex s ⊆ simplexCarrier V_tilde.n s := by
      intro s z ⟨hnn, hsum, hsupp⟩
      refine ⟨hnn, hsum, fun i hi => ?_⟩
      have hnot : ¬ (0 < z i) := fun hp => hi ((hsupp i).mpr hp)
      exact le_antisymm (not_lt.mp hnot) (hnn i)
    have hConvRelint : ∀ s : Finset (Fin V_tilde.n), Convex ℝ (relintSimplex s) := by
      intro s x hx y hy α β hα hβ hαβ
      refine ⟨fun i => add_nonneg (mul_nonneg hα (hx.1 i)) (mul_nonneg hβ (hy.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hx.2.1, hy.2.1, mul_one, mul_one, hαβ]
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        constructor
        · intro his
          have hxi : 0 < x i := (hx.2.2 i).mp his
          have hyi : 0 < y i := (hy.2.2 i).mp his
          rcases eq_or_lt_of_le hα with rfl | hα_pos
          · have hβ1 : β = 1 := by linarith
            rw [zero_mul, zero_add, hβ1, one_mul]; exact hyi
          · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos hxi) (mul_nonneg hβ (le_of_lt hyi))
        · intro hpos
          by_contra hnis
          have hxi0 : x i = 0 := (hRelintSubSimp hx).2.2 i hnis
          have hyi0 : y i = 0 := (hRelintSubSimp hy).2.2 i hnis
          rw [hxi0, hyi0] at hpos
          linarith
    have hConvΩ : ∀ t, Convex ℝ (Ω t) :=
      fun t => ((hConvRelint (tetFinset t)).linear_image L_star).inter (convex_ball (g y₁) ρ₀)
    let baryOf (s : Finset (Fin V_tilde.n)) : Fin V_tilde.n → ℝ :=
      fun i => if i ∈ s then (1 : ℝ) / (s.card : ℝ) else 0
    have hNudgeRelint : ∀ {s : Finset (Fin V_tilde.n)} {z : Fin V_tilde.n → ℝ} {θ : ℝ},
        s.Nonempty → z ∈ simplexCarrier V_tilde.n s → θ ∈ Set.Ioo (0 : ℝ) 1 →
        (1 - θ) • z + θ • baryOf s ∈ relintSimplex s := by
      intro s z θ hs_ne hz ⟨hθ0, hθ1⟩
      have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
      have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      have hb_nn : ∀ i : Fin V_tilde.n, 0 ≤ baryOf s i := by
        intro i; dsimp [baryOf]; split_ifs
        · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
        · exact le_rfl
      have hb_sum : ∑ i : Fin V_tilde.n, baryOf s i = 1 := by
        dsimp [baryOf]
        rw [Fintype.sum_ite_mem s (fun _ => (1 : ℝ) / (s.card : ℝ)), Finset.sum_const,
          nsmul_eq_mul, mul_one_div_cancel hcard_ne]
      refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hz.1 i)) (mul_nonneg (le_of_lt hθ0) (hb_nn i)),
        ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hz.2.1, hb_sum]; ring
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, baryOf]
        constructor
        · intro his
          rw [if_pos his]
          have hpos_div : 0 < (1 : ℝ) / (s.card : ℝ) := div_pos zero_lt_one hcard_pos
          have h1 : 0 ≤ (1 - θ) * z i := mul_nonneg (by linarith) (hz.1 i)
          have h2 : 0 < θ * (1 / (s.card : ℝ)) := mul_pos hθ0 hpos_div
          linarith
        · intro hpos
          by_contra hnis
          rw [if_neg hnis, hz.2.2 i hnis] at hpos
          linarith
    have hBallNudge : ∀ (p q c : R3) (R_b : ℝ),
        p ∈ Metric.ball c R_b →
        ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (1 - θ) • p + θ • q ∈ Metric.ball c R_b := by
      intro p q c R_b hp
      have hrem : 0 < R_b - dist p c := sub_pos.mpr (Metric.mem_ball.mp hp)
      have hden_pos : 0 < ‖q - p‖ + 1 := by linarith [norm_nonneg (q - p)]
      let θ : ℝ := min (1 / 2) ((R_b - dist p c) / (‖q - p‖ + 1))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hrem hden_pos)
      have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨θ, ⟨hθ_pos, hθ_lt1⟩, ?_⟩
      rw [Metric.mem_ball]
      have hdiff : (1 - θ) • p + θ • q - p = θ • (q - p) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hdist_step : dist ((1 - θ) • p + θ • q) p < R_b - dist p c := by
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        have hle : θ * (‖q - p‖ + 1) ≤ R_b - dist p c :=
          (le_div_iff₀ hden_pos).mp (min_le_right _ _)
        nlinarith [norm_nonneg (q - p)]
      calc dist ((1 - θ) • p + θ • q) c
          ≤ dist ((1 - θ) • p + θ • q) p + dist p c := dist_triangle _ p _
        _ < R_b := by linarith

    have hTetDisjBdry : ∀ t ∈ V_tilde.tets, v₀ ∈ tetFinset t →
        Disjoint (relintGeom (tetFinset t)) B_bdry ∧ Ω t ⊆ W_open := by
      intro t ht hv₀_t
      have hDisj : Disjoint (relintGeom (tetFinset t)) B_bdry := by
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz_rel, rfl⟩ ⟨z_b, ⟨⟨f, hf_bdry, hz_f⟩, hz_b_star⟩, hEqG⟩
        have hz_star : z ∈ V_tilde.closedStar v₀ := ⟨t, ht, hv₀_t, hRelintSubSimp hz_rel⟩
        have hz_eq : z = z_b := (hValid_til.2.2.2.2.2.1 v₀).2 hz_star hz_b_star hEqG.symm
        have hSub_tf : tetFinset t ⊆ f := by
          intro u hu
          have hpos : 0 < z_b u := hz_eq ▸ (hz_rel.2.2 u).mp hu
          by_contra huf
          linarith [hz_f.2.2 u huf]
        have hle := Finset.card_le_card hSub_tf
        rw [hValid_til.2.2.1 t ht, hf_bdry.1] at hle
        omega
      exact ⟨hDisj, fun y hy => ⟨hy.2, Set.disjoint_left.mp hDisj hy.1⟩⟩

    have hFaceDisjBdry : ∀ {t_a t_b}, AdjIn S₁ t_a t_b →
        Disjoint (relintGeom (tetFinset t_a ∩ tetFinset t_b)) B_bdry := by
      rintro t_a t_b ⟨ht_a, ht_b, hSa, hSb, hcard3⟩
      set f := tetFinset t_a ∩ tetFinset t_b
      have hv₀_a : v₀ ∈ tetFinset t_a := hSa hv₀_S₁
      have hta_ne_tb : t_a ≠ t_b := by
        intro hEq
        subst hEq
        dsimp only [f] at hcard3
        rw [Finset.inter_self, hValid_til.2.2.1 t_a ht_a] at hcard3
        omega
      have hNotBdry : ¬ V_tilde.isBdryFace f := by
        rintro ⟨_, hlen1⟩
        obtain ⟨t_u, ht_u⟩ := List.length_eq_one_iff.mp hlen1
        have hma : t_a ∈ V_tilde.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
          List.mem_filter.mpr ⟨ht_a, decide_eq_true Finset.inter_subset_left⟩
        have hmb : t_b ∈ V_tilde.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
          List.mem_filter.mpr ⟨ht_b, decide_eq_true Finset.inter_subset_right⟩
        rw [ht_u] at hma hmb
        exact hta_ne_tb ((List.mem_singleton.mp hma).trans (List.mem_singleton.mp hmb).symm)
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz_rel, rfl⟩ ⟨z_b, ⟨⟨f', hf'_bdry, hz_f'⟩, hz_b_star⟩, hEqG⟩
      have hz_star : z ∈ V_tilde.closedStar v₀ :=
        ⟨t_a, ht_a, hv₀_a,
          ⟨hz_rel.1, hz_rel.2.1, fun i hi => (hRelintSubSimp hz_rel).2.2 i
            (fun hif => hi (Finset.inter_subset_left hif))⟩⟩
      have hz_eq : z = z_b := (hValid_til.2.2.2.2.2.1 v₀).2 hz_star hz_b_star hEqG.symm
      have hSub_ff' : f ⊆ f' := by
        intro u hu
        have hpos : 0 < z_b u := hz_eq ▸ (hz_rel.2.2 u).mp hu
        by_contra huf'
        linarith [hz_f'.2.2 u huf']
      have hf_eq : f = f' :=
        Finset.eq_of_subset_of_card_le hSub_ff' (by rw [hf'_bdry.1, hcard3])
      exact hNotBdry (hf_eq ▸ hf'_bdry)

    have hΩ_nonempty : ∀ t ∈ V_tilde.tets, S₁ ⊆ tetFinset t → (Ω t).Nonempty := by
      intro t ht hSt
      have hz₁_t : z₁ ∈ simplexCarrier V_tilde.n (tetFinset t) :=
        ⟨hz₁_in_S₁.1, hz₁_in_S₁.2.1, fun i hi => hz₁_in_S₁.2.2 i (fun hiS => hi (hSt hiS))⟩
      have ht_ne : (tetFinset t).Nonempty := ⟨v₀, hSt hv₀_S₁⟩
      obtain ⟨θ, hθ, hInBall⟩ :=
        hBallNudge (g y₁) (V_tilde.starGeom v₀ (baryOf (tetFinset t))) (g y₁) ρ₀
          (Metric.mem_ball_self hρ₀_pos)
      refine ⟨(1 - θ) • g y₁ + θ • V_tilde.starGeom v₀ (baryOf (tetFinset t)), ⟨?_, hInBall⟩⟩
      refine ⟨(1 - θ) • z₁ + θ • baryOf (tetFinset t), hNudgeRelint ht_ne hz₁_t hθ, ?_⟩
      change L_star ((1 - θ) • z₁ + θ • baryOf (tetFinset t)) = _
      rw [map_add, map_smul, map_smul]
      rfl

    have hSeedExists : ∃ t₀ ∈ V_tilde.tets, S₁ ⊆ tetFinset t₀ ∧ Ω t₀ ⊆ U_int := by
      obtain ⟨δ_g, hδ_g_pos, hδ_g_spec⟩ :=
        Metric.continuousOn_iff.mp hPA_g_Kloc.1 y₁ hy₁_Kloc ρ₀ hρ₀_pos
      have hden_m : 0 < ‖m_box - y₁‖ + 1 := by linarith [norm_nonneg (m_box - y₁)]
      let s₀ : ℝ := min (1 / 2) (δ_g / (‖m_box - y₁‖ + 1))
      have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (div_pos hδ_g_pos hden_m)
      have hs₀_lt1 : s₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let x₀ : R3 := (1 - s₀) • y₁ + s₀ • m_box
      have hx₀_open : x₀ ∈ openBox3 a b := by
        intro i
        have hy_i := (hKloc_eq ▸ hy₁_Kloc) i
        have hm_i := hm_box_open i
        change a i < (1 - s₀) * y₁ i + s₀ * m_box i ∧ (1 - s₀) * y₁ i + s₀ * m_box i < b i
        exact ⟨by nlinarith, by nlinarith⟩
      have hx₀_int : x₀ ∈ interior K_loc := hOpenSubInt hx₀_open
      have hx₀_Kloc : x₀ ∈ K_loc := interior_subset hx₀_int
      have hdist_x₀ : dist x₀ y₁ < δ_g := by
        have hdiff : x₀ - y₁ = s₀ • (m_box - y₁) := by
          dsimp [x₀]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
        have hle : s₀ * (‖m_box - y₁‖ + 1) ≤ δ_g :=
          (le_div_iff₀ hden_m).mp (min_le_right _ _)
        nlinarith [norm_nonneg (m_box - y₁)]
      have hgx₀_ball : g x₀ ∈ Metric.ball (g y₁) ρ₀ := hδ_g_spec x₀ hx₀_Kloc hdist_x₀
      have hgx₀_Uint : g x₀ ∈ U_int := Set.mem_image_of_mem g hx₀_int
      obtain ⟨ε_u, hε_u_pos, hBall_u⟩ :=
        Metric.isOpen_iff.mp (hOpen_Uint.inter Metric.isOpen_ball) (g x₀) ⟨hgx₀_Uint, hgx₀_ball⟩
      rcases hMaps_B (hKloc_props x₀ hx₀_Kloc).1 with ⟨t₀, ht₀, hBx₀_simp⟩
      have hS₁_t₀ : S₁ ⊆ tetFinset t₀ := hNearSupp hBx₀_simp (hKloc_star x₀ hx₀_Kloc).2
      have ht₀_ne : (tetFinset t₀).Nonempty := ⟨v₀, hS₁_t₀ hv₀_S₁⟩
      obtain ⟨θ, hθ, hInBall_u⟩ :=
        hBallNudge (g x₀) (V_tilde.starGeom v₀ (baryOf (tetFinset t₀))) (g x₀) ε_u
          (Metric.mem_ball_self hε_u_pos)
      obtain ⟨hw_Uint, hw_ball⟩ := hBall_u hInBall_u
      have hw_rel : (1 - θ) • g x₀ + θ • V_tilde.starGeom v₀ (baryOf (tetFinset t₀)) ∈
          relintGeom (tetFinset t₀) := by
        refine ⟨(1 - θ) • B_til x₀ + θ • baryOf (tetFinset t₀), hNudgeRelint ht₀_ne hBx₀_simp hθ, ?_⟩
        change L_star ((1 - θ) • B_til x₀ + θ • baryOf (tetFinset t₀)) = _
        rw [map_add, map_smul, map_smul]; rfl
      refine ⟨t₀, ht₀, hS₁_t₀, ?_⟩
      exact (hConvΩ t₀).isPreconnected.subset_left_of_subset_union
        hOpen_Uint hOpen_Kimg_c hDisj_UK
        ((hTetDisjBdry t₀ ht₀ (hS₁_t₀ hv₀_S₁)).2.trans hW_sub_union)
        ⟨_, ⟨hw_rel, hw_ball⟩, hw_Uint⟩

    have hStepProp : ∀ {t_a t_b}, AdjIn S₁ t_a t_b → Ω t_a ⊆ U_int → Ω t_b ⊆ U_int := by
      intro t_a t_b hAdj hΩa_sub
      rcases hAdj with ⟨ht_a, ht_b, hSa, hSb, hcard3⟩
      set f := tetFinset t_a ∩ tetFinset t_b
      have hf_sub : S₁ ⊆ f := Finset.subset_inter hSa hSb
      have hf_ne : f.Nonempty := ⟨v₀, hf_sub hv₀_S₁⟩
      have hz₁_f : z₁ ∈ simplexCarrier V_tilde.n f :=
        ⟨hz₁_in_S₁.1, hz₁_in_S₁.2.1, fun i hi => hz₁_in_S₁.2.2 i (fun hiS => hi (hf_sub hiS))⟩
      obtain ⟨θ_f, hθ_f, hpf_ball⟩ :=
        hBallNudge (g y₁) (V_tilde.starGeom v₀ (baryOf f)) (g y₁) ρ₀ (Metric.mem_ball_self hρ₀_pos)
      let z_f : Fin V_tilde.n → ℝ := (1 - θ_f) • z₁ + θ_f • baryOf f
      have hzf_rel : z_f ∈ relintSimplex f := hNudgeRelint hf_ne hz₁_f hθ_f
      let p_f : R3 := V_tilde.starGeom v₀ z_f
      have hpf_eq : p_f = (1 - θ_f) • g y₁ + θ_f • V_tilde.starGeom v₀ (baryOf f) := by
        change L_star ((1 - θ_f) • z₁ + θ_f • baryOf f) = _
        rw [map_add, map_smul, map_smul]; rfl
      rw [← hpf_eq] at hpf_ball
      have hpf_rel : p_f ∈ relintGeom f := ⟨z_f, hzf_rel, rfl⟩
      have hDisj_f : Disjoint (relintGeom f) B_bdry :=
        hFaceDisjBdry ⟨ht_a, ht_b, hSa, hSb, hcard3⟩
      have hpf_W : p_f ∈ W_open := ⟨hpf_ball, Set.disjoint_left.mp hDisj_f hpf_rel⟩

      have hSegToTet : ∀ {t : Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n}
          {w_t : R3},
          t ∈ V_tilde.tets → v₀ ∈ tetFinset t → f ⊆ tetFinset t →
          w_t ∈ Ω t → segment ℝ w_t p_f ⊆ W_open := by
        intro t w_t ht hv₀_t hf_t ⟨⟨z_t, hzt_rel, hwt_eq⟩, hwt_ball⟩ q hq
        have hq_ball : q ∈ Metric.ball (g y₁) ρ₀ :=
          (convex_ball (g y₁) ρ₀).segment_subset hwt_ball hpf_ball hq
        rcases hq with ⟨α, β, hα, hβ, hαβ, rfl⟩
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          rw [zero_smul, zero_add, hβ1, one_smul]
          exact hpf_W
        · have hz_comb : α • z_t + β • z_f ∈ relintSimplex (tetFinset t) := by
            refine ⟨fun i => add_nonneg (mul_nonneg (le_of_lt hα_pos) (hzt_rel.1 i))
              (mul_nonneg hβ (hzf_rel.1 i)), ?_, ?_⟩
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum]
              rw [hzt_rel.2.1, hzf_rel.2.1, mul_one, mul_one, hαβ]
            · intro i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              constructor
              · intro hit
                exact add_pos_of_pos_of_nonneg (mul_pos hα_pos ((hzt_rel.2.2 i).mp hit))
                  (mul_nonneg hβ (hzf_rel.1 i))
              · intro hpos
                by_contra hnit
                have h1 : z_t i = 0 := (hRelintSubSimp hzt_rel).2.2 i hnit
                have h2 : z_f i = 0 := (hRelintSubSimp hzf_rel).2.2 i (fun hif => hnit (hf_t hif))
                rw [h1, h2] at hpos; linarith
          have hq_rel : α • w_t + β • p_f ∈ relintGeom (tetFinset t) := by
            refine ⟨α • z_t + β • z_f, hz_comb, ?_⟩
            rw [← hwt_eq]
            change L_star (α • z_t + β • z_f) = _
            rw [map_add, map_smul, map_smul]; rfl
          exact (hTetDisjBdry t ht hv₀_t).2 ⟨hq_rel, hq_ball⟩

      obtain ⟨w_a, hw_a⟩ := hΩ_nonempty t_a ht_a hSa
      have hSeg_a_sub : segment ℝ w_a p_f ⊆ U_int :=
        (convex_segment w_a p_f).isPreconnected.subset_left_of_subset_union
          hOpen_Uint hOpen_Kimg_c hDisj_UK
          ((hSegToTet ht_a (hSa hv₀_S₁) Finset.inter_subset_left hw_a).trans hW_sub_union)
          ⟨w_a, left_mem_segment ℝ w_a p_f, hΩa_sub hw_a⟩
      have hpf_Uint : p_f ∈ U_int := hSeg_a_sub (right_mem_segment ℝ w_a p_f)

      obtain ⟨w_b, hw_b⟩ := hΩ_nonempty t_b ht_b hSb
      have hSeg_b_W : segment ℝ p_f w_b ⊆ W_open := by
        rw [segment_symm]
        exact hSegToTet ht_b (hSb hv₀_S₁) Finset.inter_subset_right hw_b
      have hSeg_b_sub : segment ℝ p_f w_b ⊆ U_int :=
        (convex_segment p_f w_b).isPreconnected.subset_left_of_subset_union
          hOpen_Uint hOpen_Kimg_c hDisj_UK
          (hSeg_b_W.trans hW_sub_union)
          ⟨p_f, left_mem_segment ℝ p_f w_b, hpf_Uint⟩
      have hwb_Uint : w_b ∈ U_int := hSeg_b_sub (right_mem_segment ℝ p_f w_b)

      exact (hConvΩ t_b).isPreconnected.subset_left_of_subset_union
        hOpen_Uint hOpen_Kimg_c hDisj_UK
        ((hTetDisjBdry t_b ht_b (hSb hv₀_S₁)).2.trans hW_sub_union)
        ⟨w_b, hw_b, hwb_Uint⟩

    obtain ⟨t₀, ht₀, hS₁_t₀, hΩ₀_sub⟩ := hSeedExists
    have hAllΩ : ∀ t ∈ V_tilde.tets, S₁ ⊆ tetFinset t → Ω t ⊆ U_int := by
      intro t ht hSt
      have hRel := hConn S₁ hS₁_ne t₀ ht₀ t ht hS₁_t₀ hSt
      have hInd : ∀ {x y}, Relation.ReflTransGen (AdjIn S₁) x y → Ω x ⊆ U_int → Ω y ⊆ U_int := by
        intro x y hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact id
        | head hstep _ ih => exact fun hx => ih (hStepProp hstep hx)
      exact hInd hRel hΩ₀_sub

    let L_pos : ℝ := (∑ v : Fin V_tilde.n, ‖V_tilde.starPos v₀ v‖) + 1
    have hL_pos : 0 < L_pos := by
      have hnn : 0 ≤ ∑ v : Fin V_tilde.n, ‖V_tilde.starPos v₀ v‖ :=
        Finset.sum_nonneg (fun v _ => norm_nonneg _)
      dsimp [L_pos]; linarith
    let η : ℝ := min (μ₁ / 2) (ρ₀ / L_pos)
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hρ₀_pos hL_pos)
    refine ⟨η, hη_pos, ?_⟩
    intro w hw_carr hw_close
    rcases hw_carr with ⟨t_w, ht_w, hw_simp⟩
    have hclose_μ : ∀ v : Fin V_tilde.n, |w v - z₁ v| < μ₁ / 2 :=
      fun v => lt_of_lt_of_le (hw_close v) (min_le_left _ _)
    have hS₁_tw : S₁ ⊆ tetFinset t_w := hNearSupp hw_simp hclose_μ
    have hgw_ball : V_tilde.starGeom v₀ w ∈ Metric.ball (g y₁) ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff_eq : V_tilde.starGeom v₀ w - g y₁ =
          ∑ v : Fin V_tilde.n, (w v - z₁ v) • V_tilde.starPos v₀ v := by
        dsimp [g, ZHLoopMan3.starGeom]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [sub_smul]
      rw [hdiff_eq]
      have hsum_le : ‖∑ v : Fin V_tilde.n, (w v - z₁ v) • V_tilde.starPos v₀ v‖ ≤
          η * (∑ v : Fin V_tilde.n, ‖V_tilde.starPos v₀ v‖) := by
        calc ‖∑ v : Fin V_tilde.n, (w v - z₁ v) • V_tilde.starPos v₀ v‖
            ≤ ∑ v : Fin V_tilde.n, ‖(w v - z₁ v) • V_tilde.starPos v₀ v‖ :=
              norm_sum_le Finset.univ _
          _ = ∑ v : Fin V_tilde.n, |w v - z₁ v| * ‖V_tilde.starPos v₀ v‖ := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ v : Fin V_tilde.n, η * ‖V_tilde.starPos v₀ v‖ := by
              refine Finset.sum_le_sum fun v _ => ?_
              exact mul_le_mul_of_nonneg_right (le_of_lt (hw_close v)) (norm_nonneg _)
          _ = η * (∑ v : Fin V_tilde.n, ‖V_tilde.starPos v₀ v‖) := (Finset.mul_sum _ _ _).symm
      have hη_L : η * L_pos ≤ ρ₀ := (le_div_iff₀ hL_pos).mp (min_le_right _ _)
      dsimp [L_pos] at hη_L
      linarith [hη_pos]
    have hgw_closure : V_tilde.starGeom v₀ w ∈ closure K_img := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r_z : ℝ := min ε (ρ₀ - dist (V_tilde.starGeom v₀ w) (g y₁))
      have hr_z_pos : 0 < r_z :=
        lt_min hε (sub_pos.mpr (Metric.mem_ball.mp hgw_ball))
      obtain ⟨θ, hθ, hInBall_z⟩ :=
        hBallNudge (V_tilde.starGeom v₀ w) (V_tilde.starGeom v₀ (baryOf (tetFinset t_w)))
          (V_tilde.starGeom v₀ w) r_z (Metric.mem_ball_self hr_z_pos)
      let p_θ : R3 := (1 - θ) • V_tilde.starGeom v₀ w + θ • V_tilde.starGeom v₀ (baryOf (tetFinset t_w))
      have hpθ_dist_w : dist p_θ (V_tilde.starGeom v₀ w) < r_z := Metric.mem_ball.mp hInBall_z
      have hpθ_ball : p_θ ∈ Metric.ball (g y₁) ρ₀ := by
        rw [Metric.mem_ball]
        have hle2 : r_z ≤ ρ₀ - dist (V_tilde.starGeom v₀ w) (g y₁) := min_le_right _ _
        calc dist p_θ (g y₁)
            ≤ dist p_θ (V_tilde.starGeom v₀ w) + dist (V_tilde.starGeom v₀ w) (g y₁) :=
              dist_triangle _ _ _
          _ < ρ₀ := by linarith
      have hpθ_rel : p_θ ∈ relintGeom (tetFinset t_w) := by
        refine ⟨(1 - θ) • w + θ • baryOf (tetFinset t_w),
          hNudgeRelint ⟨v₀, hS₁_tw hv₀_S₁⟩ hw_simp hθ, ?_⟩
        change L_star ((1 - θ) • w + θ • baryOf (tetFinset t_w)) = _
        rw [map_add, map_smul, map_smul]; rfl
      have hpθ_Kimg : p_θ ∈ K_img :=
        Set.image_mono interior_subset (hAllΩ t_w ht_w hS₁_tw ⟨hpθ_rel, hpθ_ball⟩)
      refine ⟨p_θ, hpθ_Kimg, ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le hpθ_dist_w (min_le_left _ _)
    rw [hCompact_Kimg.isClosed.closure_eq] at hgw_closure
    rcases hgw_closure with ⟨x, hx_Kloc, hgx_eq⟩
    have hw_star : w ∈ V_tilde.closedStar v₀ := ⟨t_w, ht_w, hS₁_tw hv₀_S₁, hw_simp⟩
    have hBx_eq : B_til x = w :=
      (hValid_til.2.2.2.2.2.1 v₀).2 (hKloc_star x hx_Kloc).1 hw_star hgx_eq
    exact ⟨x, (hKloc_props x hx_Kloc).1, hBx_eq,
      lt_of_lt_of_le (hKloc_props x hx_Kloc).2.2 (min_le_left r r_c)⟩

  have hClause11 : ∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 → ∀ r : ℝ, 0 < r →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y' ∈ closedCube3 1,
        ‖y' - Θ y₁‖ < δ → y' ∈ D_til ∧ ‖Θ y' - y₁‖ < r := by
    let L_τ : (Fin V_tilde.n → ℝ) →ₗ[ℝ] (Fin V_tilde.n → ℝ) :=
      { toFun := pushBary τ_cov
        map_add' := fun z₁ z₂ => by
          ext j; simp only [pushBary, Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          ext j; simp only [pushBary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
    have hCont_f : ContinuousOn (fun y' : R3 => pushBary τ_cov (B_til y')) (closedCube3 1) :=
      L_τ.continuous_of_finiteDimensional.comp_continuousOn hCont_B
    intro y₁ hy₁ hy₁_z _ r hr
    obtain ⟨η, hη_pos, hSurj_η⟩ := hLocSurj y₁ (hSub_D hy₁) hy₁_z r hr
    have hΘy₁_cube : Θ y₁ ∈ closedCube3 1 := hSub_D (hMaps_Θ hy₁)
    obtain ⟨δ, hδ_pos, hδ_spec⟩ :=
      Metric.continuousOn_iff.mp hCont_f (Θ y₁) hΘy₁_cube η hη_pos
    have hf_Θy₁ : pushBary τ_cov (B_til (Θ y₁)) = B_til y₁ := by
      rw [hEq_Θ y₁ hy₁, hτ_invol]
    refine ⟨δ, hδ_pos, ?_⟩
    intro y' hy'_cube hy'_dist
    have hdist_f : dist (pushBary τ_cov (B_til y')) (B_til y₁) < η := by
      rw [← hf_Θy₁]
      exact hδ_spec y' hy'_cube (by rwa [dist_eq_norm])
    have hcoord_f : ∀ v : Fin V_tilde.n, |pushBary τ_cov (B_til y') v - B_til y₁ v| < η := by
      intro v
      have hle : ‖(pushBary τ_cov (B_til y') - B_til y₁) v‖ ≤
          ‖pushBary τ_cov (B_til y') - B_til y₁‖ :=
        norm_le_pi_norm (pushBary τ_cov (B_til y') - B_til y₁) v
      rw [Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle
      exact lt_of_le_of_lt hle hdist_f
    obtain ⟨x, hx_cube, hx_eq, hx_norm⟩ :=
      hSurj_η (pushBary τ_cov (B_til y')) (hMaps_τ (hMaps_B hy'_cube)) hcoord_f
    have hy'_D : y' ∈ D_til := (hMem_D y' hy'_cube).mpr ⟨x, hx_cube, hx_eq⟩
    have hΘy'_cube : Θ y' ∈ closedCube3 1 := hSub_D (hMaps_Θ hy'_D)
    have hΘy'_eq_x : Θ y' = x :=
      hInj_B hΘy'_cube hx_cube ((hEq_Θ y' hy'_D).trans hx_eq.symm)
    rw [hΘy'_eq_x]
    exact ⟨hy'_D, hx_norm⟩

  exact ⟨hMaps_p, hMaps_τ, hBaryId, hFiber2, hBdryRefl, hSimp_p,
    d₀, D_til, Θ, deckPieces,
    ⟨hd₀_pos, hd₀_lt, hComp_D, hSub_D, hDeckEq, hDeckPieces,
      hCont_Θ, hMaps_Θ, hInvSep_Θ, hLat_Θ, hClause11⟩,
    hMem_D, hEq_Θ⟩


theorem zh_double_cover_general_position_bicollar : ZHProperDiskBicollarProp →
    ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V V_tilde : ZHLoopMan3 N_base)
      (p_cov : Fin V_tilde.n → Fin V.n)
      (τ_cov : Fin V_tilde.n → Fin V_tilde.n),
      IsOpen O_B →
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsValidZHLoopMan3 M_carr M_bdry V_tilde →
      IsZHZMod2DoubleCover V V_tilde p_cov τ_cov →
      ZHProperEmbeddedDisk O_B M_bdry V_tilde →
      ∃ (F₀ : R3 → (Fin V.n → ℝ))
        (cirPairs₀ arcPairs₀ : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        ZHImmersedDiskBicollar O_B M_bdry V F₀ cirPairs₀ arcPairs₀ :=
by
  intro hBic N_base M_carr M_bdry O_B V V_tilde p_cov τ_cov
    hOpen hValid_V hValid_til hCov hEmb_til
  obtain ⟨cells_til, B_til, hCont_B, hInj_B, hMaps_B, hPart_B, hAff_B, hProp_B, hRim_B, hEss_B⟩ :=
    hBic N_base M_carr M_bdry O_B V_tilde hValid_til hOpen hEmb_til
  obtain ⟨hMaps_p, _, hBaryId, hFiber2, hBdryRefl, hSimp_p,
      d₀, D_til, Θ, deckPieces, hDeck, hMem_D, hEq_Θ⟩ :=
    zh_zmod2_cover_bary_and_deck_openness pa_open_image_and_sub_partition
      N_base M_carr M_bdry V V_tilde p_cov τ_cov cells_til B_til
      hValid_V hValid_til hCov hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B
  have hBase_p : ∀ z : Fin V_tilde.n → ℝ, V.baseMap (pushBary p_cov z) = V_tilde.baseMap z :=
    fun z => (hBaryId z).2.2
  obtain ⟨tris₀, Ψ, rawCirs, rawArcs, hPert⟩ :=
    equivariant_crossed_grid_general_position d₀ D_til Θ deckPieces cells_til.flatten hDeck
  obtain ⟨F₀, cells_F₀, hCont_F₀, hMaps_F₀, hPart_F₀, hAff_F₀, hProp_F₀, hRim_F₀, hEss_F₀,
      hLoc_F₀, hNoTriple_F₀, hSingEq_F₀, hCirInt_F₀⟩ :=
    zh_perturbed_prism_partition_and_rim_homotopy N_base M_carr M_bdry O_B V V_tilde
      p_cov τ_cov cells_til B_til d₀ D_til Θ deckPieces tris₀ Ψ rawCirs rawArcs
      hValid_til hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B hRim_B hEss_B
      hMaps_p hBase_p hFiber2 hBdryRefl hSimp_p hDeck hMem_D hEq_Θ hPert
  rcases hPert with ⟨_, _, _, _, _, _, _, hRawCirs, hRawArcs, hRawDisj, _, _⟩
  obtain ⟨cirPairs₀, arcPairs₀, hClause9⟩ :=
    zh_double_locus_star_partner_pairing N_base M_carr M_bdry V F₀ cells_F₀
      rawCirs rawArcs hValid_V hCont_F₀ hMaps_F₀ hPart_F₀ hAff_F₀ hProp_F₀
      hLoc_F₀ hNoTriple_F₀ hRawCirs hRawArcs hRawDisj hSingEq_F₀ hCirInt_F₀
  exact ⟨F₀, cirPairs₀, arcPairs₀,
    hCont_F₀, hMaps_F₀,
    ⟨cells_F₀, hPart_F₀, hAff_F₀⟩,
    hProp_F₀, hRim_F₀, hEss_F₀, hLoc_F₀, hNoTriple_F₀, hClause9⟩


theorem zh_bicollar_star_local_surjectivity : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base) (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ),
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsLocallyInjZHBicollar V F r_loc →
      ∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 →
      ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_loc →
      ∃ η_open : ℝ, 0 < η_open ∧
        ∀ w ∈ V.carrier, ‖w - F x₀‖ < η_open →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F x₁ = w :=
by
  classical
  intro N_base M_carr M_bdry V F r_loc hValid hBic x₀ hx₀ hx₀_z r₁ hr₁_pos hr₁_le
  rcases hValid with ⟨_hTets_ne, hNodup_map, hTetCard4, _hVertCov, _hNoSameOrient,
    hStarValid, _hFace12, hEdgeLk, hVertLk, _⟩
  rcases hBic with ⟨_hr_loc, hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hProp_F, hLocInj_F⟩

  
  
  
  let y₀ : Fin V.n → ℝ := F x₀
  have hy₀_carr : y₀ ∈ V.carrier := hMaps_F hx₀
  rcases hy₀_carr with ⟨t_init, _ht_init, hy₀_tinit⟩

  let S₀ : Finset (Fin V.n) := Finset.univ.filter (fun v => 0 < y₀ v)
  have hS₀_ne : S₀.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hzero : ∀ v : Fin V.n, y₀ v = 0 := by
      intro v
      have hnot : ¬ (0 < y₀ v) := by
        intro hp
        have hv : v ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩
        rw [hEmpty] at hv; exact Finset.notMem_empty v hv
      linarith [hy₀_tinit.1 v]
    have hsum1 := hy₀_tinit.2.1
    simp [hzero] at hsum1

  obtain ⟨v₀, hv₀_S₀⟩ := id hS₀_ne
  obtain ⟨hDet_v₀, hInj_v₀⟩ := hStarValid v₀
  have hy₀_S₀ : y₀ ∈ simplexCarrier V.n S₀ := by
    refine ⟨hy₀_tinit.1, hy₀_tinit.2.1, ?_⟩
    intro i hi
    have hnot : ¬ (0 < y₀ i) := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    linarith [hy₀_tinit.1 i]

  let μ₀ : ℝ := S₀.inf' hS₀_ne (fun v => y₀ v)
  have hμ₀_pos : 0 < μ₀ :=
    (Finset.lt_inf'_iff hS₀_ne).mpr (fun v hv => (Finset.mem_filter.mp hv).2)

  have hGuard : ∀ {w : Fin V.n → ℝ}, ‖w - y₀‖ < μ₀ / 2 →
      ∀ t ∈ V.tets, w ∈ simplexCarrier V.n (tetFinset t) →
      S₀ ⊆ tetFinset t ∧ w ∈ V.closedStar v₀ := by
    intro w hdist t ht hw_t
    have hSub : S₀ ⊆ tetFinset t := by
      intro v hv
      have hle_pi : |w v - y₀ v| ≤ ‖w - y₀‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (w - y₀) v
      have hy₀_ge : μ₀ ≤ y₀ v := Finset.inf'_le (fun u => y₀ u) hv
      have hw_pos : 0 < w v := by linarith [(abs_le.mp hle_pi).1]
      by_contra hv_not
      linarith [hw_t.2.2 v hv_not]
    exact ⟨hSub, ⟨t, ht, hSub hv₀_S₀, hw_t⟩⟩

  
  
  
  have hMapNodupInj : ∀ {α β : Type} (L : List α) (f : α → β),
      (L.map f).Nodup → ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
    intro α β L f
    induction L with
    | nil =>
      intro _ x hx
      cases hx
    | cons hd tl ih =>
      intro hnd x hx y hy hfeq
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hxtl <;>
        rcases List.mem_cons.mp hy with rfl | hytl
      · rfl
      · exact False.elim (hnd.1 (hfeq ▸ List.mem_map_of_mem hytl))
      · exact False.elim (hnd.1 (hfeq.symm ▸ List.mem_map_of_mem hxtl))
      · exact ih hnd.2 x hxtl y hytl hfeq

  have hTetEq : ∀ {t₁ t₂}, t₁ ∈ V.tets → t₂ ∈ V.tets →
      tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    fun ht₁ ht₂ h => hMapNodupInj V.tets tetFinset hNodup_map _ ht₁ _ ht₂ h

  have hCard3_le : ∀ a b c : Fin V.n, ({a, b, c} : Finset (Fin V.n)).card ≤ 3 := by
    intro a b c
    have h1 : ({a, b, c} : Finset (Fin V.n)).card ≤ ({b, c} : Finset (Fin V.n)).card + 1 :=
      Finset.card_insert_le a {b, c}
    have h2 : ({b, c} : Finset (Fin V.n)).card ≤ ({c} : Finset (Fin V.n)).card + 1 :=
      Finset.card_insert_le b {c}
    have h3 : ({c} : Finset (Fin V.n)).card = 1 := Finset.card_singleton c
    omega

  have hTetDistinct : ∀ t ∈ V.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hc4 : (tetFinset t).card = 4 := hTetCard4 t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hsub : tetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le t.2.1 t.2.2.1 t.2.2.2)
      omega
    · intro h
      have hsub : tetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le t.2.1 t.2.2.1 t.2.2.2)
      omega
    · intro h
      have hsub : tetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le t.2.1 t.2.2.1 t.2.2.2)
      omega
    · intro h
      have hsub : tetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro x hx
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le t.1 t.2.2.1 t.2.2.2)
      omega
    · intro h
      have hsub : tetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro x hx
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le t.1 t.2.2.1 t.2.2.2)
      omega
    · intro h
      have hsub : tetFinset t ⊆ {t.1, t.2.1, t.2.2.2} := by
        intro x hx
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le t.1 t.2.1 t.2.2.2)
      omega

  have hPosSuppSub : ∀ {s f : Finset (Fin V.n)} {w : Fin V.n → ℝ},
      w ∈ simplexCarrier V.n f → (∀ u ∈ s, 0 < w u) → s ⊆ f := by
    intro s f w hw hpos u hu
    by_contra hunf
    linarith [hpos u hu, hw.2.2 u hunf]

  have hNoBdry_4 : ∀ t ∈ V.tets, ∀ w ∈ simplexCarrier V.n (tetFinset t),
      (∀ u ∈ tetFinset t, 0 < w u) → w ∉ V.bdryCarrier := by
    rintro t ht w _ hpos ⟨f, ⟨hf_card, _⟩, hw_f⟩
    have hle : (tetFinset t).card ≤ f.card := Finset.card_le_card (hPosSuppSub hw_f hpos)
    rw [hTetCard4 t ht, hf_card] at hle
    omega

  have hNoBdry_3 : ∀ t_a ∈ V.tets, ∀ t_b ∈ V.tets, t_a ≠ t_b →
      (tetFinset t_a ∩ tetFinset t_b).card = 3 →
      ∀ w ∈ simplexCarrier V.n (tetFinset t_a ∩ tetFinset t_b),
      (∀ u ∈ tetFinset t_a ∩ tetFinset t_b, 0 < w u) → w ∉ V.bdryCarrier := by
    rintro t_a hta t_b htb hne hcard3 w _ hpos ⟨f', ⟨hf'_card, hf'_len⟩, hw_f'⟩
    have hsub : tetFinset t_a ∩ tetFinset t_b ⊆ f' := hPosSuppSub hw_f' hpos
    have hfeq : tetFinset t_a ∩ tetFinset t_b = f' :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← hfeq] at hf'_len
    let L := V.tets.filter (fun t => decide (tetFinset t_a ∩ tetFinset t_b ⊆ tetFinset t))
    have hL_len : L.length = 1 := hf'_len
    have hta_L : t_a ∈ L :=
      List.mem_filter.mpr ⟨hta, decide_eq_true Finset.inter_subset_left⟩
    have htb_L : t_b ∈ L :=
      List.mem_filter.mpr ⟨htb, decide_eq_true Finset.inter_subset_right⟩
    cases hL_eq : L with
    | nil => rw [hL_eq] at hL_len; simp at hL_len
    | cons t₀ tl =>
      cases tl with
      | nil =>
        rw [hL_eq] at hta_L htb_L
        simp only [List.mem_singleton] at hta_L htb_L
        exact hne (hta_L.trans htb_L.symm)
      | cons t₁ tl' =>
        rw [hL_eq] at hL_len; simp at hL_len

  let Adj : Finset (Fin V.n) →
      (Fin V.n × Fin V.n × Fin V.n × Fin V.n) →
      (Fin V.n × Fin V.n × Fin V.n × Fin V.n) → Prop :=
    fun S t_a t_b =>
      t_a ∈ V.tets ∧ t_b ∈ V.tets ∧ S ⊆ tetFinset t_a ∧ S ⊆ tetFinset t_b ∧
      t_a ≠ t_b ∧ (tetFinset t_a ∩ tetFinset t_b).card = 3

  have hAdjMono : ∀ {S₁ S₂ : Finset (Fin V.n)} {t₁ t₂},
      S₁ ⊆ S₂ → Relation.ReflTransGen (Adj S₂) t₁ t₂ →
      Relation.ReflTransGen (Adj S₁) t₁ t₂ := by
    intro S₁ S₂ t₁ t₂ hSub hWalk
    induction hWalk with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      exact ih.tail ⟨hab.1, hab.2.1, hSub.trans hab.2.2.1, hSub.trans hab.2.2.2.1,
        hab.2.2.2.2.1, hab.2.2.2.2.2⟩

  have hConn4 : ∀ (S : Finset (Fin V.n)), S.card = 4 →
      ∀ t₁ ∈ V.tets, S ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, S ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj S) t₁ t₂ := by
    intro S hcard t₁ ht₁ hs₁ t₂ ht₂ hs₂
    have heq₁ : S = tetFinset t₁ :=
      Finset.eq_of_subset_of_card_le hs₁ (by rw [hTetCard4 t₁ ht₁, hcard])
    have heq₂ : S = tetFinset t₂ :=
      Finset.eq_of_subset_of_card_le hs₂ (by rw [hTetCard4 t₂ ht₂, hcard])
    rw [hTetEq ht₁ ht₂ (heq₁.symm.trans heq₂)]

  have hConn3 : ∀ (S : Finset (Fin V.n)), S.card = 3 →
      ∀ t₁ ∈ V.tets, S ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, S ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj S) t₁ t₂ := by
    intro S hcard t₁ ht₁ hs₁ t₂ ht₂ hs₂
    by_cases hEq : t₁ = t₂
    · subst hEq; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨ht₁, ht₂, hs₁, hs₂, hEq, ?_⟩
      have hsub_int : S ⊆ tetFinset t₁ ∩ tetFinset t₂ := Finset.subset_inter hs₁ hs₂
      have hge3 : 3 ≤ (tetFinset t₁ ∩ tetFinset t₂).card := by
        rw [← hcard]; exact Finset.card_le_card hsub_int
      have hle4 : (tetFinset t₁ ∩ tetFinset t₂).card ≤ 4 := by
        rw [← hTetCard4 t₁ ht₁]; exact Finset.card_le_card Finset.inter_subset_left
      have hne4 : (tetFinset t₁ ∩ tetFinset t₂).card ≠ 4 := by
        intro hc4
        have hi₁ : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hTetCard4 t₁ ht₁, hc4])
        have hi₂ : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hTetCard4 t₂ ht₂, hc4])
        exact hEq (hTetEq ht₁ ht₂ (hi₁.symm.trans hi₂))
      omega

  have hConn2 : ∀ (e : Finset (Fin V.n)), e.card = 2 →
      ∀ t₁ ∈ V.tets, e ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, e ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj e) t₁ t₂ := by
    intro e hcard t₁ ht₁ he₁ t₂ ht₂ he₂
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hGraph : IsSimpleGraphConn lkVerts lkEdges :=
      (hEdgeLk e hcard ⟨he_ne, t₁, ht₁, he₁⟩).1
    have hPick : ∀ t ∈ V.tets, e ⊆ tetFinset t →
        ∃ u ∈ tetFinset t \ e, u ∈ lkVerts := by
      intro t ht het
      have hsd_card : (tetFinset t \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset het, hTetCard4 t ht, hcard]
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t \ e).card)
      refine ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ u, tetFinset t \ e, ?_, hu⟩⟩
      exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true het⟩, rfl⟩
    obtain ⟨u₁, hu₁_sd, hu₁_lk⟩ := hPick t₁ ht₁ he₁
    obtain ⟨u₂, hu₂_sd, hu₂_lk⟩ := hPick t₂ ht₂ he₂
    have hWalk := hGraph.2 u₁ hu₁_lk u₂ hu₂_lk
    have hStepInd : ∀ {w : Fin V.n},
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) u₁ w →
        ∀ t_w ∈ V.tets, e ⊆ tetFinset t_w → w ∈ tetFinset t_w \ e →
        Relation.ReflTransGen (Adj e) t₁ t_w := by
      intro w hRel
      induction hRel with
      | refl =>
        intro t_w htw hetw hu₁_tw
        have hu₁_not : u₁ ∉ e := (Finset.mem_sdiff.mp hu₁_sd).2
        have hc3 : (insert u₁ e).card = 3 := by
          rw [Finset.card_insert_of_notMem hu₁_not, hcard]
        exact hAdjMono (Finset.subset_insert u₁ e)
          (hConn3 (insert u₁ e) hc3
            t₁ ht₁ (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₁_sd).1, he₁⟩)
            t_w htw (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₁_tw).1, hetw⟩))
      | @tail b c _ hbc ih =>
        intro t_c htc hetc hc_tc
        rcases hbc with ⟨s, hs_lk, hb_s, hc_s⟩
        rcases List.mem_map.mp hs_lk with ⟨t_mid, ht_mid_filt, rfl⟩
        rcases List.mem_filter.mp ht_mid_filt with ⟨ht_mid, he_mid_dec⟩
        have he_mid : e ⊆ tetFinset t_mid := of_decide_eq_true he_mid_dec
        have hc_not : c ∉ e := (Finset.mem_sdiff.mp hc_s).2
        have hc3 : (insert c e).card = 3 := by
          rw [Finset.card_insert_of_notMem hc_not, hcard]
        exact Relation.ReflTransGen.trans
          (ih t_mid ht_mid he_mid hb_s)
          (hAdjMono (Finset.subset_insert c e)
            (hConn3 (insert c e) hc3
              t_mid ht_mid (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hc_s).1, he_mid⟩)
              t_c htc (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hc_tc).1, hetc⟩)))
    exact hStepInd hWalk t₂ ht₂ he₂ hu₂_sd

  have hConn1 : ∀ (S : Finset (Fin V.n)), S.card = 1 →
      ∀ t₁ ∈ V.tets, S ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, S ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj S) t₁ t₂ := by
    intro S hcard t₁ ht₁ hs₁ t₂ ht₂ hs₂
    obtain ⟨v₁, rfl⟩ := Finset.card_eq_one.mp hcard
    have hv₁ : v₁ ∈ tetFinset t₁ := hs₁ (Finset.mem_singleton_self v₁)
    have hv₂ : v₁ ∈ tetFinset t₂ := hs₂ (Finset.mem_singleton_self v₁)
    let lkTris := (V.tets.filter (fun t => decide (v₁ ∈ tetFinset t))).map
      (fun t => tetFinset t \ {v₁})
    let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
    have hGraph : IsSimpleGraphConn lkVerts lkTris := (hVertLk v₁).1
    have hPick : ∀ t ∈ V.tets, v₁ ∈ tetFinset t →
        ∃ u ∈ tetFinset t \ {v₁}, u ∈ lkVerts := by
      intro t ht hvt
      have hsub : ({v₁} : Finset (Fin V.n)) ⊆ tetFinset t :=
        Finset.singleton_subset_iff.mpr hvt
      have hsd_card : (tetFinset t \ {v₁}).card = 3 := by
        rw [Finset.card_sdiff_of_subset hsub, hTetCard4 t ht, Finset.card_singleton]
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t \ {v₁}).card)
      refine ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ u, tetFinset t \ {v₁}, ?_, hu⟩⟩
      exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩
    obtain ⟨u₁, hu₁_sd, hu₁_lk⟩ := hPick t₁ ht₁ hv₁
    obtain ⟨u₂, hu₂_sd, hu₂_lk⟩ := hPick t₂ ht₂ hv₂
    have hWalk := hGraph.2 u₁ hu₁_lk u₂ hu₂_lk
    have hStepInd : ∀ {w : Fin V.n},
        Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) u₁ w →
        ∀ t_w ∈ V.tets, v₁ ∈ tetFinset t_w → w ∈ tetFinset t_w \ {v₁} →
        Relation.ReflTransGen (Adj {v₁}) t₁ t_w := by
      intro w hRel
      induction hRel with
      | refl =>
        intro t_w htw hvtw hu₁_tw
        have hu₁_not : u₁ ∉ ({v₁} : Finset (Fin V.n)) := (Finset.mem_sdiff.mp hu₁_sd).2
        have hc2 : (insert u₁ ({v₁} : Finset (Fin V.n))).card = 2 := by
          rw [Finset.card_insert_of_notMem hu₁_not, Finset.card_singleton]
        exact hAdjMono (Finset.subset_insert u₁ {v₁})
          (hConn2 (insert u₁ {v₁}) hc2
            t₁ ht₁ (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₁_sd).1, hs₁⟩)
            t_w htw (Finset.insert_subset_iff.mpr
              ⟨(Finset.mem_sdiff.mp hu₁_tw).1, Finset.singleton_subset_iff.mpr hvtw⟩))
      | @tail b c _ hbc ih =>
        intro t_c htc hvtc hc_tc
        rcases hbc with ⟨f, hf_lk, hb_f, hc_f⟩
        rcases List.mem_map.mp hf_lk with ⟨t_mid, ht_mid_filt, rfl⟩
        rcases List.mem_filter.mp ht_mid_filt with ⟨ht_mid, hv_mid_dec⟩
        have hv_mid : v₁ ∈ tetFinset t_mid := of_decide_eq_true hv_mid_dec
        have hc_not : c ∉ ({v₁} : Finset (Fin V.n)) := (Finset.mem_sdiff.mp hc_f).2
        have hc2 : (insert c ({v₁} : Finset (Fin V.n))).card = 2 := by
          rw [Finset.card_insert_of_notMem hc_not, Finset.card_singleton]
        exact Relation.ReflTransGen.trans
          (ih t_mid ht_mid hv_mid hb_f)
          (hAdjMono (Finset.subset_insert c {v₁})
            (hConn2 (insert c {v₁}) hc2
              t_mid ht_mid (Finset.insert_subset_iff.mpr
                ⟨(Finset.mem_sdiff.mp hc_f).1, Finset.singleton_subset_iff.mpr hv_mid⟩)
              t_c htc (Finset.insert_subset_iff.mpr
                ⟨(Finset.mem_sdiff.mp hc_tc).1, Finset.singleton_subset_iff.mpr hvtc⟩)))
    exact hStepInd hWalk t₂ ht₂ hv₂ hu₂_sd

  have hStarConn : ∀ (S : Finset (Fin V.n)), S.Nonempty →
      ∀ t₁ ∈ V.tets, S ⊆ tetFinset t₁ →
      ∀ t₂ ∈ V.tets, S ⊆ tetFinset t₂ →
      Relation.ReflTransGen (Adj S) t₁ t₂ := by
    intro S hne t₁ ht₁ hs₁ t₂ ht₂ hs₂
    have hge1 : 1 ≤ S.card := Finset.one_le_card.mpr hne
    have hle4 : S.card ≤ 4 := by
      simpa [hTetCard4 t₁ ht₁] using Finset.card_le_card hs₁
    rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with
      hc1 | hc2 | hc3 | hc4
    · exact hConn1 S hc1 t₁ ht₁ hs₁ t₂ ht₂ hs₂
    · exact hConn2 S hc2 t₁ ht₁ hs₁ t₂ ht₂ hs₂
    · exact hConn3 S hc3 t₁ ht₁ hs₁ t₂ ht₂ hs₂
    · exact hConn4 S hc4 t₁ ht₁ hs₁ t₂ ht₂ hs₂

  
  
  
  let L_star : (Fin V.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := V.starGeom v₀
    map_add' := fun x y => by
      simp only [ZHLoopMan3.starGeom, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [ZHLoopMan3.starGeom, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hCont_star : Continuous (V.starGeom v₀) := L_star.continuous_of_finiteDimensional

  have hSumFour : ∀ {M_add : Type} [AddCommMonoid M_add]
      (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      t ∈ V.tets →
      ∀ (g : Fin V.n → M_add),
      (∀ i : Fin V.n, i ∉ tetFinset t → g i = 0) →
      ∑ i : Fin V.n, g i = g t.1 + g t.2.1 + g t.2.2.1 + g t.2.2.2 := by
    intro M_add _ t ht g hg0
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDistinct t ht
    rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t)) (fun i _ hi => hg0 i hi)]
    unfold tetFinset
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
    abel

  have hInnerCross : ∀ a b c : R3, inner ℝ (crossR3 a b) c = det3Vec c a b := by
    intro a b c
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hCramer_bary : ∀ (T : Tet3), 0 < tetDet T →
      ∀ b₀ b₁ b₂ b₃ : ℝ, b₀ + b₁ + b₂ + b₃ = 1 →
      let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
      tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ := by
    intro T hD b₀ b₁ b₂ b₃ hsum x
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    let v₁ := T.2.1 - T.1
    let v₂ := T.2.2.1 - T.1
    let v₃ := T.2.2.2 - T.1
    have hx_sub : x - T.1 = b₁ • v₁ + b₂ • v₂ + b₃ • v₃ := by
      dsimp only [x, v₁, v₂, v₃]
      have hb₀ : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
      rw [hb₀]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hb1 : tetBary1 T x = b₁ := by
      unfold tetBary1 tetNormal1
      change inner ℝ (crossR3 v₂ v₃) (x - T.1) / tetDet T = b₁
      rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hz2 : det3Vec v₂ v₂ v₃ = 0 := by unfold det3Vec; ring
      have hz3 : det3Vec v₃ v₂ v₃ = 0 := by unfold det3Vec; ring
      have hd1 : det3Vec v₁ v₂ v₃ = tetDet T := rfl
      rw [hz2, hz3, hd1]
      field_simp [hD_ne]
      ring
    have hb2 : tetBary2 T x = b₂ := by
      unfold tetBary2 tetNormal2
      change inner ℝ (crossR3 v₃ v₁) (x - T.1) / tetDet T = b₂
      rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hz1 : det3Vec v₁ v₃ v₁ = 0 := by unfold det3Vec; ring
      have hz3 : det3Vec v₃ v₃ v₁ = 0 := by unfold det3Vec; ring
      have hd2 : det3Vec v₂ v₃ v₁ = tetDet T := by unfold tetDet det3Vec; ring
      rw [hz1, hz3, hd2]
      field_simp [hD_ne]
      ring
    have hb3 : tetBary3 T x = b₃ := by
      unfold tetBary3 tetNormal3
      change inner ℝ (crossR3 v₁ v₂) (x - T.1) / tetDet T = b₃
      rw [hx_sub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hInnerCross, hInnerCross, hInnerCross]
      have hz1 : det3Vec v₁ v₁ v₂ = 0 := by unfold det3Vec; ring
      have hz2 : det3Vec v₂ v₁ v₂ = 0 := by unfold det3Vec; ring
      have hd3 : det3Vec v₃ v₁ v₂ = tetDet T := by unfold tetDet det3Vec; ring
      rw [hz1, hz2, hd3]
      field_simp [hD_ne]
      ring
    have hb0 : tetBary0 T x = b₀ := by
      unfold tetBary0
      rw [hb1, hb2, hb3]
      linarith
    exact ⟨hb0, hb1, hb2, hb3⟩

  have hCramer_rec : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
    intro T hD x
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    let v₁ := T.2.1 - T.1
    let v₂ := T.2.2.1 - T.1
    let v₃ := T.2.2.2 - T.1
    let u := x - T.1
    have hIdent : det3Vec u v₂ v₃ • v₁ + det3Vec u v₃ v₁ • v₂ + det3Vec u v₁ v₂ • v₃ =
        tetDet T • u := by
      ext i
      fin_cases i
      · change det3Vec u v₂ v₃ * v₁ 0 + det3Vec u v₃ v₁ * v₂ 0 + det3Vec u v₁ v₂ * v₃ 0 =
            det3Vec v₁ v₂ v₃ * u 0
        unfold det3Vec; ring
      · change det3Vec u v₂ v₃ * v₁ 1 + det3Vec u v₃ v₁ * v₂ 1 + det3Vec u v₁ v₂ * v₃ 1 =
            det3Vec v₁ v₂ v₃ * u 1
        unfold det3Vec; ring
      · change det3Vec u v₂ v₃ * v₁ 2 + det3Vec u v₃ v₁ * v₂ 2 + det3Vec u v₁ v₂ * v₃ 2 =
            det3Vec v₁ v₂ v₃ * u 2
        unfold det3Vec; ring
    have hLin : tetBary1 T x • v₁ + tetBary2 T x • v₂ + tetBary3 T x • v₃ = u := by
      unfold tetBary1 tetBary2 tetBary3 tetNormal1 tetNormal2 tetNormal3
      change (inner ℝ (crossR3 v₂ v₃) u / tetDet T) • v₁ +
             (inner ℝ (crossR3 v₃ v₁) u / tetDet T) • v₂ +
             (inner ℝ (crossR3 v₁ v₂) u / tetDet T) • v₃ = u
      rw [hInnerCross, hInnerCross, hInnerCross]
      ext i
      have hi := congrArg (fun z : R3 => z i) hIdent
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hD_ne]
      linarith
    calc tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
           tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2
        = T.1 + (tetBary1 T x • v₁ + tetBary2 T x • v₂ + tetBary3 T x • v₃) := by
          unfold tetBary0
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v₁, v₂, v₃]
          ring
      _ = T.1 + u := by rw [hLin]
      _ = x := add_sub_cancel T.1 x

  let Δ_open : (Fin V.n × Fin V.n × Fin V.n × Fin V.n) → Set R3 := fun t =>
    V.starGeom v₀ '' {w : Fin V.n → ℝ | w ∈ simplexCarrier V.n (tetFinset t) ∧
      ∀ u ∈ tetFinset t, 0 < w u}
  let Δ_closed : (Fin V.n × Fin V.n × Fin V.n × Fin V.n) → Set R3 := fun t =>
    V.starGeom v₀ '' (simplexCarrier V.n (tetFinset t))

  have hTetOpenConv : ∀ t ∈ V.tets, v₀ ∈ tetFinset t → IsOpen (Δ_open t) ∧ Convex ℝ (Δ_open t) := by
    intro t ht hv₀_t
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDistinct t ht
    let T : Tet3 := (V.starPos v₀ t.1, V.starPos v₀ t.2.1, V.starPos v₀ t.2.2.1, V.starPos v₀ t.2.2.2)
    have hD : 0 < tetDet T := hDet_v₀ t ht hv₀_t
    have hSetEq : Δ_open t =
        {x : R3 | 0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x} := by
      ext x
      constructor
      · rintro ⟨w, ⟨hw_carr, hw_pos⟩, rfl⟩
        have hw_sum : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
          rw [← hSumFour t ht w hw_carr.2.2, hw_carr.2.1]
        have hgeom_eq : V.starGeom v₀ w =
            w t.1 • T.1 + w t.2.1 • T.2.1 + w t.2.2.1 • T.2.2.1 + w t.2.2.2 • T.2.2.2 :=
          hSumFour t ht (fun i => w i • V.starPos v₀ i)
            (fun i hi => by rw [hw_carr.2.2 i hi, zero_smul])
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hCramer_bary T hD (w t.1) (w t.2.1) (w t.2.2.1) (w t.2.2.2) hw_sum
        rw [hgeom_eq]
        exact ⟨hb0.symm ▸ hw_pos t.1 (by simp [tetFinset]),
               hb1.symm ▸ hw_pos t.2.1 (by simp [tetFinset]),
               hb2.symm ▸ hw_pos t.2.2.1 (by simp [tetFinset]),
               hb3.symm ▸ hw_pos t.2.2.2 (by simp [tetFinset])⟩
      · rintro ⟨hb0, hb1, hb2, hb3⟩
        let w : Fin V.n → ℝ := fun i =>
          if i = t.1 then tetBary0 T x
          else if i = t.2.1 then tetBary1 T x
          else if i = t.2.2.1 then tetBary2 T x
          else if i = t.2.2.2 then tetBary3 T x
          else 0
        have hw0 : w t.1 = tetBary0 T x := by simp [w]
        have hw1 : w t.2.1 = tetBary1 T x := by simp [w, h01.symm]
        have hw2 : w t.2.2.1 = tetBary2 T x := by simp [w, h02.symm, h12.symm]
        have hw3 : w t.2.2.2 = tetBary3 T x := by simp [w, h03.symm, h13.symm, h23.symm]
        have hw_out : ∀ i : Fin V.n, i ∉ tetFinset t → w i = 0 := by
          intro i hi
          unfold tetFinset at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [w, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
        have hw_carr : w ∈ simplexCarrier V.n (tetFinset t) := by
          refine ⟨?_, ?_, hw_out⟩
          · intro i
            dsimp only [w]
            split_ifs <;> linarith
          · rw [hSumFour t ht w hw_out, hw0, hw1, hw2, hw3]
            unfold tetBary0
            ring
        have hw_pos : ∀ u ∈ tetFinset t, 0 < w u := by
          intro u hu
          unfold tetFinset at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · rwa [hw0]
          · rwa [hw1]
          · rwa [hw2]
          · rwa [hw3]
        refine ⟨w, ⟨hw_carr, hw_pos⟩, ?_⟩
        rw [show V.starGeom v₀ w =
              w t.1 • T.1 + w t.2.1 • T.2.1 + w t.2.2.1 • T.2.2.1 + w t.2.2.2 • T.2.2.2 from
            hSumFour t ht (fun i => w i • V.starPos v₀ i) (fun i hi => by rw [hw_out i hi, zero_smul]),
            hw0, hw1, hw2, hw3]
        exact hCramer_rec T hD x
    have hCont1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont0 : Continuous (tetBary0 T) :=
      (((continuous_const.sub hCont1).sub hCont2).sub hCont3)
    refine ⟨?_, ?_⟩
    · rw [hSetEq]
      exact (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter
          ((isOpen_lt continuous_const hCont2).inter (isOpen_lt continuous_const hCont3)))
    · have hConvDom : Convex ℝ {w : Fin V.n → ℝ | w ∈ simplexCarrier V.n (tetFinset t) ∧
          ∀ u ∈ tetFinset t, 0 < w u} := by
        rintro w₁ ⟨hw₁_c, hw₁_p⟩ w₂ ⟨hw₂_c, hw₂_p⟩ a b ha hb hab
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro i
          exact add_nonneg (mul_nonneg ha (hw₁_c.1 i)) (mul_nonneg hb (hw₂_c.1 i))
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hw₁_c.2.1, hw₂_c.2.1]
          linarith
        · intro i hi
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁_c.2.2 i hi, hw₂_c.2.2 i hi]
          ring
        · intro u hu
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rcases lt_or_eq_of_le ha with ha_pos | rfl
          · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hw₁_p u hu))
              (mul_nonneg hb (le_of_lt (hw₂_p u hu)))
          · have hb1 : b = 1 := by linarith
            rw [zero_mul, zero_add, hb1, one_mul]
            exact hw₂_p u hu
      exact hConvDom.linear_image L_star

  have hBaryPush : ∀ (s : Finset (Fin V.n)), s.Nonempty →
      ∀ w₀ ∈ simplexCarrier V.n s,
      ∀ U : Set R3, IsOpen U → V.starGeom v₀ w₀ ∈ U →
      ∃ w' ∈ simplexCarrier V.n s, (∀ u ∈ s, 0 < w' u) ∧ V.starGeom v₀ w' ∈ U := by
    intro s hs w₀ hw₀ U hOpenU hw₀U
    let b_s := simpBarycenter V.n s
    have hcard_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hbs_carr : b_s ∈ simplexCarrier V.n s := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [b_s, simpBarycenter]
        split_ifs
        · positivity
        · exact le_rfl
      · rw [← Finset.sum_subset (Finset.subset_univ s)
          (fun i _ hi => by simp [b_s, simpBarycenter, hi])]
        have hcongr : ∑ i ∈ s, b_s i = ∑ _i ∈ s, (1 : ℝ) / (s.card : ℝ) :=
          Finset.sum_congr rfl (fun i hi => by simp [b_s, simpBarycenter, hi])
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
      · intro i hi
        simp [b_s, simpBarycenter, hi]
    have hbs_pos : ∀ u ∈ s, 0 < b_s u := by
      intro u hu
      simp only [b_s, simpBarycenter, hu, ↓reduceIte]
      positivity
    obtain ⟨ε, hε_pos, hBallU⟩ := Metric.isOpen_iff.mp hOpenU (V.starGeom v₀ w₀) hw₀U
    let D_bs : ℝ := ‖V.starGeom v₀ b_s - V.starGeom v₀ w₀‖ + 1
    have hDbs_pos : 0 < D_bs := by dsimp [D_bs]; linarith [norm_nonneg (V.starGeom v₀ b_s - V.starGeom v₀ w₀)]
    let μ : ℝ := min (1 / 2) (ε / (2 * D_bs))
    have hμ_pos : 0 < μ := lt_min (by norm_num) (div_pos hε_pos (by linarith))
    have hμ_le1 : μ ≤ 1 / 2 := min_le_left _ _
    have hμ_le2 : μ ≤ ε / (2 * D_bs) := min_le_right _ _
    have h1μ_nonneg : 0 ≤ 1 - μ := by linarith
    let w' : Fin V.n → ℝ := (1 - μ) • w₀ + μ • b_s
    refine ⟨w', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg h1μ_nonneg (hw₀.1 i)) (mul_nonneg (le_of_lt hμ_pos) (hbs_carr.1 i))
    · simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₀.2.1, hbs_carr.2.1]
      ring
    · intro i hi
      simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₀.2.2 i hi, hbs_carr.2.2 i hi]
      ring
    · intro u hu
      simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1μ_nonneg (hw₀.1 u))
        (mul_pos hμ_pos (hbs_pos u hu))
    · refine hBallU ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hgeom_sub : V.starGeom v₀ w' - V.starGeom v₀ w₀ = μ • (V.starGeom v₀ b_s - V.starGeom v₀ w₀) := by
        change L_star ((1 - μ) • w₀ + μ • b_s) - L_star w₀ = μ • (L_star b_s - L_star w₀)
        rw [map_add, map_smul, map_smul]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hgeom_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hμ_pos)]
      have hmul_le : μ * (2 * D_bs) ≤ ε := (le_div_iff₀ (by linarith)).mp hμ_le2
      have hnorm_lt : ‖V.starGeom v₀ b_s - V.starGeom v₀ w₀‖ < D_bs := by dsimp [D_bs]; linarith
      nlinarith [norm_nonneg (V.starGeom v₀ b_s - V.starGeom v₀ w₀)]

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i; nlinarith [hx i, abs_nonneg (x i)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]

  have hLocalBox : ∀ (r₂ : ℝ), 0 < r₂ → r₂ ≤ (1 - |x₀ 2|) / 2 →
      let X_loc : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ ∀ i : Fin 3, |x i - x₀ i| ≤ r₂}
      let B_rad : Set R3 := {x : R3 | x ∈ X_loc ∧ ∃ i : Fin 3, |x i - x₀ i| = r₂}
      x₀ ∈ X_loc ∧
      (∀ x ∈ X_loc, ‖x - x₀‖ ≤ 2 * r₂) ∧
      IsCompact X_loc ∧
      (∃ cells_loc : List PolyCell3, IsPolyCellPartition X_loc cells_loc) ∧
      IsCompact B_rad ∧
      B_rad.Nonempty ∧
      x₀ ∉ B_rad ∧
      (∀ x ∈ X_loc, x ∉ B_rad → max (|x 0|) (|x 1|) ≠ 1 → x ∈ interior X_loc) ∧
      (∀ U : Set R3, IsOpen U → x₀ ∈ U → (U ∩ interior X_loc).Nonempty) := by
    intro r₂ hr₂_pos hr₂_z X_loc B_rad
    let a : R3 := BraidClosure.mkR3 (max (-1) (x₀ 0 - r₂)) (max (-1) (x₀ 1 - r₂)) (max (-1) (x₀ 2 - r₂))
    let b : R3 := BraidClosure.mkR3 (min 1 (x₀ 0 + r₂)) (min 1 (x₀ 1 + r₂)) (min 1 (x₀ 2 + r₂))
    have ha_i : ∀ i : Fin 3, a i = max (-1) (x₀ i - r₂) := by
      intro i; fin_cases i <;> rfl
    have hb_i : ∀ i : Fin 3, b i = min 1 (x₀ i + r₂) := by
      intro i; fin_cases i <;> rfl
    have hab_lt : ∀ i : Fin 3, a i < b i := by
      intro i
      rw [ha_i i, hb_i i]
      rcases abs_le.mp (hx₀ i) with ⟨hlo, hhi⟩
      exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
    have hz_lo : -1 < x₀ 2 - r₂ := by
      linarith [(abs_lt.mp hx₀_z).1, neg_le_abs (x₀ 2)]
    have hz_hi : x₀ 2 + r₂ < 1 := by
      linarith [(abs_lt.mp hx₀_z).2, le_abs_self (x₀ 2)]
    have hXloc_box : X_loc = closedBox3 a b := by
      ext x
      simp only [X_loc, closedCube3, closedBox3, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hc, hr⟩ i
        rw [ha_i i, hb_i i]
        rcases abs_le.mp (hc i) with ⟨hc_lo, hc_hi⟩
        rcases abs_le.mp (hr i) with ⟨hr_lo, hr_hi⟩
        exact ⟨max_le_iff.mpr ⟨hc_lo, by linarith⟩, le_min_iff.mpr ⟨hc_hi, by linarith⟩⟩
      · intro h
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have hi := h i; rw [ha_i i, hb_i i] at hi
          exact abs_le.mpr ⟨le_trans (le_max_left _ _) hi.1, le_trans hi.2 (min_le_left _ _)⟩
        · have hi := h i; rw [ha_i i, hb_i i] at hi
          have h1 : x₀ i - r₂ ≤ x i := le_trans (le_max_right _ _) hi.1
          have h2 : x i ≤ x₀ i + r₂ := le_trans hi.2 (min_le_right _ _)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hPoly_box : polyCellSet (boxPolyCell a b) = closedBox3 a b := by
      ext x
      simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3, closedBox3]
      constructor
      · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
        fin_cases i
        · change a 0 ≤ x 0 ∧ x 0 ≤ b 0; exact ⟨by linarith, by linarith⟩
        · change a 1 ≤ x 1 ∧ x 1 ≤ b 1; exact ⟨by linarith, by linarith⟩
        · change a 2 ≤ x 2 ∧ x 2 ≤ b 2; exact ⟨by linarith, by linarith⟩
      · intro h
        have h0 := h 0; have h1 := h 1; have h2 := h 2
        exact ⟨h0.2, by linarith [h0.1], h1.2, by linarith [h1.1], h2.2, by linarith [h2.1]⟩
    have hOpenBox_open : IsOpen (openBox3 a b) := by
      have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
        ext x; simp [openBox3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hCont_coord i)).inter
          (isOpen_lt (hCont_coord i) continuous_const)
    have hOpen_sub_int : openBox3 a b ⊆ interior X_loc := by
      refine interior_maximal ?_ hOpenBox_open
      rw [hXloc_box]
      exact fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    let c_box : R3 := (1 / 2 : ℝ) • (a + b)
    have hc_open : c_box ∈ openBox3 a b := by
      intro i
      have hlt := hab_lt i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
    have hx₀_mem : x₀ ∈ X_loc :=
      ⟨hx₀, fun i => by rw [sub_self, abs_zero]; exact le_of_lt hr₂_pos⟩
    have hClosed_Xloc : IsClosed X_loc := by
      rw [hXloc_box]
      have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
        ext x; simp [closedBox3]
      rw [hEq]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (hCont_coord i)).inter
          (isClosed_le (hCont_coord i) continuous_const)
    have hComp_Xloc : IsCompact X_loc :=
      IsCompact.of_isClosed_subset hCompCube1 hClosed_Xloc (fun _ hx => hx.1)
    have hClosed_Brad : IsClosed B_rad := by
      have hEq : B_rad = X_loc ∩ ⋃ i : Fin 3, {x : R3 | |x i - x₀ i| = r₂} := by
        ext x; simp [B_rad]
      rw [hEq]
      exact hClosed_Xloc.inter (isClosed_iUnion_of_finite fun i =>
        isClosed_eq ((hCont_coord i).sub continuous_const).abs continuous_const)
    refine ⟨hx₀_mem, ?_, hComp_Xloc, ⟨[boxPolyCell a b], ?_⟩,
      IsCompact.of_isClosed_subset hComp_Xloc hClosed_Brad (fun _ hx => hx.1),
      ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hsq : ∀ i : Fin 3, |x i - x₀ i| ^ 2 ≤ r₂ ^ 2 := by
        intro i; nlinarith [hx.2 i, abs_nonneg (x i - x₀ i)]
      have hnorm_sq : ‖x - x₀‖ ^ 2 = ∑ i : Fin 3, ‖(x - x₀).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x - x₀)
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖(x - x₀).ofLp 0‖ ^ 2 = |x 0 - x₀ 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖(x - x₀).ofLp 1‖ ^ 2 = |x 1 - x₀ 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖(x - x₀).ofLp 2‖ ^ 2 = |x 2 - x₀ 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg (x - x₀)]
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH
        subst hH
        rw [hPoly_box, ← hXloc_box]
        exact ⟨c_box, hOpen_sub_int hc_open⟩
      · intro i j hij
        exfalso
        exact hij (Fin.ext (by have hi := i.isLt; have hj := j.isLt; dsimp at hi hj; omega))
      · ext x
        simp [hPoly_box, hXloc_box]
    · let x_rad : R3 := BraidClosure.mkR3 (x₀ 0) (x₀ 1) (x₀ 2 + r₂)
      refine ⟨x_rad, ⟨?_, ?_⟩, ⟨2, ?_⟩⟩
      · intro i
        fin_cases i
        · exact hx₀ 0
        · exact hx₀ 1
        · change |x₀ 2 + r₂| ≤ 1
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro i
        fin_cases i
        · change |x₀ 0 - x₀ 0| ≤ r₂; rw [sub_self, abs_zero]; exact le_of_lt hr₂_pos
        · change |x₀ 1 - x₀ 1| ≤ r₂; rw [sub_self, abs_zero]; exact le_of_lt hr₂_pos
        · change |x₀ 2 + r₂ - x₀ 2| ≤ r₂; rw [add_sub_cancel_left, abs_of_pos hr₂_pos]
      · change |x₀ 2 + r₂ - x₀ 2| = r₂
        rw [add_sub_cancel_left, abs_of_pos hr₂_pos]
    · rintro ⟨_, i, hi⟩
      rw [sub_self, abs_zero] at hi
      linarith
    · intro x hx hnotB hmax_ne
      have hlt_r : ∀ j : Fin 3, |x j - x₀ j| < r₂ :=
        fun j => lt_of_le_of_ne (hx.2 j) (fun heq => hnotB ⟨hx, j, heq⟩)
      have hmax_lt : max (|x 0|) (|x 1|) < 1 :=
        lt_of_le_of_ne (max_le (hx.1 0) (hx.1 1)) hmax_ne
      have hx_lt1 : ∀ j : Fin 3, |x j| < 1 := by
        intro j
        fin_cases j
        · exact lt_of_le_of_lt (le_max_left _ _) hmax_lt
        · exact lt_of_le_of_lt (le_max_right _ _) hmax_lt
        · change |x 2| < 1
          rcases abs_lt.mp (hlt_r 2) with ⟨hr2_lo, hr2_hi⟩
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      refine hOpen_sub_int (fun i => ?_)
      rw [ha_i i, hb_i i]
      rcases abs_lt.mp (hlt_r i) with ⟨hr_lo, hr_hi⟩
      rcases abs_lt.mp (hx_lt1 i) with ⟨hc_lo, hc_hi⟩
      exact ⟨max_lt hc_lo (by linarith), lt_min hc_hi (by linarith)⟩
    · intro U hOpenU hx₀U
      obtain ⟨ε, hε_pos, hBallU⟩ := Metric.isOpen_iff.mp hOpenU x₀ hx₀U
      let D_c : ℝ := ‖c_box - x₀‖ + 1
      have hDc_pos : 0 < D_c := by dsimp [D_c]; linarith [norm_nonneg (c_box - x₀)]
      let θ : ℝ := min (1 / 2) (ε / (2 * D_c))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε_pos (by linarith))
      have hθ_le1 : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le2 : θ ≤ ε / (2 * D_c) := min_le_right _ _
      let x_θ : R3 := (1 - θ) • x₀ + θ • c_box
      refine ⟨x_θ, hBallU ?_, hOpen_sub_int (fun i => ?_)⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x_θ - x₀ = θ • (c_box - x₀) := by
          dsimp only [x_θ]
          ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        have hmul_le : θ * (2 * D_c) ≤ ε := (le_div_iff₀ (by linarith)).mp hθ_le2
        nlinarith [norm_nonneg (c_box - x₀), show ‖c_box - x₀‖ < D_c by dsimp [D_c]; linarith]
      · have hx₀_box : a i ≤ x₀ i ∧ x₀ i ≤ b i := by
          have hmem := hx₀_mem; rw [hXloc_box] at hmem; exact hmem i
        have hc_i := hc_open i
        change a i < (1 - θ) * x₀ i + θ * c_box i ∧ (1 - θ) * x₀ i + θ * c_box i < b i
        exact ⟨by nlinarith, by nlinarith⟩

  
  
  
  let G : R3 → R3 := fun x => V.starGeom v₀ (F x)
  have hPA_G_cube : IsPiecewiseAffineMapOn (closedCube3 1) G := by
    refine ⟨hCont_star.comp_continuousOn hCont_F, cells_F, hPart_F, ?_⟩
    intro H hH
    obtain ⟨⟨A_H, hEq_H⟩, _⟩ := hAff_F H hH
    refine ⟨L_star.toAffineMap.comp A_H, ?_⟩
    intro x hx
    change V.starGeom v₀ (F x) = V.starGeom v₀ (A_H x)
    rw [hEq_H hx]

  obtain ⟨δ_F, hδ_F_pos, hCont_F_x₀⟩ :=
    Metric.continuousOn_iff.mp hCont_F x₀ hx₀ (μ₀ / 2) (by linarith)

  let r₂ : ℝ := min (min (r₁ / 6) (δ_F / 4)) ((1 - |x₀ 2|) / 2)
  have hr₂_pos : 0 < r₂ :=
    lt_min (lt_min (by linarith) (by linarith)) (by linarith [(abs_lt.mp hx₀_z).2])
  have hr₂_le_r1 : r₂ ≤ r₁ / 6 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr₂_le_δF : r₂ ≤ δ_F / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr₂_le_z : r₂ ≤ (1 - |x₀ 2|) / 2 := min_le_right _ _

  let X_loc : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ ∀ i : Fin 3, |x i - x₀ i| ≤ r₂}
  let B_rad : Set R3 := {x : R3 | x ∈ X_loc ∧ ∃ i : Fin 3, |x i - x₀ i| = r₂}
  obtain ⟨hx₀_Xloc, hNorm_Xloc, hComp_Xloc, ⟨cells_loc, hPart_Xloc⟩,
      hComp_Brad, hNe_Brad, hx₀_not_Brad, hInt_crit, hDense_x₀⟩ :=
    hLocalBox r₂ hr₂_pos hr₂_le_z

  have hFx_close : ∀ x ∈ X_loc, ‖F x - y₀‖ < μ₀ / 2 := by
    intro x hx
    have hdist_lt : dist x x₀ < δ_F := by
      rw [dist_eq_norm]
      linarith [hNorm_Xloc x hx]
    simpa only [dist_eq_norm] using hCont_F_x₀ x hx.1 hdist_lt

  have hFx_star : ∀ x ∈ X_loc, F x ∈ V.closedStar v₀ := by
    intro x hx
    rcases hMaps_F hx.1 with ⟨t, ht, hFx_t⟩
    exact (hGuard (hFx_close x hx) t ht hFx_t).2

  have hInj_G : Set.InjOn G X_loc := by
    intro x₁ hx₁ x₂ hx₂ hGeq
    have hFeq : F x₁ = F x₂ := hInj_v₀ (hFx_star x₁ hx₁) (hFx_star x₂ hx₂) hGeq
    have hdist_lt : ‖x₁ - x₂‖ < r_loc := by
      have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - x₀‖ + ‖x₂ - x₀‖ := by
        calc ‖x₁ - x₂‖ = ‖(x₁ - x₀) - (x₂ - x₀)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ ‖x₁ - x₀‖ + ‖x₂ - x₀‖ := norm_sub_le _ _
      linarith [hNorm_Xloc x₁ hx₁, hNorm_Xloc x₂ hx₂]
    exact hLocInj_F x₁ hx₁.1 x₂ hx₂.1 hdist_lt hFeq

  have hPA_G_loc : IsPiecewiseAffineMapOn X_loc G :=
    pa_open_image_and_sub_partition.2.2.1 (closedCube3 1) X_loc cells_loc G
      hPA_G_cube (fun _ hx => hx.1) hPart_Xloc
  have hOpen_Gint : IsOpen (G '' interior X_loc) :=
    (pa_open_image_and_sub_partition.1 X_loc G hComp_Xloc hPA_G_loc hInj_G).1
  have hClosed_Gimg : IsClosed (G '' X_loc) :=
    (hComp_Xloc.image_of_continuousOn hPA_G_loc.1).isClosed

  have hCont_grad : ContinuousOn (fun x : R3 => ‖G x - G x₀‖) B_rad :=
    ((hPA_G_loc.1.mono (fun _ hx => hx.1)).sub continuousOn_const).norm
  obtain ⟨x_min, hx_min_B, hMin_rad⟩ := hComp_Brad.exists_isMinOn hNe_Brad hCont_grad
  let m₀ : ℝ := ‖G x_min - G x₀‖
  have hm₀_pos : 0 < m₀ := by
    have hne : x_min ≠ x₀ := fun h => hx₀_not_Brad (h ▸ hx_min_B)
    exact norm_sub_pos_iff.mpr (fun hG => hne (hInj_G hx_min_B.1 hx₀_Xloc hG))
  have hm₀_le : ∀ x ∈ B_rad, m₀ ≤ ‖G x - G x₀‖ := isMinOn_iff.mp hMin_rad

  let B₀ : Set R3 := Metric.ball (G x₀) m₀
  have hLiftToInt : ∀ x ∈ X_loc, G x ∈ B₀ → F x ∉ V.bdryCarrier → x ∈ interior X_loc := by
    intro x hx hGx_B₀ hFx_nbdry
    have hlt_m₀ : ‖G x - G x₀‖ < m₀ := by
      simpa only [B₀, Metric.mem_ball, dist_eq_norm] using hGx_B₀
    have hnot_B : x ∉ B_rad := fun hxB => not_lt_of_ge (hm₀_le x hxB) hlt_m₀
    have hmax_ne : max (|x 0|) (|x 1|) ≠ 1 := fun hm1 => hFx_nbdry ((hProp_F x hx.1).mpr hm1)
    exact hInt_crit x hx hnot_B hmax_ne

  have hTetCover : ∀ t ∈ V.tets, S₀ ⊆ tetFinset t →
      ((Δ_open t ∩ B₀) ∩ (G '' interior X_loc)).Nonempty →
      Δ_closed t ∩ B₀ ⊆ G '' X_loc := by
    intro t ht hS₀_t hHit
    let U_t : Set R3 := Δ_open t ∩ B₀
    have hPreconn_Ut : IsPreconnected U_t :=
      ((hTetOpenConv t ht (hS₀_t hv₀_S₀)).2.inter (convex_ball (G x₀) m₀)).isPreconnected
    let O₁ : Set R3 := G '' interior X_loc
    let O₂ : Set R3 := (G '' X_loc)ᶜ
    have hDisj_O : Disjoint O₁ O₂ :=
      Set.disjoint_left.mpr (fun _ hy₁ hy₂ => hy₂ (Set.image_mono interior_subset hy₁))
    have hSub_Ut : U_t ⊆ O₁ ∪ O₂ := by
      intro y hy
      by_cases hy_img : y ∈ G '' X_loc
      · left
        rcases hy_img with ⟨x, hx_loc, hGx⟩
        rcases hy.1 with ⟨w_int, ⟨hw_carr, hw_pos⟩, hw_geom⟩
        have hw_star : w_int ∈ V.closedStar v₀ := ⟨t, ht, hS₀_t hv₀_S₀, hw_carr⟩
        have hFx_eq : F x = w_int :=
          hInj_v₀ (hFx_star x hx_loc) hw_star (hGx.trans hw_geom.symm)
        have hFx_nbdry : F x ∉ V.bdryCarrier :=
          hFx_eq ▸ hNoBdry_4 t ht w_int hw_carr hw_pos
        exact ⟨x, hLiftToInt x hx_loc (hGx.symm ▸ hy.2) hFx_nbdry, hGx⟩
      · exact Or.inr hy_img
    have hOpenSub : U_t ⊆ G '' X_loc :=
      (hPreconn_Ut.subset_left_of_subset_union hOpen_Gint hClosed_Gimg.isOpen_compl
        hDisj_O hSub_Ut hHit).trans (Set.image_mono interior_subset)
    rintro y ⟨⟨w₀, hw₀_carr, rfl⟩, hy_B₀⟩
    rw [← hClosed_Gimg.closure_eq, mem_closure_iff]
    intro W hOpenW hyW
    obtain ⟨w', hw'_carr, hw'_pos, hw'_WB⟩ :=
      hBaryPush (tetFinset t) ⟨v₀, hS₀_t hv₀_S₀⟩ w₀ hw₀_carr (W ∩ B₀)
        (hOpenW.inter Metric.isOpen_ball) ⟨hyW, hy_B₀⟩
    exact ⟨V.starGeom v₀ w', hw'_WB.1, hOpenSub ⟨⟨w', ⟨hw'_carr, hw'_pos⟩, rfl⟩, hw'_WB.2⟩⟩

  obtain ⟨δ_G, hδ_G_pos, hCont_G_x₀⟩ :=
    Metric.continuousOn_iff.mp hPA_G_loc.1 x₀ hx₀_Xloc m₀ hm₀_pos
  obtain ⟨x_in, hx_in_ball, hx_in_int⟩ :=
    hDense_x₀ (Metric.ball x₀ δ_G) Metric.isOpen_ball (Metric.mem_ball_self hδ_G_pos)
  have hx_in_loc : x_in ∈ X_loc := interior_subset hx_in_int
  have hGx_in_B₀ : G x_in ∈ B₀ := hCont_G_x₀ x_in hx_in_loc hx_in_ball
  rcases hMaps_F hx_in_loc.1 with ⟨t₀, ht₀, hFx_in_t₀⟩
  have hS₀_t₀ : S₀ ⊆ tetFinset t₀ := (hGuard (hFx_close x_in hx_in_loc) t₀ ht₀ hFx_in_t₀).1
  obtain ⟨w_init, hw_init_carr, hw_init_pos, hw_init_mem⟩ :=
    hBaryPush (tetFinset t₀) ⟨v₀, hS₀_t₀ hv₀_S₀⟩ (F x_in) hFx_in_t₀
      (B₀ ∩ (G '' interior X_loc)) (Metric.isOpen_ball.inter hOpen_Gint)
      ⟨hGx_in_B₀, Set.mem_image_of_mem G hx_in_int⟩
  have hCover_t₀ : Δ_closed t₀ ∩ B₀ ⊆ G '' X_loc :=
    hTetCover t₀ ht₀ hS₀_t₀
      ⟨V.starGeom v₀ w_init, ⟨⟨w_init, ⟨hw_init_carr, hw_init_pos⟩, rfl⟩, hw_init_mem.1⟩, hw_init_mem.2⟩

  have hFaceStep : ∀ {t_a t_b}, Adj S₀ t_a t_b →
      Δ_closed t_a ∩ B₀ ⊆ G '' X_loc → Δ_closed t_b ∩ B₀ ⊆ G '' X_loc := by
    rintro t_a t_b ⟨hta, htb, hSa, hSb, hne_ab, hcard_f⟩ hCov_a
    let f := tetFinset t_a ∩ tetFinset t_b
    have hS₀_f : S₀ ⊆ f := Finset.subset_inter hSa hSb
    have hy₀_f : y₀ ∈ simplexCarrier V.n f :=
      ⟨hy₀_S₀.1, hy₀_S₀.2.1, fun i hi => hy₀_S₀.2.2 i (fun hS => hi (hS₀_f hS))⟩
    obtain ⟨w_f, hw_f_carr, hw_f_pos, hw_f_B₀⟩ :=
      hBaryPush f ⟨v₀, hS₀_f hv₀_S₀⟩ y₀ hy₀_f B₀
        Metric.isOpen_ball (Metric.mem_ball_self hm₀_pos)
    have hwf_ta : w_f ∈ simplexCarrier V.n (tetFinset t_a) :=
      ⟨hw_f_carr.1, hw_f_carr.2.1,
        fun i hi => hw_f_carr.2.2 i (fun hf => hi (Finset.inter_subset_left hf))⟩
    have hwf_tb : w_f ∈ simplexCarrier V.n (tetFinset t_b) :=
      ⟨hw_f_carr.1, hw_f_carr.2.1,
        fun i hi => hw_f_carr.2.2 i (fun hf => hi (Finset.inter_subset_right hf))⟩
    obtain ⟨x_f, hx_f_loc, hGx_f⟩ := hCov_a ⟨⟨w_f, hwf_ta, rfl⟩, hw_f_B₀⟩
    have hwf_star : w_f ∈ V.closedStar v₀ := ⟨t_a, hta, hSa hv₀_S₀, hwf_ta⟩
    have hFxf_eq : F x_f = w_f :=
      hInj_v₀ (hFx_star x_f hx_f_loc) hwf_star hGx_f
    have hFxf_nbdry : F x_f ∉ V.bdryCarrier :=
      hFxf_eq ▸ hNoBdry_3 t_a hta t_b htb hne_ab hcard_f w_f hw_f_carr hw_f_pos
    have hx_f_int : x_f ∈ interior X_loc :=
      hLiftToInt x_f hx_f_loc (hGx_f.symm ▸ hw_f_B₀) hFxf_nbdry
    obtain ⟨w_b, hw_b_carr, hw_b_pos, hw_b_mem⟩ :=
      hBaryPush (tetFinset t_b) ⟨v₀, hSb hv₀_S₀⟩ w_f hwf_tb
        (B₀ ∩ (G '' interior X_loc)) (Metric.isOpen_ball.inter hOpen_Gint)
        ⟨hw_f_B₀, hGx_f ▸ Set.mem_image_of_mem G hx_f_int⟩
    exact hTetCover t_b htb hSb
      ⟨V.starGeom v₀ w_b, ⟨⟨w_b, ⟨hw_b_carr, hw_b_pos⟩, rfl⟩, hw_b_mem.1⟩, hw_b_mem.2⟩

  have hCoverAll : ∀ t ∈ V.tets, S₀ ⊆ tetFinset t → Δ_closed t ∩ B₀ ⊆ G '' X_loc := by
    intro t ht hS₀_t
    have hWalk := hStarConn S₀ ⟨v₀, hv₀_S₀⟩ t₀ ht₀ hS₀_t₀ t ht hS₀_t
    clear ht hS₀_t
    induction hWalk with
    | refl => exact hCover_t₀
    | tail _ hab ih => exact hFaceStep hab ih

  obtain ⟨δ_star, hδ_star_pos, hCont_star_y₀⟩ :=
    Metric.continuousAt_iff.mp hCont_star.continuousAt m₀ hm₀_pos

  refine ⟨min (μ₀ / 2) δ_star, lt_min (by linarith) hδ_star_pos, ?_⟩
  intro w hw_carr hw_dist
  have hw_lt_μ : ‖w - y₀‖ < μ₀ / 2 := lt_of_lt_of_le hw_dist (min_le_left _ _)
  have hw_lt_δ : dist w y₀ < δ_star := by
    rw [dist_eq_norm]
    exact lt_of_lt_of_le hw_dist (min_le_right _ _)
  rcases hw_carr with ⟨t, ht, hw_t⟩
  obtain ⟨hS₀_t, hw_star⟩ := hGuard hw_lt_μ t ht hw_t
  have hstar_B₀ : V.starGeom v₀ w ∈ B₀ := hCont_star_y₀ hw_lt_δ
  obtain ⟨x₁, hx₁_loc, hGx₁⟩ := hCoverAll t ht hS₀_t ⟨⟨w, hw_t, rfl⟩, hstar_B₀⟩
  refine ⟨x₁, hx₁_loc.1, ?_, hInj_v₀ (hFx_star x₁ hx₁_loc) hw_star hGx₁⟩
  linarith [hNorm_Xloc x₁ hx₁_loc]

