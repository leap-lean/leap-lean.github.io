import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part33

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem locally_flat_pl_disk_to_checkerboard_movie (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hPL : IsLocallyFlatPLSliceDisk D R X) :
    ∃ (L₀ L_end : CheckerboardLink),
      L₀.crossings = D ∧
      L₀.numFree = 0 ∧
      L₀.numSecondComps = 0 ∧
      L_end.crossings = [] ∧
      L_end.numFree = 1 ∧
      L_end.numSecondComps = 0 ∧
      IsValidCheckerboardLink L₀ ∧
      IsValidCheckerboardLink L_end ∧
      CheckerboardMovieZeroChi L₀ L_end :=
by
  rcases hPL.1 with ⟨hR, hSingle, hBdy, hIntPos, hIntDist, hInj4, hStar, η₀, hη₀_pos, hη₀_lt, hCollar⟩
  obtain ⟨hLinkProps, hEulerSum, hMaxSignZero, hSliceTop⟩ :=
    mesh_euler_and_sublevel_topology R X hR hBdy hIntPos hIntDist
  obtain ⟨hExtValid, hExtPerm, hExtInit, hExtEnd⟩ := ray_parity_checkerboard_extraction
  obtain ⟨hRegEmb, hSlabIso, hVertStep⟩ := pl_slice_step_transitions_locally_flat D R X hPL

  have movie_trans : ∀ {M₁ M₂ M₃ : CheckerboardLink} {d₁ d₂ : ℤ},
      CheckerboardMovie M₁ M₂ d₁ → CheckerboardMovie M₂ M₃ d₂ →
      CheckerboardMovie M₁ M₃ (d₁ + d₂) := by
    intro M₁ M₂ M₃ d₁ d₂ hm₁
    induction hm₁ with
    | refl M hM =>
        intro hm₂
        simpa using hm₂
    | step A B C a₁ a₂ hA hB hStep hRest ih =>
        intro hm₂
        have h := CheckerboardMovie.step A B M₃ a₁ (a₂ + d₂) hA hB hStep (ih hm₂)
        rwa [← add_assoc] at h

  have elem_len : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → A.length = B.length := by
    intro A B h
    rcases h with ⟨_, _, hlen, _⟩
    exact hlen

  have iso_len : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → A.length = B.length := by
    intro A B h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (elem_len hbc)

  have elem_symm : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → ElementaryLinkStep B A := by
    intro A B h
    rcases h with ⟨hEmbA, hEmbB, hlen, i, hOther, hCase⟩
    refine ⟨hEmbB, hEmbA, hlen.symm, ⟨i.val, hlen ▸ i.isLt⟩, ?_, ?_⟩
    · intro j hj
      have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := by
        intro heq
        have hval : j.val = i.val := congrArg (fun x : Fin A.length => x.val) heq
        exact hj (Fin.ext hval)
      exact (hOther ⟨j.val, hlen.symm ▸ j.isLt⟩ hjA).symm
    · dsimp only at hCase ⊢
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

  have iso_symm : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (elem_symm hbc)) ih

  let permAt : ∀ {α : Type} (m : ℕ) (σ : Equiv.Perm (Fin m)) (L : List α), L.length = m → List α :=
    fun m σ L hL =>
      List.ofFn (fun k : Fin m => L[(σ k).val]'(Nat.lt_of_lt_of_eq (σ k).isLt hL.symm))

  have permAt_refl : ∀ {α : Type} (m : ℕ) (L : List α) (hL : L.length = m),
      permAt m (Equiv.refl (Fin m)) L hL = L := by
    intro α m L hL
    apply List.ext_getElem (by simp [permAt, hL])
    intro k hk₁ hk₂
    simp [permAt]

  have permAt_comp : ∀ {α : Type} (m : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin m))
      (L : List α) (hL : L.length = m),
      permAt m σ₂ (permAt m σ₁ L hL) List.length_ofFn = permAt m (σ₂.trans σ₁) L hL := by
    intro α m σ₁ σ₂ L hL
    apply List.ext_getElem (by simp [permAt])
    intro k hk₁ hk₂
    simp [permAt]

  have getElem_congr_list : ∀ {U V : List R3} (hUV : U = V) (idx : ℕ)
      (hU : idx < U.length) (hV : idx < V.length),
      U[idx]'hU = V[idx]'hV := by
    intro U V hUV idx hU hV
    subst hUV
    rfl

  have edgeVec_congr : ∀ {U V : List R3} (hUV : U = V) (idx : ℕ)
      (hU : idx < U.length) (hV : idx < V.length),
      projXY (U[(idx + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hU))) - projXY (U[idx]'hU) =
      projXY (V[(idx + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hV))) - projXY (V[idx]'hV) := by
    intro U V hUV idx hU hV
    subst hUV
    rfl

  have emb_permAt : ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) (L : List (List R3)) (hL : L.length = m),
      IsEmbeddedPolygonalLink L → IsEmbeddedPolygonalLink (permAt m σ L hL) := by
    intro m σ L hL hEmb
    rcases hEmb with ⟨h1, hSimple, hDisj⟩
    refine ⟨by simp [permAt, ← hL, h1], ?_, ?_⟩
    · intro P hP
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨k, hk, rfl⟩
      simp only [permAt, List.getElem_ofFn]
      exact hSimple _ (List.getElem_mem _)
    · intro i j hij
      have hi_m : i.val < m := by simpa [permAt] using i.isLt
      have hj_m : j.val < m := by simpa [permAt] using j.isLt
      let iL : Fin L.length := ⟨(σ ⟨i.val, hi_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨i.val, hi_m⟩).isLt hL.symm⟩
      let jL : Fin L.length := ⟨(σ ⟨j.val, hj_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨j.val, hj_m⟩).isLt hL.symm⟩
      have hijL : iL ≠ jL := by
        intro heq
        have hv1 : (σ ⟨i.val, hi_m⟩).val = (σ ⟨j.val, hj_m⟩).val :=
          congrArg (fun x : Fin L.length => x.val) heq
        have hfin := σ.injective (Fin.ext hv1)
        have hv2 : i.val = j.val := congrArg (fun x : Fin m => x.val) hfin
        exact hij (Fin.ext hv2)
      simpa [permAt, iL, jL] using hDisj iL jL hijL

  have reg_permAt : ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) (L : List (List R3)) (hL : L.length = m),
      IsRegularPolygonalLink L → IsRegularPolygonalLink (permAt m σ L hL) := by
    intro m σ L hL hReg
    refine ⟨emb_permAt m σ L hL hReg.1, ?_, ?_, ?_⟩
    · intro P hP
      have hP_in : P ∈ L := by
        rw [List.mem_iff_getElem] at hP
        rcases hP with ⟨idx, hidx, rfl⟩
        simp only [permAt, List.getElem_ofFn]
        exact List.getElem_mem _
      exact hReg.2.1 P hP_in
    · intro i k j s hs hproj
      have hi_m : i.val < m := by simpa [permAt] using i.isLt
      have hj_m : j.val < m := by simpa [permAt] using j.isLt
      let iL : Fin L.length := ⟨(σ ⟨i.val, hi_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨i.val, hi_m⟩).isLt hL.symm⟩
      let jL : Fin L.length := ⟨(σ ⟨j.val, hj_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨j.val, hj_m⟩).isLt hL.symm⟩
      have hi_eq : (permAt m σ L hL)[i.val]'i.isLt = L[iL.val]'iL.isLt := by simp [permAt, iL]
      have hj_eq : (permAt m σ L hL)[j.val]'j.isLt = L[jL.val]'jL.isLt := by simp [permAt, jL]
      let kL : Fin (L[iL.val]'iL.isLt).length := ⟨k.val, hi_eq ▸ k.isLt⟩
      have hsL : s ∈ Set.Ico (0 : ℝ) ((L[jL.val]'jL.isLt).length : ℝ) := by
        rwa [← hj_eq]
      have hprojL : projXY ((L[iL.val]'iL.isLt)[kL.val]'kL.isLt) =
          projXY (plCurve (L[jL.val]'jL.isLt) s) := by
        have h1 := getElem_congr_list hi_eq k.val k.isLt kL.isLt
        rw [← h1, ← hj_eq]
        exact hproj
      obtain ⟨hijL, hs_eq⟩ := hReg.2.2.1 iL kL jL s hsL hprojL
      have hv1 : (σ ⟨i.val, hi_m⟩).val = (σ ⟨j.val, hj_m⟩).val :=
        congrArg (fun x : Fin L.length => x.val) hijL
      have hv2 : i.val = j.val :=
        congrArg (fun x : Fin m => x.val) (σ.injective (Fin.ext hv1))
      exact ⟨Fin.ext hv2, hs_eq⟩
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hproj
      have hi₁_m : i₁.val < m := by simpa [permAt] using i₁.isLt
      have hi₂_m : i₂.val < m := by simpa [permAt] using i₂.isLt
      let i₁L : Fin L.length := ⟨(σ ⟨i₁.val, hi₁_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨i₁.val, hi₁_m⟩).isLt hL.symm⟩
      let i₂L : Fin L.length := ⟨(σ ⟨i₂.val, hi₂_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨i₂.val, hi₂_m⟩).isLt hL.symm⟩
      have hi₁_eq : (permAt m σ L hL)[i₁.val]'i₁.isLt = L[i₁L.val]'i₁L.isLt := by simp [permAt, i₁L]
      have hi₂_eq : (permAt m σ L hL)[i₂.val]'i₂.isLt = L[i₂L.val]'i₂L.isLt := by simp [permAt, i₂L]
      let k₁L : Fin (L[i₁L.val]'i₁L.isLt).length := ⟨k₁.val, hi₁_eq ▸ k₁.isLt⟩
      let k₂L : Fin (L[i₂L.val]'i₂L.isLt).length := ⟨k₂.val, hi₂_eq ▸ k₂.isLt⟩
      have hneL : (i₁L.val, s₁) ≠ (i₂L.val, s₂) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hval, hs_eq⟩
        have hσ : σ ⟨i₁.val, hi₁_m⟩ = σ ⟨i₂.val, hi₂_m⟩ := Fin.ext hval
        have hi_eq_val : i₁.val = i₂.val := congrArg (fun x : Fin m => x.val) (σ.injective hσ)
        exact hne (Prod.ext hi_eq_val hs_eq)
      have hprojL : projXY (plCurve (L[i₁L.val]'i₁L.isLt) s₁) =
          projXY (plCurve (L[i₂L.val]'i₂L.isLt) s₂) := by
        rwa [← hi₁_eq, ← hi₂_eq]
      obtain ⟨hdetL, h3rd⟩ := hReg.2.2.2 i₁L i₂L k₁L k₂L s₁ hs₁ s₂ hs₂ hneL hprojL
      dsimp only
      have hd₁_eq := edgeVec_congr hi₁_eq k₁.val k₁.isLt k₁L.isLt
      have hd₂_eq := edgeVec_congr hi₂_eq k₂.val k₂.isLt k₂L.isLt
      refine ⟨by rwa [hd₁_eq, hd₂_eq], ?_⟩
      intro i₃ s₃ hs₃ hproj₃
      have hi₃_m : i₃.val < m := by simpa [permAt] using i₃.isLt
      let i₃L : Fin L.length := ⟨(σ ⟨i₃.val, hi₃_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨i₃.val, hi₃_m⟩).isLt hL.symm⟩
      have hi₃_eq : (permAt m σ L hL)[i₃.val]'i₃.isLt = L[i₃L.val]'i₃L.isLt := by simp [permAt, i₃L]
      have hs₃L : s₃ ∈ Set.Ico (0 : ℝ) ((L[i₃L.val]'i₃L.isLt).length : ℝ) := by
        rwa [← hi₃_eq]
      have hproj₃L : projXY (plCurve (L[i₃L.val]'i₃L.isLt) s₃) =
          projXY (plCurve (L[i₁L.val]'i₁L.isLt) s₁) := by
        rwa [← hi₃_eq, ← hi₁_eq]
      rcases h3rd i₃L s₃ hs₃L hproj₃L with ⟨heqL, hs_eq⟩ | ⟨heqL, hs_eq⟩
      · left
        have hv1 : (σ ⟨i₃.val, hi₃_m⟩).val = (σ ⟨i₁.val, hi₁_m⟩).val :=
          congrArg (fun x : Fin L.length => x.val) heqL
        have hv2 : i₃.val = i₁.val :=
          congrArg (fun x : Fin m => x.val) (σ.injective (Fin.ext hv1))
        exact ⟨Fin.ext hv2, hs_eq⟩
      · right
        have hv1 : (σ ⟨i₃.val, hi₃_m⟩).val = (σ ⟨i₂.val, hi₂_m⟩).val :=
          congrArg (fun x : Fin L.length => x.val) heqL
        have hv2 : i₃.val = i₂.val :=
          congrArg (fun x : Fin m => x.val) (σ.injective (Fin.ext hv1))
        exact ⟨Fin.ext hv2, hs_eq⟩

  have elem_permAt : ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) (A B : List (List R3))
      (hA : A.length = m) (hB : B.length = m),
      ElementaryLinkStep A B → ElementaryLinkStep (permAt m σ A hA) (permAt m σ B hB) := by
    intro m σ A B hA hB hStep
    rcases hStep with ⟨hEmbA, hEmbB, hlenAB, i, hOther, hCase⟩
    have hAm : (permAt m σ A hA).length = m := List.length_ofFn
    have hBm : (permAt m σ B hB).length = m := List.length_ofFn
    have hlen' : (permAt m σ A hA).length = (permAt m σ B hB).length := hAm.trans hBm.symm
    have hi_m : i.val < m := by omega
    let k₀ : Fin m := σ.symm ⟨i.val, hi_m⟩
    have hk₀_A : k₀.val < (permAt m σ A hA).length := by omega
    let i' : Fin (permAt m σ A hA).length := ⟨k₀.val, hk₀_A⟩
    have hσk₀ : (σ ⟨i'.val, k₀.isLt⟩).val = i.val := by
      have hk : (⟨i'.val, k₀.isLt⟩ : Fin m) = k₀ := Fin.ext rfl
      rw [hk]
      simp [k₀]
    have hAi' : (permAt m σ A hA)[i'.val]'i'.isLt = A[i.val]'i.isLt := by
      simp only [permAt, List.getElem_ofFn]
      congr 1
    have hBi' : (permAt m σ B hB)[i'.val]'(hlen' ▸ i'.isLt) = B[i.val]'(hlenAB ▸ i.isLt) := by
      simp only [permAt, List.getElem_ofFn]
      congr 1
    refine ⟨emb_permAt m σ A hA hEmbA, emb_permAt m σ B hB hEmbB, hlen', i', ?_, ?_⟩
    · intro j' hj'
      have hj'_m : j'.val < m := by omega
      let jA : Fin A.length := ⟨(σ ⟨j'.val, hj'_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨j'.val, hj'_m⟩).isLt hA.symm⟩
      have hjA_ne : jA ≠ i := by
        intro heq
        have hv1 : (σ ⟨j'.val, hj'_m⟩).val = i.val := congrArg (fun x : Fin A.length => x.val) heq
        have hσ_eq : σ ⟨j'.val, hj'_m⟩ = ⟨i.val, hi_m⟩ := Fin.ext hv1
        have hsymm : ⟨j'.val, hj'_m⟩ = k₀ := by
          dsimp [k₀]
          rw [← hσ_eq, σ.symm_apply_apply]
        have hv2 : j'.val = i'.val := congrArg (fun x : Fin m => x.val) hsymm
        exact hj' (Fin.ext hv2)
      have hO := hOther jA hjA_ne
      simpa [permAt, jA] using hO
    · dsimp only at hCase ⊢
      rw [hAi', hBi']
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        rcases h3 with ⟨L₁, X₁, X₂, X₃, L₂, hP₁, hP₂, hHull, hDisjOther⟩
        refine ⟨L₁, X₁, X₂, X₃, L₂, hP₁, hP₂, hHull, ?_⟩
        intro j' hj'
        have hj'_m : j'.val < m := by omega
        let jA : Fin A.length := ⟨(σ ⟨j'.val, hj'_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨j'.val, hj'_m⟩).isLt hA.symm⟩
        have hjA_ne : jA ≠ i := by
          intro heq
          have hv1 : (σ ⟨j'.val, hj'_m⟩).val = i.val := congrArg (fun x : Fin A.length => x.val) heq
          have hσ_eq : σ ⟨j'.val, hj'_m⟩ = ⟨i.val, hi_m⟩ := Fin.ext hv1
          have hsymm : ⟨j'.val, hj'_m⟩ = k₀ := by
            dsimp [k₀]
            rw [← hσ_eq, σ.symm_apply_apply]
          have hv2 : j'.val = i'.val := congrArg (fun x : Fin m => x.val) hsymm
          exact hj' (Fin.ext hv2)
        simpa [permAt, jA] using hDisjOther jA hjA_ne
      · right; right; right
        rcases h4 with ⟨L₁, X₁, X₂, X₃, L₂, hP₂, hP₁, hHull, hDisjOther⟩
        refine ⟨L₁, X₁, X₂, X₃, L₂, hP₂, hP₁, hHull, ?_⟩
        intro j' hj'
        have hj'_m : j'.val < m := by omega
        let jB : Fin B.length := ⟨(σ ⟨j'.val, hj'_m⟩).val, Nat.lt_of_lt_of_eq (σ ⟨j'.val, hj'_m⟩).isLt hB.symm⟩
        have hjB_ne : jB ≠ ⟨i.val, hlenAB ▸ i.isLt⟩ := by
          intro heq
          have hv1 : (σ ⟨j'.val, hj'_m⟩).val = i.val := congrArg (fun x : Fin B.length => x.val) heq
          have hσ_eq : σ ⟨j'.val, hj'_m⟩ = ⟨i.val, hi_m⟩ := Fin.ext hv1
          have hsymm : ⟨j'.val, hj'_m⟩ = k₀ := by
            dsimp [k₀]
            rw [← hσ_eq, σ.symm_apply_apply]
          have hv2 : j'.val = i'.val := congrArg (fun x : Fin m => x.val) hsymm
          exact hj' (Fin.ext hv2)
        simpa [permAt, jB] using hDisjOther jB hjB_ne

  have iso_permAt : ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) {A B : List (List R3)},
      PLLinkIsotopic A B → ∀ (hA : A.length = m) (hB : B.length = m),
      PLLinkIsotopic (permAt m σ A hA) (permAt m σ B hB) := by
    intro m σ A B hIso
    induction hIso with
    | refl =>
        intro hA hB
        exact Relation.ReflTransGen.refl
    | @tail C D hab hcd ih =>
        intro hA hD
        have hC : C.length = m := (iso_len hab).symm.trans hA
        exact Relation.ReflTransGen.tail (ih hA hC) (elem_permAt m σ C D hC hD hcd)

  have perm_equiv_refl : ∀ (P : List (List R3)) (scs : List ℕ) (q : ℕ),
      scs.length = P.length → PermutedLinkEquiv P scs q P scs q := by
    intro P scs q hlen
    refine ⟨rfl, Equiv.refl (Fin P.length), id, rfl, Set.bijOn_id _, ?_, ?_⟩
    · have heq : List.ofFn (fun i : Fin P.length =>
          P[(Equiv.refl (Fin P.length) i).val]'(Equiv.refl (Fin P.length) i).isLt) = P := by
        apply List.ext_getElem (by simp)
        intro k hk₁ hk₂
        simp
      rw [heq]
      exact Relation.ReflTransGen.refl
    · apply List.ext_getElem (by simp [hlen])
      intro k hk₁ hk₂
      simp only [List.getElem_ofFn, Equiv.refl_apply, id_eq]
      exact (List.getD_eq_getElem scs 0 hk₁).symm

  have slab_movie : ∀ (t₁ t₂ : ℝ) (P₁ P₂ : List (List R3)) (scs₁ scs₂ : List ℕ),
      0 < t₁ → t₁ < t₂ →
      (∀ v < hexPolarNumIntVerts R, (X v).2 < t₁ ∨ t₂ < (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t₂ < (X v).2) →
      IsRegularPolygonalLink P₁ →
      IsRegularPolygonalLink P₂ →
      IsValidSurfLabeling P₁ scs₁ (rawSliceNumSecond R X t₁) →
      IsValidSurfLabeling P₂ scs₂ (rawSliceNumSecond R X t₂) →
      PermutedLinkEquiv
        (rawSlicePolys R X t₁) (rawSliceSurfComps R X t₁) (rawSliceNumSecond R X t₁)
        P₁ scs₁ (rawSliceNumSecond R X t₁) →
      PermutedLinkEquiv
        (rawSlicePolys R X t₂) (rawSliceSurfComps R X t₂) (rawSliceNumSecond R X t₂)
        P₂ scs₂ (rawSliceNumSecond R X t₂) →
      CheckerboardMovie
        (extractCheckerboardLink P₁ scs₁ (rawSliceNumSecond R X t₁))
        (extractCheckerboardLink P₂ scs₂ (rawSliceNumSecond R X t₂)) 0 := by
    intro t₁ t₂ P₁ P₂ scs₁ scs₂ ht₁ ht₁₂ hAvoid hHi₂ hReg₁ hReg₂ hSurf₁ hSurf₂ hEq₁ hEq₂
    have ht₁_ne : ∀ v < hexPolarNumIntVerts R, t₁ ≠ (X v).2 := by
      intro v hv heq
      rcases hAvoid v hv with hlo | hhi <;> linarith
    have hHi₁ : ∃ v < hexPolarNumIntVerts R, t₁ < (X v).2 := by
      rcases hHi₂ with ⟨v, hv, hlt⟩
      exact ⟨v, hv, lt_trans ht₁₂ hlt⟩
    have hSurfR₁ : IsValidSurfLabeling
        (rawSlicePolys R X t₁) (rawSliceSurfComps R X t₁) (rawSliceNumSecond R X t₁) :=
      (hSliceTop t₁ ht₁ ht₁_ne hHi₁).1
    obtain ⟨hScsR_eq, hQ_eq, hIsoR⟩ := hSlabIso t₁ t₂ ht₁ ht₁₂ hAvoid hHi₂
    let R₁ := rawSlicePolys R X t₁
    let R₂ := rawSlicePolys R X t₂
    let rscs := rawSliceSurfComps R X t₁
    let q := rawSliceNumSecond R X t₁
    change PLLinkIsotopic R₁ R₂ at hIsoR
    change IsValidSurfLabeling R₁ rscs q at hSurfR₁
    change IsValidSurfLabeling P₁ scs₁ q at hSurf₁
    change PermutedLinkEquiv R₁ rscs q P₁ scs₁ q at hEq₁
    have hEq₂' : PermutedLinkEquiv R₂ rscs q P₂ scs₂ q := by
      simpa [R₂, rscs, q, hScsR_eq, hQ_eq] using hEq₂
    have hSurf₂' : IsValidSurfLabeling P₂ scs₂ q := by
      simpa [q, hQ_eq] using hSurf₂
    rcases hEq₁ with ⟨_, σ₁, τ₁, hτ₁_0, hτ₁_bij, hIso₁, hscs₁⟩
    rcases hEq₂' with ⟨_, σ₂, τ₂, hτ₂_0, hτ₂_bij, hIso₂, hscs₂⟩
    let m := R₁.length
    have hR₁_len : R₁.length = m := rfl
    have hR₂_len : R₂.length = m := (iso_len hIsoR).symm
    have hP₁_len : P₁.length = m := by
      have h := iso_len hIso₁
      simpa [m] using h.symm
    have hP₂_len : P₂.length = m := by
      have h := iso_len hIso₂
      simpa [hR₂_len] using h.symm
    let σ₂' : Equiv.Perm (Fin m) :=
      (finCongr hR₂_len).symm.trans (σ₂.trans (finCongr hR₂_len))
    let σ_tot : Equiv.Perm (Fin m) := σ₂'.trans σ₁.symm
    let P_mid := permAt m σ_tot P₁ hP₁_len
    have hP_mid_len : P_mid.length = m := List.length_ofFn
    have hReg_mid : IsRegularPolygonalLink P_mid := reg_permAt m σ_tot P₁ hP₁_len hReg₁
    have hSurf_mid : IsValidSurfLabeling P_mid scs₂ q :=
      ⟨hSurf₂'.1.trans (hP₂_len.trans hP_mid_len.symm), hSurf₂'.2⟩
    have hOfFn₁ : List.ofFn (fun i : Fin R₁.length => R₁[(σ₁ i).val]'(σ₁ i).isLt) =
        permAt m σ₁ R₁ hR₁_len := rfl
    have hOfFn₂ : List.ofFn (fun i : Fin R₂.length => R₂[(σ₂ i).val]'(σ₂ i).isLt) =
        permAt m σ₂' R₂ hR₂_len := by
      apply List.ext_getElem (by simp [permAt, hR₂_len])
      intro k hk₁ hk₂
      simp [permAt, σ₂']
    have hIso_P₁_R₁ : PLLinkIsotopic (permAt m σ₁.symm P₁ hP₁_len) R₁ := by
      have hsym : PLLinkIsotopic P₁ (permAt m σ₁ R₁ hR₁_len) := by
        rw [← hOfFn₁]
        exact iso_symm hIso₁
      have hp := iso_permAt m σ₁.symm hsym hP₁_len List.length_ofFn
      rw [permAt_comp m σ₁ σ₁.symm R₁ hR₁_len] at hp
      have hid : σ₁.symm.trans σ₁ = Equiv.refl (Fin m) := σ₁.symm_trans_self
      rw [hid, permAt_refl m R₁ hR₁_len] at hp
      exact hp
    have hIso_P₁_R₂ : PLLinkIsotopic (permAt m σ₁.symm P₁ hP₁_len) R₂ :=
      Relation.ReflTransGen.trans hIso_P₁_R₁ hIsoR
    have hIso_mid_R₂ : PLLinkIsotopic P_mid (permAt m σ₂' R₂ hR₂_len) := by
      have hp := iso_permAt m σ₂' hIso_P₁_R₂ List.length_ofFn hR₂_len
      rwa [permAt_comp] at hp
    have hIso_mid_P₂ : PLLinkIsotopic P_mid P₂ := by
      rw [← hOfFn₂] at hIso_mid_R₂
      exact Relation.ReflTransGen.trans hIso_mid_R₂ hIso₂

    let τ₁_inv : ℕ → ℕ := fun β =>
      if hβ : β ∈ Set.Icc 1 q then Classical.choose (hτ₁_bij.surjOn hβ) else 0
    have hτ₁_inv_0 : τ₁_inv 0 = 0 := by
      dsimp only [τ₁_inv]
      rw [dif_neg]
      simp [Set.mem_Icc]
    have hτ₁_right : ∀ β ∈ Set.Icc 1 q, τ₁_inv β ∈ Set.Icc 1 q ∧ τ₁ (τ₁_inv β) = β := by
      intro β hβ
      dsimp only [τ₁_inv]
      rw [dif_pos hβ]
      exact Classical.choose_spec (hτ₁_bij.surjOn hβ)
    have hτ₁_left : ∀ α ≤ q, τ₁_inv (τ₁ α) = α := by
      intro α hα
      by_cases hα0 : α = 0
      · subst hα0
        rw [hτ₁_0, hτ₁_inv_0]
      · have hα_mem : α ∈ Set.Icc 1 q := ⟨by omega, hα⟩
        have hβ_mem : τ₁ α ∈ Set.Icc 1 q := hτ₁_bij.mapsTo hα_mem
        obtain ⟨hinv_mem, hinv_eq⟩ := hτ₁_right (τ₁ α) hβ_mem
        exact hτ₁_bij.injOn hinv_mem hα_mem hinv_eq
    have hτ₁_inv_bij : Set.BijOn τ₁_inv (Set.Icc 1 q) (Set.Icc 1 q) := by
      refine ⟨fun β hβ => (hτ₁_right β hβ).1, ?_, ?_⟩
      · intro β₁ hβ₁ β₂ hβ₂ heq
        have h1 := (hτ₁_right β₁ hβ₁).2
        have h2 := (hτ₁_right β₂ hβ₂).2
        rw [← h1, ← h2, heq]
      · intro α hα
        exact ⟨τ₁ α, hτ₁_bij.mapsTo hα, hτ₁_left α hα.2⟩
    let τ_tot : ℕ → ℕ := τ₂ ∘ τ₁_inv
    have hτ_tot_0 : τ_tot 0 = 0 := by
      dsimp only [τ_tot, Function.comp]
      rw [hτ₁_inv_0, hτ₂_0]
    have hτ_tot_bij : Set.BijOn τ_tot (Set.Icc 1 q) (Set.Icc 1 q) :=
      hτ₂_bij.comp hτ₁_inv_bij

    let σ_P₁ : Equiv.Perm (Fin P₁.length) :=
      (finCongr hP₁_len).trans (σ_tot.trans (finCongr hP₁_len).symm)
    have hP_mid_eq : P_mid = List.ofFn (fun i : Fin P₁.length => P₁[(σ_P₁ i).val]'(σ_P₁ i).isLt) := by
      apply List.ext_getElem (by simp [P_mid, permAt, hP₁_len])
      intro k hk₁ hk₂
      simp [P_mid, permAt, σ_P₁]
    have hscs₂_eq : scs₂ = List.ofFn (fun i : Fin P₁.length => τ_tot (scs₁.getD (σ_P₁ i).val 0)) := by
      have hlen_scs₂ : scs₂.length = m := hSurf₂'.1.trans hP₂_len
      apply List.ext_getElem (by simp [hlen_scs₂, hP₁_len])
      intro k hk₁ hk₂
      simp only [List.getElem_ofFn]
      have hk_m : k < m := by omega
      have hk_R₂ : k < R₂.length := by omega
      have hk_P₁ : k < P₁.length := by omega
      have hscs₂_k : scs₂[k]'hk₁ = τ₂ (rscs.getD (σ₂ ⟨k, hk_R₂⟩).val 0) := by
        rw [← List.getD_eq_getElem scs₂ 0 hk₁, hscs₂]
        have hk_ofFn : k < (List.ofFn (fun i : Fin R₂.length => τ₂ (rscs.getD (σ₂ i).val 0))).length := by
          simp [hk_R₂]
        rw [List.getD_eq_getElem _ 0 hk_ofFn]
        simp
      rw [hscs₂_k]
      have hσ_P₁_val : ∀ hp : k < P₁.length, (σ_P₁ ⟨k, hp⟩).val = (σ_tot ⟨k, hk_m⟩).val := by
        intro hp
        simp [σ_P₁]
      rw [hσ_P₁_val]
      have hscs₁_get : scs₁.getD (σ_tot ⟨k, hk_m⟩).val 0 =
          τ₁ (rscs.getD (σ₁ (σ_tot ⟨k, hk_m⟩)).val 0) := by
        rw [hscs₁]
        have h_idx : (σ_tot ⟨k, hk_m⟩).val <
            (List.ofFn (fun i : Fin R₁.length => τ₁ (rscs.getD (σ₁ i).val 0))).length := by
          simp [hR₁_len, (σ_tot ⟨k, hk_m⟩).isLt]
        rw [List.getD_eq_getElem _ 0 h_idx]
        simp
      rw [hscs₁_get]
      have hσ₁_apply : σ₁ (σ_tot ⟨k, hk_m⟩) = σ₂' ⟨k, hk_m⟩ := by
        dsimp [σ_tot]
        exact σ₁.apply_symm_apply (σ₂' ⟨k, hk_m⟩)
      rw [hσ₁_apply]
      have hσ₂'_val : (σ₂' ⟨k, hk_m⟩).val = (σ₂ ⟨k, hk_R₂⟩).val := by
        simp [σ₂']
      rw [hσ₂'_val]
      have hr_idx : (σ₂ ⟨k, hk_R₂⟩).val < rscs.length := by
        rw [hSurfR₁.1]
        exact Nat.lt_of_lt_of_eq (σ₂ ⟨k, hk_R₂⟩).isLt hR₂_len
      have hα_le : rscs.getD (σ₂ ⟨k, hk_R₂⟩).val 0 ≤ q := by
        rw [List.getD_eq_getElem rscs 0 hr_idx]
        exact hSurfR₁.2.1 _ (List.getElem_mem hr_idx)
      dsimp only [τ_tot, Function.comp]
      rw [hτ₁_left _ hα_le]

    have hMov₁ : CheckerboardMovie
        (extractCheckerboardLink P₁ scs₁ q)
        (extractCheckerboardLink P_mid scs₂ q) 0 :=
      hExtPerm P₁ P_mid scs₁ scs₂ q hReg₁ hReg_mid hSurf₁ hSurf_mid
        ⟨σ_P₁, τ_tot, hτ_tot_0, hτ_tot_bij, hP_mid_eq, hscs₂_eq⟩
    have hMov₂ : CheckerboardMovie
        (extractCheckerboardLink P_mid scs₂ q)
        (extractCheckerboardLink P₂ scs₂ q) 0 :=
      polygonal_isotopy_to_zero_chi_movie P_mid P₂ scs₂ q hReg_mid hReg₂ hSurf_mid hIso_mid_P₂
    have hMov₁₂ := movie_trans hMov₁ hMov₂
    rw [add_zero] at hMov₁₂
    rwa [← hQ_eq]

  
  set N := hexPolarNumIntVerts R
  have hN_ge7 : 7 ≤ N := by
    have h1 : 1 ≤ R - 1 := by omega
    have h6 : 6 ≤ 3 * R * (R - 1) := by nlinarith
    dsimp [N, hexPolarNumIntVerts]
    omega

  let hFn : Fin N → ℝ := fun i => (X i.val).2
  have hFn_inj : Function.Injective hFn := by
    intro i j hij
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hIntDist i.val j.val hlt j.isLt hij
    · exact hIntDist j.val i.val hgt i.isLt hij.symm

  let π : Equiv.Perm (Fin N) := Tuple.sort hFn
  have hStrict : StrictMono (hFn ∘ π) :=
    (Tuple.monotone_sort hFn).strictMono_of_injective (hFn_inj.comp π.injective)
  let vSeq : ℕ → ℕ := fun s => if hs : s < N then (π ⟨s, hs⟩).val else 0

  have hvSeq_lt : ∀ s < N, vSeq s < N := by
    intro s hs
    dsimp only [vSeq]
    rw [dif_pos hs]
    exact (π ⟨s, hs⟩).isLt

  have hvSeq_strict : ∀ s₁ s₂, s₁ < s₂ → s₂ < N → (X (vSeq s₁)).2 < (X (vSeq s₂)).2 := by
    intro s₁ s₂ h12 hs₂
    have hs₁ : s₁ < N := lt_trans h12 hs₂
    dsimp only [vSeq]
    rw [dif_pos hs₁, dif_pos hs₂]
    exact hStrict h12

  have hvSeq_mono : ∀ s₁ s₂, s₁ ≤ s₂ → s₂ < N → (X (vSeq s₁)).2 ≤ (X (vSeq s₂)).2 := by
    intro s₁ s₂ h12 hs₂
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hvSeq_strict s₁ s₂ hlt hs₂)

  have hvSeq_surj : ∀ u < N, ∃ idx < N, vSeq idx = u := by
    intro u hu
    let idx := π.symm ⟨u, hu⟩
    refine ⟨idx.val, idx.isLt, ?_⟩
    dsimp only [vSeq]
    rw [dif_pos idx.isLt]
    have hfin : (⟨idx.val, idx.isLt⟩ : Fin N) = idx := Fin.ext rfl
    rw [hfin, π.apply_symm_apply]

  have hvSeq_inj : ∀ s₁ < N, ∀ s₂ < N, vSeq s₁ = vSeq s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only [vSeq] at heq
    rw [dif_pos hs₁, dif_pos hs₂] at heq
    have hπ : π ⟨s₁, hs₁⟩ = π ⟨s₂, hs₂⟩ := Fin.ext heq
    exact congrArg Fin.val (π.injective hπ)

  let v_max := vSeq (N - 1)
  have hv_max_lt : v_max < N := hvSeq_lt (N - 1) (by omega)
  have hv_max_top : ∀ u < N, u ≠ v_max → (X u).2 < (X v_max).2 := by
    intro u hu hne
    obtain ⟨idx, hidx_lt, rfl⟩ := hvSeq_surj u hu
    have hidx_ne : idx ≠ N - 1 := fun h => hne (congrArg vSeq h)
    exact hvSeq_strict idx (N - 1) (by omega) (by omega)

  
  let gaps : Finset ℝ :=
    insert ((X (vSeq 0)).2)
      ((Finset.range (N - 1)).image (fun s => (X (vSeq (s + 1))).2 - (X (vSeq s)).2))
  have hgaps_ne : gaps.Nonempty := Finset.insert_nonempty _ _
  let g_min : ℝ := gaps.min' hgaps_ne
  have hg_min_pos : 0 < g_min := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [gaps, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with rfl | ⟨s, hs, rfl⟩
    · exact hIntPos (vSeq 0) (hvSeq_lt 0 (by omega))
    · have hlt := hvSeq_strict s (s + 1) (by omega) (by omega)
      linarith
  have hg_le_v0 : g_min ≤ (X (vSeq 0)).2 :=
    Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
  have hg_le_adj : ∀ s < N - 1, g_min ≤ (X (vSeq (s + 1))).2 - (X (vSeq s)).2 := by
    intro s hs
    apply Finset.min'_le gaps
    simp only [gaps, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨s, hs, rfl⟩

  let δ_gap : ℝ := g_min / 3
  have hδ_pos : 0 < δ_gap := by dsimp [δ_gap]; linarith

  let gEuler : ℕ → ℤ := fun v => (1 : ℤ) - ((plSignChanges R X v : ℤ) / 2)
  let dSeq : ℕ → ℤ := fun s => gEuler (vSeq s)

  have hVertTuple : ∀ s : ℕ,
      ∃ w : ℝ × List (List R3) × List (List R3) × List ℕ × List ℕ,
        s < N - 1 →
        let η := w.1
        let P_m := w.2.1
        let P_p := w.2.2.1
        let scs_m := w.2.2.2.1
        let scs_p := w.2.2.2.2
        0 < η ∧ η < δ_gap ∧
        IsRegularPolygonalLink P_m ∧
        IsRegularPolygonalLink P_p ∧
        IsValidSurfLabeling P_m scs_m (rawSliceNumSecond R X ((X (vSeq s)).2 - η)) ∧
        IsValidSurfLabeling P_p scs_p (rawSliceNumSecond R X ((X (vSeq s)).2 + η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X (vSeq s)).2 - η))
          (rawSliceSurfComps R X ((X (vSeq s)).2 - η))
          (rawSliceNumSecond R X ((X (vSeq s)).2 - η))
          P_m scs_m (rawSliceNumSecond R X ((X (vSeq s)).2 - η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X (vSeq s)).2 + η))
          (rawSliceSurfComps R X ((X (vSeq s)).2 + η))
          (rawSliceNumSecond R X ((X (vSeq s)).2 + η))
          P_p scs_p (rawSliceNumSecond R X ((X (vSeq s)).2 + η)) ∧
        CheckerboardMovie
          (extractCheckerboardLink P_m scs_m (rawSliceNumSecond R X ((X (vSeq s)).2 - η)))
          (extractCheckerboardLink P_p scs_p (rawSliceNumSecond R X ((X (vSeq s)).2 + η)))
          (dSeq s) := by
    intro s
    by_cases hs : s < N - 1
    · have hvs_lt : vSeq s < N := hvSeq_lt s (by omega)
      have h_hi : ∃ v_hi < N, (X (vSeq s)).2 < (X v_hi).2 :=
        ⟨v_max, hv_max_lt, hvSeq_strict s (N - 1) (by omega) (by omega)⟩
      have hδ_lt_vs : δ_gap < (X (vSeq s)).2 := by
        have hle := hvSeq_mono 0 s (by omega) (by omega)
        dsimp [δ_gap]
        linarith
      have hδ_sep : ∀ u < N, u ≠ vSeq s → δ_gap < |(X u).2 - (X (vSeq s)).2| := by
        intro u hu hne
        obtain ⟨idx, hidx_lt, rfl⟩ := hvSeq_surj u hu
        have hidx_ne : idx ≠ s := fun h => hne (congrArg vSeq h)
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · have hs_pos : 1 ≤ s := by omega
          have h1 := hvSeq_mono idx (s - 1) (by omega) (by omega)
          have h2 := hg_le_adj (s - 1) (by omega)
          have hsub : s - 1 + 1 = s := by omega
          rw [hsub] at h2
          have hdiff : g_min ≤ (X (vSeq s)).2 - (X (vSeq idx)).2 := by linarith
          have habs : (X (vSeq s)).2 - (X (vSeq idx)).2 ≤ |(X (vSeq idx)).2 - (X (vSeq s)).2| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          dsimp [δ_gap]
          linarith
        · have h1 := hg_le_adj s hs
          have h2 := hvSeq_mono (s + 1) idx (by omega) hidx_lt
          have hdiff : g_min ≤ (X (vSeq idx)).2 - (X (vSeq s)).2 := by linarith
          have habs : (X (vSeq idx)).2 - (X (vSeq s)).2 ≤ |(X (vSeq idx)).2 - (X (vSeq s)).2| :=
            le_abs_self _
          dsimp [δ_gap]
          linarith
      obtain ⟨η, ⟨hη0, hη1⟩, P_m, P_p, scs_m, scs_p, hProps⟩ :=
        hVertStep (vSeq s) hvs_lt h_hi δ_gap hδ_pos hδ_lt_vs hδ_sep
      exact ⟨(η, P_m, P_p, scs_m, scs_p), fun _ => ⟨hη0, hη1, hProps⟩⟩
    · exact ⟨(0, [], [], [], []), fun h => False.elim (hs h)⟩

  let wSeq : ℕ → ℝ × List (List R3) × List (List R3) × List ℕ × List ℕ :=
    fun s => Classical.choose (hVertTuple s)
  have hwSeq := fun s (hs : s < N - 1) => Classical.choose_spec (hVertTuple s) hs

  let ηSeq : ℕ → ℝ := fun s => (wSeq s).1
  let PmSeq : ℕ → List (List R3) := fun s => (wSeq s).2.1
  let PpSeq : ℕ → List (List R3) := fun s => (wSeq s).2.2.1
  let scsmSeq : ℕ → List ℕ := fun s => (wSeq s).2.2.2.1
  let scspSeq : ℕ → List ℕ := fun s => (wSeq s).2.2.2.2
  let tmSeq : ℕ → ℝ := fun s => (X (vSeq s)).2 - ηSeq s
  let tpSeq : ℕ → ℝ := fun s => (X (vSeq s)).2 + ηSeq s
  let LmAt : ℕ → CheckerboardLink := fun s =>
    extractCheckerboardLink (PmSeq s) (scsmSeq s) (rawSliceNumSecond R X (tmSeq s))
  let LpAt : ℕ → CheckerboardLink := fun s =>
    extractCheckerboardLink (PpSeq s) (scspSeq s) (rawSliceNumSecond R X (tpSeq s))

  have htm_pos : ∀ s < N - 1, 0 < tmSeq s := by
    intro s hs
    have hη := (hwSeq s hs).2.1
    have hle := hvSeq_mono 0 s (by omega) (by omega)
    dsimp [tmSeq, δ_gap] at hη ⊢
    linarith

  
  have hs0 : 0 < N - 1 := by omega
  have htm0_pos : 0 < tmSeq 0 := htm_pos 0 hs0
  let t_init : ℝ := min η₀ (tmSeq 0 / 2)
  have ht_init_pos : 0 < t_init := lt_min hη₀_pos (by linarith)
  have ht_init_le_η₀ : t_init ≤ η₀ := min_le_left _ _
  have ht_init_lt_tm0 : t_init < tmSeq 0 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have htm0_lt_all : ∀ v < N, tmSeq 0 < (X v).2 := by
    intro v hv
    obtain ⟨idx, hidx_lt, rfl⟩ := hvSeq_surj v hv
    have hle := hvSeq_mono 0 idx (by omega) hidx_lt
    have hη0 := (hwSeq 0 hs0).1
    dsimp [tmSeq]
    linarith
  have ht_init_lt_all : ∀ v < N, t_init < (X v).2 :=
    fun v hv => lt_trans ht_init_lt_tm0 (htm0_lt_all v hv)
  have ht_init_ne : ∀ v < N, t_init ≠ (X v).2 :=
    fun v hv => ne_of_lt (ht_init_lt_all v hv)
  have ht_init_hi : ∃ v < N, t_init < (X v).2 :=
    ⟨v_max, hv_max_lt, ht_init_lt_all v_max hv_max_lt⟩

  obtain ⟨hSurf_init_raw, hCol_eq, _⟩ := hSliceTop t_init ht_init_pos ht_init_ne ht_init_hi
  obtain ⟨hPolys_init, hScs_init, hQ_init⟩ := hCol_eq ht_init_lt_all
  let P_init := plCollarPolygon R X t_init
  have hProj_init : ProjectsPolygonalTo P_init D := hCollar t_init ht_init_pos ht_init_le_η₀
  obtain ⟨hReg_init, L₀, hL₀_cr, hL₀_nf, hL₀_ns, hL₀_val, hMov_L₀_ext⟩ :=
    hExtInit P_init D hProj_init

  have hSurf_P_init : IsValidSurfLabeling [P_init] [0] (rawSliceNumSecond R X t_init) := by
    simpa [hPolys_init, hScs_init] using hSurf_init_raw
  have hEq_P_init : PermutedLinkEquiv
      (rawSlicePolys R X t_init) (rawSliceSurfComps R X t_init) (rawSliceNumSecond R X t_init)
      [P_init] [0] (rawSliceNumSecond R X t_init) := by
    rw [hPolys_init, hScs_init]
    exact perm_equiv_refl [P_init] [0] _ rfl

  have hMov_slab0 : CheckerboardMovie
      (extractCheckerboardLink [P_init] [0] 0) (LmAt 0) 0 := by
    have h := slab_movie t_init (tmSeq 0) [P_init] (PmSeq 0) [0] (scsmSeq 0)
      ht_init_pos ht_init_lt_tm0
      (fun v hv => Or.inr (htm0_lt_all v hv))
      ⟨v_max, hv_max_lt, htm0_lt_all v_max hv_max_lt⟩
      hReg_init (hwSeq 0 hs0).2.2.1 hSurf_P_init (hwSeq 0 hs0).2.2.2.2.1
      hEq_P_init (hwSeq 0 hs0).2.2.2.2.2.2.1
    rwa [hQ_init] at h

  have hMov_base : CheckerboardMovie L₀ (LpAt 0) (dSeq 0) := by
    have h01 : CheckerboardMovie L₀ (LmAt 0) 0 := by
      have h := movie_trans hMov_L₀_ext hMov_slab0
      rwa [add_zero] at h
    have h02 : CheckerboardMovie (LmAt 0) (LpAt 0) (dSeq 0) :=
      (hwSeq 0 hs0).2.2.2.2.2.2.2.2
    have h := movie_trans h01 h02
    rwa [zero_add] at h

  
  have hSweep : ∀ k : ℕ, k ≤ N - 2 →
      CheckerboardMovie L₀ (LpAt k) (∑ s ∈ Finset.range (k + 1), dSeq s) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [Finset.range_one, Finset.sum_singleton]
        exact hMov_base
    | succ k ih =>
        intro hk
        have hk_le : k ≤ N - 2 := by omega
        have hk_lt : k < N - 1 := by omega
        have hk1_lt : k + 1 < N - 1 := by omega
        have hPrev := ih hk_le
        have htp_pos : 0 < tpSeq k := by
          have hv_pos := hIntPos (vSeq k) (hvSeq_lt k (by omega))
          have hη_pos := (hwSeq k hk_lt).1
          dsimp [tpSeq]
          linarith
        have htp_lt_tm : tpSeq k < tmSeq (k + 1) := by
          have hgap := hg_le_adj k hk_lt
          have hηk := (hwSeq k hk_lt).2.1
          have hηk1 := (hwSeq (k + 1) hk1_lt).2.1
          dsimp [tpSeq, tmSeq, δ_gap] at hηk hηk1 ⊢
          linarith
        have hSlabAvoid : ∀ v < N, (X v).2 < tpSeq k ∨ tmSeq (k + 1) < (X v).2 := by
          intro v hv
          obtain ⟨idx, hidx_lt, rfl⟩ := hvSeq_surj v hv
          by_cases hle : idx ≤ k
          · left
            have hm := hvSeq_mono idx k hle (by omega)
            have hηk := (hwSeq k hk_lt).1
            dsimp [tpSeq]
            linarith
          · right
            have hm := hvSeq_mono (k + 1) idx (by omega) hidx_lt
            have hηk1 := (hwSeq (k + 1) hk1_lt).1
            dsimp [tmSeq]
            linarith
        have hSlabHi : ∃ v < N, tmSeq (k + 1) < (X v).2 := by
          refine ⟨v_max, hv_max_lt, ?_⟩
          have hm := hvSeq_strict (k + 1) (N - 1) (by omega) (by omega)
          have hηk1 := (hwSeq (k + 1) hk1_lt).1
          dsimp [tmSeq]
          linarith
        have hMovSlab : CheckerboardMovie (LpAt k) (LmAt (k + 1)) 0 :=
          slab_movie (tpSeq k) (tmSeq (k + 1)) (PpSeq k) (PmSeq (k + 1))
            (scspSeq k) (scsmSeq (k + 1))
            htp_pos htp_lt_tm hSlabAvoid hSlabHi
            (hwSeq k hk_lt).2.2.2.1 (hwSeq (k + 1) hk1_lt).2.2.1
            (hwSeq k hk_lt).2.2.2.2.2.1 (hwSeq (k + 1) hk1_lt).2.2.2.2.1
            (hwSeq k hk_lt).2.2.2.2.2.2.2.1 (hwSeq (k + 1) hk1_lt).2.2.2.2.2.2.1
        have hMovVert : CheckerboardMovie (LmAt (k + 1)) (LpAt (k + 1)) (dSeq (k + 1)) :=
          (hwSeq (k + 1) hk1_lt).2.2.2.2.2.2.2.2
        have hStep0 : CheckerboardMovie L₀ (LmAt (k + 1)) (∑ s ∈ Finset.range (k + 1), dSeq s) := by
          have h := movie_trans hPrev hMovSlab
          rwa [add_zero] at h
        have hStep1 := movie_trans hStep0 hMovVert
        rwa [← Finset.sum_range_succ] at hStep1

  have hSubN : N - 2 + 1 = N - 1 := by omega
  have hMov_to_last : CheckerboardMovie L₀ (LpAt (N - 2)) (∑ s ∈ Finset.range (N - 1), dSeq s) := by
    have h := hSweep (N - 2) le_rfl
    rwa [hSubN] at h

  
  have hs_last : N - 2 < N - 1 := by omega
  have htp_last_lt_max : tpSeq (N - 2) < (X v_max).2 := by
    have hgap := hg_le_adj (N - 2) hs_last
    rw [hSubN] at hgap
    have hη := (hwSeq (N - 2) hs_last).2.1
    dsimp [tpSeq, v_max, δ_gap] at hη ⊢
    linarith
  have htp_last_pos : 0 < tpSeq (N - 2) := by
    have hv_pos := hIntPos (vSeq (N - 2)) (hvSeq_lt (N - 2) (by omega))
    have hη := (hwSeq (N - 2) hs_last).1
    dsimp [tpSeq]
    linarith

  let t_end : ℝ := (tpSeq (N - 2) + (X v_max).2) / 2
  have ht_end_gt : tpSeq (N - 2) < t_end := by dsimp [t_end]; linarith
  have ht_end_lt_max : t_end < (X v_max).2 := by dsimp [t_end]; linarith
  have ht_end_pos : 0 < t_end := lt_trans htp_last_pos ht_end_gt
  have hLower_lt_tp_last : ∀ u < N, u ≠ v_max → (X u).2 < tpSeq (N - 2) := by
    intro u hu hne
    obtain ⟨idx, hidx_lt, rfl⟩ := hvSeq_surj u hu
    have hidx_ne : idx ≠ N - 1 := fun h => hne (congrArg vSeq h)
    have hm := hvSeq_mono idx (N - 2) (by omega) (by omega)
    have hη := (hwSeq (N - 2) hs_last).1
    dsimp [tpSeq]
    linarith
  have hLower_lt_end : ∀ u < N, u ≠ v_max → (X u).2 < t_end :=
    fun u hu hne => lt_trans (hLower_lt_tp_last u hu hne) ht_end_gt
  have ht_end_ne : ∀ v < N, t_end ≠ (X v).2 := by
    intro v hv
    by_cases heq : v = v_max
    · subst heq; exact ne_of_lt ht_end_lt_max
    · exact ne_of_gt (hLower_lt_end v hv heq)
  have ht_end_hi : ∃ v < N, t_end < (X v).2 := ⟨v_max, hv_max_lt, ht_end_lt_max⟩

  obtain ⟨hSurf_end_raw, _, hTop6⟩ := hSliceTop t_end ht_end_pos ht_end_ne ht_end_hi
  obtain ⟨P_end, T_of, w_of, hPolys_end, hPend_len, hScs_end, hQ_end, hPend_bary, hPend_wt_inj⟩ :=
    hTop6 v_max hv_max_lt hv_max_top hLower_lt_end ht_end_lt_max

  have hc_vmax : plSignChanges R X v_max = 0 := hMaxSignZero v_max hv_max_lt hv_max_top
  have hStar_max := (hStar v_max hv_max_lt (by omega)).2.1
  have hPend_xy_inj : ∀ s₁ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
      ∀ s₂ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
      projXY (plCurve P_end s₁) = projXY (plCurve P_end s₂) → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hxy
    obtain ⟨hT₁, hv₁, hw₁, hcur₁⟩ := hPend_bary s₁ hs₁
    obtain ⟨hT₂, hv₂, hw₂, hcur₂⟩ := hPend_bary s₂ hs₂
    rw [hcur₁, hcur₂] at hxy
    exact hPend_wt_inj s₁ hs₁ s₂ hs₂ (hStar_max (T_of s₁) hT₁ hv₁ (w_of s₁) hw₁ (T_of s₂) hT₂ hv₂ (w_of s₂) hw₂ hxy)

  obtain ⟨hReg_end, hLend_cr, hLend_nf, hLend_ns⟩ :=
    hExtEnd P_end (by omega) hPend_xy_inj
  let L_end := extractCheckerboardLink [P_end] [0] 0
  have hSurf_end_zero : IsValidSurfLabeling [P_end] [0] 0 := by
    simpa [hPolys_end, hScs_end, hQ_end] using hSurf_end_raw
  have hLend_val : IsValidCheckerboardLink L_end :=
    (hExtValid [P_end] [0] 0 hReg_end hSurf_end_zero).1

  have hSurf_Pend : IsValidSurfLabeling [P_end] [0] (rawSliceNumSecond R X t_end) := by
    simpa [hPolys_end, hScs_end] using hSurf_end_raw
  have hEq_Pend : PermutedLinkEquiv
      (rawSlicePolys R X t_end) (rawSliceSurfComps R X t_end) (rawSliceNumSecond R X t_end)
      [P_end] [0] (rawSliceNumSecond R X t_end) := by
    rw [hPolys_end, hScs_end]
    exact perm_equiv_refl [P_end] [0] _ rfl

  have hEndSlabAvoid : ∀ v < N, (X v).2 < tpSeq (N - 2) ∨ t_end < (X v).2 := by
    intro v hv
    by_cases heq : v = v_max
    · subst heq; exact Or.inr ht_end_lt_max
    · exact Or.inl (hLower_lt_tp_last v hv heq)

  have hMov_slab_end : CheckerboardMovie (LpAt (N - 2)) L_end 0 := by
    have h := slab_movie (tpSeq (N - 2)) t_end (PpSeq (N - 2)) [P_end] (scspSeq (N - 2)) [0]
      htp_last_pos ht_end_gt hEndSlabAvoid ht_end_hi
      (hwSeq (N - 2) hs_last).2.2.2.1 hReg_end
      (hwSeq (N - 2) hs_last).2.2.2.2.2.1 hSurf_Pend
      (hwSeq (N - 2) hs_last).2.2.2.2.2.2.2.1 hEq_Pend
    rwa [hQ_end] at h

  have hMov_total : CheckerboardMovie L₀ L_end ((∑ s ∈ Finset.range (N - 1), dSeq s) + 0) :=
    movie_trans hMov_to_last hMov_slab_end

  
  have hListSumEq : ∀ (m : ℕ) (f : ℕ → ℤ),
      ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

  have hSumRangeN : ∑ v ∈ Finset.range N, gEuler v = 1 := by
    rw [← hListSumEq N gEuler]
    exact hEulerSum

  have hSumPerm : ∑ s ∈ Finset.range N, dSeq s = 1 := by
    rw [← Fin.sum_univ_eq_sum_range dSeq N]
    have h_eq : (∑ i : Fin N, dSeq i.val) = ∑ i : Fin N, gEuler (π i).val := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [dSeq, vSeq]
      rw [dif_pos i.isLt]
    rw [h_eq, Equiv.sum_comp π (fun j : Fin N => gEuler j.val),
      Fin.sum_univ_eq_sum_range gEuler N, hSumRangeN]

  have hN_succ : (N - 1) + 1 = N := by omega
  have hSplitSum : (∑ s ∈ Finset.range (N - 1), dSeq s) + dSeq (N - 1) = 1 := by
    rw [← Finset.sum_range_succ, hN_succ, hSumPerm]

  have hd_last : dSeq (N - 1) = 1 := by
    change (1 : ℤ) - ((plSignChanges R X v_max : ℤ) / 2) = 1
    rw [hc_vmax]
    decide

  have hDegZero : (∑ s ∈ Finset.range (N - 1), dSeq s) + 0 = 0 := by omega

  refine ⟨L₀, L_end, hL₀_cr, hL₀_nf, hL₀_ns, hLend_cr, hLend_nf, hLend_ns,
    hL₀_val, hLend_val, ?_⟩
  unfold CheckerboardMovieZeroChi
  rwa [hDegZero] at hMov_total


theorem canonical_cocycle_inner_orthogonality (L : CheckerboardLink)
    (hL : IsValidCheckerboardLink L) :
    (∀ o : List Bool × List Bool, IsValidLinkOri L o →
      0 < innerLinkLee L (canonicalCocycle L o) (canonicalCocycle L o)) ∧
    (∀ o₁ o₂ : List Bool × List Bool,
      IsValidLinkOri L o₁ → IsValidLinkOri L o₂ → o₁ ≠ o₂ →
      innerLinkLee L (canonicalCocycle L o₁) (canonicalCocycle L o₂) = 0) ∧
    (∀ (o : List Bool × List Bool) (b : LinkLeeGen → ℚ),
      IsValidLinkOri L o →
      innerLinkLee L (canonicalCocycle L o) (linkLeeDiff L b) = 0) :=
by
  
  have h_bool_eq_not : ∀ (a b : Bool), a = !b → b = !a := by
    intro a b h; subst h; cases b <;> rfl

  have h_bool_ne_not_self : ∀ (b : Bool), b = !b → False := by
    intro b h; cases b <;> cases h

  have h_beq_ne_of_ne : ∀ (b₁ b₂ c : Bool), b₁ ≠ b₂ → (b₁ == c) ≠ (b₂ == c) := by
    intro b₁ b₂ c hne
    cases b₁ <;> cases b₂ <;> cases c <;> simp at hne ⊢

  have h_ori_res_port : ∀ (f : ℕ → Bool) (r j : ℕ),
      j < 4 →
      f (4 * r + 2) = !f (4 * r) →
      f (4 * r + 3) = !f (4 * r + 1) →
      f (4 * r + (if f (4 * r) == f (4 * r + 1) then
          match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
        else
          match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2)) = !f (4 * r + j) := by
    intro f r j hj h2 h3
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      cases hb0 : f (4 * r) <;>
      cases hb1 : f (4 * r + 1) <;>
      simp [h2, h3, hb0, hb1]

  rcases hL with ⟨h_n0_or_wf, h_cb_len, h_frc_len, _, _, h_cb1, h_cb2, _⟩
  let D := L.crossings
  let n := D.length
  let cb : ℕ → Bool := fun p => L.cornerColor.getD p false

  
  have h_getD_eq_getElem : ∀ {α : Type} (xs : List α) (i : ℕ) (d : α) (h : i < xs.length),
      xs.getD i d = xs[i]'h := by
    intro α xs i d h
    simp [List.getD_eq_getElem?_getD, h]

  have h_getD_map_range : ∀ {α : Type} (m : ℕ) (g : ℕ → α) (p : ℕ) (d : α),
      p < m → ((List.range m).map g).getD p d = g p := by
    intro α m g p d hp
    simp [List.getD_eq_getElem?_getD, hp]

  have h_getD_rep_false : ∀ (m k : ℕ),
      (List.replicate m false).getD k false = false := by
    intro m k
    simp [List.getD_eq_getElem?_getD]

  have h_getD_set : ∀ (v : List Bool) (r k : ℕ) (b : Bool),
      r < v.length → (v.set r b).getD k false = if k = r then b else v.getD k false := by
    intro v r k b hr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hkr : k = r
    · subst hkr; simp [hr]
    · simp [hkr, Ne.symm hkr]

  have h_setCol_len : ∀ (C : List ℕ) (b : Bool) (fp : List Bool),
      (setCircleLabelFlat n C b fp).length = 4 * n := by
    intro C b fp
    simp [setCircleLabelFlat]

  have h_setCol_getD : ∀ (C : List ℕ) (b : Bool) (fp : List Bool) (p : ℕ),
      p < 4 * n →
      (setCircleLabelFlat n C b fp).getD p false = if p ∈ C then b else fp.getD p false := by
    intro C b fp p hp
    unfold setCircleLabelFlat
    rw [h_getD_map_range (4 * n) _ p false hp]
    by_cases hmem : p ∈ C
    · rw [List.contains_iff_mem.mpr hmem, if_pos rfl, if_pos hmem]
    · have hcont : C.contains p = false :=
        Bool.eq_false_iff.mpr (fun hc => hmem (List.contains_iff_mem.mp hc))
      rw [hcont, if_neg Bool.false_ne_true, if_neg hmem]

  have h_ext_bool_list : ∀ (xs ys : List Bool) (m : ℕ),
      xs.length = m → ys.length = m →
      (∀ i < m, xs.getD i false = ys.getD i false) → xs = ys := by
    intro xs ys m hlen1 hlen2 hpt
    apply List.ext_getElem (hlen1.trans hlen2.symm)
    intro i hi1 hi2
    have h := hpt i (hlen1 ▸ hi1)
    rwa [h_getD_eq_getElem xs i false hi1, h_getD_eq_getElem ys i false hi2] at h

  
  have h_cb_pred3 : ∀ p < 4 * n,
      cb (4 * (p / 4) + (p % 4 + 3) % 4) = !cb p := by
    intro p hp
    have hr : p / 4 < n := by omega
    let j3 := (p % 4 + 3) % 4
    have hj3 : j3 < 4 := by omega
    have h_step : cb (4 * (p / 4) + (j3 + 1) % 4) = !cb (4 * (p / 4) + j3) :=
      h_cb1 (p / 4) hr j3 hj3
    have h_idx : 4 * (p / 4) + (j3 + 1) % 4 = p := by omega
    rw [h_idx] at h_step
    exact h_bool_eq_not _ _ h_step

  have h_arcs_len : ∀ (cs : PlanarDiagram), (diagramAllArcsFlat cs).length = 4 * cs.length := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c tl ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢
        omega

  have h_perm_insert : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl [x]
    | cons y tl ih =>
        unfold insertSortedNat
        split_ifs
        · exact List.Perm.refl (x :: y :: tl)
        · exact (ih.cons y).trans (List.Perm.swap x y tl)

  have h_perm_sort : ∀ (xs : List ℕ), (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl []
    | cons x tl ih =>
        unfold sortNatList
        exact (h_perm_insert x (sortNatList tl)).trans (ih.cons x)

  have h_count_double_range : ∀ (m a : ℕ),
      ((List.range m).flatMap (fun k => [k + 1, k + 1])).count a =
        if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
    intro m a
    induction m with
    | zero =>
        simp only [List.range_zero, List.flatMap_nil, List.count_nil]
        split_ifs with h
        · omega
        · rfl
    | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.count_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases ha : a = m + 1
        · subst ha
          have h_not : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
          have h_yes : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
          rw [if_neg h_not, if_pos h_yes]
          simp
        · have h_neq : m + 1 ≠ a := Ne.symm ha
          have h_c0 : [m + 1, m + 1].count a = 0 := by
            simp [h_neq]
          rw [h_c0, add_zero]
          by_cases hm : 1 ≤ a ∧ a ≤ m
          · have hm' : 1 ≤ a ∧ a ≤ m + 1 := by omega
            rw [if_pos hm, if_pos hm']
          · have hm' : ¬ (1 ≤ a ∧ a ≤ m + 1) := by omega
            rw [if_neg hm, if_neg hm']

  have h_count_map_filter : ∀ (xs : List ℕ) (g : ℕ → ℕ) (a : ℕ),
      (xs.map g).count a = (xs.filter (fun q => g q == a)).length := by
    intro xs g a
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        rw [List.map_cons, List.count_cons, List.filter_cons, ih]
        by_cases h : g hd = a
        · simp [h]
        · have hb : (g hd == a) = false := beq_false_of_ne h
          simp [hb]

  have h_sigmaArc : ∀ p < 4 * n,
      sigmaArcFlat D p < 4 * n ∧
      sigmaArcFlat D (sigmaArcFlat D p) = p ∧
      cb (sigmaArcFlat D p) = !cb p := by
    intro p hp
    have hn_ne : n ≠ 0 := by omega
    have h_wf : isWellFormedDiagramBool D = true := by
      rcases h_n0_or_wf with ⟨hn0, _⟩ | ⟨hwf, _⟩
      · exact False.elim (hn_ne hn0)
      · exact hwf
    unfold isWellFormedDiagramBool at h_wf
    simp only [Bool.and_eq_true, beq_iff_eq] at h_wf
    have h_sort_eq : sortNatList (diagramAllArcsFlat D) =
        (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) := h_wf.2
    let arcs := diagramAllArcsFlat D
    have harcs_len : arcs.length = 4 * n := h_arcs_len D
    have harcs_count : ∀ a : ℕ, arcs.count a = if 1 ≤ a ∧ a ≤ 2 * n then 2 else 0 := by
      intro a
      have hp_eq := (h_perm_sort arcs).symm.count_eq a
      rw [hp_eq, h_sort_eq, h_count_double_range]
    have harcs_map : arcs = (List.range (4 * n)).map (fun q => arcs.getD q 0) := by
      apply List.ext_getElem (by simp [harcs_len])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      exact (h_getD_eq_getElem arcs i 0 hi1).symm
    have h_pair_for_lbl : ∀ q₀ < 4 * n,
        ∃ x y : ℕ, x ≠ y ∧
          ∀ q : ℕ, (q < 4 * n ∧ arcs.getD q 0 = arcs.getD q₀ 0) ↔ (q = x ∨ q = y) := by
      intro q₀ hq₀
      let lbl := arcs.getD q₀ 0
      have hq₀_len : q₀ < arcs.length := by omega
      have h_mem_lbl : lbl ∈ arcs := by
        have h_eq : lbl = arcs[q₀]'hq₀_len := h_getD_eq_getElem arcs q₀ 0 hq₀_len
        rw [h_eq]
        exact List.getElem_mem hq₀_len
      have h_pos_cnt : 0 < arcs.count lbl := List.count_pos_iff.mpr h_mem_lbl
      have h_cnt2 : arcs.count lbl = 2 := by
        have hc := harcs_count lbl
        split_ifs at hc with h_in
        · exact hc
        · rw [hc] at h_pos_cnt; omega
      let L_lbl := (List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)
      have hL_len : L_lbl.length = 2 := by
        have hm := congrArg (fun l => l.count lbl) harcs_map
        rw [h_cnt2, h_count_map_filter] at hm
        exact hm.symm
      have hL_nodup : L_lbl.Nodup := List.nodup_range.filter _
      have hL_mem : ∀ q : ℕ, q ∈ L_lbl ↔ q < 4 * n ∧ arcs.getD q 0 = lbl := by
        intro q
        simp only [L_lbl, List.mem_filter, List.mem_range, beq_iff_eq]
      rcases hL_eq : L_lbl with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
      · simp [hL_eq] at hL_len
      · simp [hL_eq] at hL_len
      · rw [hL_eq] at hL_nodup
        have hxy : x ≠ y := by simpa using hL_nodup
        refine ⟨x, y, hxy, ?_⟩
        intro q
        rw [← hL_mem q, hL_eq]
        simp
      · simp [hL_eq] at hL_len
    have h_step_arc : ∀ q₀ < 4 * n,
        sigmaArcFlat D q₀ < 4 * n ∧
        sigmaArcFlat D q₀ ≠ q₀ ∧
        arcs.getD (sigmaArcFlat D q₀) 0 = arcs.getD q₀ 0 := by
      intro q₀ hq₀
      obtain ⟨x, y, hxy, hiff⟩ := h_pair_for_lbl q₀ hq₀
      have hq₀_xy : q₀ = x ∨ q₀ = y := (hiff q₀).mp ⟨hq₀, rfl⟩
      let cand := if q₀ = x then y else x
      have hcand_xy : cand = x ∨ cand = y := by
        dsimp only [cand]
        by_cases hqx : q₀ = x
        · rw [if_pos hqx]; exact Or.inr rfl
        · rw [if_neg hqx]; exact Or.inl rfl
      have hcand_ne : cand ≠ q₀ := by
        dsimp only [cand]
        by_cases hqx : q₀ = x
        · rw [if_pos hqx]; omega
        · rw [if_neg hqx]; exact Ne.symm hqx
      have ⟨hcand_lt, hcand_lbl⟩ := (hiff cand).mpr hcand_xy
      dsimp only [sigmaArcFlat]
      cases hfind : (List.range (4 * D.length)).find?
          (fun q => (q != q₀) && ((diagramAllArcsFlat D).getD q 0 == (diagramAllArcsFlat D).getD q₀ 0)) with
      | none =>
          have hnone := List.find?_eq_none.mp hfind cand (List.mem_range.mpr hcand_lt)
          have htrue : ((cand != q₀) && (arcs.getD cand 0 == arcs.getD q₀ 0)) = true := by
            rw [hcand_lbl]
            simp [hcand_ne]
          exact False.elim (hnone htrue)
      | some z =>
          dsimp only
          have hz_lt : z < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hz_pred := List.find?_some hfind
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hz_pred
          exact ⟨hz_lt, hz_pred.1, hz_pred.2⟩
    obtain ⟨hz_lt, hz_ne, hz_lbl⟩ := h_step_arc p hp
    obtain ⟨hw_lt, hw_ne, hw_lbl⟩ := h_step_arc (sigmaArcFlat D p) hz_lt
    obtain ⟨x, y, hxy, hiff⟩ := h_pair_for_lbl p hp
    have hp_xy : p = x ∨ p = y := (hiff p).mp ⟨hp, rfl⟩
    have hz_xy : sigmaArcFlat D p = x ∨ sigmaArcFlat D p = y :=
      (hiff (sigmaArcFlat D p)).mp ⟨hz_lt, hz_lbl⟩
    have hw_xy : sigmaArcFlat D (sigmaArcFlat D p) = x ∨ sigmaArcFlat D (sigmaArcFlat D p) = y :=
      (hiff (sigmaArcFlat D (sigmaArcFlat D p))).mp ⟨hw_lt, hw_lbl.trans hz_lbl⟩
    have h_inv : sigmaArcFlat D (sigmaArcFlat D p) = p := by
      rcases hp_xy with rfl | rfl <;> rcases hz_xy with hz | hz <;> rcases hw_xy with hw | hw <;> omega
    have h_cb_arc : cb (sigmaArcFlat D p) = !cb p := by
      have hr : p / 4 < n := by omega
      have hj : p % 4 < 4 := by omega
      have h_eq_p : 4 * (p / 4) + p % 4 = p := by omega
      have h2 : cb (sigmaArcFlat D (4 * (p / 4) + p % 4)) = cb (4 * (p / 4) + (p % 4 + 3) % 4) :=
        h_cb2 (p / 4) hr (p % 4) hj
      rw [h_eq_p] at h2
      exact h2.trans (h_cb_pred3 p hp)
    exact ⟨hz_lt, h_inv, h_cb_arc⟩

  have h_sigmaRes_eval : ∀ (v : List Bool) (r j : ℕ), j < 4 →
      sigmaResFlat v (4 * r + j) = 4 * r +
        (if v.getD r false then
          match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
        else
          match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) := by
    intro v r j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · have hdiv : (4 * r + 0) / 4 = r := by omega
      have hmod : (4 * r + 0) % 4 = 0 := by omega
      unfold sigmaResFlat; dsimp only; rw [hdiv, hmod]; all_goals rfl
    · have hdiv : (4 * r + 1) / 4 = r := by omega
      have hmod : (4 * r + 1) % 4 = 1 := by omega
      unfold sigmaResFlat; dsimp only; rw [hdiv, hmod]; all_goals rfl
    · have hdiv : (4 * r + 2) / 4 = r := by omega
      have hmod : (4 * r + 2) % 4 = 2 := by omega
      unfold sigmaResFlat; dsimp only; rw [hdiv, hmod]; all_goals rfl
    · have hdiv : (4 * r + 3) / 4 = r := by omega
      have hmod : (4 * r + 3) % 4 = 3 := by omega
      unfold sigmaResFlat; dsimp only; rw [hdiv, hmod]; all_goals rfl

  have h_sigmaRes : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
      sigmaResFlat v p < 4 * n ∧
      sigmaResFlat v (sigmaResFlat v p) = p ∧
      cb (sigmaResFlat v p) = !cb p := by
    intro v p hp
    let r := p / 4
    let j := p % 4
    have hr : r < n := by omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    have hp_eq : p = 4 * r + j := by omega
    have hc0 : cb (4 * r + 1) = !cb (4 * r) := h_cb1 r hr 0 (by omega)
    have hc1 : cb (4 * r + 2) = !cb (4 * r + 1) := h_cb1 r hr 1 (by omega)
    have hc2 : cb (4 * r + 3) = !cb (4 * r + 2) := h_cb1 r hr 2 (by omega)
    have hc3 : cb (4 * r) = !cb (4 * r + 3) := h_cb1 r hr 3 (by omega)
    rw [hp_eq]
    rcases hj_cases with hj | hj | hj | hj <;> rw [hj] <;> cases hv : v.getD r false
    · have hs1 : sigmaResFlat v (4 * r + 0) = 4 * r + 1 := by rw [h_sigmaRes_eval v r 0 (by omega), hv]; rfl
      have hs2 : sigmaResFlat v (4 * r + 1) = 4 * r + 0 := by rw [h_sigmaRes_eval v r 1 (by omega), hv]; rfl
      rw [hs1, hs2]; exact ⟨by omega, rfl, hc0⟩
    · have hs1 : sigmaResFlat v (4 * r + 0) = 4 * r + 3 := by rw [h_sigmaRes_eval v r 0 (by omega), hv]; rfl
      have hs2 : sigmaResFlat v (4 * r + 3) = 4 * r + 0 := by rw [h_sigmaRes_eval v r 3 (by omega), hv]; rfl
      rw [hs1, hs2]; exact ⟨by omega, rfl, h_bool_eq_not _ _ hc3⟩
    · have hs1 : sigmaResFlat v (4 * r + 1) = 4 * r + 0 := by rw [h_sigmaRes_eval v r 1 (by omega), hv]; rfl
      have hs2 : sigmaResFlat v (4 * r + 0) = 4 * r + 1 := by rw [h_sigmaRes_eval v r 0 (by omega), hv]; rfl
      rw [hs1, hs2]; exact ⟨by omega, rfl, h_bool_eq_not _ _ hc0⟩
    · have hs1 : sigmaResFlat v (4 * r + 1) = 4 * r + 2 := by rw [h_sigmaRes_eval v r 1 (by omega), hv]; rfl
      have hs2 : sigmaResFlat v (4 * r + 2) = 4 * r + 1 := by rw [h_sigmaRes_eval v r 2 (by omega), hv]; rfl
      rw [hs1, hs2]; exact ⟨by omega, rfl, hc1⟩
    · have hs1 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by rw [h_sigmaRes_eval v r 2 (by omega), hv]; rfl
      have hs2 : sigmaResFlat v (4 * r + 3) = 4 * r + 2 := by rw [h_sigmaRes_eval v r 3 (by omega), hv]; rfl
      rw [hs1, hs2]; exact ⟨by omega, rfl, hc2⟩
    · have hs1 : sigmaResFlat v (4 * r + 2) = 4 * r + 1 := by rw [h_sigmaRes_eval v r 2 (by omega), hv]; rfl
      have hs2 : sigmaResFlat v (4 * r + 1) = 4 * r + 2 := by rw [h_sigmaRes_eval v r 1 (by omega), hv]; rfl
      rw [hs1, hs2]; exact ⟨by omega, rfl, h_bool_eq_not _ _ hc1⟩
    · have hs1 : sigmaResFlat v (4 * r + 3) = 4 * r + 2 := by rw [h_sigmaRes_eval v r 3 (by omega), hv]; rfl
      have hs2 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by rw [h_sigmaRes_eval v r 2 (by omega), hv]; rfl
      rw [hs1, hs2]; exact ⟨by omega, rfl, h_bool_eq_not _ _ hc2⟩
    · have hs1 : sigmaResFlat v (4 * r + 3) = 4 * r + 0 := by rw [h_sigmaRes_eval v r 3 (by omega), hv]; rfl
      have hs2 : sigmaResFlat v (4 * r + 0) = 4 * r + 3 := by rw [h_sigmaRes_eval v r 0 (by omega), hv]; rfl
      rw [hs1, hs2]; exact ⟨by omega, rfl, hc3⟩

  
  have h_mem_dedupNat : ∀ (xs : List ℕ) (y : ℕ), y ∈ dedupNat xs ↔ y ∈ xs := by
    intro xs
    induction xs with
    | nil =>
        intro y
        simp [dedupNat]
    | cons x tl ih =>
        intro y
        dsimp only [dedupNat]
        split_ifs with hcont
        · have hx_tl : x ∈ tl := (ih x).mp (List.contains_iff_mem.mp hcont)
          rw [ih y]
          simp only [List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun hyx => hyx ▸ hx_tl) id⟩
        · simp [List.mem_cons, ih y]

  let stepFinset : List Bool → Finset ℕ → Finset ℕ := fun v A =>
    A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat v)

  have h_step_toFinset : ∀ (v : List Bool) (xs : List ℕ),
      (leeStepPortFlat D v xs).toFinset = stepFinset v xs.toFinset := by
    intro v xs
    ext y
    simp only [List.mem_toFinset, leeStepPortFlat, h_mem_dedupNat, List.mem_append, List.mem_map,
      stepFinset, Finset.mem_union, Finset.mem_image]

  have h_iter_toFinset : ∀ (v : List Bool) (k : ℕ) (xs : List ℕ),
      (((leeStepPortFlat D v)^[k]) xs).toFinset = ((stepFinset v)^[k]) xs.toFinset := by
    intro v k xs
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h_step_toFinset, ih]

  have h_circle_toFinset : ∀ (v : List Bool) (p : ℕ),
      (circleOfFlat D v p).toFinset = ((stepFinset v)^[4 * n]) {p} := by
    intro v p
    unfold circleOfFlat
    rw [h_iter_toFinset]
    have h_sng : ([p] : List ℕ).toFinset = {p} := by simp
    rw [h_sng]

  have h_step_self_sub : ∀ (v : List Bool) (A : Finset ℕ), A ⊆ stepFinset v A := by
    intro v A x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

  have h_iter_mem_start : ∀ (v : List Bool) (p k : ℕ),
      p ∈ ((stepFinset v)^[k]) {p} := by
    intro v p k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact h_step_self_sub v _ ih

  have h_iter_ind : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
      ∀ (P : ℕ → Prop), P p →
      (∀ q < 4 * n, P q → P (sigmaArcFlat D q) ∧ P (sigmaResFlat v q)) →
      ∀ (k q : ℕ), q ∈ ((stepFinset v)^[k]) {p} → q < 4 * n ∧ P q := by
    intro v p hp P hPp hPstep k
    induction k with
    | zero =>
        intro q hq
        simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hq
        subst hq
        exact ⟨hp, hPp⟩
    | succ k ih =>
        intro q hq
        rw [Function.iterate_succ_apply'] at hq
        simp only [stepFinset, Finset.mem_union, Finset.mem_image] at hq
        rcases hq with (hq | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
        · exact ih q hq
        · obtain ⟨hx_lt, hxP⟩ := ih x hx
          exact ⟨(h_sigmaArc x hx_lt).1, (hPstep x hx_lt hxP).1⟩
        · obtain ⟨hx_lt, hxP⟩ := ih x hx
          exact ⟨(h_sigmaRes v x hx_lt).1, (hPstep x hx_lt hxP).2⟩

  have h_iter_least : ∀ (v : List Bool) (p : ℕ) (A : Finset ℕ),
      p ∈ A → stepFinset v A ⊆ A → ∀ k : ℕ, ((stepFinset v)^[k]) {p} ⊆ A := by
    intro v p A hpA hclosed k
    induction k with
    | zero =>
        intro x hx
        simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hx
        exact hx ▸ hpA
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro y hy
        apply hclosed
        simp only [stepFinset, Finset.mem_union, Finset.mem_image] at hy ⊢
        rcases hy with (hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
        · exact Or.inl (Or.inl (ih hy))
        · exact Or.inl (Or.inr ⟨x, ih hx, rfl⟩)
        · exact Or.inr ⟨x, ih hx, rfl⟩

  have h_circle_fixed : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
      stepFinset v ((circleOfFlat D v p).toFinset) = (circleOfFlat D v p).toFinset := by
    intro v p hp
    let iter : ℕ → Finset ℕ := fun k => ((stepFinset v)^[k]) {p}
    rw [h_circle_toFinset v p]
    change stepFinset v (iter (4 * n)) = iter (4 * n)
    by_contra h_neq
    have h_step_neq : ∀ j < 4 * n, iter (j + 1) ≠ iter j := by
      intro j hj h_eq_j
      have h_step_j : stepFinset v (iter j) = iter j := by
        have h1 : iter (j + 1) = stepFinset v (iter j) :=
          Function.iterate_succ_apply' (stepFinset v) j {p}
        exact h1.symm.trans h_eq_j
      have h_stab : ∀ m : ℕ, iter (j + m) = iter j := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            have h_idx : j + (m + 1) = (j + m) + 1 := by omega
            have h_it : iter (j + (m + 1)) = stepFinset v (iter (j + m)) := by
              dsimp only [iter]
              rw [h_idx]
              exact Function.iterate_succ_apply' (stepFinset v) (j + m) {p}
            rw [h_it, ihm, h_step_j]
      have h_at_4n : iter (4 * n) = iter j := by
        have h_4n : 4 * n = j + (4 * n - j) := by omega
        rw [h_4n]
        exact h_stab (4 * n - j)
      apply h_neq
      rw [h_at_4n, h_step_j]
    have h_card_lb : ∀ k ≤ 4 * n, k + 1 ≤ (iter k).card := by
      intro k hk
      induction k with
      | zero => simp [iter]
      | succ k ih =>
          have ihk := ih (by omega)
          have hsub : iter k ⊆ iter (k + 1) := by
            dsimp only [iter]
            rw [Function.iterate_succ_apply']
            exact h_step_self_sub v _
          have hssub : iter k ⊂ iter (k + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, (h_step_neq k (by omega)).symm⟩
          have hlt := Finset.card_lt_card hssub
          omega
    have h_sub_range : iter (4 * n) ⊆ Finset.range (4 * n) := by
      intro q hq
      exact Finset.mem_range.mpr
        ((h_iter_ind v p hp (fun _ => True) trivial (fun _ _ _ => ⟨trivial, trivial⟩) (4 * n) q hq).1)
    have h_card_ub : (iter (4 * n)).card ≤ 4 * n := by
      have hle := Finset.card_le_card h_sub_range
      simpa using hle
    have h_lb_4n := h_card_lb (4 * n) (le_refl _)
    omega

  have h_circle_props : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
      p ∈ circleOfFlat D v p ∧
      (∀ q ∈ circleOfFlat D v p,
        q < 4 * n ∧
        sigmaArcFlat D q ∈ circleOfFlat D v p ∧
        sigmaResFlat v q ∈ circleOfFlat D v p) ∧
      (∀ P : ℕ → Prop, P p →
        (∀ q < 4 * n, P q → P (sigmaArcFlat D q) ∧ P (sigmaResFlat v q)) →
        ∀ q ∈ circleOfFlat D v p, P q) := by
    intro v p hp
    have h_toFin := h_circle_toFinset v p
    refine ⟨?_, ?_, ?_⟩
    · rw [← List.mem_toFinset, h_toFin]
      exact h_iter_mem_start v p (4 * n)
    · intro q hq
      have hq_fin : q ∈ ((stepFinset v)^[4 * n]) {p} := by rwa [← h_toFin, List.mem_toFinset]
      have hq_lt : q < 4 * n :=
        (h_iter_ind v p hp (fun _ => True) trivial (fun _ _ _ => ⟨trivial, trivial⟩) (4 * n) q hq_fin).1
      have hfix := h_circle_fixed v p hp
      have hq_cf : q ∈ (circleOfFlat D v p).toFinset := List.mem_toFinset.mpr hq
      have harc_mem : sigmaArcFlat D q ∈ (circleOfFlat D v p).toFinset := by
        rw [← hfix]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq_cf))
      have hres_mem : sigmaResFlat v q ∈ (circleOfFlat D v p).toFinset := by
        rw [← hfix]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq_cf)
      exact ⟨hq_lt, List.mem_toFinset.mp harc_mem, List.mem_toFinset.mp hres_mem⟩
    · intro P hPp hPstep q hq
      have hq_fin : q ∈ ((stepFinset v)^[4 * n]) {p} := by rwa [← h_toFin, List.mem_toFinset]
      exact (h_iter_ind v p hp P hPp hPstep (4 * n) q hq_fin).2

  have h_circle_trans : ∀ (v : List Bool) (p q u : ℕ),
      p < 4 * n → q ∈ circleOfFlat D v p → u ∈ circleOfFlat D v q → u ∈ circleOfFlat D v p := by
    intro v p q u hp hqp huq
    have hfix : stepFinset v ((circleOfFlat D v p).toFinset) ⊆ (circleOfFlat D v p).toFinset := by
      rw [h_circle_fixed v p hp]
    have h_sub := h_iter_least v q ((circleOfFlat D v p).toFinset) (List.mem_toFinset.mpr hqp) hfix (4 * n)
    have hu_fin : u ∈ ((stepFinset v)^[4 * n]) {q} := by
      rwa [← h_circle_toFinset v q, List.mem_toFinset]
    exact List.mem_toFinset.mp (h_sub hu_fin)

  have h_circle_symm : ∀ (v : List Bool) (p q : ℕ),
      p < 4 * n → q < 4 * n → (q ∈ circleOfFlat D v p ↔ p ∈ circleOfFlat D v q) := by
    have h_dir : ∀ (v : List Bool) (p q : ℕ),
        p < 4 * n → q < 4 * n → q ∈ circleOfFlat D v p → p ∈ circleOfFlat D v q := by
      intro v p q hp hq hqp
      by_contra hp_not
      let Cq := (circleOfFlat D v q).toFinset
      let B := Finset.range (4 * n) \ Cq
      have hpB : p ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp, fun hc => hp_not (List.mem_toFinset.mp hc)⟩
      have hB_closed : stepFinset v B ⊆ B := by
        intro y hy
        simp only [stepFinset, Finset.mem_union, Finset.mem_image] at hy
        rcases hy with (hy | ⟨x, hxB, rfl⟩) | ⟨x, hxB, rfl⟩
        · exact hy
        · rcases Finset.mem_sdiff.mp hxB with ⟨hx_rg, hx_not_Cq⟩
          have hx_lt : x < 4 * n := Finset.mem_range.mp hx_rg
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (h_sigmaArc x hx_lt).1, ?_⟩
          intro harc_Cq
          have hx_in : sigmaArcFlat D (sigmaArcFlat D x) ∈ circleOfFlat D v q :=
            ((h_circle_props v q hq).2.1 _ (List.mem_toFinset.mp harc_Cq)).2.1
          rw [(h_sigmaArc x hx_lt).2.1] at hx_in
          exact hx_not_Cq (List.mem_toFinset.mpr hx_in)
        · rcases Finset.mem_sdiff.mp hxB with ⟨hx_rg, hx_not_Cq⟩
          have hx_lt : x < 4 * n := Finset.mem_range.mp hx_rg
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (h_sigmaRes v x hx_lt).1, ?_⟩
          intro hres_Cq
          have hx_in : sigmaResFlat v (sigmaResFlat v x) ∈ circleOfFlat D v q :=
            ((h_circle_props v q hq).2.1 _ (List.mem_toFinset.mp hres_Cq)).2.2
          rw [(h_sigmaRes v x hx_lt).2.1] at hx_in
          exact hx_not_Cq (List.mem_toFinset.mpr hx_in)
      have h_sub := h_iter_least v p B hpB hB_closed (4 * n)
      have hqp_fin : q ∈ ((stepFinset v)^[4 * n]) {p} := by
        rwa [← h_circle_toFinset v p, List.mem_toFinset]
      have hqB := h_sub hqp_fin
      have hqq : q ∈ Cq := List.mem_toFinset.mpr (h_circle_props v q hq).1
      exact (Finset.mem_sdiff.mp hqB).2 hqq
    intro v p q hp hq
    exact ⟨h_dir v p q hp hq, h_dir v q p hq hp⟩

  have h_sameCircle_fun_eq : ∀ (v : List Bool) (p q : ℕ),
      p < 4 * n → q ∈ circleOfFlat D v p →
      (fun u => sameCircleFlat D v q u) = (fun u => sameCircleFlat D v p u) := by
    intro v p q hp hqp
    have hq : q < 4 * n := ((h_circle_props v p hp).2.1 q hqp).1
    have hpq : p ∈ circleOfFlat D v q := (h_circle_symm v p q hp hq).mp hqp
    funext u
    unfold sameCircleFlat
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact ⟨fun huq => h_circle_trans v p q u hp hqp huq,
           fun hup => h_circle_trans v q p u hq hpq hup⟩

  have h_reps_props : ∀ v : List Bool,
      (circleRepsFlat D v).Nodup ∧
      (∀ rep ∈ circleRepsFlat D v, rep < 4 * n) ∧
      (∀ p < 4 * n, ∃ rep ∈ circleRepsFlat D v, p ∈ circleOfFlat D v rep) ∧
      (∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, ∀ x,
        x ∈ circleOfFlat D v r₁ → x ∈ circleOfFlat D v r₂ → r₁ = r₂) := by
    intro v
    let ports := List.range (4 * n)
    refine ⟨List.nodup_range.filter _, ?_, ?_, ?_⟩
    · intro rep hrep
      exact List.mem_range.mp (List.mem_filter.mp hrep).1
    · intro p hp
      cases hfind : ports.find? (fun q => sameCircleFlat D v p q) with
      | none =>
          have hnone := List.find?_eq_none.mp hfind p (List.mem_range.mpr hp)
          have hpp : sameCircleFlat D v p p = true :=
            List.contains_iff_mem.mpr (h_circle_props v p hp).1
          exact False.elim (hnone hpp)
      | some r₀ =>
          have hr₀_lt : r₀ < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hr₀_in : r₀ ∈ circleOfFlat D v p :=
            List.contains_iff_mem.mp (List.find?_some hfind)
          have hp_in_r₀ : p ∈ circleOfFlat D v r₀ :=
            (h_circle_symm v p r₀ hp hr₀_lt).mp hr₀_in
          have h_feq := h_sameCircle_fun_eq v p r₀ hp hr₀_in
          have hr₀_rep : r₀ ∈ circleRepsFlat D v := by
            unfold circleRepsFlat
            refine List.mem_filter.mpr ⟨List.mem_range.mpr hr₀_lt, ?_⟩
            change (ports.find? (fun q => sameCircleFlat D v r₀ q) == some r₀) = true
            rw [h_feq, hfind]
            simp
          exact ⟨r₀, hr₀_rep, hp_in_r₀⟩
    · intro r₁ hr₁ r₂ hr₂ x hxr₁ hxr₂
      rcases List.mem_filter.mp hr₁ with ⟨hr₁_rg, hr₁_f⟩
      rcases List.mem_filter.mp hr₂ with ⟨hr₂_rg, hr₂_f⟩
      have hr₁_lt : r₁ < 4 * n := List.mem_range.mp hr₁_rg
      have hr₂_lt : r₂ < 4 * n := List.mem_range.mp hr₂_rg
      have hx_lt : x < 4 * n := ((h_circle_props v r₁ hr₁_lt).2.1 x hxr₁).1
      have hr₁_x : r₁ ∈ circleOfFlat D v x := (h_circle_symm v r₁ x hr₁_lt hx_lt).mp hxr₁
      have hr₁_r₂ : r₁ ∈ circleOfFlat D v r₂ := h_circle_trans v r₂ x r₁ hr₂_lt hxr₂ hr₁_x
      have h_feq := h_sameCircle_fun_eq v r₂ r₁ hr₂_lt hr₁_r₂
      simp only [beq_iff_eq] at hr₁_f hr₂_f
      change ports.find? (fun q => sameCircleFlat D v r₁ q) = some r₁ at hr₁_f
      change ports.find? (fun q => sameCircleFlat D v r₂ q) = some r₂ at hr₂_f
      rw [h_feq, hr₂_f] at hr₁_f
      exact Option.some.inj hr₁_f.symm

  
  have h_allBoolLists : ∀ k : ℕ,
      (allBoolLists k).Nodup ∧ (∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k) := by
    intro k
    induction k with
    | zero =>
        refine ⟨List.nodup_singleton [], ?_⟩
        intro bs
        simp [allBoolLists, List.length_eq_zero_iff]
    | succ k ih =>
        rcases ih with ⟨ih_nodup, ih_mem⟩
        unfold allBoolLists
        refine ⟨?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨ih_nodup.map (fun _ _ h => List.cons.inj h |>.2),
                  ih_nodup.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
          intro x₁ hx₁ x₂ hx₂ heq
          rcases List.mem_map.mp hx₁ with ⟨a, _, rfl⟩
          rcases List.mem_map.mp hx₂ with ⟨b, _, rfl⟩
          cases heq
        · intro bs
          simp only [List.mem_append, List.mem_map]
          constructor
          · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩) <;> simp [(ih_mem tl).mp htl]
          · intro hlen
            rcases bs with _ | ⟨b, tl⟩
            · simp at hlen
            · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              have htl : tl ∈ allBoolLists k := (ih_mem tl).mpr hlen
              cases b
              · exact Or.inl ⟨tl, htl, rfl⟩
              · exact Or.inr ⟨tl, htl, rfl⟩

  have h_allCircleLabelings : ∀ v : List Bool,
      (allCircleLabelingsFlat D v).Nodup ∧
      (∀ fp : List Bool, fp ∈ allCircleLabelingsFlat D v ↔
        fp.length = 4 * n ∧
        ∀ rep ∈ circleRepsFlat D v, ∀ p ∈ circleOfFlat D v rep,
          fp.getD p false = fp.getD rep false) := by
    intro v
    obtain ⟨hreps_nodup, hreps_lt, hreps_cov, hreps_disj⟩ := h_reps_props v
    let stepFn : ℕ → List (List Bool) → List (List Bool) := fun rep acc =>
      let c := circleOfFlat D v rep
      acc.map (fun f => setCircleLabelFlat n c false f) ++
      acc.map (fun f => setCircleLabelFlat n c true f)
    have h_fold : ∀ (rs : List ℕ),
        rs.Nodup →
        (∀ r ∈ rs, r < 4 * n) →
        (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, ∀ x, x ∈ circleOfFlat D v r₁ → x ∈ circleOfFlat D v r₂ → r₁ = r₂) →
        let fl := rs.foldr stepFn [List.replicate (4 * n) false]
        fl.Nodup ∧
        (∀ fp : List Bool, fp ∈ fl ↔
          fp.length = 4 * n ∧
          (∀ r ∈ rs, ∀ p ∈ circleOfFlat D v r, fp.getD p false = fp.getD r false) ∧
          (∀ p < 4 * n, (∀ r ∈ rs, p ∉ circleOfFlat D v r) → fp.getD p false = false)) := by
      intro rs
      induction rs with
      | nil =>
          intro _ _ _
          refine ⟨List.nodup_singleton _, ?_⟩
          intro fp
          simp only [List.foldr_nil, List.mem_singleton]
          constructor
          · rintro rfl
            exact ⟨List.length_replicate,
                   fun r hr => False.elim (List.not_mem_nil hr),
                   fun p _ _ => h_getD_rep_false (4 * n) p⟩
          · rintro ⟨hlen, _, hzero⟩
            exact h_ext_bool_list fp (List.replicate (4 * n) false) (4 * n) hlen List.length_replicate
              (fun p hp => (hzero p hp (fun r hr => False.elim (List.not_mem_nil hr))).trans
                (h_getD_rep_false (4 * n) p).symm)
      | cons rep tl ih =>
          intro hrs_nodup hrs_lt hrs_disj
          rcases List.nodup_cons.mp hrs_nodup with ⟨hrep_not_tl, htl_nodup⟩
          have hrep_lt : rep < 4 * n := hrs_lt rep (by simp)
          have hrep_in_self : rep ∈ circleOfFlat D v rep := (h_circle_props v rep hrep_lt).1
          obtain ⟨ih_nodup, ih_mem⟩ := ih htl_nodup
            (fun r hr => hrs_lt r (by simp [hr]))
            (fun r₁ hr₁ r₂ hr₂ x hx1 hx2 => hrs_disj r₁ (by simp [hr₁]) r₂ (by simp [hr₂]) x hx1 hx2)
          let fl_tl := tl.foldr stepFn [List.replicate (4 * n) false]
          let c := circleOfFlat D v rep
          have h_disj_tl : ∀ r ∈ tl, ∀ x, x ∈ c → x ∈ circleOfFlat D v r → False := by
            intro r hr x hxc hxr
            have heq := hrs_disj rep (by simp) r (by simp [hr]) x hxc hxr
            subst heq
            exact hrep_not_tl hr
          have h_mem_step : ∀ fp : List Bool,
              fp ∈ stepFn rep fl_tl ↔
                fp.length = 4 * n ∧
                (∀ r ∈ rep :: tl, ∀ p ∈ circleOfFlat D v r, fp.getD p false = fp.getD r false) ∧
                (∀ p < 4 * n, (∀ r ∈ rep :: tl, p ∉ circleOfFlat D v r) → fp.getD p false = false) := by
            intro fp
            dsimp only [stepFn]
            simp only [List.mem_append, List.mem_map]
            constructor
            · have h_branch : ∀ (b : Bool) (f : List Bool), f ∈ fl_tl →
                  let fp' := setCircleLabelFlat n c b f
                  fp'.length = 4 * n ∧
                  (∀ r ∈ rep :: tl, ∀ p ∈ circleOfFlat D v r, fp'.getD p false = fp'.getD r false) ∧
                  (∀ p < 4 * n, (∀ r ∈ rep :: tl, p ∉ circleOfFlat D v r) → fp'.getD p false = false) := by
                intro b f hf
                obtain ⟨hf_len, hf_const, hf_out⟩ := (ih_mem f).mp hf
                refine ⟨h_setCol_len c b f, ?_, ?_⟩
                · intro r hr p hp_in
                  rcases List.mem_cons.mp hr with rfl | hr_tl
                  · have hp_lt : p < 4 * n := ((h_circle_props v r hrep_lt).2.1 p hp_in).1
                    rw [h_setCol_getD c b f p hp_lt, if_pos hp_in,
                        h_setCol_getD c b f r hrep_lt, if_pos hrep_in_self]
                  · have hr_lt : r < 4 * n := hrs_lt r (by simp [hr_tl])
                    have hp_lt : p < 4 * n := ((h_circle_props v r hr_lt).2.1 p hp_in).1
                    have hp_not_c : p ∉ c := fun hpc => h_disj_tl r hr_tl p hpc hp_in
                    have hr_not_c : r ∉ c := fun hrc => h_disj_tl r hr_tl r hrc (h_circle_props v r hr_lt).1
                    rw [h_setCol_getD c b f p hp_lt, if_neg hp_not_c,
                        h_setCol_getD c b f r hr_lt, if_neg hr_not_c]
                    exact hf_const r hr_tl p hp_in
                · intro p hp_lt hp_out
                  have hp_not_c : p ∉ c := hp_out rep (by simp)
                  rw [h_setCol_getD c b f p hp_lt, if_neg hp_not_c]
                  exact hf_out p hp_lt (fun r hr => hp_out r (by simp [hr]))
              rintro (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
              · exact h_branch false f hf
              · exact h_branch true f hf
            · rintro ⟨hfp_len, hfp_const, hfp_out⟩
              let b := fp.getD rep false
              let f₀ := setCircleLabelFlat n c false fp
              have hf₀_mem : f₀ ∈ fl_tl := by
                apply (ih_mem f₀).mpr
                refine ⟨h_setCol_len c false fp, ?_, ?_⟩
                · intro r hr_tl p hp_in
                  have hr_lt : r < 4 * n := hrs_lt r (by simp [hr_tl])
                  have hp_lt : p < 4 * n := ((h_circle_props v r hr_lt).2.1 p hp_in).1
                  have hp_not_c : p ∉ c := fun hpc => h_disj_tl r hr_tl p hpc hp_in
                  have hr_not_c : r ∉ c := fun hrc => h_disj_tl r hr_tl r hrc (h_circle_props v r hr_lt).1
                  dsimp only [f₀]
                  rw [h_setCol_getD c false fp p hp_lt, if_neg hp_not_c,
                      h_setCol_getD c false fp r hr_lt, if_neg hr_not_c]
                  exact hfp_const r (by simp [hr_tl]) p hp_in
                · intro p hp_lt hp_not_tl
                  dsimp only [f₀]
                  rw [h_setCol_getD c false fp p hp_lt]
                  by_cases hpc : p ∈ c
                  · rw [if_pos hpc]
                  · rw [if_neg hpc]
                    exact hfp_out p hp_lt (fun r hr => by
                      rcases List.mem_cons.mp hr with rfl | hr_tl
                      · exact hpc
                      · exact hp_not_tl r hr_tl)
              have h_eq_fp : setCircleLabelFlat n c b f₀ = fp := by
                apply h_ext_bool_list _ _ (4 * n) (h_setCol_len c b f₀) hfp_len
                intro p hp_lt
                rw [h_setCol_getD c b f₀ p hp_lt]
                by_cases hpc : p ∈ c
                · rw [if_pos hpc]
                  exact (hfp_const rep (by simp) p hpc).symm
                · rw [if_neg hpc]
                  dsimp only [f₀]
                  rw [h_setCol_getD c false fp p hp_lt, if_neg hpc]
              cases hb : b
              · rw [hb] at h_eq_fp
                exact Or.inl ⟨f₀, hf₀_mem, h_eq_fp⟩
              · rw [hb] at h_eq_fp
                exact Or.inr ⟨f₀, hf₀_mem, h_eq_fp⟩
          have h_inj_b : ∀ b : Bool,
              ∀ f₁ ∈ fl_tl, ∀ f₂ ∈ fl_tl,
                setCircleLabelFlat n c b f₁ = setCircleLabelFlat n c b f₂ → f₁ = f₂ := by
            intro b f₁ hf₁ f₂ hf₂ heq
            obtain ⟨hlen1, _, hout1⟩ := (ih_mem f₁).mp hf₁
            obtain ⟨hlen2, _, hout2⟩ := (ih_mem f₂).mp hf₂
            apply h_ext_bool_list f₁ f₂ (4 * n) hlen1 hlen2
            intro p hp_lt
            by_cases hpc : p ∈ c
            · have hp_not_tl : ∀ r ∈ tl, p ∉ circleOfFlat D v r :=
                fun r hr hpr => h_disj_tl r hr p hpc hpr
              rw [hout1 p hp_lt hp_not_tl, hout2 p hp_lt hp_not_tl]
            · have h_at := congrArg (fun l => l.getD p false) heq
              rwa [h_setCol_getD c b f₁ p hp_lt, if_neg hpc,
                   h_setCol_getD c b f₂ p hp_lt, if_neg hpc] at h_at
          have h_nodup_step : (stepFn rep fl_tl).Nodup := by
            dsimp only [stepFn]
            rw [List.nodup_append]
            refine ⟨ih_nodup.map_on (h_inj_b false), ih_nodup.map_on (h_inj_b true), ?_⟩
            intro x₁ hx₁ x₂ hx₂ heq
            rcases List.mem_map.mp hx₁ with ⟨f₁, _, rfl⟩
            rcases List.mem_map.mp hx₂ with ⟨f₂, _, rfl⟩
            have h_at := congrArg (fun l => l.getD rep false) heq
            rw [h_setCol_getD c false f₁ rep hrep_lt, if_pos hrep_in_self,
                h_setCol_getD c true f₂ rep hrep_lt, if_pos hrep_in_self] at h_at
            cases h_at
          exact ⟨h_nodup_step, h_mem_step⟩
    obtain ⟨hf_nodup, hf_mem⟩ := h_fold (circleRepsFlat D v) hreps_nodup hreps_lt hreps_disj
    refine ⟨hf_nodup, ?_⟩
    intro fp
    change fp ∈ (circleRepsFlat D v).foldr stepFn [List.replicate (4 * n) false] ↔ _
    rw [hf_mem fp]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      intro p hp_lt hp_none
      obtain ⟨rep, hrep, hp_in⟩ := hreps_cov p hp_lt
      exact False.elim (hp_none rep hrep hp_in)

  have h_nodup_flatMap : ∀ {α β : Type} (xs : List α) (F : α → List β),
      xs.Nodup →
      (∀ x ∈ xs, (F x).Nodup) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → ∀ y, y ∈ F x₁ → y ∈ F x₂ → False) →
      (xs.flatMap F).Nodup := by
    intro α β xs F hnodup hF hdisj
    induction xs with
    | nil => simp
    | cons x tl ih =>
        rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, htl_nodup⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hF x (by simp),
          ih htl_nodup (fun a ha => hF a (by simp [ha]))
            (fun a₁ ha₁ a₂ ha₂ hne => hdisj a₁ (by simp [ha₁]) a₂ (by simp [ha₂]) hne), ?_⟩
        intro y₁ hy₁ y₂ hy₂ heq
        subst heq
        rcases List.mem_flatMap.mp hy₂ with ⟨x₂, hx₂, hyx₂⟩
        have hne : x ≠ x₂ := fun heq => hx_not_mem (heq ▸ hx₂)
        exact hdisj x (by simp) x₂ (by simp [hx₂]) hne y₁ hy₁ hyx₂

  have h_allValidLeeGens :
      (allValidLeeGens D).Nodup ∧
      (∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true) := by
    refine ⟨?_, ?_⟩
    · unfold allValidLeeGens
      apply h_nodup_flatMap (allBoolLists n) _ (h_allBoolLists n).1
      · intro v _
        exact (h_allCircleLabelings v).1.map (fun _ _ h => Prod.mk.inj h |>.2)
      · intro v₁ _ v₂ _ hne g hg₁ hg₂
        rcases List.mem_map.mp hg₁ with ⟨f₁, _, rfl⟩
        rcases List.mem_map.mp hg₂ with ⟨f₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    · intro ⟨v, fp⟩
      unfold allValidLeeGens isValidLeeGen
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, List.mem_range]
      constructor
      · rintro ⟨v', hv'_mem, fp', hfp'_mem, rfl, rfl⟩
        have hv_len : v'.length = n := ((h_allBoolLists n).2 v').mp hv'_mem
        obtain ⟨hfp_len, hfp_const⟩ := ((h_allCircleLabelings v').2 fp').mp hfp'_mem
        refine ⟨⟨hv_len, hfp_len⟩, ?_⟩
        intro p hp
        obtain ⟨rep, hrep, hp_in⟩ := (h_reps_props v').2.2.1 p hp
        have hrep_lt : rep < 4 * n := (h_reps_props v').2.1 rep hrep
        have harc_in : sigmaArcFlat D p ∈ circleOfFlat D v' rep :=
          ((h_circle_props v' rep hrep_lt).2.1 p hp_in).2.1
        have hres_in : sigmaResFlat v' p ∈ circleOfFlat D v' rep :=
          ((h_circle_props v' rep hrep_lt).2.1 p hp_in).2.2
        rw [hfp_const rep hrep p hp_in, hfp_const rep hrep _ harc_in, hfp_const rep hrep _ hres_in]
        exact ⟨rfl, rfl⟩
      · rintro ⟨⟨hv_len, hfp_len⟩, h_inv⟩
        refine ⟨v, ((h_allBoolLists n).2 v).mpr hv_len, fp, ?_, rfl, rfl⟩
        apply ((h_allCircleLabelings v).2 fp).mpr ⟨hfp_len, ?_⟩
        intro rep hrep p hp_in
        have hrep_lt : rep < 4 * n := (h_reps_props v).2.1 rep hrep
        exact (h_circle_props v rep hrep_lt).2.2
          (fun q => fp.getD q false = fp.getD rep false) rfl
          (fun q hq hq_eq => ⟨(h_inv q hq).1.trans hq_eq, (h_inv q hq).2.trans hq_eq⟩)
          p hp_in

  have h_gens_spec :
      (allValidLinkLeeGens L).Nodup ∧
      (∀ g : LinkLeeGen, g ∈ allValidLinkLeeGens L ↔
        isValidLeeGen D (g.1, g.2.1) = true ∧ g.2.2.length = L.numFree) := by
    refine ⟨?_, ?_⟩
    · unfold allValidLinkLeeGens
      apply h_nodup_flatMap (allValidLeeGens D) _ h_allValidLeeGens.1
      · intro g _
        exact (h_allBoolLists L.numFree).1.map (fun _ _ h => by injection h with _ h2; injection h2)
      · intro ⟨v₁, fp₁⟩ _ ⟨v₂, fp₂⟩ _ hne x hx₁ hx₂
        rcases List.mem_map.mp hx₁ with ⟨ff₁, _, rfl⟩
        rcases List.mem_map.mp hx₂ with ⟨ff₂, _, heq⟩
        dsimp only at heq
        injection heq with hv hrest
        injection hrest with hfp _
        exact hne (Prod.ext hv.symm hfp.symm)
    · intro ⟨v, fp, ff⟩
      unfold allValidLinkLeeGens
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨v', fp'⟩, hg_mem, ff', hff_mem, rfl, rfl, rfl⟩
        exact ⟨(h_allValidLeeGens.2 (v', fp')).mp hg_mem,
               ((h_allBoolLists L.numFree).2 ff').mp hff_mem⟩
      · rintro ⟨hval, hff_len⟩
        exact ⟨(v, fp), (h_allValidLeeGens.2 (v, fp)).mpr hval,
               ff, ((h_allBoolLists L.numFree).2 ff).mpr hff_len, rfl, rfl, rfl⟩

  
  have h_portRightCol_eq : ∀ (o : List Bool × List Bool) (p : ℕ),
      p < 4 * n → portRightCol L o p = (o.1.getD p false == cb p) := by
    intro o p hp
    unfold portRightCol
    have h_pred := h_cb_pred3 p hp
    change (if o.1.getD p false then cb p else cb (4 * (p / 4) + (p % 4 + 3) % 4)) = _
    rw [h_pred]
    cases o.1.getD p false <;> cases cb p <;> rfl

  have h_oriRes_len : ∀ o : List Bool × List Bool, (oriRes L o).length = n := by
    intro o; simp [oriRes, n, D]

  have h_oriRes_getD : ∀ (o : List Bool × List Bool) (r : ℕ),
      r < n → (oriRes L o).getD r false = (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) := by
    intro o r hr
    unfold oriRes
    exact h_getD_map_range n _ r false hr

  have h_rightCol_props : ∀ o : List Bool × List Bool, IsValidLinkOri L o →
      (∀ p < 4 * n, ∀ q ∈ circleOfFlat D (oriRes L o) p,
        portRightCol L o q = portRightCol L o p) ∧
      (∀ r < n, portRightCol L o (4 * r + 2) = !portRightCol L o (4 * r)) := by
    intro o ⟨ho1_len, ho2_len, ho_arc, ho_opp⟩
    refine ⟨?_, ?_⟩
    · intro p hp q hq
      apply (h_circle_props (oriRes L o) p hp).2.2
        (fun u => portRightCol L o u = portRightCol L o p) rfl _ q hq
      intro u hu hu_eq
      have harc_lt : sigmaArcFlat D u < 4 * n := (h_sigmaArc u hu).1
      have harc_col : portRightCol L o (sigmaArcFlat D u) = portRightCol L o p := by
        rw [h_portRightCol_eq o (sigmaArcFlat D u) harc_lt, ← hu_eq, h_portRightCol_eq o u hu,
            ho_arc u hu, (h_sigmaArc u hu).2.2]
        cases o.1.getD u false <;> cases cb u <;> rfl
      have hres_lt : sigmaResFlat (oriRes L o) u < 4 * n := (h_sigmaRes (oriRes L o) u hu).1
      have hres_o1 : o.1.getD (sigmaResFlat (oriRes L o) u) false = !o.1.getD u false := by
        let r := u / 4
        let j := u % 4
        have hr : r < n := by omega
        have hj_lt : j < 4 := by omega
        have hu_eq_rj : u = 4 * r + j := by omega
        have hopp0 : o.1.getD (4 * r + 2) false = !o.1.getD (4 * r) false :=
          ho_opp r hr 0 (by omega)
        have hopp1 : o.1.getD (4 * r + 3) false = !o.1.getD (4 * r + 1) false :=
          ho_opp r hr 1 (by omega)
        have hvr := h_oriRes_getD o r hr
        rw [hu_eq_rj, h_sigmaRes_eval (oriRes L o) r j hj_lt, hvr]
        exact h_ori_res_port (fun k => o.1.getD k false) r j hj_lt hopp0 hopp1
      have hres_col : portRightCol L o (sigmaResFlat (oriRes L o) u) = portRightCol L o p := by
        rw [h_portRightCol_eq o (sigmaResFlat (oriRes L o) u) hres_lt, ← hu_eq,
            h_portRightCol_eq o u hu, hres_o1, (h_sigmaRes (oriRes L o) u hu).2.2]
        cases o.1.getD u false <;> cases cb u <;> rfl
      exact ⟨harc_col, hres_col⟩
    · intro r hr
      have hc0 : cb (4 * r + 1) = !cb (4 * r) := h_cb1 r hr 0 (by omega)
      have hc1 : cb (4 * r + 2) = !cb (4 * r + 1) := h_cb1 r hr 1 (by omega)
      have hopp0 : o.1.getD (4 * r + 2) false = !o.1.getD (4 * r) false :=
        ho_opp r hr 0 (by omega)
      rw [h_portRightCol_eq o (4 * r + 2) (by omega), h_portRightCol_eq o (4 * r) (by omega),
          hopp0, hc1, hc0]
      cases o.1.getD (4 * r) false <;> cases cb (4 * r) <;> rfl

  have h_prod_ones : ∀ {α : Type} (xs : List α), (xs.map (fun _ => (1 : ℚ))).prod = 1 := by
    intro α xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih, mul_one]

  have h_sum_zeros : ∀ {α : Type} (xs : List α), (xs.map (fun _ => (0 : ℚ))).sum = 0 := by
    intro α xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, add_zero]

  
  have h_clause1 : ∀ o : List Bool × List Bool, IsValidLinkOri L o →
      0 < innerLinkLee L (canonicalCocycle L o) (canonicalCocycle L o) := by
    intro o ho
    let v_o := oriRes L o
    let g₀ : LinkLeeGen := (v_o, List.replicate (4 * n) false, List.replicate L.numFree false)
    have hg₀_val : isValidLeeGen D (v_o, List.replicate (4 * n) false) = true := by
      unfold isValidLeeGen
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨h_oriRes_len o, List.length_replicate⟩, ?_⟩
      intro p _
      rw [h_getD_rep_false, h_getD_rep_false, h_getD_rep_false]
      exact ⟨rfl, rfl⟩
    have hg₀_mem : g₀ ∈ allValidLinkLeeGens L :=
      (h_gens_spec.2 g₀).mpr ⟨hg₀_val, List.length_replicate⟩
    have hs_g₀ : canonicalCocycle L o g₀ = 1 := by
      unfold canonicalCocycle
      have hcont : (allValidLinkLeeGens L).contains g₀ = true := List.contains_iff_mem.mpr hg₀_mem
      have hv_eq : (g₀.1 == oriRes L o) = true := beq_self_eq_true v_o
      rw [hcont, hv_eq]
      simp only [Bool.and_self, ↓reduceIte, g₀, h_getD_rep_false, Bool.and_false, Bool.false_eq_true]
      rw [h_prod_ones, h_prod_ones, mul_one]
    have h_sq_nonneg : ∀ (xs : List LinkLeeGen) (u : LinkLeeGen → ℚ),
        0 ≤ (xs.map (fun g => u g * u g)).sum := by
      intro xs u
      induction xs with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (mul_self_nonneg (u hd)) ih
    have h_sq_pos : ∀ (xs : List LinkLeeGen) (u : LinkLeeGen → ℚ),
        g₀ ∈ xs → 0 < u g₀ * u g₀ → 0 < (xs.map (fun g => u g * u g)).sum := by
      intro xs u hmem hpos
      induction xs with
      | nil => cases hmem
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact add_pos_of_pos_of_nonneg hpos (h_sq_nonneg tl u)
          · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (u hd)) (ih htl)
    exact h_sq_pos (allValidLinkLeeGens L) (canonicalCocycle L o) hg₀_mem (by rw [hs_g₀]; norm_num)

  
  let gs := allValidLinkLeeGens L

  have h_sum_neg : ∀ {α : Type} (xs : List α) (f : α → ℚ),
      (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
    intro α xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

  have h_inv_sum_zero : ∀ (ι : LinkLeeGen → LinkLeeGen) (f : LinkLeeGen → ℚ),
      (∀ g ∈ gs, ι g ∈ gs ∧ ι (ι g) = g) →
      (∀ g ∈ gs, f (ι g) = -f g) →
      (gs.map f).sum = 0 := by
    intro ι f hι hneg
    have h_inj : ∀ g₁ ∈ gs, ∀ g₂ ∈ gs, ι g₁ = ι g₂ → g₁ = g₂ := by
      intro g₁ hg₁ g₂ hg₂ heq
      calc g₁ = ι (ι g₁) := ((hι g₁ hg₁).2).symm
        _ = ι (ι g₂) := congrArg ι heq
        _ = g₂ := (hι g₂ hg₂).2
    have h_map_nodup : (gs.map ι).Nodup := h_gens_spec.1.map_on h_inj
    have h_perm : (gs.map ι).Perm gs := by
      rw [List.perm_ext_iff_of_nodup h_map_nodup h_gens_spec.1]
      intro x
      constructor
      · intro hx
        rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
        exact (hι g hg).1
      · intro hx
        exact List.mem_map.mpr ⟨ι x, (hι x hx).1, (hι x hx).2⟩
    have h_sum_eq : ((gs.map ι).map f).sum = (gs.map f).sum := (h_perm.map f).sum_eq
    have h_comp : (gs.map ι).map f = gs.map (fun g => -f g) := by
      rw [List.map_map]
      exact List.map_congr_left (fun g hg => hneg g hg)
    rw [h_comp, h_sum_neg] at h_sum_eq
    linarith

  have h_prod_flip_single : ∀ {α : Type} [DecidableEq α] (xs : List α) (x₀ : α) (F₁ F₂ : α → ℚ),
      xs.Nodup → x₀ ∈ xs → F₁ x₀ = -F₂ x₀ → (∀ x ∈ xs, x ≠ x₀ → F₁ x = F₂ x) →
      (xs.map F₁).prod = -(xs.map F₂).prod := by
    intro α _ xs x₀ F₁ F₂ hnodup hx₀ hflip hsame
    induction xs with
    | nil => cases hx₀
    | cons hd tl ih =>
        rcases List.nodup_cons.mp hnodup with ⟨hhd, htl⟩
        simp only [List.map_cons, List.prod_cons]
        by_cases heq : hd = x₀
        · subst heq
          have h_tl_eq : tl.map F₁ = tl.map F₂ :=
            List.map_congr_left (fun x hx => hsame x (by simp [hx]) (fun h => hhd (h ▸ hx)))
          rw [hflip, h_tl_eq]
          ring
        · have hx₀_tl : x₀ ∈ tl := by
            rcases List.mem_cons.mp hx₀ with rfl | hmem
            · exact False.elim (heq rfl)
            · exact hmem
          rw [hsame hd (by simp) heq,
              ih htl hx₀_tl (fun x hx hne => hsame x (by simp [hx]) hne)]
          ring

  have h_exists_diff_idx : ∀ (xs ys : List Bool) (m : ℕ),
      xs.length = m → ys.length = m → xs ≠ ys →
      ∃ i < m, xs.getD i false ≠ ys.getD i false := by
    intro xs ys m hlen1 hlen2 hne
    by_contra h_none
    refine hne (h_ext_bool_list xs ys m hlen1 hlen2 fun i hi => ?_)
    by_contra h_di
    exact h_none ⟨i, hi, h_di⟩

  
  have h_clause2 : ∀ o₁ o₂ : List Bool × List Bool,
      IsValidLinkOri L o₁ → IsValidLinkOri L o₂ → o₁ ≠ o₂ →
      innerLinkLee L (canonicalCocycle L o₁) (canonicalCocycle L o₂) = 0 := by
    intro o₁ o₂ ho₁ ho₂ hne_o
    unfold innerLinkLee
    change (gs.map (fun g => canonicalCocycle L o₁ g * canonicalCocycle L o₂ g)).sum = 0
    by_cases h_res : oriRes L o₁ = oriRes L o₂
    · let v₀ := oriRes L o₁
      by_cases h_free : o₁.2 = o₂.2
      · 
        have h_port_ne : o₁.1 ≠ o₂.1 := fun hp_eq => hne_o (Prod.ext hp_eq h_free)
        obtain ⟨p_star, hp_star_lt, hp_star_ne⟩ :=
          h_exists_diff_idx o₁.1 o₂.1 (4 * n) ho₁.1 ho₂.1 h_port_ne
        obtain ⟨p₀, hp₀_rep, hp_star_in⟩ := (h_reps_props v₀).2.2.1 p_star hp_star_lt
        have hp₀_lt : p₀ < 4 * n := (h_reps_props v₀).2.1 p₀ hp₀_rep
        have h_col1_eq : portRightCol L o₁ p_star = portRightCol L o₁ p₀ :=
          (h_rightCol_props o₁ ho₁).1 p₀ hp₀_lt p_star hp_star_in
        have h_col2_eq : portRightCol L o₂ p_star = portRightCol L o₂ p₀ := by
          have hp_star_in2 : p_star ∈ circleOfFlat D (oriRes L o₂) p₀ := by rwa [← h_res]
          exact (h_rightCol_props o₂ ho₂).1 p₀ hp₀_lt p_star hp_star_in2
        have h_col_ne : portRightCol L o₁ p₀ ≠ portRightCol L o₂ p₀ := by
          rw [← h_col1_eq, ← h_col2_eq, h_portRightCol_eq o₁ p_star hp_star_lt,
              h_portRightCol_eq o₂ p_star hp_star_lt]
          exact h_beq_ne_of_ne _ _ _ hp_star_ne
        let c₀ := circleOfFlat D v₀ p₀
        have hp₀_in_c₀ : p₀ ∈ c₀ := (h_circle_props v₀ p₀ hp₀_lt).1
        have h_flip_valid : ∀ (fp : List Bool),
            isValidLeeGen D (v₀, fp) = true →
            let fp' := setCircleLabelFlat n c₀ (!fp.getD p₀ false) fp
            isValidLeeGen D (v₀, fp') = true ∧
            setCircleLabelFlat n c₀ (!fp'.getD p₀ false) fp' = fp := by
          intro fp hval
          have hval_parts : v₀.length = n ∧ fp.length = 4 * n ∧
              ∀ p < 4 * n,
                fp.getD (sigmaArcFlat D p) false = fp.getD p false ∧
                fp.getD (sigmaResFlat v₀ p) false = fp.getD p false := by
            unfold isValidLeeGen at hval
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, and_assoc] at hval
            exact hval
          let fp' := setCircleLabelFlat n c₀ (!fp.getD p₀ false) fp
          have hfp'_val : isValidLeeGen D (v₀, fp') = true := by
            unfold isValidLeeGen
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
            refine ⟨⟨hval_parts.1, h_setCol_len c₀ _ fp⟩, ?_⟩
            intro q hq
            have hqa_lt : sigmaArcFlat D q < 4 * n := (h_sigmaArc q hq).1
            have hqr_lt : sigmaResFlat v₀ q < 4 * n := (h_sigmaRes v₀ q hq).1
            have hqa_iff : sigmaArcFlat D q ∈ c₀ ↔ q ∈ c₀ :=
              ⟨fun h_in => by have h2 := ((h_circle_props v₀ p₀ hp₀_lt).2.1 _ h_in).2.1; rwa [(h_sigmaArc q hq).2.1] at h2,
               fun h_in => ((h_circle_props v₀ p₀ hp₀_lt).2.1 q h_in).2.1⟩
            have hqr_iff : sigmaResFlat v₀ q ∈ c₀ ↔ q ∈ c₀ :=
              ⟨fun h_in => by have h2 := ((h_circle_props v₀ p₀ hp₀_lt).2.1 _ h_in).2.2; rwa [(h_sigmaRes v₀ q hq).2.1] at h2,
               fun h_in => ((h_circle_props v₀ p₀ hp₀_lt).2.1 q h_in).2.2⟩
            dsimp only [fp']
            rw [h_setCol_getD c₀ _ fp q hq, h_setCol_getD c₀ _ fp _ hqa_lt,
                h_setCol_getD c₀ _ fp _ hqr_lt]
            by_cases hqc : q ∈ c₀
            · rw [if_pos hqc, if_pos (hqa_iff.mpr hqc), if_pos (hqr_iff.mpr hqc)]
              exact ⟨rfl, rfl⟩
            · have hqa_not : sigmaArcFlat D q ∉ c₀ := fun h => hqc (hqa_iff.mp h)
              have hqr_not : sigmaResFlat v₀ q ∉ c₀ := fun h => hqc (hqr_iff.mp h)
              rw [if_neg hqc, if_neg hqa_not, if_neg hqr_not]
              exact hval_parts.2.2 q hq
          have hfp'_p₀ : fp'.getD p₀ false = !fp.getD p₀ false := by
            dsimp only [fp']
            rw [h_setCol_getD c₀ _ fp p₀ hp₀_lt, if_pos hp₀_in_c₀]
          have hfp_const_c₀ : ∀ q ∈ c₀, fp.getD q false = fp.getD p₀ false := by
            intro q hq_in
            exact (h_circle_props v₀ p₀ hp₀_lt).2.2
              (fun u => fp.getD u false = fp.getD p₀ false) rfl
              (fun u hu hu_eq => ⟨(hval_parts.2.2 u hu).1.trans hu_eq, (hval_parts.2.2 u hu).2.trans hu_eq⟩)
              q hq_in
          have hfp''_eq : setCircleLabelFlat n c₀ (!fp'.getD p₀ false) fp' = fp := by
            rw [hfp'_p₀, Bool.not_not]
            apply h_ext_bool_list _ _ (4 * n) (h_setCol_len c₀ _ fp') hval_parts.2.1
            intro q hq
            rw [h_setCol_getD c₀ _ fp' q hq]
            by_cases hqc : q ∈ c₀
            · rw [if_pos hqc]
              exact (hfp_const_c₀ q hqc).symm
            · rw [if_neg hqc]
              dsimp only [fp']
              rw [h_setCol_getD c₀ _ fp q hq, if_neg hqc]
          exact ⟨hfp'_val, hfp''_eq⟩
        let ι : LinkLeeGen → LinkLeeGen := fun g =>
          if g.1 == v₀ then
            (g.1, setCircleLabelFlat n c₀ (!g.2.1.getD p₀ false) g.2.1, g.2.2)
          else g
        apply h_inv_sum_zero ι
        · intro ⟨v, fp, ff⟩ hg
          obtain ⟨hval, hff_len⟩ := (h_gens_spec.2 (v, fp, ff)).mp hg
          dsimp only at hval hff_len
          dsimp only [ι]
          by_cases hv : v = v₀
          · subst hv
            obtain ⟨hfp'_val, hfp''_eq⟩ := h_flip_valid fp hval
            have hv_t : (v₀ == v₀) = true := beq_self_eq_true v₀
            rw [if_pos hv_t]
            dsimp only
            rw [if_pos hv_t, hfp''_eq]
            exact ⟨(h_gens_spec.2 (v₀, _, ff)).mpr ⟨hfp'_val, hff_len⟩, rfl⟩
          · have hv_be : ¬ ((v == v₀) = true) := by rw [beq_false_of_ne hv]; exact Bool.false_ne_true
            rw [if_neg hv_be, if_neg hv_be]
            exact ⟨hg, rfl⟩
        · intro ⟨v, fp, ff⟩ hg
          obtain ⟨hval, hff_len⟩ := (h_gens_spec.2 (v, fp, ff)).mp hg
          dsimp only at hval hff_len
          dsimp only [ι]
          by_cases hv : v = v₀
          · subst hv
            obtain ⟨hfp'_val, _⟩ := h_flip_valid fp hval
            simp only [beq_self_eq_true, ↓reduceIte]
            let fp' := setCircleLabelFlat n c₀ (!fp.getD p₀ false) fp
            have hg_cont : gs.contains (v₀, fp, ff) = true := List.contains_iff_mem.mpr hg
            have hg'_cont : gs.contains (v₀, fp', ff) = true :=
              List.contains_iff_mem.mpr ((h_gens_spec.2 (v₀, fp', ff)).mpr ⟨hfp'_val, hff_len⟩)
            unfold canonicalCocycle
            change (if gs.contains (v₀, fp', ff) && (v₀ == oriRes L o₁) then _ else 0) *
                   (if gs.contains (v₀, fp', ff) && (v₀ == oriRes L o₂) then _ else 0) =
                 -((if gs.contains (v₀, fp, ff) && (v₀ == oriRes L o₁) then _ else 0) *
                   (if gs.contains (v₀, fp, ff) && (v₀ == oriRes L o₂) then _ else 0))
            have hv1 : (v₀ == oriRes L o₁) = true := beq_self_eq_true v₀
            have hv2 : (v₀ == oriRes L o₂) = true := by rw [← h_res]; exact beq_self_eq_true v₀
            rw [hg_cont, hg'_cont, hv1, hv2]
            simp only [Bool.and_self, ↓reduceIte]
            have hfp'_p₀ : fp'.getD p₀ false = !fp.getD p₀ false := by
              dsimp only [fp']; rw [h_setCol_getD c₀ _ fp p₀ hp₀_lt, if_pos hp₀_in_c₀]
            have hfp'_other : ∀ p ∈ circleRepsFlat D v₀, p ≠ p₀ → fp'.getD p false = fp.getD p false := by
              intro p hp_rep hp_ne
              have hp_lt : p < 4 * n := (h_reps_props v₀).2.1 p hp_rep
              have hp_not_c₀ : p ∉ c₀ := fun hpc =>
                hp_ne ((h_reps_props v₀).2.2.2 p hp_rep p₀ hp₀_rep p (h_circle_props v₀ p hp_lt).1 hpc)
              dsimp only [fp']; rw [h_setCol_getD c₀ _ fp p hp_lt, if_neg hp_not_c₀]
            have h_pProd_effect : ∀ o : List Bool × List Bool,
                ((circleRepsFlat D v₀).map (fun p =>
                  if (!portRightCol L o p) && fp'.getD p false then (-1 : ℚ) else 1)).prod =
                (if portRightCol L o p₀ then 1 else -1) *
                  ((circleRepsFlat D v₀).map (fun p =>
                    if (!portRightCol L o p) && fp.getD p false then (-1 : ℚ) else 1)).prod := by
              intro o
              cases hc : portRightCol L o p₀
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
                apply h_prod_flip_single (circleRepsFlat D v₀) p₀ _ _
                  (h_reps_props v₀).1 hp₀_rep
                · rw [hc, hfp'_p₀]
                  cases fp.getD p₀ false <;> norm_num
                · intro p hp_rep hp_ne
                  rw [hfp'_other p hp_rep hp_ne]
              · simp only [↓reduceIte, one_mul]
                apply congrArg List.prod
                apply List.map_congr_left
                intro p hp_rep
                by_cases hp_eq : p = p₀
                · subst hp_eq
                  simp only [hc, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                · rw [hfp'_other p hp_rep hp_eq]
            rw [h_pProd_effect o₁, h_pProd_effect o₂]
            cases hc1 : portRightCol L o₁ p₀ <;> cases hc2 : portRightCol L o₂ p₀
            · exact False.elim (h_col_ne (hc1.trans hc2.symm))
            · simp only [Bool.false_eq_true, ↓reduceIte]; ring
            · simp only [Bool.false_eq_true, ↓reduceIte]; ring
            · exact False.elim (h_col_ne (hc1.trans hc2.symm))
          · have hv_be : (v == v₀) = false := beq_false_of_ne hv
            simp only [hv_be, Bool.false_eq_true, ↓reduceIte]
            have hs1_0 : canonicalCocycle L o₁ (v, fp, ff) = 0 := by
              unfold canonicalCocycle
              change (if _ && (v == v₀) then _ else 0) = 0
              simp only [hv_be, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hs1_0, zero_mul, neg_zero]
      · 
        obtain ⟨u₀, hu₀_lt, hu₀_ne⟩ :=
          h_exists_diff_idx o₁.2 o₂.2 L.numFree ho₁.2.1 ho₂.2.1 h_free
        have h_fcol_ne : freeRightCol L o₁ u₀ ≠ freeRightCol L o₂ u₀ :=
          h_beq_ne_of_ne _ _ _ hu₀_ne
        let ι : LinkLeeGen → LinkLeeGen := fun g =>
          (g.1, g.2.1, g.2.2.set u₀ (!g.2.2.getD u₀ false))
        apply h_inv_sum_zero ι
        · intro ⟨v, fp, ff⟩ hg
          obtain ⟨hval, hff_len⟩ := (h_gens_spec.2 (v, fp, ff)).mp hg
          dsimp only at hval hff_len
          dsimp only [ι]
          have hff'_len : (ff.set u₀ (!ff.getD u₀ false)).length = L.numFree := by
            simp only [List.length_set, hff_len]
          refine ⟨(h_gens_spec.2 (v, fp, _)).mpr ⟨hval, hff'_len⟩, ?_⟩
          have hu₀_ff : u₀ < ff.length := by omega
          have h_restore : (ff.set u₀ (!ff.getD u₀ false)).set u₀
              (!(ff.set u₀ (!ff.getD u₀ false)).getD u₀ false) = ff := by
            apply h_ext_bool_list _ _ L.numFree (by simp only [List.length_set, hff_len]) hff_len
            intro i hi
            rw [h_getD_set _ u₀ i _ (by simp only [List.length_set, hu₀_ff]),
                h_getD_set ff u₀ u₀ _ hu₀_ff, if_pos rfl, Bool.not_not]
            by_cases hi_eq : i = u₀
            · subst hi_eq; rw [if_pos rfl]
            · rw [if_neg hi_eq, h_getD_set ff u₀ i _ hu₀_ff, if_neg hi_eq]
          rw [h_restore]
        · intro ⟨v, fp, ff⟩ hg
          obtain ⟨hval, hff_len⟩ := (h_gens_spec.2 (v, fp, ff)).mp hg
          dsimp only at hval hff_len
          dsimp only [ι]
          let ff' := ff.set u₀ (!ff.getD u₀ false)
          by_cases hv : v = v₀
          · subst hv
            have hg_cont : gs.contains (v₀, fp, ff) = true := List.contains_iff_mem.mpr hg
            have hg'_cont : gs.contains (v₀, fp, ff') = true :=
              List.contains_iff_mem.mpr ((h_gens_spec.2 (v₀, fp, ff')).mpr ⟨hval, by simp only [ff', List.length_set, hff_len]⟩)
            unfold canonicalCocycle
            change (if gs.contains (v₀, fp, ff') && (v₀ == oriRes L o₁) then _ else 0) *
                   (if gs.contains (v₀, fp, ff') && (v₀ == oriRes L o₂) then _ else 0) =
                 -((if gs.contains (v₀, fp, ff) && (v₀ == oriRes L o₁) then _ else 0) *
                   (if gs.contains (v₀, fp, ff) && (v₀ == oriRes L o₂) then _ else 0))
            have hv1 : (v₀ == oriRes L o₁) = true := beq_self_eq_true v₀
            have hv2 : (v₀ == oriRes L o₂) = true := by rw [← h_res]; exact beq_self_eq_true v₀
            rw [hg_cont, hg'_cont, hv1, hv2]
            simp only [Bool.and_self, ↓reduceIte]
            have hu₀_ff : u₀ < ff.length := by omega
            have h_fProd_effect : ∀ o : List Bool × List Bool,
                ((List.range L.numFree).map (fun u =>
                  if (!freeRightCol L o u) && ff'.getD u false then (-1 : ℚ) else 1)).prod =
                (if freeRightCol L o u₀ then 1 else -1) *
                  ((List.range L.numFree).map (fun u =>
                    if (!freeRightCol L o u) && ff.getD u false then (-1 : ℚ) else 1)).prod := by
              intro o
              cases hc : freeRightCol L o u₀
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
                apply h_prod_flip_single (List.range L.numFree) u₀ _ _
                  List.nodup_range (List.mem_range.mpr hu₀_lt)
                · dsimp only [ff']
                  rw [hc, h_getD_set ff u₀ u₀ _ hu₀_ff, if_pos rfl]
                  cases ff.getD u₀ false <;> norm_num
                · intro u _ hu_ne
                  dsimp only [ff']
                  rw [h_getD_set ff u₀ u _ hu₀_ff, if_neg hu_ne]
              · simp only [↓reduceIte, one_mul]
                apply congrArg List.prod
                apply List.map_congr_left
                intro u _
                by_cases hu_eq : u = u₀
                · subst hu_eq
                  simp only [hc, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                · dsimp only [ff']
                  rw [h_getD_set ff u₀ u _ hu₀_ff, if_neg hu_eq]
            rw [h_fProd_effect o₁, h_fProd_effect o₂]
            cases hc1 : freeRightCol L o₁ u₀ <;> cases hc2 : freeRightCol L o₂ u₀
            · exact False.elim (h_fcol_ne (hc1.trans hc2.symm))
            · simp only [Bool.false_eq_true, ↓reduceIte]; ring
            · simp only [Bool.false_eq_true, ↓reduceIte]; ring
            · exact False.elim (h_fcol_ne (hc1.trans hc2.symm))
          · have hv_be : (v == oriRes L o₁) = false := beq_false_of_ne hv
            unfold canonicalCocycle
            simp only [hv_be, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul, neg_zero]
    · 
      have h_map_zero : gs.map (fun g => canonicalCocycle L o₁ g * canonicalCocycle L o₂ g) =
          gs.map (fun _ => (0 : ℚ)) := by
        apply List.map_congr_left
        intro g _
        by_cases hv1 : g.1 = oriRes L o₁
        · have hv2 : g.1 ≠ oriRes L o₂ := fun h2 => h_res (hv1.symm.trans h2)
          have hv2_be : (g.1 == oriRes L o₂) = false := beq_false_of_ne hv2
          have hs2 : canonicalCocycle L o₂ g = 0 := by
            unfold canonicalCocycle
            simp only [hv2_be, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hs2, mul_zero]
        · have hv1_be : (g.1 == oriRes L o₁) = false := beq_false_of_ne hv1
          have hs1 : canonicalCocycle L o₁ g = 0 := by
            unfold canonicalCocycle
            simp only [hv1_be, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hs1, zero_mul]
      rw [h_map_zero, h_sum_zeros]

  
  have h_sum_mul_left : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ),
      c * (xs.map f).sum = (xs.map (fun x => c * f x)).sum := by
    intro α c xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

  have h_sum_comm : ∀ {α β : Type} (xs : List α) (ys : List β) (F : α → β → ℚ),
      (xs.map (fun x => (ys.map (fun y => F x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => F x y)).sum)).sum := by
    intro α β xs ys F
    induction xs with
    | nil => exact (h_sum_zeros ys).symm
    | cons x tl ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

  have h_int_cast_sum : ∀ {α : Type} (xs : List α) (f : α → ℤ),
      (((xs.map f).sum : ℤ) : ℚ) = (xs.map (fun x => (f x : ℚ))).sum := by
    intro α xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]

  have h_sum_ite_single : ∀ (target : LinkLeeGen) (val : ℚ),
      target ∈ gs →
      (gs.map (fun g' => if g' = target then val else 0)).sum = val := by
    intro target val hmem
    have h_gen : ∀ (xs : List LinkLeeGen),
        xs.Nodup → target ∈ xs →
        (xs.map (fun g' => if g' = target then val else 0)).sum = val := by
      intro xs hnod htarget
      induction xs with
      | nil => cases htarget
      | cons hd tl ih =>
          rcases List.nodup_cons.mp hnod with ⟨hhd, htl⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases heq : hd = target
          · subst heq
            have h_tl_0 : (tl.map (fun g' => if g' = hd then val else 0)).sum = 0 := by
              rw [List.map_congr_left (g := fun _ => (0 : ℚ))]
              · exact h_sum_zeros tl
              · intro x hx
                have hne : x ≠ hd := fun h => hhd (h ▸ hx)
                rw [if_neg hne]
            rw [if_pos rfl, h_tl_0, add_zero]
          · have htarget_tl : target ∈ tl := by
              rcases List.mem_cons.mp htarget with rfl | hm
              · exact False.elim (heq rfl)
              · exact hm
            rw [if_neg heq, zero_add, ih htl htarget_tl]
    exact h_gen gs h_gens_spec.1 hmem

  have h_prod_extract_filter : ∀ (xs : List ℕ) (x₀ : ℕ) (F : ℕ → ℚ),
      xs.Nodup → x₀ ∈ xs →
      (xs.map F).prod = F x₀ * ((xs.filter (fun x => x != x₀)).map F).prod := by
    intro xs x₀ F hnod hx₀
    induction xs with
    | nil => cases hx₀
    | cons hd tl ih =>
        rcases List.nodup_cons.mp hnod with ⟨hhd, htl⟩
        simp only [List.map_cons, List.prod_cons, List.filter_cons]
        by_cases heq : hd = x₀
        · subst heq
          have h_flt_eq : tl.filter (fun x => x != hd) = tl := by
            apply List.filter_eq_self.mpr
            intro x hx
            exact bne_iff_ne.mpr (fun h => hhd (h ▸ hx))
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_flt_eq]
        · have hx₀_tl : x₀ ∈ tl := by
            rcases List.mem_cons.mp hx₀ with rfl | hm
            · exact False.elim (heq rfl)
            · exact hm
          have hbe : (hd != x₀) = true := bne_iff_ne.mpr heq
          simp only [hbe, ↓reduceIte, List.map_cons, List.prod_cons]
          rw [ih htl hx₀_tl]
          ring

  have h_even_of_cb_flip : ∀ (S : Finset ℕ) (τ : ℕ → ℕ),
      (∀ x ∈ S, τ x ∈ S ∧ τ (τ x) = x ∧ cb (τ x) = !cb x) →
      ∃ m : ℕ, S.card = 2 * m := by
    intro S τ hτ
    let P : ℕ → Prop := fun x => cb x = true
    have h_bij : (S.filter P).card = (S.filter (fun x => ¬ P x)).card := by
      apply Finset.card_bij' (fun x _ => τ x) (fun y _ => τ y)
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxP⟩
        obtain ⟨h1, _, h3⟩ := hτ x hxS
        exact Finset.mem_filter.mpr ⟨h1, by dsimp only [P] at hxP ⊢; rw [h3, hxP]; decide⟩
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hyP⟩
        obtain ⟨h1, _, h3⟩ := hτ y hyS
        refine Finset.mem_filter.mpr ⟨h1, ?_⟩
        dsimp only [P] at hyP ⊢
        rw [h3]
        cases hcy : cb y
        · rfl
        · exact False.elim (hyP hcy)
      · intro x hx; exact (hτ x (Finset.mem_filter.mp hx).1).2.1
      · intro y hy; exact (hτ y (Finset.mem_filter.mp hy).1).2.1
    have h_sum := Finset.card_filter_add_card_filter_not P (s := S)
    exact ⟨(S.filter P).card, by omega⟩

  have h_clause3 : ∀ (o : List Bool × List Bool) (b : LinkLeeGen → ℚ),
      IsValidLinkOri L o →
      innerLinkLee L (canonicalCocycle L o) (linkLeeDiff L b) = 0 := by
    intro o b ho
    obtain ⟨hColConst, hColOpp⟩ := h_rightCol_props o ho
    let s_o := canonicalCocycle L o
    let v_o := oriRes L o
    let col : ℕ → Bool := fun x => portRightCol L o x
    unfold innerLinkLee
    change (gs.map (fun g' => s_o g' * linkLeeDiff L b g')).sum = 0
    have h_expand_outer : gs.map (fun g' => s_o g' * linkLeeDiff L b g') =
        gs.map (fun g' => (gs.map (fun g => b g * (s_o g' * (linkLeeDiffCoeffInt L g g' : ℚ)))).sum) := by
      apply List.map_congr_left
      intro g' hg'
      unfold linkLeeDiff
      rw [List.contains_iff_mem.mpr hg']
      simp only [↓reduceIte]
      rw [h_sum_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro g _
      ring
    rw [h_expand_outer, h_sum_comm]
    have h_each_g : ∀ g ∈ gs,
        (gs.map (fun g' => s_o g' * (linkLeeDiffCoeffInt L g g' : ℚ))).sum = 0 := by
      intro ⟨v, fp, ff⟩ hg
      obtain ⟨hval, hff_len⟩ := (h_gens_spec.2 (v, fp, ff)).mp hg
      dsimp only at hval hff_len
      have hval_parts : v.length = n ∧ fp.length = 4 * n ∧
          ∀ p < 4 * n,
            fp.getD (sigmaArcFlat D p) false = fp.getD p false ∧
            fp.getD (sigmaResFlat v p) false = fp.getD p false := by
        unfold isValidLeeGen at hval
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, and_assoc] at hval
        exact hval
      have h_coeff_expand : ∀ g' : LinkLeeGen,
          s_o g' * (linkLeeDiffCoeffInt L (v, fp, ff) g' : ℚ) =
          ((List.range n).map (fun r =>
            s_o g' * (if ff == g'.2.2 then (leeEdgeCoeffInt D (v, fp) (g'.1, g'.2.1) r : ℚ) else 0))).sum := by
        intro g'
        unfold linkLeeDiffCoeffInt leeDiffCoeffInt
        rw [hval, ← h_sum_mul_left]
        simp only [↓reduceIte]
        congr 1
        by_cases hff_eq : ff = g'.2.2
        · have hbe : (ff == g'.2.2) = true := beq_iff_eq.mpr hff_eq
          rw [hbe]
          simp only [↓reduceIte]
          exact h_int_cast_sum (List.range n) (fun r => leeEdgeCoeffInt D (v, fp) (g'.1, g'.2.1) r)
        · have hbe : (ff == g'.2.2) = false := beq_false_of_ne hff_eq
          rw [hbe]
          simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
          exact (h_sum_zeros (List.range n)).symm
      rw [List.map_congr_left (fun g' _ => h_coeff_expand g'), h_sum_comm]
      have h_each_r : ∀ r ∈ List.range n,
          (gs.map (fun g' =>
            s_o g' * (if ff == g'.2.2 then (leeEdgeCoeffInt D (v, fp) (g'.1, g'.2.1) r : ℚ) else 0))).sum = 0 := by
        intro r hr_mem
        have hr : r < n := List.mem_range.mp hr_mem
        cases hvr : v.getD r false
        · 
          by_cases hv_set : v.set r true = v_o
          · 
            have hv_o_r : v_o.getD r false = true := by
              rw [← hv_set, h_getD_set v r r true (by omega), if_pos rfl]
            have h4r1_to_4r2 : 4 * r + 2 ∈ circleOfFlat D v_o (4 * r + 1) := by
              have hres_eq : sigmaResFlat v_o (4 * r + 1) = 4 * r + 2 := by
                rw [h_sigmaRes_eval v_o r 1 (by omega), hv_o_r]
                rfl
              rw [← hres_eq]
              exact ((h_circle_props v_o (4 * r + 1) (by omega)).2.1 (4 * r + 1)
                (h_circle_props v_o (4 * r + 1) (by omega)).1).2.2
            have h_col_4r1 : col (4 * r + 1) = !col (4 * r) := by
              have h1 : col (4 * r + 2) = col (4 * r + 1) :=
                hColConst (4 * r + 1) (by omega) (4 * r + 2) h4r1_to_4r2
              exact h1.symm.trans (hColOpp r hr)
            
            have h_same_true : sameCircleFlat D v (4 * r) (4 * r + 2) = true := by
              by_contra h_not_true
              have h_same_false : sameCircleFlat D v (4 * r) (4 * r + 2) = false :=
                Bool.eq_false_iff.mpr h_not_true
              have h_4r2_not_mem : 4 * r + 2 ∉ circleOfFlat D v (4 * r) := fun hm => by
                have hc : sameCircleFlat D v (4 * r) (4 * r + 2) = true :=
                  List.contains_iff_mem.mpr hm
                rw [h_same_false] at hc; cases hc
              have h_4r3_not_mem : 4 * r + 3 ∉ circleOfFlat D v (4 * r) := by
                intro hm3
                apply h_4r2_not_mem
                have hres3 : sigmaResFlat v (4 * r + 3) = 4 * r + 2 := by
                  rw [h_sigmaRes_eval v r 3 (by omega), hvr]
                  rfl
                rw [← hres3]
                exact ((h_circle_props v (4 * r) (by omega)).2.1 (4 * r + 3) hm3).2.2
              let C := (circleOfFlat D v (4 * r)).toFinset
              let A_pos := C.filter (fun x => col x = col (4 * r))
              let B_pos := A_pos.erase (4 * r)
              have h_4r_in_A : 4 * r ∈ A_pos :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (h_circle_props v (4 * r) (by omega)).1, rfl⟩
              have h_B_div_ne : ∀ x ∈ B_pos, x / 4 ≠ r := by
                intro x hxB
                rcases Finset.mem_erase.mp hxB with ⟨hx_ne_4r, hxA⟩
                rcases Finset.mem_filter.mp hxA with ⟨hxC, hx_col⟩
                have hx_mem : x ∈ circleOfFlat D v (4 * r) := List.mem_toFinset.mp hxC
                intro hdiv_eq
                have hx_cases : x = 4 * r ∨ x = 4 * r + 1 ∨ x = 4 * r + 2 ∨ x = 4 * r + 3 := by omega
                rcases hx_cases with rfl | rfl | rfl | rfl
                · exact hx_ne_4r rfl
                · exact h_bool_ne_not_self (col (4 * r)) (hx_col.symm.trans h_col_4r1)
                · exact h_4r2_not_mem hx_mem
                · exact h_4r3_not_mem hx_mem
              obtain ⟨m₁, hm₁⟩ := h_even_of_cb_flip A_pos (sigmaArcFlat D) (by
                intro x hxA
                rcases Finset.mem_filter.mp hxA with ⟨hxC, hx_col⟩
                have hx_mem : x ∈ circleOfFlat D v (4 * r) := List.mem_toFinset.mp hxC
                obtain ⟨hx_lt, harc_mem, _⟩ := (h_circle_props v (4 * r) (by omega)).2.1 x hx_mem
                have harc_in_vo : sigmaArcFlat D x ∈ circleOfFlat D v_o x :=
                  ((h_circle_props v_o x hx_lt).2.1 x (h_circle_props v_o x hx_lt).1).2.1
                have harc_col : col (sigmaArcFlat D x) = col (4 * r) :=
                  (hColConst x hx_lt (sigmaArcFlat D x) harc_in_vo).trans hx_col
                exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr harc_mem, harc_col⟩,
                       (h_sigmaArc x hx_lt).2.1, (h_sigmaArc x hx_lt).2.2⟩)
              obtain ⟨m₂, hm₂⟩ := h_even_of_cb_flip B_pos (sigmaResFlat v) (by
                intro x hxB
                have hdiv_ne : x / 4 ≠ r := h_B_div_ne x hxB
                rcases Finset.mem_erase.mp hxB with ⟨_, hxA⟩
                rcases Finset.mem_filter.mp hxA with ⟨hxC, hx_col⟩
                have hx_mem : x ∈ circleOfFlat D v (4 * r) := List.mem_toFinset.mp hxC
                obtain ⟨hx_lt, _, hres_mem⟩ := (h_circle_props v (4 * r) (by omega)).2.1 x hx_mem
                have h_res_eq_vo : sigmaResFlat v x = sigmaResFlat v_o x := by
                  unfold sigmaResFlat
                  have hv_vo_eq : v_o.getD (x / 4) false = v.getD (x / 4) false := by
                    rw [← hv_set, h_getD_set v r (x / 4) true (by omega), if_neg hdiv_ne]
                  dsimp only
                  rw [hv_vo_eq]
                have hres_in_vo : sigmaResFlat v_o x ∈ circleOfFlat D v_o x :=
                  ((h_circle_props v_o x hx_lt).2.1 x (h_circle_props v_o x hx_lt).1).2.2
                have hres_col : col (sigmaResFlat v x) = col (4 * r) := by
                  rw [h_res_eq_vo]
                  exact (hColConst x hx_lt (sigmaResFlat v_o x) hres_in_vo).trans hx_col
                have hres_ne_4r : sigmaResFlat v x ≠ 4 * r := by
                  intro heq4r
                  apply hdiv_ne
                  have hx_split : x = 4 * (x / 4) + x % 4 := by omega
                  rw [hx_split, h_sigmaRes_eval v (x / 4) (x % 4) (by omega)] at heq4r
                  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
                    cases hb_x : v.getD (x / 4) false <;>
                    rw [h, hb_x] at heq4r <;>
                    simp only [Bool.false_eq_true, ↓reduceIte] at heq4r <;>
                    omega
                refine ⟨Finset.mem_erase.mpr ⟨hres_ne_4r,
                  Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hres_mem, hres_col⟩⟩,
                  (h_sigmaRes v x hx_lt).2.1, (h_sigmaRes v x hx_lt).2.2⟩)
              have h_card_add := Finset.card_erase_add_one h_4r_in_A
              change B_pos.card + 1 = A_pos.card at h_card_add
              omega
            
            let c₁ := circleOfFlat D v_o (4 * r)
            let c₂ := circleOfFlat D v_o (4 * r + 1)
            have hc₁_disj_c₂ : ∀ x, x ∈ c₁ → x ∈ c₂ → False := by
              intro x hx1 hx2
              have hcol1 : col x = col (4 * r) := hColConst (4 * r) (by omega) x hx1
              have hcol2 : col x = !col (4 * r) :=
                (hColConst (4 * r + 1) (by omega) x hx2).trans h_col_4r1
              exact h_bool_ne_not_self (col (4 * r)) (hcol1.symm.trans hcol2)
            have h4r_in_c₁ : 4 * r ∈ c₁ := (h_circle_props v_o (4 * r) (by omega)).1
            have h4r3_in_c₁ : 4 * r + 3 ∈ c₁ := by
              have hres0 : sigmaResFlat v_o (4 * r) = 4 * r + 3 := by
                have h := h_sigmaRes_eval v_o r 0 (by omega)
                rw [Nat.add_zero, hv_o_r] at h
                exact h
              rw [← hres0]
              exact ((h_circle_props v_o (4 * r) (by omega)).2.1 (4 * r) h4r_in_c₁).2.2
            have h4r1_in_c₂ : 4 * r + 1 ∈ c₂ := (h_circle_props v_o (4 * r + 1) (by omega)).1
            have h4r2_in_c₂ : 4 * r + 2 ∈ c₂ := h4r1_to_4r2
            let fout : Bool → Bool → List Bool := fun β₁ β₂ =>
              setCircleLabelFlat n c₁ β₁ (setCircleLabelFlat n c₂ β₂ fp)
            have hfout_getD : ∀ (β₁ β₂ : Bool) (p : ℕ), p < 4 * n →
                (fout β₁ β₂).getD p false =
                  if p ∈ c₁ then β₁ else if p ∈ c₂ then β₂ else fp.getD p false := by
              intro β₁ β₂ p hp
              dsimp only [fout]
              rw [h_setCol_getD c₁ β₁ _ p hp, h_setCol_getD c₂ β₂ fp p hp]
            have hfout_mem : ∀ β₁ β₂ : Bool, (v_o, fout β₁ β₂, ff) ∈ gs := by
              intro β₁ β₂
              apply (h_gens_spec.2 (v_o, fout β₁ β₂, ff)).mpr ⟨?_, hff_len⟩
              unfold isValidLeeGen
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
              refine ⟨⟨h_oriRes_len o, h_setCol_len c₁ β₁ _⟩, ?_⟩
              intro p hp
              have hqa_lt : sigmaArcFlat D p < 4 * n := (h_sigmaArc p hp).1
              have hqr_lt : sigmaResFlat v_o p < 4 * n := (h_sigmaRes v_o p hp).1
              have hc₁_arc : sigmaArcFlat D p ∈ c₁ ↔ p ∈ c₁ :=
                ⟨fun h => by have h2 := ((h_circle_props v_o (4 * r) (by omega)).2.1 _ h).2.1; rwa [(h_sigmaArc p hp).2.1] at h2,
                 fun h => ((h_circle_props v_o (4 * r) (by omega)).2.1 p h).2.1⟩
              have hc₁_res : sigmaResFlat v_o p ∈ c₁ ↔ p ∈ c₁ :=
                ⟨fun h => by have h2 := ((h_circle_props v_o (4 * r) (by omega)).2.1 _ h).2.2; rwa [(h_sigmaRes v_o p hp).2.1] at h2,
                 fun h => ((h_circle_props v_o (4 * r) (by omega)).2.1 p h).2.2⟩
              have hc₂_arc : sigmaArcFlat D p ∈ c₂ ↔ p ∈ c₂ :=
                ⟨fun h => by have h2 := ((h_circle_props v_o (4 * r + 1) (by omega)).2.1 _ h).2.1; rwa [(h_sigmaArc p hp).2.1] at h2,
                 fun h => ((h_circle_props v_o (4 * r + 1) (by omega)).2.1 p h).2.1⟩
              have hc₂_res : sigmaResFlat v_o p ∈ c₂ ↔ p ∈ c₂ :=
                ⟨fun h => by have h2 := ((h_circle_props v_o (4 * r + 1) (by omega)).2.1 _ h).2.2; rwa [(h_sigmaRes v_o p hp).2.1] at h2,
                 fun h => ((h_circle_props v_o (4 * r + 1) (by omega)).2.1 p h).2.2⟩
              rw [hfout_getD β₁ β₂ p hp, hfout_getD β₁ β₂ _ hqa_lt, hfout_getD β₁ β₂ _ hqr_lt]
              by_cases hpc₁ : p ∈ c₁
              · rw [if_pos hpc₁, if_pos (hc₁_arc.mpr hpc₁), if_pos (hc₁_res.mpr hpc₁)]
                exact ⟨rfl, rfl⟩
              · have hqa_not1 : sigmaArcFlat D p ∉ c₁ := fun h => hpc₁ (hc₁_arc.mp h)
                have hqr_not1 : sigmaResFlat v_o p ∉ c₁ := fun h => hpc₁ (hc₁_res.mp h)
                rw [if_neg hpc₁, if_neg hqa_not1, if_neg hqr_not1]
                by_cases hpc₂ : p ∈ c₂
                · rw [if_pos hpc₂, if_pos (hc₂_arc.mpr hpc₂), if_pos (hc₂_res.mpr hpc₂)]
                  exact ⟨rfl, rfl⟩
                · have hqa_not2 : sigmaArcFlat D p ∉ c₂ := fun h => hpc₂ (hc₂_arc.mp h)
                  have hqr_not2 : sigmaResFlat v_o p ∉ c₂ := fun h => hpc₂ (hc₂_res.mp h)
                  rw [if_neg hpc₂, if_neg hqa_not2, if_neg hqr_not2]
                  have hp_div_ne : p / 4 ≠ r := by
                    intro hdiv
                    have hp_cases : p = 4 * r ∨ p = 4 * r + 1 ∨ p = 4 * r + 2 ∨ p = 4 * r + 3 := by omega
                    rcases hp_cases with rfl | rfl | rfl | rfl
                    · exact hpc₁ h4r_in_c₁
                    · exact hpc₂ h4r1_in_c₂
                    · exact hpc₂ h4r2_in_c₂
                    · exact hpc₁ h4r3_in_c₁
                  have hqr_eq : sigmaResFlat v_o p = sigmaResFlat v p := by
                    unfold sigmaResFlat
                    dsimp only
                    rw [← hv_set, h_getD_set v r (p / 4) true (by omega), if_neg hp_div_ne]
                  rw [hqr_eq]
                  exact hval_parts.2.2 p hp
            
            let b0 := fp.getD (4 * r) false
            let β₁₁ := if b0 then true else false
            let β₂₁ := false
            let β₁₂ := if b0 then false else true
            let β₂₂ := true
            let g₁' : LinkLeeGen := (v_o, fout β₁₁ β₂₁, ff)
            let g₂' : LinkLeeGen := (v_o, fout β₁₂ β₂₂, ff)
            let sgn : ℚ := (koszulSignInt v r : ℚ)
            have h_summand_eq : ∀ g' : LinkLeeGen,
                s_o g' * (if ff == g'.2.2 then (leeEdgeCoeffInt D (v, fp) (g'.1, g'.2.1) r : ℚ) else 0) =
                (if g' = g₁' then s_o g₁' * sgn else 0) +
                (if g' = g₂' then s_o g₂' * sgn else 0) := by
              intro ⟨w₁, w₂, w₃⟩
              dsimp only [leeEdgeCoeffInt]
              rw [hvr]
              simp only [Bool.false_eq_true, ↓reduceIte, hv_set, h_same_true, Bool.not_true]
              have h_edge_split :
                  (if b0 then
                    (if (w₁, w₂) == (v_o, fout true false) then koszulSignInt v r else 0) +
                    (if (w₁, w₂) == (v_o, fout false true) then koszulSignInt v r else 0)
                  else
                    (if (w₁, w₂) == (v_o, fout false false) then koszulSignInt v r else 0) +
                    (if (w₁, w₂) == (v_o, fout true true) then koszulSignInt v r else 0)) =
                  (if (w₁, w₂) == (v_o, fout β₁₁ β₂₁) then koszulSignInt v r else 0) +
                  (if (w₁, w₂) == (v_o, fout β₁₂ β₂₂) then koszulSignInt v r else 0) := by
                cases hb0 : b0 <;> simp only [β₁₁, β₂₁, β₁₂, β₂₂, hb0, Bool.false_eq_true, ↓reduceIte]
              change s_o (w₁, w₂, w₃) * (if ff == w₃ then ((_ : ℤ) : ℚ) else 0) = _
              rw [h_edge_split]
              push_cast
              by_cases hw3 : ff = w₃
              · subst hw3
                simp only [beq_self_eq_true, ↓reduceIte, mul_add]
                congr 1
                · by_cases hw12 : (w₁, w₂) = (v_o, fout β₁₁ β₂₁)
                  · rcases Prod.mk.inj hw12 with ⟨rfl, rfl⟩
                    simp only [beq_self_eq_true, ↓reduceIte, g₁', sgn]
                  · have hbe : ((w₁, w₂) == (v_o, fout β₁₁ β₂₁)) = false := beq_false_of_ne hw12
                    have hne_g : (w₁, w₂, ff) ≠ g₁' := fun h =>
                      hw12 (Prod.ext (by injection h) (by injection h with _ h2; injection h2))
                    simp only [hbe, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero, if_neg hne_g]
                · by_cases hw12 : (w₁, w₂) = (v_o, fout β₁₂ β₂₂)
                  · rcases Prod.mk.inj hw12 with ⟨rfl, rfl⟩
                    simp only [beq_self_eq_true, ↓reduceIte, g₂', sgn]
                  · have hbe : ((w₁, w₂) == (v_o, fout β₁₂ β₂₂)) = false := beq_false_of_ne hw12
                    have hne_g : (w₁, w₂, ff) ≠ g₂' := fun h =>
                      hw12 (Prod.ext (by injection h) (by injection h with _ h2; injection h2))
                    simp only [hbe, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero, if_neg hne_g]
              · have hbe3 : (ff == w₃) = false := beq_false_of_ne hw3
                have hne1 : (w₁, w₂, w₃) ≠ g₁' := fun h =>
                  hw3 (by injection h with _ h2; injection h2 with _ h3; exact h3.symm)
                have hne2 : (w₁, w₂, w₃) ≠ g₂' := fun h =>
                  hw3 (by injection h with _ h2; injection h2 with _ h3; exact h3.symm)
                simp only [hbe3, Bool.false_eq_true, ↓reduceIte, mul_zero, if_neg hne1, if_neg hne2, add_zero]
            rw [List.map_congr_left (fun g' _ => h_summand_eq g'), List.sum_map_add,
                h_sum_ite_single g₁' (s_o g₁' * sgn) (hfout_mem β₁₁ β₂₁),
                h_sum_ite_single g₂' (s_o g₂' * sgn) (hfout_mem β₁₂ β₂₂)]
            suffices h_pair_cancel : s_o g₁' + s_o g₂' = 0 by
              calc s_o g₁' * sgn + s_o g₂' * sgn = (s_o g₁' + s_o g₂') * sgn := by ring
                _ = 0 := by rw [h_pair_cancel, zero_mul]
            
            obtain ⟨hreps_nodup, hreps_lt, hreps_cov, hreps_disj⟩ := h_reps_props v_o
            obtain ⟨p₁, hp₁_rep, h4r_in_p₁⟩ := hreps_cov (4 * r) (by omega)
            obtain ⟨p₂, hp₂_rep, h4r1_in_p₂⟩ := hreps_cov (4 * r + 1) (by omega)
            have hp₁_lt : p₁ < 4 * n := hreps_lt p₁ hp₁_rep
            have hp₂_lt : p₂ < 4 * n := hreps_lt p₂ hp₂_rep
            have hp₁_in_c₁ : p₁ ∈ c₁ := (h_circle_symm v_o p₁ (4 * r) hp₁_lt (by omega)).mp h4r_in_p₁
            have hp₂_in_c₂ : p₂ ∈ c₂ := (h_circle_symm v_o p₂ (4 * r + 1) hp₂_lt (by omega)).mp h4r1_in_p₂
            have hp₁_ne_p₂ : p₁ ≠ p₂ := fun heq => hc₁_disj_c₂ p₁ hp₁_in_c₁ (heq ▸ hp₂_in_c₂)
            have hp₂_not_c₁ : p₂ ∉ c₁ := fun h => hc₁_disj_c₂ p₂ h hp₂_in_c₂
            have hcol_p₁ : col p₁ = col (4 * r) := hColConst (4 * r) (by omega) p₁ hp₁_in_c₁
            have hcol_p₂ : col p₂ = !col p₁ :=
              (hColConst (4 * r + 1) (by omega) p₂ hp₂_in_c₂).trans (h_col_4r1.trans (congrArg Bool.not hcol_p₁.symm))
            let reps₁ := (circleRepsFlat D v_o).filter (fun p => p != p₁)
            let reps₂ := reps₁.filter (fun p => p != p₂)
            have hp₂_in_reps₁ : p₂ ∈ reps₁ :=
              List.mem_filter.mpr ⟨hp₂_rep, bne_iff_ne.mpr hp₁_ne_p₂.symm⟩
            have h_other_reps : ∀ p ∈ reps₂, p ∉ c₁ ∧ p ∉ c₂ := by
              intro p hp_mem2
              rcases List.mem_filter.mp hp_mem2 with ⟨hp_mem1, hp_ne2_be⟩
              rcases List.mem_filter.mp hp_mem1 with ⟨hp_rep, hp_ne1_be⟩
              have hp_ne1 : p ≠ p₁ := bne_iff_ne.mp hp_ne1_be
              have hp_ne2 : p ≠ p₂ := bne_iff_ne.mp hp_ne2_be
              have hp_lt : p < 4 * n := hreps_lt p hp_rep
              refine ⟨?_, ?_⟩
              · intro hpc₁
                have hp_in_p₁ : p ∈ circleOfFlat D v_o p₁ :=
                  h_circle_trans v_o p₁ (4 * r) p hp₁_lt h4r_in_p₁ hpc₁
                exact hp_ne1 (hreps_disj p hp_rep p₁ hp₁_rep p (h_circle_props v_o p hp_lt).1 hp_in_p₁)
              · intro hpc₂
                have hp_in_p₂ : p ∈ circleOfFlat D v_o p₂ :=
                  h_circle_trans v_o p₂ (4 * r + 1) p hp₂_lt h4r1_in_p₂ hpc₂
                exact hp_ne2 (hreps_disj p hp_rep p₂ hp₂_rep p (h_circle_props v_o p hp_lt).1 hp_in_p₂)
            let φ : Bool → Bool → ℚ := fun c β => if (!c) && β then -1 else 1
            let R_tail : ℚ :=
              (reps₂.map (fun p => φ (col p) (fp.getD p false))).prod *
              ((List.range L.numFree).map (fun u =>
                if (!freeRightCol L o u) && ff.getD u false then (-1 : ℚ) else 1)).prod
            have hs_eval : ∀ β₁ β₂ : Bool,
                s_o (v_o, fout β₁ β₂, ff) =
                  φ (col p₁) β₁ * φ (!col p₁) β₂ * R_tail := by
              intro β₁ β₂
              dsimp only [s_o, R_tail]
              unfold canonicalCocycle
              rw [List.contains_iff_mem.mpr (hfout_mem β₁ β₂)]
              have hv_be : (v_o == oriRes L o) = true := beq_self_eq_true v_o
              rw [hv_be]
              simp only [Bool.and_self, ↓reduceIte]
              let F_cur : ℕ → ℚ := fun p => φ (col p) ((fout β₁ β₂).getD p false)
              change ((circleRepsFlat D v_o).map F_cur).prod * _ = _
              rw [h_prod_extract_filter (circleRepsFlat D v_o) p₁ F_cur hreps_nodup hp₁_rep,
                  h_prod_extract_filter reps₁ p₂ F_cur (hreps_nodup.filter _) hp₂_in_reps₁]
              have hFp₁ : F_cur p₁ = φ (col p₁) β₁ := by
                dsimp only [F_cur]
                rw [hfout_getD β₁ β₂ p₁ hp₁_lt, if_pos hp₁_in_c₁]
              have hFp₂ : F_cur p₂ = φ (!col p₁) β₂ := by
                dsimp only [F_cur]
                rw [hfout_getD β₁ β₂ p₂ hp₂_lt, if_neg hp₂_not_c₁, if_pos hp₂_in_c₂, hcol_p₂]
              have hF_rest : reps₂.map F_cur = reps₂.map (fun p => φ (col p) (fp.getD p false)) := by
                apply List.map_congr_left
                intro p hp_m
                obtain ⟨hnot1, hnot2⟩ := h_other_reps p hp_m
                have hp_rep : p ∈ circleRepsFlat D v_o :=
                  (List.mem_filter.mp (List.mem_filter.mp hp_m).1).1
                dsimp only [F_cur]
                rw [hfout_getD β₁ β₂ p (hreps_lt p hp_rep), if_neg hnot1, if_neg hnot2]
              rw [hFp₁, hFp₂, hF_rest]
              ring
            dsimp only [g₁', g₂']
            rw [hs_eval β₁₁ β₂₁, hs_eval β₁₂ β₂₂]
            have h_phi_cancel : φ (col p₁) β₁₁ * φ (!col p₁) β₂₁ + φ (col p₁) β₁₂ * φ (!col p₁) β₂₂ = 0 := by
              dsimp only [φ, β₁₁, β₂₁, β₁₂, β₂₂]
              cases col p₁ <;> cases b0 <;> norm_num
            calc φ (col p₁) β₁₁ * φ (!col p₁) β₂₁ * R_tail + φ (col p₁) β₁₂ * φ (!col p₁) β₂₂ * R_tail
                = (φ (col p₁) β₁₁ * φ (!col p₁) β₂₁ + φ (col p₁) β₁₂ * φ (!col p₁) β₂₂) * R_tail := by ring
              _ = 0 := by rw [h_phi_cancel, zero_mul]
          · 
            rw [List.map_congr_left (g := fun _ => (0 : ℚ))]
            · exact h_sum_zeros gs
            · intro ⟨w₁, w₂, w₃⟩ _
              by_cases hw1 : w₁ = v_o
              · subst hw1
                have h_edge_0 : leeEdgeCoeffInt D (v, fp) (v_o, w₂) r = 0 := by
                  have hne_pair : ∀ fout : List Bool, ((v_o, w₂) == (v.set r true, fout)) = false := by
                    intro fout
                    exact beq_false_of_ne (fun h => hv_set (Prod.mk.inj h).1.symm)
                  dsimp only [leeEdgeCoeffInt]
                  rw [hvr]
                  cases sameCircleFlat D v (4 * r) (4 * r + 2) <;>
                    cases fp.getD (4 * r) false <;>
                    simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, hne_pair, add_zero]
                rw [h_edge_0]
                simp only [Int.cast_zero, ite_self, mul_zero]
              · have hv_be : (w₁ == v_o) = false := beq_false_of_ne hw1
                have hs0 : s_o (w₁, w₂, w₃) = 0 := by
                  dsimp only [s_o]
                  unfold canonicalCocycle
                  change (if _ && (w₁ == v_o) then _ else 0) = 0
                  simp only [hv_be, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [hs0, zero_mul]
        · 
          rw [List.map_congr_left (g := fun _ => (0 : ℚ))]
          · exact h_sum_zeros gs
          · intro g' _
            have h0 : leeEdgeCoeffInt D (v, fp) (g'.1, g'.2.1) r = 0 := by
              dsimp only [leeEdgeCoeffInt]; rw [hvr]; rfl
            rw [h0]
            simp only [Int.cast_zero, ite_self, mul_zero]
      rw [List.map_congr_left (fun r hr => h_each_r r hr)]
      exact h_sum_zeros (List.range n)
    rw [List.map_congr_left (g := fun _ => (0 : ℚ))]
    · exact h_sum_zeros gs
    · intro g hg
      rw [← h_sum_mul_left, h_each_g g hg, mul_zero]

  exact ⟨h_clause1, h_clause2, h_clause3⟩


theorem psi_basis_hadamard_and_diff (L : CheckerboardLink)
    (hL : IsValidCheckerboardLink L)
    (hf : L.numFree = 0)
    (hn : 1 ≤ L.crossings.length) :
    ((allValidLeeGens L.crossings).Nodup ∧
      ∀ g : LeeGen, g ∈ allValidLeeGens L.crossings ↔ isValidLeeGen L.crossings g = true) ∧
    (∀ (v κ : List Bool), isValidLeeGen L.crossings (v, κ) = true →
      IsLinkLeeChain L (leeHomGrading L.crossings v) (psiBasis L v κ)) ∧
    (∀ (v₁ κ₁ v₂ κ₂ : List Bool),
      isValidLeeGen L.crossings (v₁, κ₁) = true →
      isValidLeeGen L.crossings (v₂, κ₂) = true →
      innerLinkLee L (psiBasis L v₁ κ₁) (psiBasis L v₂ κ₂) =
        if v₁ = v₂ ∧ κ₁ = κ₂ then (2 : ℚ) ^ (circleRepsFlat L.crossings v₁).length else 0) ∧
    (∀ (i : ℤ) (z : LinkLeeGen → ℚ), IsLinkLeeChain L i z →
      z = ((((allValidLeeGens L.crossings).map Prod.snd).dedup).map (fun κ =>
        (((allBoolLists L.crossings.length).filter (fun v =>
          isValidLeeGen L.crossings (v, κ) && (leeHomGrading L.crossings v == i))).map (fun v =>
            hadamardCoeff L z v κ • psiBasis L v κ)).sum)).sum) ∧
    (∀ (v κ : List Bool), isValidLeeGen L.crossings (v, κ) = true →
      linkLeeDiff L (psiBasis L v κ) =
        ((List.range L.crossings.length).map (fun r =>
          muEdgeCoeff L.crossings v κ r • psiBasis L (v.set r true) κ)).sum ∧
      (∀ r < L.crossings.length,
        v.getD r false = false →
        κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
        isValidLeeGen L.crossings (v.set r true, κ) = true ∧
        ((circleRepsFlat L.crossings (v.set r true)).length : ℤ) =
          ((circleRepsFlat L.crossings v).length : ℤ) +
            (if sameCircleFlat L.crossings v (4 * r) (4 * r + 2) then 1 else -1))) :=
by
  let WellFormedCircleSpec : PlanarDiagram → Prop := fun D =>
    let n := D.length
    (∀ p < 4 * n, sigmaArcFlat D p < 4 * n ∧ sigmaArcFlat D (sigmaArcFlat D p) = p) ∧
    (∀ (v : List Bool) (p : ℕ), p < 4 * n →
      sigmaResFlat v p < 4 * n ∧ sigmaResFlat v (sigmaResFlat v p) = p) ∧
    (∀ (v : List Bool) (p : ℕ), p < 4 * n →
      p ∈ circleOfFlat D v p ∧
      (∀ x ∈ circleOfFlat D v p,
        x < 4 * n ∧
        sigmaArcFlat D x ∈ circleOfFlat D v p ∧
        sigmaResFlat v x ∈ circleOfFlat D v p) ∧
      (∀ S : Set ℕ, p ∈ S →
        (∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S) →
        ∀ x ∈ circleOfFlat D v p, x ∈ S)) ∧
    (∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
      sameCircleFlat D v p q = sameCircleFlat D v q p) ∧
    (∀ (v : List Bool) (p q w : ℕ), p < 4 * n →
      sameCircleFlat D v p q = true → sameCircleFlat D v q w = true →
      sameCircleFlat D v p w = true) ∧
    (∀ v : List Bool,
      (circleRepsFlat D v).Nodup ∧
      (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
      (∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, r₁ ≠ r₂ →
        sameCircleFlat D v r₁ r₂ = false) ∧
      (∀ q < 4 * n, ∃ r ∈ circleRepsFlat D v, sameCircleFlat D v r q = true)) ∧
    (∀ v f : List Bool, isValidLeeGen D (v, f) = true →
      ∀ p < 4 * n, ∀ x ∈ circleOfFlat D v p, f.getD x false = f.getD p false) ∧
    (∀ k : ℕ, (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k) ∧
    (∀ v : List Bool, (allCircleLabelingsFlat D v).Nodup) ∧
    (∀ v f : List Bool, v.length = n →
      (f ∈ allCircleLabelingsFlat D v ↔ isValidLeeGen D (v, f) = true)) ∧
    (allValidLeeGens D).Nodup ∧
    (∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true)

  let ResolutionSurgerySpec : PlanarDiagram → List Bool → ℕ → Prop := fun D v r =>
    let v' := v.set r true
    ((circleRepsFlat D v').length : ℤ) =
      ((circleRepsFlat D v).length : ℤ) +
        (if sameCircleFlat D v (4 * r) (4 * r + 2) then 1 else -1) ∧
    (∀ κ : List Bool,
      isValidLeeGen D (v, κ) = true →
      κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
      isValidLeeGen D (v', κ) = true) ∧
    (sameCircleFlat D v (4 * r) (4 * r + 2) = false →
      (∀ x : ℕ, x ∈ circleOfFlat D v' (4 * r) ↔
        x ∈ circleOfFlat D v (4 * r) ∨ x ∈ circleOfFlat D v (4 * r + 2)) ∧
      (∀ q < 4 * D.length, q ∉ circleOfFlat D v' (4 * r) →
        ∀ x : ℕ, x ∈ circleOfFlat D v' q ↔ x ∈ circleOfFlat D v q)) ∧
    (sameCircleFlat D v (4 * r) (4 * r + 2) = true →
      sameCircleFlat D v' (4 * r) (4 * r + 1) = false ∧
      4 * r + 2 ∈ circleOfFlat D v' (4 * r + 1) ∧
      (∀ x : ℕ, x ∈ circleOfFlat D v (4 * r) ↔
        x ∈ circleOfFlat D v' (4 * r) ∨ x ∈ circleOfFlat D v' (4 * r + 1)) ∧
      (∀ q < 4 * D.length, q ∉ circleOfFlat D v (4 * r) →
        ∀ x : ℕ, x ∈ circleOfFlat D v' q ↔ x ∈ circleOfFlat D v q))

  have h_part1 : ∀ (D₀ : PlanarDiagram), IsWellFormedDiagram D₀ → WellFormedCircleSpec D₀ := by
    clear L hL hf hn
    intro D hWF
    let n := D.length
    have h_getD_lt : ∀ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length),
        l.getD i d = l[i]'hi := by
      intro α l i d hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl

    have h_wf_parts : 1 ≤ n ∧
        sortNatList (diagramAllArcsFlat D) =
          (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) := by
      unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hWF
      exact hWF

    have h_insert_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
      intro x ys
      induction ys with
      | nil => simp [insertSortedNat]
      | cons y tl ih =>
          unfold insertSortedNat
          split_ifs
          · exact List.Perm.refl _
          · exact (ih.cons y).trans (List.Perm.swap x y tl)

    have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
      intro xs
      induction xs with
      | nil => simp [sortNatList]
      | cons x tl ih => exact (h_insert_perm x (sortNatList tl)).trans (ih.cons x)

    have h_arcs_len : ∀ D' : PlanarDiagram, (diagramAllArcsFlat D').length = 4 * D'.length := by
      intro D'
      induction D' with
      | nil => rfl
      | cons c tl ih =>
          simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
            List.length_nil] at ih ⊢
          omega

    have h_model_count : ∀ (m a : ℕ),
        ((List.range m).flatMap (fun k => [k + 1, k + 1])).count a =
          if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
      intro m a
      induction m with
      | zero =>
          simp
          omega
      | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.count_append, ih]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.count_cons, List.count_nil, beq_iff_eq]
          split_ifs <;> omega

    have h_map_count_filter : ∀ (xs : List ℕ) (fn : ℕ → ℕ) (lbl : ℕ),
        (xs.map fn).count lbl = (xs.filter (fun q => fn q == lbl)).length := by
      intro xs fn lbl
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
          simp only [List.map_cons, List.count_cons, List.filter_cons, beq_iff_eq]
          by_cases h : fn hd = lbl
          · simp [h, ih]
          · simp [h, ih]

    let arcs := diagramAllArcsFlat D
    have h_arcs_eq_map : arcs = (List.range (4 * n)).map (fun q => arcs.getD q 0) := by
      apply List.ext_getElem
      · simp [arcs, n, h_arcs_len D]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_range]
        exact (h_getD_lt arcs i 0 hi₁).symm

    have h_arcs_filter_len : ∀ lbl : ℕ,
        ((List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)).length =
          if 1 ≤ lbl ∧ lbl ≤ 2 * n then 2 else 0 := by
      intro lbl
      rw [← h_map_count_filter, ← h_arcs_eq_map]
      have h_cnt := (h_sort_perm arcs).count_eq (a := lbl)
      rw [h_wf_parts.2, h_model_count] at h_cnt
      exact h_cnt.symm

    have h_arc_eval : ∀ (u v₀ : ℕ),
        u < 4 * n → v₀ < 4 * n → u ≠ v₀ →
        arcs.getD u 0 = arcs.getD v₀ 0 →
        (∀ q < 4 * n, q ≠ u → arcs.getD q 0 = arcs.getD u 0 → q = v₀) →
        sigmaArcFlat D u = v₀ := by
      intro u v₀ _ hv₀ hne heq huniq
      unfold sigmaArcFlat
      change (match (List.range (4 * n)).find? (fun q => (q != u) && (arcs.getD q 0 == arcs.getD u 0)) with
        | some q => q
        | none => u) = v₀
      cases hfind : (List.range (4 * n)).find? (fun q => (q != u) && (arcs.getD q 0 == arcs.getD u 0)) with
      | none =>
          exfalso
          have hnone := (List.find?_eq_none.mp hfind) v₀ (List.mem_range.mpr hv₀)
          exact hnone (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hne.symm, beq_iff_eq.mpr heq.symm⟩)
      | some q₁ =>
          have hmem : q₁ < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hpred
          exact huniq q₁ hmem hpred.1 hpred.2

    have h_arc : ∀ p < 4 * n, sigmaArcFlat D p < 4 * n ∧ sigmaArcFlat D (sigmaArcFlat D p) = p := by
      intro p hp
      let lbl := arcs.getD p 0
      let qs := (List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)
      have hp_mem : p ∈ qs := by
        simp [qs, hp, lbl]
      have hqs_pos : 1 ≤ qs.length := by
        cases hq : qs with
        | nil => simp [hq] at hp_mem
        | cons _ _ => simp
      have hqs_len : qs.length = 2 := by
        have hlen := h_arcs_filter_len lbl
        change qs.length = _ at hlen
        split_ifs at hlen
        · exact hlen
        · omega
      have hqs_nodup : qs.Nodup := List.Nodup.filter _ List.nodup_range
      rcases hqs_eq : qs with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · simp [hqs_eq] at hqs_len
      · simp [hqs_eq] at hqs_len
      · rw [hqs_eq] at hp_mem hqs_nodup
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true] at hqs_nodup
        have h_qs_iff : ∀ q : ℕ, q ∈ [a, b] ↔ q < 4 * n ∧ arcs.getD q 0 = lbl := by
          intro q
          rw [← hqs_eq]
          simp [qs, beq_iff_eq]
        have ha_prop := (h_qs_iff a).mp (by simp)
        have hb_prop := (h_qs_iff b).mp (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
        rcases hp_mem with rfl | rfl
        · have h1 : sigmaArcFlat D p = b := by
            apply h_arc_eval p b hp hb_prop.1 hqs_nodup (hb_prop.2.symm)
            intro q hq hqne hqlbl
            have hq_ab := (h_qs_iff q).mpr ⟨hq, hqlbl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_ab
            rcases hq_ab with rfl | rfl
            · exact False.elim (hqne rfl)
            · rfl
          have h2 : sigmaArcFlat D b = p := by
            apply h_arc_eval b p hb_prop.1 hp (Ne.symm hqs_nodup) hb_prop.2
            intro q hq hqne hqlbl
            rw [hb_prop.2] at hqlbl
            have hq_ab := (h_qs_iff q).mpr ⟨hq, hqlbl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_ab
            rcases hq_ab with rfl | rfl
            · rfl
            · exact False.elim (hqne rfl)
          rw [h1, h2]
          exact ⟨hb_prop.1, rfl⟩
        · have h1 : sigmaArcFlat D p = a := by
            apply h_arc_eval p a hp ha_prop.1 (Ne.symm hqs_nodup) (ha_prop.2.symm)
            intro q hq hqne hqlbl
            have hq_ab := (h_qs_iff q).mpr ⟨hq, hqlbl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_ab
            rcases hq_ab with rfl | rfl
            · rfl
            · exact False.elim (hqne rfl)
          have h2 : sigmaArcFlat D a = p := by
            apply h_arc_eval a p ha_prop.1 hp hqs_nodup ha_prop.2
            intro q hq hqne hqlbl
            rw [ha_prop.2] at hqlbl
            have hq_ab := (h_qs_iff q).mpr ⟨hq, hqlbl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_ab
            rcases hq_ab with rfl | rfl
            · exact False.elim (hqne rfl)
            · rfl
          rw [h1, h2]
          exact ⟨ha_prop.1, rfl⟩
      · simp [hqs_eq] at hqs_len

    have h_res : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
        sigmaResFlat v p < 4 * n ∧ sigmaResFlat v (sigmaResFlat v p) = p := by
      intro v p hp
      have hr : p / 4 < n := by omega
      have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      rcases hj with hj | hj | hj | hj <;> cases hv : v.getD (p / 4) false
      all_goals
        dsimp only [sigmaResFlat]
        rw [hv, hj]
        simp only [Bool.false_eq_true, ite_false, ite_true]
        refine ⟨by omega, ?_⟩
        have hd : (4 * (p / 4) + 3) / 4 = p / 4 ∧ (4 * (p / 4) + 2) / 4 = p / 4 ∧
            (4 * (p / 4) + 1) / 4 = p / 4 ∧ (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 3) % 4 = 3 ∧ (4 * (p / 4) + 2) % 4 = 2 ∧
            (4 * (p / 4) + 1) % 4 = 1 ∧ (4 * (p / 4) + 0) % 4 = 0 := by omega
        try rw [hd.1, hm.1, hv]
        try rw [hd.2.1, hm.2.1, hv]
        try rw [hd.2.2.1, hm.2.2.1, hv]
        try rw [hd.2.2.2, hm.2.2.2, hv]
        simp only [Bool.false_eq_true, ite_false, ite_true]
        omega

    have h_dedup_mem : ∀ (L : List ℕ) (x : ℕ), x ∈ dedupNat L ↔ x ∈ L := by
      intro L
      induction L with
      | nil => intro x; simp [dedupNat]
      | cons hd tl ih =>
          intro x
          unfold dedupNat
          dsimp only
          split_ifs with hcont
          · have h_in : hd ∈ dedupNat tl := List.contains_iff_mem.mp hcont
            simp only [List.mem_cons]
            exact ⟨fun hx => Or.inr ((ih x).mp hx), fun hx => hx.elim (fun heq => heq ▸ h_in) (ih x).mpr⟩
          · simp only [List.mem_cons, ih x]

    have h_circle : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
        p ∈ circleOfFlat D v p ∧
        (∀ x ∈ circleOfFlat D v p,
          x < 4 * n ∧
          sigmaArcFlat D x ∈ circleOfFlat D v p ∧
          sigmaResFlat v x ∈ circleOfFlat D v p) ∧
        (∀ S : Set ℕ, p ∈ S →
          (∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S) →
          ∀ x ∈ circleOfFlat D v p, x ∈ S) := by
      intro v p hp
      let F : Finset ℕ → Finset ℕ := fun A =>
        A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat v)
      have h_step_finset : ∀ M : List ℕ,
          (leeStepPortFlat D v M).toFinset = F M.toFinset := by
        intro M
        ext x
        simp only [leeStepPortFlat, List.mem_toFinset, h_dedup_mem, List.mem_append, List.mem_map,
          F, Finset.mem_union, Finset.mem_image]
      have h_iter_finset : ∀ k : ℕ,
          (((leeStepPortFlat D v)^[k]) [p]).toFinset = (F^[k]) {p} := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h_step_finset, ih]
      let A : ℕ → Finset ℕ := fun k => (F^[k]) {p}
      have hA_sub_succ : ∀ k : ℕ, A k ⊆ A (k + 1) := by
        intro k x hx
        dsimp only [A] at hx ⊢
        rw [Function.iterate_succ_apply']
        dsimp only [F]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      have hA_p : ∀ k : ℕ, p ∈ A k := by
        intro k
        induction k with
        | zero => simp [A]
        | succ k ih => exact hA_sub_succ k ih
      have hA_range : ∀ k : ℕ, A k ⊆ Finset.range (4 * n) := by
        intro k
        induction k with
        | zero =>
            intro x hx
            simp only [A, Function.iterate_zero, id_eq, Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_range.mpr hp
        | succ k ih =>
            intro x hx
            dsimp only [A] at hx
            rw [Function.iterate_succ_apply'] at hx
            dsimp only [F] at hx
            simp only [Finset.mem_union, Finset.mem_image] at hx
            rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
            · exact ih hx
            · exact Finset.mem_range.mpr (h_arc y (Finset.mem_range.mp (ih hy))).1
            · exact Finset.mem_range.mpr (h_res v y (Finset.mem_range.mp (ih hy))).1
      have h_exists_stab : ∃ k₀ < 4 * n, A (k₀ + 1) = A k₀ := by
        by_contra h_all
        simp only [not_exists, not_and] at h_all
        have h_card_lb : ∀ k ≤ 4 * n, k + 1 ≤ (A k).card := by
          intro k hk
          induction k with
          | zero => simp [A]
          | succ k ih =>
              have hk_lt : k < 4 * n := by omega
              have h_ssub : A k ⊂ A (k + 1) :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub_succ k, fun heq => h_all k hk_lt heq.symm⟩
              have h_lt : (A k).card < (A (k + 1)).card := Finset.card_lt_card h_ssub
              have h_prev := ih (by omega)
              omega
        have h_4n_lb := h_card_lb (4 * n) (le_refl _)
        have h_4n_ub : (A (4 * n)).card ≤ 4 * n := by
          have h := Finset.card_le_card (hA_range (4 * n))
          simpa using h
        omega
      rcases h_exists_stab with ⟨k₀, hk₀_lt, hk₀_eq⟩
      have hk₀_F : F (A k₀) = A k₀ := by
        dsimp only [A] at hk₀_eq ⊢
        rwa [Function.iterate_succ_apply'] at hk₀_eq
      have h_stab_add : ∀ d : ℕ, A (k₀ + d) = A k₀ := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
            have h_idx : k₀ + (d + 1) = (k₀ + d) + 1 := by omega
            rw [h_idx]
            dsimp only [A] at ih ⊢
            rw [Function.iterate_succ_apply', ih]
            exact hk₀_F
      have hA_4n_eq : A (4 * n) = A k₀ := by
        have h_sum : 4 * n = k₀ + (4 * n - k₀) := by omega
        rw [h_sum, h_stab_add]
      have hF_4n : F (A (4 * n)) = A (4 * n) := by
        rw [hA_4n_eq]
        exact hk₀_F
      have h_mem_iff : ∀ x : ℕ, x ∈ circleOfFlat D v p ↔ x ∈ A (4 * n) := by
        intro x
        unfold circleOfFlat
        rw [← List.mem_toFinset]
        change x ∈ (((leeStepPortFlat D v)^[4 * n]) [p]).toFinset ↔ x ∈ A (4 * n)
        rw [h_iter_finset]
      refine ⟨(h_mem_iff p).mpr (hA_p (4 * n)), ?_, ?_⟩
      · intro x hx
        have hxA : x ∈ A (4 * n) := (h_mem_iff x).mp hx
        refine ⟨Finset.mem_range.mp (hA_range (4 * n) hxA), ?_, ?_⟩
        · rw [h_mem_iff, ← hF_4n]
          dsimp only [F]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxA))
        · rw [h_mem_iff, ← hF_4n]
          dsimp only [F]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxA)
      · intro S hpS hS_closed x hx
        have h_ind : ∀ k : ℕ, ∀ y ∈ A k, y ∈ S := by
          intro k
          induction k with
          | zero =>
              intro y hy
              simp only [A, Function.iterate_zero, id_eq, Finset.mem_singleton] at hy
              subst hy
              exact hpS
          | succ k ih =>
              intro y hy
              dsimp only [A] at hy
              rw [Function.iterate_succ_apply'] at hy
              dsimp only [F] at hy
              simp only [Finset.mem_union, Finset.mem_image] at hy
              rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
              · exact ih y hy
              · exact (hS_closed z (ih z hz) (Finset.mem_range.mp (hA_range k hz))).1
              · exact (hS_closed z (ih z hz) (Finset.mem_range.mp (hA_range k hz))).2
        exact h_ind (4 * n) x ((h_mem_iff x).mp hx)

    have h_same_iff : ∀ (v : List Bool) (a b : ℕ),
        sameCircleFlat D v a b = true ↔ b ∈ circleOfFlat D v a := by
      intro v a b
      unfold sameCircleFlat
      exact List.contains_iff_mem

    have h_same_trans : ∀ (v : List Bool) (p q w : ℕ), p < 4 * n →
        sameCircleFlat D v p q = true → sameCircleFlat D v q w = true →
        sameCircleFlat D v p w = true := by
      intro v p q w hp hpq hqw
      rw [h_same_iff] at hpq hqw ⊢
      have hcp := h_circle v p hp
      have hq_lt : q < 4 * n := (hcp.2.1 q hpq).1
      have hcq := h_circle v q hq_lt
      exact hcq.2.2 {x | x ∈ circleOfFlat D v p} hpq
        (fun x hx _ => ⟨(hcp.2.1 x hx).2.1, (hcp.2.1 x hx).2.2⟩) w hqw

    have h_same_symm_imp : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
        sameCircleFlat D v p q = true → sameCircleFlat D v q p = true := by
      intro v p q hp hq hpq
      rw [h_same_iff] at hpq ⊢
      by_contra hnot
      have hcp := h_circle v p hp
      have hcq := h_circle v q hq
      let S : Set ℕ := {x | x < 4 * n ∧ x ∉ circleOfFlat D v q}
      have h_sub := hcp.2.2 S ⟨hp, hnot⟩ (by
        intro x hx _
        refine ⟨⟨(h_arc x hx.1).1, ?_⟩, ⟨(h_res v x hx.1).1, ?_⟩⟩
        · intro h_in
          have h_back := (hcq.2.1 (sigmaArcFlat D x) h_in).2.1
          rw [(h_arc x hx.1).2] at h_back
          exact hx.2 h_back
        · intro h_in
          have h_back := (hcq.2.1 (sigmaResFlat v x) h_in).2.2
          rw [(h_res v x hx.1).2] at h_back
          exact hx.2 h_back)
      exact (h_sub q hpq).2 hcq.1

    have h_same_symm : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
        sameCircleFlat D v p q = sameCircleFlat D v q p := by
      intro v p q hp hq
      cases h1 : sameCircleFlat D v p q <;> cases h2 : sameCircleFlat D v q p
      · rfl
      · exfalso; have h := h_same_symm_imp v q p hq hp h2; rw [h1] at h; cases h
      · exfalso; have h := h_same_symm_imp v p q hp hq h1; rw [h2] at h; cases h
      · rfl

    have h_same_fn_eq : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
        sameCircleFlat D v p q = true →
        (fun w => sameCircleFlat D v p w) = (fun w => sameCircleFlat D v q w) := by
      intro v p q hp hq hpq
      have hqp : sameCircleFlat D v q p = true := h_same_symm_imp v p q hp hq hpq
      funext w
      cases h1 : sameCircleFlat D v p w <;> cases h2 : sameCircleFlat D v q w
      · rfl
      · exfalso; have h := h_same_trans v p q w hp hpq h2; rw [h1] at h; cases h
      · exfalso; have h := h_same_trans v q p w hq hqp h1; rw [h2] at h; cases h
      · rfl

    have h_reps : ∀ v : List Bool,
        (circleRepsFlat D v).Nodup ∧
        (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
        (∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, r₁ ≠ r₂ →
          sameCircleFlat D v r₁ r₂ = false) ∧
        (∀ q < 4 * n, ∃ r ∈ circleRepsFlat D v, sameCircleFlat D v r q = true) := by
      intro v
      refine ⟨List.Nodup.filter _ List.nodup_range, ?_, ?_, ?_⟩
      · intro r hr
        unfold circleRepsFlat at hr
        exact List.mem_range.mp (List.mem_filter.mp hr).1
      · intro r₁ hr₁ r₂ hr₂ hne
        cases hsame : sameCircleFlat D v r₁ r₂ with
        | false => rfl
        | true =>
            exfalso
            unfold circleRepsFlat at hr₁ hr₂
            have hf₁ := (List.mem_filter.mp hr₁)
            have hf₂ := (List.mem_filter.mp hr₂)
            have hlt₁ : r₁ < 4 * n := List.mem_range.mp hf₁.1
            have hlt₂ : r₂ < 4 * n := List.mem_range.mp hf₂.1
            have heq₁ : (List.range (4 * n)).find? (fun q => sameCircleFlat D v r₁ q) = some r₁ :=
              beq_iff_eq.mp hf₁.2
            have heq₂ : (List.range (4 * n)).find? (fun q => sameCircleFlat D v r₂ q) = some r₂ :=
              beq_iff_eq.mp hf₂.2
            rw [h_same_fn_eq v r₁ r₂ hlt₁ hlt₂ hsame, heq₂] at heq₁
            injection heq₁ with h_eq
            exact hne h_eq.symm
      · intro q hq
        let ports := List.range (4 * n)
        cases hfind : ports.find? (fun w => sameCircleFlat D v q w) with
        | none =>
            exfalso
            have hqq : sameCircleFlat D v q q = true := (h_same_iff v q q).mpr (h_circle v q hq).1
            exact (List.find?_eq_none.mp hfind) q (List.mem_range.mpr hq) hqq
        | some r =>
            have hr_lt : r < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hqr : sameCircleFlat D v q r = true := List.find?_some hfind
            have hrq : sameCircleFlat D v r q = true := h_same_symm_imp v q r hq hr_lt hqr
            refine ⟨r, ?_, hrq⟩
            unfold circleRepsFlat
            rw [List.mem_filter]
            refine ⟨List.mem_range.mpr hr_lt, beq_iff_eq.mpr ?_⟩
            change ports.find? (fun w => sameCircleFlat D v r w) = some r
            rw [h_same_fn_eq v r q hr_lt hq hrq]
            exact hfind

    have h_const : ∀ v f : List Bool, isValidLeeGen D (v, f) = true →
        ∀ p < 4 * n, ∀ x ∈ circleOfFlat D v p, f.getD x false = f.getD p false := by
      intro v f hval p hp x hx
      unfold isValidLeeGen at hval
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hval
      exact (h_circle v p hp).2.2 {z | f.getD z false = f.getD p false} rfl
        (fun z hz hz_lt => by
          have hstep := hval.2 z hz_lt
          exact ⟨hstep.1.trans hz, hstep.2.trans hz⟩) x hx

    have h_bool_lists : ∀ k : ℕ,
        (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
      intro k
      induction k with
      | zero =>
          refine ⟨by simp [allBoolLists], ?_⟩
          intro bs
          simp [allBoolLists, List.length_eq_zero_iff]
      | succ k ih =>
          unfold allBoolLists
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.Nodup.map (fun _ _ h => by injection h) ih.1,
                    List.Nodup.map (fun _ _ h => by injection h) ih.1, ?_⟩
            intro a ha b hb heq
            rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
            cases heq
          · intro bs
            simp only [List.mem_append, List.mem_map]
            constructor
            · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩) <;> simp [(ih.2 tl).mp htl]
            · intro hlen
              cases bs with
              | nil => simp at hlen
              | cons b tl =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
                  have htl := (ih.2 tl).mpr hlen
                  cases b
                  · exact Or.inl ⟨tl, htl, rfl⟩
                  · exact Or.inr ⟨tl, htl, rfl⟩

    have h_setC_len : ∀ (C : List ℕ) (b : Bool) (f : List Bool),
        (setCircleLabelFlat n C b f).length = 4 * n := by
      intro C b f
      simp [setCircleLabelFlat]

    have h_setC_getD : ∀ (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ), p < 4 * n →
        (setCircleLabelFlat n C b f).getD p false =
          if C.contains p then b else f.getD p false := by
      intro C b f p hp
      rw [h_getD_lt _ p false (by rw [h_setC_len]; exact hp)]
      simp [setCircleLabelFlat]

    let foldStep : List Bool → ℕ → List (List Bool) → List (List Bool) :=
      fun v rep acc =>
        let c := circleOfFlat D v rep
        acc.map (fun f => setCircleLabelFlat n c false f) ++
        acc.map (fun f => setCircleLabelFlat n c true f)

    have h_fold_lbls : ∀ (v : List Bool) (rs : List ℕ),
        rs.Nodup → (∀ r ∈ rs, r ∈ circleRepsFlat D v) →
        let L_rs := rs.foldr (foldStep v) [List.replicate (4 * n) false]
        L_rs.Nodup ∧
        ∀ f : List Bool, f ∈ L_rs ↔
          f.length = 4 * n ∧
          (∀ r ∈ rs, ∀ x ∈ circleOfFlat D v r, f.getD x false = f.getD r false) ∧
          (∀ q < 4 * n, (∀ r ∈ rs, q ∉ circleOfFlat D v r) → f.getD q false = false) := by
      intro v rs
      induction rs with
      | nil =>
          intro _ _
          dsimp only [List.foldr_nil]
          refine ⟨List.nodup_singleton _, ?_⟩
          intro f
          simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
          constructor
          · rintro rfl
            refine ⟨by simp, ?_⟩
            intro q hq _
            rw [h_getD_lt _ q false (by simp [hq])]
            simp
          · rintro ⟨hlen, hzero⟩
            apply List.ext_getElem
            · simp [hlen]
            · intro i hi₁ hi₂
              have h := hzero i (by simpa [hlen] using hi₁)
              rw [h_getD_lt f i false hi₁] at h
              simpa using h
      | cons r₀ tl ih =>
          intro hnodup hsub
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hr₀_not_tl, htl_nodup⟩
          have htl_sub : ∀ r ∈ tl, r ∈ circleRepsFlat D v := fun r hr => hsub r (by simp [hr])
          obtain ⟨ih_nodup, ih_mem⟩ := ih htl_nodup htl_sub
          have hr₀_rep : r₀ ∈ circleRepsFlat D v := hsub r₀ (by simp)
          have hr₀_lt : r₀ < 4 * n := (h_reps v).2.1 r₀ hr₀_rep
          have hr₀_self : r₀ ∈ circleOfFlat D v r₀ := (h_circle v r₀ hr₀_lt).1
          have h_disj : ∀ r ∈ tl, ∀ x ∈ circleOfFlat D v r₀, x ∉ circleOfFlat D v r := by
            intro r hr x hx₀ hxr
            have hr_rep : r ∈ circleRepsFlat D v := htl_sub r hr
            have hr_lt : r < 4 * n := (h_reps v).2.1 r hr_rep
            have hne : r₀ ≠ r := fun heq => hr₀_not_tl (heq ▸ hr)
            have hfalse := (h_reps v).2.2.1 r₀ hr₀_rep r hr_rep hne
            have hx_lt : x < 4 * n := ((h_circle v r₀ hr₀_lt).2.1 x hx₀).1
            have h1 : sameCircleFlat D v r₀ x = true := (h_same_iff v r₀ x).mpr hx₀
            have h2 : sameCircleFlat D v x r = true :=
              h_same_symm_imp v r x hr_lt hx_lt ((h_same_iff v r x).mpr hxr)
            have h3 := h_same_trans v r₀ x r hr₀_lt h1 h2
            rw [hfalse] at h3
            cases h3
          let c₀ := circleOfFlat D v r₀
          have h_left_inv : ∀ (b : Bool) (g : List Bool),
              g.length = 4 * n →
              (∀ x ∈ c₀, g.getD x false = false) →
              setCircleLabelFlat n c₀ false (setCircleLabelFlat n c₀ b g) = g := by
            intro b g hglen hg_c₀
            apply List.ext_getElem
            · rw [h_setC_len, hglen]
            · intro p hp₁ hp₂
              rw [h_setC_len] at hp₁
              have h_lhs := h_setC_getD c₀ false (setCircleLabelFlat n c₀ b g) p hp₁
              rw [h_getD_lt _ p false (by rw [h_setC_len]; exact hp₁)] at h_lhs
              rw [h_lhs, ← h_getD_lt g p false hp₂]
              cases hcont : c₀.contains p with
              | true => exact (hg_c₀ p (List.contains_iff_mem.mp hcont)).symm
              | false =>
                  rw [h_setC_getD c₀ b g p hp₁, hcont]
                  rfl
          have hg_zero_on_c₀ : ∀ g ∈ tl.foldr (foldStep v) [List.replicate (4 * n) false],
              g.length = 4 * n ∧ ∀ x ∈ c₀, g.getD x false = false := by
            intro g hg
            have ⟨hglen, _, hg_out⟩ := (ih_mem g).mp hg
            refine ⟨hglen, fun x hx => hg_out x (((h_circle v r₀ hr₀_lt).2.1 x hx).1) (fun r hr => h_disj r hr x hx)⟩
          dsimp only [List.foldr_cons, foldStep]
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨?_, ?_, ?_⟩
            · refine List.Nodup.map_on ?_ ih_nodup
              intro g₁ hg₁ g₂ hg₂ heq
              have ⟨hl₁, hz₁⟩ := hg_zero_on_c₀ g₁ hg₁
              have ⟨hl₂, hz₂⟩ := hg_zero_on_c₀ g₂ hg₂
              have h := congrArg (setCircleLabelFlat n c₀ false) heq
              rwa [h_left_inv false g₁ hl₁ hz₁, h_left_inv false g₂ hl₂ hz₂] at h
            · refine List.Nodup.map_on ?_ ih_nodup
              intro g₁ hg₁ g₂ hg₂ heq
              have ⟨hl₁, hz₁⟩ := hg_zero_on_c₀ g₁ hg₁
              have ⟨hl₂, hz₂⟩ := hg_zero_on_c₀ g₂ hg₂
              have h := congrArg (setCircleLabelFlat n c₀ false) heq
              rwa [h_left_inv true g₁ hl₁ hz₁, h_left_inv true g₂ hl₂ hz₂] at h
            · intro a ha b hb heq
              rcases List.mem_map.mp ha with ⟨g₁, _, rfl⟩
              rcases List.mem_map.mp hb with ⟨g₂, _, rfl⟩
              have h_eval := congrArg (fun l => l.getD r₀ false) heq
              have hc₀_r₀ : c₀.contains r₀ = true := List.contains_iff_mem.mpr hr₀_self
              rw [h_setC_getD c₀ false g₁ r₀ hr₀_lt, h_setC_getD c₀ true g₂ r₀ hr₀_lt, hc₀_r₀] at h_eval
              simp at h_eval
          · intro f
            simp only [List.mem_append, List.mem_map]
            have h_branch : ∀ (b : Bool) (g : List Bool),
                g ∈ tl.foldr (foldStep v) [List.replicate (4 * n) false] →
                let fb := setCircleLabelFlat n c₀ b g
                fb.length = 4 * n ∧
                (∀ r ∈ r₀ :: tl, ∀ x ∈ circleOfFlat D v r, fb.getD x false = fb.getD r false) ∧
                (∀ q < 4 * n, (∀ r ∈ r₀ :: tl, q ∉ circleOfFlat D v r) → fb.getD q false = false) := by
              intro b g hg
              have ⟨hglen, hg_const, hg_out⟩ := (ih_mem g).mp hg
              refine ⟨h_setC_len c₀ b g, ?_, ?_⟩
              · intro r hr x hx
                have hr_lt : r < 4 * n := (h_reps v).2.1 r (hsub r hr)
                have hx_lt : x < 4 * n := ((h_circle v r hr_lt).2.1 x hx).1
                rw [h_setC_getD c₀ b g x hx_lt, h_setC_getD c₀ b g r hr_lt]
                rcases List.mem_cons.mp hr with rfl | hrtl
                · rw [List.contains_iff_mem.mpr hx, List.contains_iff_mem.mpr hr₀_self]
                  rfl
                · have hx_not : c₀.contains x = false :=
                    Bool.eq_false_iff.mpr (fun hc => h_disj r hrtl x (List.contains_iff_mem.mp hc) hx)
                  have hr_not : c₀.contains r = false :=
                    Bool.eq_false_iff.mpr (fun hc => h_disj r hrtl r (List.contains_iff_mem.mp hc) (h_circle v r hr_lt).1)
                  rw [hx_not, hr_not]
                  exact hg_const r hrtl x hx
              · intro q hq hq_not
                rw [h_setC_getD c₀ b g q hq]
                have hq_not_c₀ : c₀.contains q = false :=
                  Bool.eq_false_iff.mpr (fun hc => hq_not r₀ (by simp) (List.contains_iff_mem.mp hc))
                rw [hq_not_c₀]
                exact hg_out q hq (fun r hr => hq_not r (by simp [hr]))
            constructor
            · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
              · exact h_branch false g hg
              · exact h_branch true g hg
            · rintro ⟨hflen, hf_const, hf_out⟩
              let g := setCircleLabelFlat n c₀ false f
              have hg_mem : g ∈ tl.foldr (foldStep v) [List.replicate (4 * n) false] := by
                rw [ih_mem]
                refine ⟨h_setC_len c₀ false f, ?_, ?_⟩
                · intro r hrtl x hx
                  have hr_lt : r < 4 * n := (h_reps v).2.1 r (htl_sub r hrtl)
                  have hx_lt : x < 4 * n := ((h_circle v r hr_lt).2.1 x hx).1
                  have hx_not : c₀.contains x = false :=
                    Bool.eq_false_iff.mpr (fun hc => h_disj r hrtl x (List.contains_iff_mem.mp hc) hx)
                  have hr_not : c₀.contains r = false :=
                    Bool.eq_false_iff.mpr (fun hc => h_disj r hrtl r (List.contains_iff_mem.mp hc) (h_circle v r hr_lt).1)
                  rw [h_setC_getD c₀ false f x hx_lt, h_setC_getD c₀ false f r hr_lt, hx_not, hr_not]
                  exact hf_const r (by simp [hrtl]) x hx
                · intro q hq hq_not
                  rw [h_setC_getD c₀ false f q hq]
                  cases hcont : c₀.contains q with
                  | true => rfl
                  | false =>
                      exact hf_out q hq (fun r hr => by
                        rcases List.mem_cons.mp hr with rfl | hrtl
                        · exact fun hmem => by rw [List.contains_iff_mem.mpr hmem] at hcont; cases hcont
                        · exact hq_not r hrtl)
              let b := f.getD r₀ false
              have h_rec : setCircleLabelFlat n c₀ b g = f := by
                apply List.ext_getElem
                · rw [h_setC_len, hflen]
                · intro p hp₁ hp₂
                  rw [h_setC_len] at hp₁
                  have h_lhs := h_setC_getD c₀ b g p hp₁
                  rw [h_getD_lt _ p false (by rw [h_setC_len]; exact hp₁)] at h_lhs
                  rw [h_lhs, ← h_getD_lt f p false hp₂]
                  cases hcont : c₀.contains p with
                  | true =>
                      exact (hf_const r₀ (by simp) p (List.contains_iff_mem.mp hcont)).symm
                  | false =>
                      rw [h_setC_getD c₀ false f p hp₁, hcont]
                      simp
              cases hb : b
              · rw [hb] at h_rec; exact Or.inl ⟨g, hg_mem, h_rec⟩
              · rw [hb] at h_rec; exact Or.inr ⟨g, hg_mem, h_rec⟩

    have h_lbls_nodup : ∀ v : List Bool, (allCircleLabelingsFlat D v).Nodup := by
      intro v
      exact (h_fold_lbls v (circleRepsFlat D v) (h_reps v).1 (fun _ h => h)).1

    have h_lbls_mem : ∀ v f : List Bool, v.length = n →
        (f ∈ allCircleLabelingsFlat D v ↔ isValidLeeGen D (v, f) = true) := by
      intro v f hvlen
      have h_iff := (h_fold_lbls v (circleRepsFlat D v) (h_reps v).1 (fun _ h => h)).2 f
      change (f ∈ allCircleLabelingsFlat D v ↔ _) at h_iff
      rw [h_iff]
      constructor
      · rintro ⟨hflen, hf_const, _⟩
        unfold isValidLeeGen
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨hvlen, hflen⟩, ?_⟩
        intro p hp
        obtain ⟨r, hr_mem, hrp⟩ := (h_reps v).2.2.2 p hp
        have hr_lt : r < 4 * n := (h_reps v).2.1 r hr_mem
        have hp_in : p ∈ circleOfFlat D v r := (h_same_iff v r p).mp hrp
        have h_arc_in : sigmaArcFlat D p ∈ circleOfFlat D v r := ((h_circle v r hr_lt).2.1 p hp_in).2.1
        have h_res_in : sigmaResFlat v p ∈ circleOfFlat D v r := ((h_circle v r hr_lt).2.1 p hp_in).2.2
        rw [hf_const r hr_mem p hp_in, hf_const r hr_mem _ h_arc_in, hf_const r hr_mem _ h_res_in]
        exact ⟨rfl, rfl⟩
      · intro hval
        have hval' := hval
        unfold isValidLeeGen at hval'
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hval'
        refine ⟨hval'.1.2, ?_, ?_⟩
        · intro r hr x hx
          exact h_const v f hval r ((h_reps v).2.1 r hr) x hx
        · intro q hq hq_none
          obtain ⟨r, hr_mem, hrq⟩ := (h_reps v).2.2.2 q hq
          exact False.elim (hq_none r hr_mem ((h_same_iff v r q).mp hrq))

    have h_gens_nodup : (allValidLeeGens D).Nodup := by
      unfold allValidLeeGens
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro v _
        exact List.Nodup.map (fun _ _ h => by injection h) (h_lbls_nodup v)
      · refine List.Pairwise.imp ?_ (h_bool_lists n).1
        intro v₁ v₂ hne g hg₁ hg₂
        rcases List.mem_map.mp hg₁ with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hg₂ with ⟨_, _, heq⟩
        injection heq with hv _
        exact hne hv.symm

    have h_gens_mem : ∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true := by
      intro ⟨v, f⟩
      unfold allValidLeeGens
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨v', hv', f', hf', rfl, rfl⟩
        have hvlen : v'.length = n := ((h_bool_lists n).2 v').mp hv'
        exact (h_lbls_mem v' f' hvlen).mp hf'
      · intro hval
        have hvlen : v.length = n := by
          unfold isValidLeeGen at hval
          simp only [Bool.and_eq_true, beq_iff_eq] at hval
          exact hval.1.1
        exact ⟨v, ((h_bool_lists n).2 v).mpr hvlen, f, (h_lbls_mem v f hvlen).mpr hval, rfl, rfl⟩

    exact ⟨h_arc, h_res, h_circle, h_same_symm, h_same_trans, h_reps, h_const, h_bool_lists,
      h_lbls_nodup, h_lbls_mem, h_gens_nodup, h_gens_mem⟩

  have h_part2 : ∀ (L₀ : CheckerboardLink),
      L₀.numFree = 0 →
      WellFormedCircleSpec L₀.crossings →
      (∀ (v κ : List Bool), isValidLeeGen L₀.crossings (v, κ) = true →
        IsLinkLeeChain L₀ (leeHomGrading L₀.crossings v) (psiBasis L₀ v κ)) ∧
      (∀ (v₁ κ₁ v₂ κ₂ : List Bool),
        isValidLeeGen L₀.crossings (v₁, κ₁) = true →
        isValidLeeGen L₀.crossings (v₂, κ₂) = true →
        innerLinkLee L₀ (psiBasis L₀ v₁ κ₁) (psiBasis L₀ v₂ κ₂) =
          if v₁ = v₂ ∧ κ₁ = κ₂ then (2 : ℚ) ^ (circleRepsFlat L₀.crossings v₁).length else 0) ∧
      (∀ (i : ℤ) (z : LinkLeeGen → ℚ), IsLinkLeeChain L₀ i z →
        z = ((((allValidLeeGens L₀.crossings).map Prod.snd).dedup).map (fun κ =>
          (((allBoolLists L₀.crossings.length).filter (fun v =>
            isValidLeeGen L₀.crossings (v, κ) && (leeHomGrading L₀.crossings v == i))).map (fun v =>
              hadamardCoeff L₀ z v κ • psiBasis L₀ v κ)).sum)).sum) := by
    clear L hL hf hn h_part1
    intro L hf hWFC
    let D := L.crossings
    let n := D.length
    rcases hWFC with ⟨_, _, h_circle, _, _, h_reps, h_const, h_bool_lists,
      h_lbls_nodup, h_lbls_mem, _, h_gens_mem⟩

    have h_getD_lt : ∀ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length),
        l.getD i d = l[i]'hi := by
      intro α l i d hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl

    have h_setC_getD : ∀ (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ), p < 4 * n →
        (setCircleLabelFlat n C b f).getD p false =
          if C.contains p then b else f.getD p false := by
      intro C b f p hp
      rw [h_getD_lt _ p false (by simp [setCircleLabelFlat]; exact hp)]
      simp [setCircleLabelFlat]

    have h_rat_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (fn : α → ℚ),
        (xs.map (fun x => c * fn x)).sum = c * (xs.map fn).sum := by
      intro α c xs fn
      induction xs with
      | nil => simp
      | cons _ _ ih => simp [mul_add, ih]

    have h_sum_zero : ∀ {α : Type} (xs : List α) (fn : α → ℚ),
        (∀ x ∈ xs, fn x = 0) → (xs.map fn).sum = 0 := by
      intro α xs fn hzero
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
          exact ih (fun x hx => hzero x (by simp [hx]))

    have h_sum_single : ∀ {α : Type} (xs : List α) (x₀ : α) (fn : α → ℚ),
        xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → fn x = 0) →
        (xs.map fn).sum = fn x₀ := by
      intro α xs x₀ fn hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not, htl_nodup⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases heq : x₀ = hd
          · subst heq
            rw [h_sum_zero tl fn (fun x hx => hzero x (by simp [hx]) (fun h => hhd_not (h ▸ hx))), add_zero]
          · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
            rw [hzero hd (by simp) (Ne.symm heq), zero_add]
            exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

    have h_flatMap_single : ∀ {α β : Type} (xs : List α) (x₀ : α) (G : α → List β) (fn : α → β → ℚ),
        xs.Nodup → x₀ ∈ xs →
        (∀ u ∈ xs, u ≠ x₀ → ∀ b ∈ G u, fn u b = 0) →
        ((xs.flatMap (fun u => (G u).map (fn u)))).sum = ((G x₀).map (fn x₀)).sum := by
      intro α β xs x₀ G fn hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not, htl_nodup⟩
          simp only [List.flatMap_cons, List.sum_append]
          by_cases heq : x₀ = hd
          · subst heq
            have h_tl : ((tl.flatMap (fun u => (G u).map (fn u)))).sum = 0 := by
              have h_all : ∀ y ∈ tl.flatMap (fun u => (G u).map (fn u)), y = 0 := by
                intro y hy
                rcases List.mem_flatMap.mp hy with ⟨u, hu, hy_u⟩
                rcases List.mem_map.mp hy_u with ⟨b, hb, rfl⟩
                exact hzero u (by simp [hu]) (fun h => hhd_not (h ▸ hu)) b hb
              revert h_all
              induction (tl.flatMap (fun u => (G u).map (fn u))) with
              | nil => intro _; rfl
              | cons z zs ihz =>
                  intro h_all
                  rw [List.sum_cons, h_all z (by simp), zero_add]
                  exact ihz (fun w hw => h_all w (by simp [hw]))
            rw [h_tl, add_zero]
          · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
            rw [h_sum_zero (G hd) (fn hd) (fun b hb => hzero hd (by simp) (Ne.symm heq) b hb), zero_add]
            exact ih htl_nodup hx₀_tl (fun u hu hne b hb => hzero u (by simp [hu]) hne b hb)

    have h_eval_sum : ∀ {α : Type} (xs : List α) (F : α → LinkLeeGen → ℚ) (g₀ : LinkLeeGen),
        ((xs.map F).sum) g₀ = (xs.map (fun x => F x g₀)).sum := by
      intro α xs F g₀
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [Pi.add_apply, ih]

    have h_sum_comm : ∀ {α β : Type} (xs : List α) (ys : List β) (fn : α → β → ℚ),
        (xs.map (fun x => (ys.map (fun y => fn x y)).sum)).sum =
          (ys.map (fun y => (xs.map (fun x => fn x y)).sum)).sum := by
      intro α β xs ys fn
      induction xs with
      | nil =>
          simp only [List.map_nil, List.sum_nil]
          symm
          exact h_sum_zero ys (fun _ => 0) (fun _ _ => rfl)
      | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

    have h_link_gens_eq : allValidLinkLeeGens L =
        (allValidLeeGens D).map (fun g => (g.1, g.2, ([] : List Bool))) := by
      unfold allValidLinkLeeGens
      rw [hf]
      change (allValidLeeGens D).flatMap (fun g => [(g.1, g.2, ([] : List Bool))]) = _
      induction (allValidLeeGens D) with
      | nil => rfl
      | cons _ _ ih => simp [ih]

    have h_link_gens_blocks : allValidLinkLeeGens L =
        (allBoolLists n).flatMap (fun u =>
          (allCircleLabelingsFlat D u).map (fun f => (u, f, ([] : List Bool)))) := by
      rw [h_link_gens_eq]
      unfold allValidLeeGens
      rw [List.map_flatMap]
      congr 1
      funext u
      rw [List.map_map]
      rfl

    have h_link_gens_cont : ∀ g : LinkLeeGen,
        (allValidLinkLeeGens L).contains g = true ↔
          g.2.2 = [] ∧ isValidLeeGen D (g.1, g.2.1) = true := by
      intro ⟨v, fp, ff⟩
      rw [List.contains_iff_mem, h_link_gens_eq, List.mem_map]
      constructor
      · rintro ⟨⟨v', fp'⟩, hmem, heq⟩
        injection heq with hv hrest
        injection hrest with hfp hff
        subst hv hfp
        exact ⟨hff.symm, (h_gens_mem (v', fp')).mp hmem⟩
      · rintro ⟨rfl, hval⟩
        exact ⟨(v, fp), (h_gens_mem (v, fp)).mpr hval, rfl⟩

    have h_clause1 : ∀ (v κ : List Bool), isValidLeeGen D (v, κ) = true →
        IsLinkLeeChain L (leeHomGrading D v) (psiBasis L v κ) := by
      intro v κ _ g hne
      unfold psiBasis at hne
      cases hcond : ((allValidLinkLeeGens L).contains g && (g.1 == v)) with
      | false =>
          rw [hcond] at hne
          exact False.elim (hne rfl)
      | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          refine ⟨hcond.1, ?_⟩
          unfold linkLeeHomGrading
          rw [hcond.2]

    let chi : Bool → Bool → ℚ := fun a b => if (!a) && b then (-1 : ℚ) else 1
    have h_chi_row : ∀ x y : Bool,
        chi x false * chi y false + chi x true * chi y true = if x = y then 2 else 0 := by
      intro x y
      cases x <;> cases y <;> norm_num [chi]
    have h_chi_col : ∀ x y : Bool,
        chi false x * chi false y + chi true x * chi true y = if x = y then 2 else 0 := by
      intro x y
      cases x <;> cases y <;> norm_num [chi]

    let foldStep : List Bool → ℕ → List (List Bool) → List (List Bool) :=
      fun v rep acc =>
        let c := circleOfFlat D v rep
        acc.map (fun f => setCircleLabelFlat n c false f) ++
        acc.map (fun f => setCircleLabelFlat n c true f)

    have h_unified_orth : ∀ (Φ : Bool → Bool → ℚ),
        (∀ x y : Bool, Φ false x * Φ false y + Φ true x * Φ true y = if x = y then 2 else 0) →
        ∀ (v u₁ u₂ : List Bool) (rs : List ℕ),
        rs.Nodup → (∀ r ∈ rs, r ∈ circleRepsFlat D v) →
        let foldLbls := rs.foldr (foldStep v) [List.replicate (4 * n) false]
        let prodF := fun (f u : List Bool) =>
          (rs.map (fun p => Φ (f.getD p false) (u.getD p false))).prod
        (foldLbls.map (fun f => prodF f u₁ * prodF f u₂)).sum =
          if (∀ p ∈ rs, u₁.getD p false = u₂.getD p false) then (2 : ℚ) ^ rs.length else 0 := by
      intro Φ hΦ v u₁ u₂ rs
      induction rs with
      | nil =>
          intro _ _
          simp
      | cons r₀ tl ih =>
          intro hnodup hsub
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hr₀_not, htl_nodup⟩
          have htl_sub : ∀ r ∈ tl, r ∈ circleRepsFlat D v := fun r hr => hsub r (by simp [hr])
          have h_ih := ih htl_nodup htl_sub
          dsimp only at h_ih ⊢
          have hr₀_rep : r₀ ∈ circleRepsFlat D v := hsub r₀ (by simp)
          have hr₀_lt : r₀ < 4 * n := (h_reps v).2.1 r₀ hr₀_rep
          have hr₀_self : r₀ ∈ circleOfFlat D v r₀ := (h_circle v r₀ hr₀_lt).1
          let c₀ := circleOfFlat D v r₀
          have hc₀_r₀ : c₀.contains r₀ = true := List.contains_iff_mem.mpr hr₀_self
          have hc₀_tl : ∀ p ∈ tl, c₀.contains p = false := by
            intro p hp
            have hne : r₀ ≠ p := fun heq => hr₀_not (heq ▸ hp)
            exact (h_reps v).2.2.1 r₀ hr₀_rep p (htl_sub p hp) hne
          let L_tl := tl.foldr (foldStep v) [List.replicate (4 * n) false]
          let prodTl := fun (f u : List Bool) =>
            (tl.map (fun p => Φ (f.getD p false) (u.getD p false))).prod
          have h_prod_cons : ∀ (b : Bool) (f u : List Bool),
              ((r₀ :: tl).map (fun p =>
                Φ ((setCircleLabelFlat n c₀ b f).getD p false) (u.getD p false))).prod =
              Φ b (u.getD r₀ false) * prodTl f u := by
            intro b f u
            simp only [List.map_cons, List.prod_cons]
            rw [h_setC_getD c₀ b f r₀ hr₀_lt, hc₀_r₀]
            dsimp only [prodTl]
            congr 2
            apply List.map_congr_left
            intro p hp
            have hp_lt : p < 4 * n := (h_reps v).2.1 p (htl_sub p hp)
            rw [h_setC_getD c₀ b f p hp_lt, hc₀_tl p hp]
            rfl
          simp only [List.foldr_cons, foldStep, List.map_append, List.sum_append, List.map_map]
          have h_map_b : ∀ b : Bool,
              (L_tl.map ((fun f =>
                ((r₀ :: tl).map (fun p => Φ (f.getD p false) (u₁.getD p false))).prod *
                ((r₀ :: tl).map (fun p => Φ (f.getD p false) (u₂.getD p false))).prod) ∘
                (fun f => setCircleLabelFlat n c₀ b f))).sum =
              (Φ b (u₁.getD r₀ false) * Φ b (u₂.getD r₀ false)) *
                (L_tl.map (fun f => prodTl f u₁ * prodTl f u₂)).sum := by
            intro b
            have h_fn : ((fun f : List Bool =>
                ((r₀ :: tl).map (fun p => Φ (f.getD p false) (u₁.getD p false))).prod *
                ((r₀ :: tl).map (fun p => Φ (f.getD p false) (u₂.getD p false))).prod) ∘
                (fun f => setCircleLabelFlat n c₀ b f)) =
                (fun f => (Φ b (u₁.getD r₀ false) * Φ b (u₂.getD r₀ false)) *
                  (prodTl f u₁ * prodTl f u₂)) := by
              funext f
              simp only [Function.comp_apply, h_prod_cons]
              ring
            rw [h_fn]
            exact h_rat_sum_mul _ L_tl _
          change (L_tl.map (_ ∘ _)).sum + (L_tl.map (_ ∘ _)).sum = _
          rw [h_map_b false, h_map_b true, ← add_mul, hΦ (u₁.getD r₀ false) (u₂.getD r₀ false), h_ih]
          by_cases h0 : u₁.getD r₀ false = u₂.getD r₀ false
          · by_cases hrest : ∀ p ∈ tl, u₁.getD p false = u₂.getD p false
            · simp only [List.forall_mem_cons, h0, eq_true hrest, and_self, ↓reduceIte, List.length_cons, pow_succ]
              ring
            · simp only [List.forall_mem_cons, h0, eq_false hrest, and_false, ↓reduceIte]
              ring
          · simp only [List.forall_mem_cons, h0, false_and, ↓reduceIte]
            ring

    have h_valid_eq_on_reps : ∀ (v u₁ u₂ : List Bool),
        isValidLeeGen D (v, u₁) = true →
        isValidLeeGen D (v, u₂) = true →
        ((∀ p ∈ circleRepsFlat D v, u₁.getD p false = u₂.getD p false) ↔ u₁ = u₂) := by
      intro v u₁ u₂ hu₁ hu₂
      refine ⟨?_, fun h => by subst h; intro _ _; rfl⟩
      intro h_on_reps
      have hl₁ : u₁.length = 4 * n := by
        unfold isValidLeeGen at hu₁; simp only [Bool.and_eq_true, beq_iff_eq] at hu₁; exact hu₁.1.2
      have hl₂ : u₂.length = 4 * n := by
        unfold isValidLeeGen at hu₂; simp only [Bool.and_eq_true, beq_iff_eq] at hu₂; exact hu₂.1.2
      apply List.ext_getElem (hl₁.trans hl₂.symm)
      intro q hq₁ hq₂
      have hq_lt : q < 4 * n := by omega
      obtain ⟨r, hr_mem, hrq⟩ := (h_reps v).2.2.2 q hq_lt
      have hq_in : q ∈ circleOfFlat D v r := List.contains_iff_mem.mp hrq
      have hr_lt : r < 4 * n := (h_reps v).2.1 r hr_mem
      rw [← h_getD_lt u₁ q false hq₁, ← h_getD_lt u₂ q false hq₂]
      rw [h_const v u₁ hu₁ r hr_lt q hq_in, h_const v u₂ hu₂ r hr_lt q hq_in]
      exact h_on_reps r hr_mem

    have h_psi_on_valid : ∀ (v κ f : List Bool),
        v.length = n → f ∈ allCircleLabelingsFlat D v →
        psiBasis L v κ (v, f, []) =
          ((circleRepsFlat D v).map (fun p => chi (κ.getD p false) (f.getD p false))).prod := by
      intro v κ f hvlen hf_mem
      have hval : isValidLeeGen D (v, f) = true := (h_lbls_mem v f hvlen).mp hf_mem
      have hcont : (allValidLinkLeeGens L).contains (v, f, []) = true :=
        (h_link_gens_cont (v, f, [])).mpr ⟨rfl, hval⟩
      unfold psiBasis
      rw [hcont]
      simp [chi, D]

    have h_clause2 : ∀ (v₁ κ₁ v₂ κ₂ : List Bool),
        isValidLeeGen D (v₁, κ₁) = true →
        isValidLeeGen D (v₂, κ₂) = true →
        innerLinkLee L (psiBasis L v₁ κ₁) (psiBasis L v₂ κ₂) =
          if v₁ = v₂ ∧ κ₁ = κ₂ then (2 : ℚ) ^ (circleRepsFlat D v₁).length else 0 := by
      intro v₁ κ₁ v₂ κ₂ hv₁ hv₂
      by_cases hv_eq : v₁ = v₂
      · subst hv_eq
        have hvlen : v₁.length = n := by
          unfold isValidLeeGen at hv₁; simp only [Bool.and_eq_true, beq_iff_eq] at hv₁; exact hv₁.1.1
        have hv_mem : v₁ ∈ allBoolLists n := ((h_bool_lists n).2 v₁).mpr hvlen
        unfold innerLinkLee
        rw [h_link_gens_blocks, List.map_flatMap]
        have h_rewrite_map : (fun u =>
            List.map (fun g => psiBasis L v₁ κ₁ g * psiBasis L v₁ κ₂ g)
              (List.map (fun f => (u, f, ([] : List Bool))) (allCircleLabelingsFlat D u))) =
            (fun u => (allCircleLabelingsFlat D u).map (fun f =>
              psiBasis L v₁ κ₁ (u, f, []) * psiBasis L v₁ κ₂ (u, f, []))) := by
          funext u; rw [List.map_map]; rfl
        rw [h_rewrite_map]
        rw [h_flatMap_single (allBoolLists n) v₁ (allCircleLabelingsFlat D)
          (fun u f => psiBasis L v₁ κ₁ (u, f, []) * psiBasis L v₁ κ₂ (u, f, []))
          (h_bool_lists n).1 hv_mem
          (fun u _ hne f _ => by
            unfold psiBasis
            have hbeq : ((u, f, ([] : List Bool)).1 == v₁) = false := beq_false_of_ne hne
            simp [hbeq])]
        have h_on_v₁ : (allCircleLabelingsFlat D v₁).map (fun f =>
              psiBasis L v₁ κ₁ (v₁, f, []) * psiBasis L v₁ κ₂ (v₁, f, [])) =
            (allCircleLabelingsFlat D v₁).map (fun f =>
              ((circleRepsFlat D v₁).map (fun p => chi (κ₁.getD p false) (f.getD p false))).prod *
              ((circleRepsFlat D v₁).map (fun p => chi (κ₂.getD p false) (f.getD p false))).prod) := by
          apply List.map_congr_left
          intro f hf_mem
          rw [h_psi_on_valid v₁ κ₁ f hvlen hf_mem, h_psi_on_valid v₁ κ₂ f hvlen hf_mem]
        rw [h_on_v₁]
        have h_orth := h_unified_orth (fun b a => chi a b) h_chi_row v₁ κ₁ κ₂
          (circleRepsFlat D v₁) (h_reps v₁).1 (fun _ h => h)
        dsimp only at h_orth
        change ((allCircleLabelingsFlat D v₁).map _).sum = _ at h_orth
        rw [h_orth]
        simp only [true_and, h_valid_eq_on_reps v₁ κ₁ κ₂ hv₁ hv₂, D]
      · unfold innerLinkLee
        rw [h_sum_zero (allValidLinkLeeGens L)]
        · simp [hv_eq]
        · intro g _
          unfold psiBasis
          by_cases hg1 : g.1 = v₁
          · have hg2 : (g.1 == v₂) = false := beq_false_of_ne (hg1 ▸ hv_eq)
            simp [hg2]
          · have hg1' : (g.1 == v₁) = false := beq_false_of_ne hg1
            simp [hg1']

    have h_clause3 : ∀ (i : ℤ) (z : LinkLeeGen → ℚ), IsLinkLeeChain L i z →
        z = ((((allValidLeeGens D).map Prod.snd).dedup).map (fun κ =>
          (((allBoolLists n).filter (fun v =>
            isValidLeeGen D (v, κ) && (leeHomGrading D v == i))).map (fun v =>
              hadamardCoeff L z v κ • psiBasis L v κ)).sum)).sum := by
      intro i z hz
      funext g₀
      rcases g₀ with ⟨v₀, fp₀, ff₀⟩
      let kappas := ((allValidLeeGens D).map Prod.snd).dedup
      let vs := fun κ : List Bool =>
        (allBoolLists n).filter (fun v => isValidLeeGen D (v, κ) && (leeHomGrading D v == i))
      rw [h_eval_sum]
      by_cases hg₀_supp : (allValidLinkLeeGens L).contains (v₀, fp₀, ff₀) = true ∧
          leeHomGrading D v₀ = i
      · rcases hg₀_supp with ⟨hg₀_cont, hg₀_gr⟩
        obtain ⟨rfl, hg₀_val⟩ := (h_link_gens_cont (v₀, fp₀, ff₀)).mp hg₀_cont
        have hv₀_len : v₀.length = n := by
          unfold isValidLeeGen at hg₀_val; simp only [Bool.and_eq_true, beq_iff_eq] at hg₀_val; exact hg₀_val.1.1
        have hv₀_bool : v₀ ∈ allBoolLists n := ((h_bool_lists n).2 v₀).mpr hv₀_len
        have hfp₀_mem : fp₀ ∈ allCircleLabelingsFlat D v₀ := (h_lbls_mem v₀ fp₀ hv₀_len).mpr hg₀_val
        have h_inner_v : ∀ κ : List Bool,
            (((vs κ).map (fun v => hadamardCoeff L z v κ • psiBasis L v κ)).sum) (v₀, fp₀, []) =
              if isValidLeeGen D (v₀, κ) = true then
                hadamardCoeff L z v₀ κ * psiBasis L v₀ κ (v₀, fp₀, [])
              else 0 := by
          intro κ
          rw [h_eval_sum]
          cases hvk : isValidLeeGen D (v₀, κ) with
          | true =>
              have hv₀_in_vs : v₀ ∈ vs κ := by
                simp [vs, hv₀_bool, hvk, hg₀_gr]
              have hvs_nodup : (vs κ).Nodup := List.Nodup.filter _ (h_bool_lists n).1
              rw [h_sum_single (vs κ) v₀
                (fun v => (hadamardCoeff L z v κ • psiBasis L v κ) (v₀, fp₀, []))
                hvs_nodup hv₀_in_vs
                (fun v _ hne => by
                  simp only [Pi.smul_apply, smul_eq_mul, psiBasis]
                  have hbeq : ((v₀, fp₀, ([] : List Bool)).1 == v) = false := beq_false_of_ne (Ne.symm hne)
                  simp [hbeq])]
              simp [Pi.smul_apply, smul_eq_mul]
          | false =>
              apply h_sum_zero (vs κ)
              intro v hv_in
              have hne : v ≠ v₀ := by
                intro rfl
                have hf := (List.mem_filter.mp hv_in).2
                simp [hvk] at hf
              simp only [Pi.smul_apply, smul_eq_mul, psiBasis]
              have hbeq : ((v₀, fp₀, ([] : List Bool)).1 == v) = false := beq_false_of_ne (Ne.symm hne)
              simp [hbeq]
        have h_map_kappas : (kappas.map (fun κ =>
              (((vs κ).map (fun v => hadamardCoeff L z v κ • psiBasis L v κ)).sum) (v₀, fp₀, []))).sum =
            ((kappas.filter (fun κ => isValidLeeGen D (v₀, κ))).map (fun κ =>
              hadamardCoeff L z v₀ κ * psiBasis L v₀ κ (v₀, fp₀, []))).sum := by
          have h_eq : kappas.map (fun κ =>
                (((vs κ).map (fun v => hadamardCoeff L z v κ • psiBasis L v κ)).sum) (v₀, fp₀, [])) =
              kappas.map (fun κ =>
                if isValidLeeGen D (v₀, κ) = true then
                  hadamardCoeff L z v₀ κ * psiBasis L v₀ κ (v₀, fp₀, [])
                else 0) := by
            apply List.map_congr_left
            intro κ _; exact h_inner_v κ
          rw [h_eq]
          clear h_eq
          induction kappas with
          | nil => simp
          | cons κ tl ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              cases hk : isValidLeeGen D (v₀, κ) <;> simp [ih]
        dsimp only [kappas, vs, D, n] at h_map_kappas ⊢
        rw [h_map_kappas]
        have h_perm_lbls : (kappas.filter (fun κ => isValidLeeGen D (v₀, κ))).Perm
            (allCircleLabelingsFlat D v₀) := by
          rw [List.perm_ext_iff_of_nodup
            (List.Nodup.filter _ (List.nodup_dedup _))
            (h_lbls_nodup v₀)]
          intro κ
          rw [List.mem_filter, h_lbls_mem v₀ κ hv₀_len]
          refine ⟨fun h => h.2, fun hval => ⟨?_, hval⟩⟩
          rw [List.mem_dedup, List.mem_map]
          exact ⟨(v₀, κ), (h_gens_mem (v₀, κ)).mpr hval, rfl⟩
        rw [(h_perm_lbls.map (fun κ =>
          hadamardCoeff L z v₀ κ * psiBasis L v₀ κ (v₀, fp₀, []))).sum_eq]
        let denom : ℚ := (2 : ℚ) ^ (circleRepsFlat D v₀).length
        have h_denom_ne : denom ≠ 0 := pow_ne_zero _ (by norm_num)
        have h_inner_z : ∀ κ ∈ allCircleLabelingsFlat D v₀,
            innerLinkLee L z (psiBasis L v₀ κ) =
              ((allCircleLabelingsFlat D v₀).map (fun fp =>
                z (v₀, fp, []) * psiBasis L v₀ κ (v₀, fp, []))).sum := by
          intro κ _
          unfold innerLinkLee
          rw [h_link_gens_blocks, List.map_flatMap]
          have h_rw : (fun u =>
              List.map (fun g => z g * psiBasis L v₀ κ g)
                (List.map (fun f => (u, f, ([] : List Bool))) (allCircleLabelingsFlat D u))) =
              (fun u => (allCircleLabelingsFlat D u).map (fun f =>
                z (u, f, []) * psiBasis L v₀ κ (u, f, []))) := by
            funext u; rw [List.map_map]; rfl
          rw [h_rw]
          exact h_flatMap_single (allBoolLists n) v₀ (allCircleLabelingsFlat D)
            (fun u f => z (u, f, []) * psiBasis L v₀ κ (u, f, []))
            (h_bool_lists n).1 hv₀_bool
            (fun u _ hne f _ => by
              unfold psiBasis
              have hbeq : ((u, f, ([] : List Bool)).1 == v₀) = false := beq_false_of_ne hne
              simp [hbeq])
        have h_expand_sum : ((allCircleLabelingsFlat D v₀).map (fun κ =>
              hadamardCoeff L z v₀ κ * psiBasis L v₀ κ (v₀, fp₀, []))).sum =
            denom⁻¹ * ((allCircleLabelingsFlat D v₀).map (fun κ =>
              ((allCircleLabelingsFlat D v₀).map (fun fp =>
                z (v₀, fp, []) *
                  (psiBasis L v₀ κ (v₀, fp, []) * psiBasis L v₀ κ (v₀, fp₀, [])))).sum)).sum := by
          rw [← h_rat_sum_mul]
          congr 1
          apply List.map_congr_left
          intro κ hκ
          unfold hadamardCoeff
          change (innerLinkLee L z (psiBasis L v₀ κ) / denom) * psiBasis L v₀ κ (v₀, fp₀, []) = _
          rw [h_inner_z κ hκ, div_eq_mul_inv]
          have h_mul_in : ((allCircleLabelingsFlat D v₀).map (fun fp =>
                z (v₀, fp, []) * psiBasis L v₀ κ (v₀, fp, []))).sum * psiBasis L v₀ κ (v₀, fp₀, []) =
              ((allCircleLabelingsFlat D v₀).map (fun fp =>
                z (v₀, fp, []) * (psiBasis L v₀ κ (v₀, fp, []) * psiBasis L v₀ κ (v₀, fp₀, [])))).sum := by
            rw [mul_comm, ← h_rat_sum_mul]
            congr 1
            apply List.map_congr_left
            intro fp _
            ring
          rw [← h_mul_in]
          ring
        rw [h_expand_sum, h_sum_comm]
        have h_col_sum : ∀ fp ∈ allCircleLabelingsFlat D v₀,
            ((allCircleLabelingsFlat D v₀).map (fun κ =>
              z (v₀, fp, []) * (psiBasis L v₀ κ (v₀, fp, []) * psiBasis L v₀ κ (v₀, fp₀, [])))).sum =
            if fp = fp₀ then z (v₀, fp₀, []) * denom else 0 := by
          intro fp hfp
          rw [h_rat_sum_mul]
          have h_psi_rw : (allCircleLabelingsFlat D v₀).map (fun κ =>
                psiBasis L v₀ κ (v₀, fp, []) * psiBasis L v₀ κ (v₀, fp₀, [])) =
              (allCircleLabelingsFlat D v₀).map (fun κ =>
                ((circleRepsFlat D v₀).map (fun p => chi (κ.getD p false) (fp.getD p false))).prod *
                ((circleRepsFlat D v₀).map (fun p => chi (κ.getD p false) (fp₀.getD p false))).prod) := by
            apply List.map_congr_left
            intro κ _
            rw [h_psi_on_valid v₀ κ fp hv₀_len hfp, h_psi_on_valid v₀ κ fp₀ hv₀_len hfp₀_mem]
          rw [h_psi_rw]
          have h_orth := h_unified_orth chi h_chi_col v₀ fp fp₀
            (circleRepsFlat D v₀) (h_reps v₀).1 (fun _ h => h)
          dsimp only at h_orth
          change ((allCircleLabelingsFlat D v₀).map _).sum = _ at h_orth
          rw [h_orth]
          have hfp_val : isValidLeeGen D (v₀, fp) = true := (h_lbls_mem v₀ fp hv₀_len).mp hfp
          simp only [h_valid_eq_on_reps v₀ fp fp₀ hfp_val hg₀_val]
          split_ifs with heq
          · subst heq; rfl
          · simp
        have h_fp_map : (allCircleLabelingsFlat D v₀).map (fun fp =>
              ((allCircleLabelingsFlat D v₀).map (fun κ =>
                z (v₀, fp, []) * (psiBasis L v₀ κ (v₀, fp, []) * psiBasis L v₀ κ (v₀, fp₀, [])))).sum) =
            (allCircleLabelingsFlat D v₀).map (fun fp =>
              if fp = fp₀ then z (v₀, fp₀, []) * denom else 0) := by
          apply List.map_congr_left
          intro fp hfp; exact h_col_sum fp hfp
        rw [h_fp_map]
        rw [h_sum_single (allCircleLabelingsFlat D v₀) fp₀
          (fun fp => if fp = fp₀ then z (v₀, fp₀, []) * denom else 0)
          (h_lbls_nodup v₀) hfp₀_mem
          (fun fp _ hne => by simp [hne])]
        simp only [ite_true]
        rw [mul_comm (z (v₀, fp₀, [])) denom, ← mul_assoc, inv_mul_cancel₀ h_denom_ne, one_mul]
      · have hz_zero : z (v₀, fp₀, ff₀) = 0 := by
          by_contra hne
          have ⟨hc, hgr⟩ := hz (v₀, fp₀, ff₀) hne
          exact hg₀_supp ⟨hc, hgr⟩
        rw [hz_zero]
        symm
        apply h_sum_zero kappas
        intro κ _
        rw [h_eval_sum]
        apply h_sum_zero (vs κ)
        intro v hv_in
        have hv_flt := (List.mem_filter.mp hv_in).2
        simp only [Bool.and_eq_true, beq_iff_eq] at hv_flt
        simp only [Pi.smul_apply, smul_eq_mul, psiBasis]
        by_cases hc : (allValidLinkLeeGens L).contains (v₀, fp₀, ff₀) = true
        · have hv_ne : v₀ ≠ v := by
            intro rfl
            exact hg₀_supp ⟨hc, hv_flt.2⟩
          have hbeq : ((v₀, fp₀, ff₀).1 == v) = false := beq_false_of_ne hv_ne
          simp [hbeq]
        · have hc_f : (allValidLinkLeeGens L).contains (v₀, fp₀, ff₀) = false :=
            Bool.eq_false_iff.mpr hc
          rw [hc_f]
          simp

    exact ⟨h_clause1, h_clause2, h_clause3⟩

  have h_part3 : ∀ (L₀ : CheckerboardLink),
      IsValidCheckerboardLink L₀ →
      WellFormedCircleSpec L₀.crossings →
      ∀ (v : List Bool) (r : ℕ),
        v.length = L₀.crossings.length →
        r < L₀.crossings.length →
        v.getD r false = false →
        ResolutionSurgerySpec L₀.crossings v r := by
    clear L hL hf hn h_part1 h_part2
    intro L hL hWFC v r hv_len hr hvr
    dsimp only [ResolutionSurgerySpec]
    rcases hWFC with ⟨h_arc, h_res, h_circle, h_same_symm, h_same_trans, h_reps,
      _, _, _, _, _, _⟩
    rcases hL with ⟨_, _, _, _, _, hCB1, hCB2, _, _, _, _, _⟩
    set D := L.crossings
    set n := D.length
    set v' := v.set r true
    let cb : ℕ → Bool := fun p => L.cornerColor.getD p false

    have h_getD_lt : ∀ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length),
        l.getD i d = l[i]'hi := by
      intro α l i d hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl

    have h_same_iff : ∀ (w : List Bool) (a b : ℕ),
        sameCircleFlat D w a b = true ↔ b ∈ circleOfFlat D w a := by
      intro w a b
      unfold sameCircleFlat
      exact List.contains_iff_mem

    have hv'_len : v'.length = n := by
      simp [v', hv_len, n]

    have hv'_getD : ∀ r' < n, v'.getD r' false = if r = r' then true else v.getD r' false := by
      intro r' hr'
      rw [h_getD_lt v' r' false (by omega), List.getElem_set]
      by_cases heq : r = r'
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        exact (h_getD_lt v r' false (by omega)).symm

    have hv'_r : v'.getD r false = true := by
      rw [hv'_getD r hr]
      simp

    have h_res_div4 : ∀ (w : List Bool) (p : ℕ), (sigmaResFlat w p) / 4 = p / 4 := by
      intro w p
      have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      rcases hj with hj | hj | hj | hj <;> cases hw : w.getD (p / 4) false
      all_goals
        dsimp only [sigmaResFlat]
        rw [hw, hj]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

    have h_res_eq_off : ∀ p : ℕ, p < 4 * n → p / 4 ≠ r → sigmaResFlat v' p = sigmaResFlat v p := by
      intro p hp hne
      dsimp only [sigmaResFlat]
      rw [hv'_getD (p / 4) (by omega)]
      have hne' : ¬ (r = p / 4) := fun h => hne h.symm
      simp only [hne', ↓reduceIte]

    have h_res_v_r0 : sigmaResFlat v (4 * r) = 4 * r + 1 := by
      dsimp only [sigmaResFlat]
      have hd : (4 * r) / 4 = r := by omega
      have hm : (4 * r) % 4 = 0 := by omega
      rw [hd, hm, hvr]
      rfl

    have h_res_v_r2 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by
      dsimp only [sigmaResFlat]
      have hd : (4 * r + 2) / 4 = r := by omega
      have hm : (4 * r + 2) % 4 = 2 := by omega
      rw [hd, hm, hvr]
      rfl

    have h_res_v'_r1 : sigmaResFlat v' (4 * r + 1) = 4 * r + 2 := by
      dsimp only [sigmaResFlat]
      have hd : (4 * r + 1) / 4 = r := by omega
      have hm : (4 * r + 1) % 4 = 1 := by omega
      rw [hd, hm, hv'_r]
      rfl

    have h_clause2 : ∀ κ : List Bool,
        isValidLeeGen D (v, κ) = true →
        κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
        isValidLeeGen D (v', κ) = true := by
      intro κ hvκ hκ02
      unfold isValidLeeGen at hvκ ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hvκ ⊢
      refine ⟨⟨hv'_len, hvκ.1.2⟩, ?_⟩
      have hκ01 : κ.getD (4 * r + 1) false = κ.getD (4 * r) false := by
        have h := (hvκ.2 (4 * r) (by omega)).2
        rwa [h_res_v_r0] at h
      have hκ23 : κ.getD (4 * r + 3) false = κ.getD (4 * r + 2) false := by
        have h := (hvκ.2 (4 * r + 2) (by omega)).2
        rwa [h_res_v_r2] at h
      have hκ_block : ∀ q : ℕ, q / 4 = r → κ.getD q false = κ.getD (4 * r) false := by
        intro q hqdiv
        have hj : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
        rcases hj with hj | hj | hj | hj
        · have hq : q = 4 * r := by omega
          rw [hq]
        · have hq : q = 4 * r + 1 := by omega
          rw [hq, hκ01]
        · have hq : q = 4 * r + 2 := by omega
          rw [hq, hκ02]
        · have hq : q = 4 * r + 3 := by omega
          rw [hq, hκ23, hκ02]
      intro p hp
      refine ⟨(hvκ.2 p hp).1, ?_⟩
      by_cases hp_div : p / 4 = r
      · have hres_div : (sigmaResFlat v' p) / 4 = r := (h_res_div4 v' p).trans hp_div
        rw [hκ_block _ hres_div, hκ_block p hp_div]
      · rw [h_res_eq_off p hp hp_div]
        exact (hvκ.2 p hp).2

    have h_cb_ports : ∀ r' < n,
        cb (4 * r' + 1) = !cb (4 * r') ∧
        cb (4 * r' + 2) = cb (4 * r') ∧
        cb (4 * r' + 3) = !cb (4 * r') := by
      intro r' hr'
      have h0 := hCB1 r' hr' 0 (by omega)
      have h1 := hCB1 r' hr' 1 (by omega)
      have h2 := hCB1 r' hr' 2 (by omega)
      dsimp only [cb] at h0 h1 h2 ⊢
      simp only [Nat.add_zero] at h0
      have hm0 : (0 + 1) % 4 = 1 := by decide
      have hm1 : (1 + 1) % 4 = 2 := by decide
      have hm2 : (2 + 1) % 4 = 3 := by decide
      rw [hm0] at h0
      rw [hm1, h0, Bool.not_not] at h1
      rw [hm2, h1] at h2
      exact ⟨h0, h1, h2⟩

    have h_cb_res : ∀ (w : List Bool) (p : ℕ), p < 4 * n → cb (sigmaResFlat w p) = !cb p := by
      intro w p hp
      let r' := p / 4
      have hr' : r' < n := by omega
      obtain ⟨hc1, hc2, hc3⟩ := h_cb_ports r' hr'
      have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      unfold sigmaResFlat
      rcases hj with hj | hj | hj | hj <;> cases hw : w.getD r' false
      all_goals
        have hp_eq : p = 4 * r' + p % 4 := by omega
        rw [hp_eq]
        dsimp only
        have hd : (4 * r' + p % 4) / 4 = r' := by omega
        have hm : (4 * r' + p % 4) % 4 = p % 4 := by omega
        rw [hd, hm, hw, hj]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hc1, hc2, hc3, Bool.not_not]

    have h_cb_arc : ∀ p < 4 * n, cb (sigmaArcFlat D p) = !cb p := by
      intro p hp
      set r' := p / 4
      set j := p % 4
      have hr' : r' < n := by omega
      have hj_lt : j < 4 := by omega
      have hp_eq : p = 4 * r' + j := by omega
      obtain ⟨hc1, hc2, hc3⟩ := h_cb_ports r' hr'
      have h_arc_cb := hCB2 r' hr' j hj_lt
      change cb (sigmaArcFlat D (4 * r' + j)) = cb (4 * r' + (j + 3) % 4) at h_arc_cb
      rw [hp_eq, h_arc_cb]
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj_cases with hj0 | hj1 | hj2 | hj3
      · rw [hj0]; change cb (4 * r' + 3) = !cb (4 * r' + 0); rw [hc3]; rfl
      · rw [hj1]; change cb (4 * r' + 0) = !cb (4 * r' + 1); rw [Nat.add_zero, hc1, Bool.not_not]
      · rw [hj2]; change cb (4 * r' + 1) = !cb (4 * r' + 2); rw [hc1, hc2]
      · rw [hj3]; change cb (4 * r' + 2) = !cb (4 * r' + 3); rw [hc2, hc3, Bool.not_not]

    let tau : List Bool → ℕ → ℕ := fun w p => sigmaResFlat w (sigmaArcFlat D p)
    let tauInv : List Bool → ℕ → ℕ := fun w p => sigmaArcFlat D (sigmaResFlat w p)

    have h_tau_step : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
        tau w p < 4 * n ∧ cb (tau w p) = cb p ∧ tauInv w (tau w p) = p := by
      intro w p hp
      have harc_lt : sigmaArcFlat D p < 4 * n := (h_arc p hp).1
      have htau_lt : tau w p < 4 * n := (h_res w _ harc_lt).1
      have hcb : cb (tau w p) = cb p := by
        dsimp only [tau]
        rw [h_cb_res w _ harc_lt, h_cb_arc p hp, Bool.not_not]
      have hinv : tauInv w (tau w p) = p := by
        dsimp only [tau, tauInv]
        rw [(h_res w _ harc_lt).2, (h_arc p hp).2]
      exact ⟨htau_lt, hcb, hinv⟩

    have h_tau_iter : ∀ (w : List Bool) (k p : ℕ), p < 4 * n →
        ((tau w)^[k]) p < 4 * n ∧
        cb (((tau w)^[k]) p) = cb p ∧
        ((tauInv w)^[k]) (((tau w)^[k]) p) = p := by
      intro w k p hp
      induction k with
      | zero => simp [hp]
      | succ k ih =>
          rw [Function.iterate_succ_apply' (tau w), Function.iterate_succ_apply (tauInv w)]
          obtain ⟨hlt, hcb, hinv⟩ := h_tau_step w (((tau w)^[k]) p) ih.1
          refine ⟨hlt, hcb.trans ih.2.1, ?_⟩
          rw [hinv]
          exact ih.2.2

    have h_cyc_char : ∀ (w : List Bool) (orb : List ℕ) (hm : 1 ≤ orb.length),
        (∀ x ∈ orb, x < 4 * n) →
        (∀ (k : ℕ) (hk : k < orb.length),
          tau w (orb[k]'hk) = orb[(k + 1) % orb.length]'(Nat.mod_lt _ (by omega))) →
        ∀ y : ℕ, y ∈ circleOfFlat D w (orb[0]'(by omega)) ↔
          (y ∈ orb ∨ y ∈ orb.map (sigmaArcFlat D)) := by
      intro w orb hm hbnd hstep
      let m := orb.length
      let x₀ := orb[0]'(by omega)
      have hx₀_lt : x₀ < 4 * n := hbnd x₀ (List.getElem_mem _)
      have h_orb_in_C : ∀ (k : ℕ) (hk : k < m), orb[k]'hk ∈ circleOfFlat D w x₀ := by
        intro k
        induction k with
        | zero =>
            intro _
            exact (h_circle w x₀ hx₀_lt).1
        | succ k ih =>
            intro hk
            have hk_prev : k < m := by omega
            have hprev_in : orb[k]'hk_prev ∈ circleOfFlat D w x₀ := ih hk_prev
            have h_arc_in := ((h_circle w x₀ hx₀_lt).2.1 _ hprev_in).2.1
            have h_tau_in : tau w (orb[k]'hk_prev) ∈ circleOfFlat D w x₀ :=
              ((h_circle w x₀ hx₀_lt).2.1 _ h_arc_in).2.2
            rw [hstep k hk_prev] at h_tau_in
            have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
            simpa [m, hmod] using h_tau_in
      intro y
      constructor
      · intro hy
        let S : Set ℕ := {z | z ∈ orb ∨ z ∈ orb.map (sigmaArcFlat D)}
        have hx₀_S : x₀ ∈ S := Or.inl (List.getElem_mem _)
        have hS_closed : ∀ z ∈ S, z < 4 * n → sigmaArcFlat D z ∈ S ∧ sigmaResFlat w z ∈ S := by
          intro z hz _
          rcases hz with hz_orb | hz_map
          · refine ⟨Or.inr (List.mem_map_of_mem hz_orb), ?_⟩
            rcases List.mem_iff_getElem.mp hz_orb with ⟨j, hj, rfl⟩
            let k := if j = 0 then m - 1 else j - 1
            have hk : k < m := by dsimp only [k]; split_ifs <;> omega
            have hmod : (k + 1) % m = j := by
              dsimp only [k]
              split_ifs with hj0
              · subst hj0
                have h1 : m - 1 + 1 = m := by omega
                rw [h1, Nat.mod_self]
              · have h1 : j - 1 + 1 = j := by omega
                rw [h1]
                exact Nat.mod_eq_of_lt hj
            have htau_eq := hstep k hk
            have h_idx : orb[(k + 1) % m]'(Nat.mod_lt _ (by omega)) = orb[j]'hj := by
              congr 1
            rw [h_idx] at htau_eq
            have horb_k_lt : orb[k]'hk < 4 * n := hbnd _ (List.getElem_mem _)
            have harc_k_lt : sigmaArcFlat D (orb[k]'hk) < 4 * n := (h_arc _ horb_k_lt).1
            have hres_inv : sigmaResFlat w (orb[j]'hj) = sigmaArcFlat D (orb[k]'hk) := by
              rw [← htau_eq]
              dsimp only [tau]
              exact (h_res w _ harc_k_lt).2
            rw [hres_inv]
            exact Or.inr (List.mem_map_of_mem (List.getElem_mem _))
          · rcases List.mem_map.mp hz_map with ⟨u, hu_orb, rfl⟩
            have hu_lt : u < 4 * n := hbnd u hu_orb
            refine ⟨Or.inl ((h_arc u hu_lt).2.symm ▸ hu_orb), ?_⟩
            rcases List.mem_iff_getElem.mp hu_orb with ⟨k, hk, rfl⟩
            change tau w (orb[k]'hk) ∈ S
            rw [hstep k hk]
            exact Or.inl (List.getElem_mem _)
        exact (h_circle w x₀ hx₀_lt).2.2 S hx₀_S hS_closed y hy
      · rintro (hy_orb | hy_map)
        · rcases List.mem_iff_getElem.mp hy_orb with ⟨k, hk, rfl⟩
          exact h_orb_in_C k hk
        · rcases List.mem_map.mp hy_map with ⟨u, hu_orb, rfl⟩
          rcases List.mem_iff_getElem.mp hu_orb with ⟨k, hk, rfl⟩
          exact ((h_circle w x₀ hx₀_lt).2.1 _ (h_orb_in_C k hk)).2.1

    have h_min_orb : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
        ∃ orb : List ℕ,
          1 ≤ orb.length ∧
          orb.Nodup ∧
          (∀ h0 : 0 < orb.length, orb[0]'h0 = p) ∧
          (∀ x ∈ orb, x < 4 * n ∧ cb x = cb p) ∧
          (∀ (k : ℕ) (hk : k < orb.length),
            tau w (orb[k]'hk) = orb[(k + 1) % orb.length]'(Nat.mod_lt _ (by omega))) ∧
          (∀ y : ℕ, y ∈ circleOfFlat D w p ↔ (y ∈ orb ∨ y ∈ orb.map (sigmaArcFlat D))) ∧
          (∀ y : ℕ, cb y = cb p → (y ∈ circleOfFlat D w p ↔ y ∈ orb)) := by
      intro w p hp
      have h_maps : Set.MapsTo (fun k => ((tau w)^[k]) p)
          (Finset.range (4 * n + 1) : Set ℕ) (Finset.range (4 * n) : Set ℕ) := by
        intro k _
        exact Finset.mem_range.mpr (h_tau_iter w k p hp).1
      have h_card_lt : (Finset.range (4 * n)).card < (Finset.range (4 * n + 1)).card := by
        simp
      obtain ⟨a, _, b, _, hab_ne, hab_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to h_card_lt h_maps
      have h_cancel : ∀ i j : ℕ, i < j → ((tau w)^[i]) p = ((tau w)^[j]) p →
          1 ≤ j - i ∧ ((tau w)^[j - i]) p = p := by
        intro i j hij heq
        refine ⟨by omega, ?_⟩
        have hj_eq : j = i + (j - i) := by omega
        rw [hj_eq, Function.iterate_add_apply] at heq
        have h_ap := congrArg ((tauInv w)^[i]) heq
        have h_lhs := (h_tau_iter w i p hp).2.2
        have h_rhs := (h_tau_iter w i (((tau w)^[j - i]) p) (h_tau_iter w (j - i) p hp).1).2.2
        rw [h_lhs, h_rhs] at h_ap
        exact h_ap.symm
      have h_ex_per : ∃ d : ℕ, 1 ≤ d ∧ ((tau w)^[d]) p = p := by
        rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hgt
        · exact ⟨b - a, h_cancel a b hlt hab_eq⟩
        · exact ⟨a - b, h_cancel b a hgt hab_eq.symm⟩
      classical
      let d := Nat.find h_ex_per
      obtain ⟨hd_pos, hd_per⟩ := Nat.find_spec h_ex_per
      have hd_min : ∀ m < d, ¬ (1 ≤ m ∧ ((tau w)^[m]) p = p) := fun m hm => Nat.find_min h_ex_per hm
      let orb := (List.range d).map (fun k => ((tau w)^[k]) p)
      have horb_len : orb.length = d := by simp [orb]
      have horb_pos : 1 ≤ orb.length := by omega
      have horb_0 : ∀ h0 : 0 < orb.length, orb[0]'h0 = p := by
        intro _
        simp [orb]
      have horb_mem : ∀ x ∈ orb, x < 4 * n ∧ cb x = cb p := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
        exact ⟨(h_tau_iter w k p hp).1, (h_tau_iter w k p hp).2.1⟩
      have horb_nodup : orb.Nodup := by
        refine List.Nodup.map_on ?_ List.nodup_range
        intro i hi j hj heq
        have hi_lt : i < d := List.mem_range.mp hi
        have hj_lt : j < d := List.mem_range.mp hj
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hd_min (j - i) (by omega) (h_cancel i j hlt heq)
        · exact hd_min (i - j) (by omega) (h_cancel j i hgt heq.symm)
      have horb_step : ∀ (k : ℕ) (hk : k < orb.length),
          tau w (orb[k]'hk) = orb[(k + 1) % orb.length]'(Nat.mod_lt _ (by omega)) := by
        intro k hk
        have hk_d : k < d := by omega
        simp only [orb, List.getElem_map, List.getElem_range, horb_len]
        rw [← Function.iterate_succ_apply' (tau w) k p]
        by_cases hk1 : k + 1 < d
        · rw [Nat.mod_eq_of_lt hk1]
        · have hk_eq : k + 1 = d := by omega
          rw [hk_eq, Nat.mod_self, Function.iterate_zero, id_eq]
          change ((tau w)^[k + 1]) p = p
          rw [hk_eq]
          exact hd_per
      have horb_char : ∀ y : ℕ, y ∈ circleOfFlat D w p ↔
          (y ∈ orb ∨ y ∈ orb.map (sigmaArcFlat D)) := by
        have h := h_cyc_char w orb horb_pos (fun x hx => (horb_mem x hx).1) horb_step
        rwa [horb_0 (by omega)] at h
      have horb_cb : ∀ y : ℕ, cb y = cb p → (y ∈ circleOfFlat D w p ↔ y ∈ orb) := by
        intro y hy_cb
        rw [horb_char y]
        refine ⟨?_, Or.inl⟩
        rintro (hy_in | hy_map)
        · exact hy_in
        · exfalso
          rcases List.mem_map.mp hy_map with ⟨z, hz_orb, rfl⟩
          have hz_props := horb_mem z hz_orb
          have h_arc_cb := h_cb_arc z hz_props.1
          rw [hz_props.2, hy_cb] at h_arc_cb
          cases cb p <;> simp at h_arc_cb
      exact ⟨orb, horb_pos, horb_nodup, horb_0, horb_mem, horb_step, horb_char, horb_cb⟩

    have h_tau_transp : ∀ x < 4 * n, cb x = cb (4 * r) →
        tau v' x =
          if tau v x = 4 * r then 4 * r + 2
          else if tau v x = 4 * r + 2 then 4 * r
          else tau v x := by
      intro x hx hcb_x
      let y := sigmaArcFlat D x
      have hy_lt : y < 4 * n := (h_arc x hx).1
      have hy_cb : cb y = !cb (4 * r) := (h_cb_arc x hx).trans (congrArg Bool.not hcb_x)
      by_cases hy_div : y / 4 = r
      · obtain ⟨hc1, hc2, hc3⟩ := h_cb_ports r hr
        have hj : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
        rcases hj with hj0 | hj1 | hj2 | hj3
        · exfalso
          have hy_eq : y = 4 * r := by omega
          rw [hy_eq] at hy_cb
          cases cb (4 * r) <;> simp at hy_cb
        · have hy_eq : y = 4 * r + 1 := by omega
          have htv : tau v x = 4 * r := by
            change sigmaResFlat v y = 4 * r
            rw [hy_eq]
            dsimp only [sigmaResFlat]
            have hd : (4 * r + 1) / 4 = r := by omega
            have hm : (4 * r + 1) % 4 = 1 := by omega
            rw [hd, hm, hvr]
            simp
          have htv' : tau v' x = 4 * r + 2 := by
            change sigmaResFlat v' y = 4 * r + 2
            rw [hy_eq, h_res_v'_r1]
          rw [htv, htv']
          simp
        · exfalso
          have hy_eq : y = 4 * r + 2 := by omega
          rw [hy_eq, hc2] at hy_cb
          cases cb (4 * r) <;> simp at hy_cb
        · have hy_eq : y = 4 * r + 3 := by omega
          have htv : tau v x = 4 * r + 2 := by
            change sigmaResFlat v y = 4 * r + 2
            rw [hy_eq]
            dsimp only [sigmaResFlat]
            have hd : (4 * r + 3) / 4 = r := by omega
            have hm : (4 * r + 3) % 4 = 3 := by omega
            rw [hd, hm, hvr]
            rfl
          have htv' : tau v' x = 4 * r := by
            change sigmaResFlat v' y = 4 * r
            rw [hy_eq]
            dsimp only [sigmaResFlat]
            have hd : (4 * r + 3) / 4 = r := by omega
            have hm : (4 * r + 3) % 4 = 3 := by omega
            rw [hd, hm, hv'_r]
            simp
          have hne20 : 4 * r + 2 ≠ 4 * r := by omega
          rw [htv, htv']
          simp only [hne20, ↓reduceIte]
      · have htv_eq : tau v' x = tau v x := h_res_eq_off y hy_lt hy_div
        have htv_div : (tau v x) / 4 ≠ r := (h_res_div4 v y).trans_ne hy_div
        have hne0 : tau v x ≠ 4 * r := fun h => htv_div (by omega)
        have hne2 : tau v x ≠ 4 * r + 2 := fun h => htv_div (by omega)
        rw [htv_eq]
        simp [hne0, hne2]

    have h_nodup_inj : ∀ (xs : List ℕ), xs.Nodup →
        ∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
          xs[i]'hi = xs[j]'hj → i = j := by
      intro xs
      induction xs with
      | nil => intro _ i _ hi; simp at hi
      | cons hd tl ih =>
          intro hnod i j hi hj heq
          rw [List.nodup_cons] at hnod
          cases i with
          | zero =>
              cases j with
              | zero => rfl
              | succ j' =>
                  exfalso
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                  exact hnod.1 (heq ▸ List.getElem_mem _)
          | succ i' =>
              cases j with
              | zero =>
                  exfalso
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                  exact hnod.1 (heq.symm ▸ List.getElem_mem _)
              | succ j' =>
                  simp only [List.getElem_cons_succ] at heq
                  exact congrArg Nat.succ (ih hnod.2 i' j' (by simpa using hi) (by simpa using hj) heq)

    have h_filter_len_split : ∀ (xs : List ℕ) (pred : ℕ → Bool),
        xs.length = (xs.filter pred).length + (xs.filter (fun p => !pred p)).length := by
      intro xs pred
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
          simp only [List.length_cons, List.filter_cons]
          cases pred hd <;> simp [ih] <;> omega

    have h_passive_sub : ∀ (wa wb : List Bool) (q : ℕ), q < 4 * n →
        (∀ p < 4 * n, p / 4 ≠ r → sigmaResFlat wa p = sigmaResFlat wb p) →
        (∀ x ∈ circleOfFlat D wa q, x / 4 ≠ r) →
        ∀ x ∈ circleOfFlat D wa q, x ∈ circleOfFlat D wb q := by
      intro wa wb q hq hres_off hav x hx
      have h_both := (h_circle wa q hq).2.2
        {z | z ∈ circleOfFlat D wa q ∧ z ∈ circleOfFlat D wb q}
        ⟨(h_circle wa q hq).1, (h_circle wb q hq).1⟩
        (fun z hz hz_lt => by
          refine ⟨⟨((h_circle wa q hq).2.1 z hz.1).2.1, ((h_circle wb q hq).2.1 z hz.2).2.1⟩, ?_⟩
          refine ⟨((h_circle wa q hq).2.1 z hz.1).2.2, ?_⟩
          rw [hres_off z hz_lt (hav z hz.1)]
          exact ((h_circle wb q hq).2.1 z hz.2).2.2)
        x hx
      exact h_both.2

    have h_rest_eq : ∀ (C_act : List ℕ),
        (∀ p < 4 * n, p ∉ C_act →
          ∀ x : ℕ, x ∈ circleOfFlat D v' p ↔ x ∈ circleOfFlat D v p) →
        (circleRepsFlat D v').filter (fun p => !C_act.contains p) =
          (circleRepsFlat D v).filter (fun p => !C_act.contains p) := by
      intro C_act h_eq_off
      unfold circleRepsFlat
      rw [List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro p hp
      have hp_lt : p < 4 * n := List.mem_range.mp hp
      cases hcont : C_act.contains p with
      | true => simp
      | false =>
          simp only [Bool.not_false, Bool.true_and]
          have hp_not : p ∉ C_act := fun hm => by rw [List.contains_iff_mem.mpr hm] at hcont; cases hcont
          have h_fn : (fun q => sameCircleFlat D v' p q) = (fun q => sameCircleFlat D v p q) := by
            funext q
            cases h1 : sameCircleFlat D v' p q <;> cases h2 : sameCircleFlat D v p q
            · rfl
            · exfalso
              have h := (h_eq_off p hp_lt hp_not q).mpr ((h_same_iff v p q).mp h2)
              rw [← h_same_iff v' p q, h1] at h; cases h
            · exfalso
              have h := (h_eq_off p hp_lt hp_not q).mp ((h_same_iff v' p q).mp h1)
              rw [← h_same_iff v p q, h2] at h; cases h
            · rfl
          rw [h_fn]

    have h_unique_rep : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
        ∃ r₀ ∈ circleRepsFlat D w,
          r₀ ∈ circleOfFlat D w p ∧
          ∀ r' ∈ circleRepsFlat D w, r' ∈ circleOfFlat D w p → r' = r₀ := by
      intro w p hp
      obtain ⟨r₀, hr₀_mem, hr₀_p⟩ := (h_reps w).2.2.2 p hp
      have hr₀_lt : r₀ < 4 * n := (h_reps w).2.1 r₀ hr₀_mem
      have hp_r₀ : sameCircleFlat D w p r₀ = true := by
        rw [h_same_symm w p r₀ hp hr₀_lt]; exact hr₀_p
      refine ⟨r₀, hr₀_mem, (h_same_iff w p r₀).mp hp_r₀, ?_⟩
      intro r' hr'_mem hr'_in
      by_contra hne
      have h_pr' : sameCircleFlat D w p r' = true := (h_same_iff w p r').mpr hr'_in
      have h_r₀r' : sameCircleFlat D w r₀ r' = true := h_same_trans w r₀ p r' hr₀_lt hr₀_p h_pr'
      have h_false := (h_reps w).2.2.1 r₀ hr₀_mem r' hr'_mem (Ne.symm hne)
      rw [h_false] at h_r₀r'; cases h_r₀r'

    have h_ports_in_v02 : ∀ x : ℕ, x / 4 = r →
        x ∈ circleOfFlat D v (4 * r) ∨ x ∈ circleOfFlat D v (4 * r + 2) := by
      intro x hdiv
      have hj : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hj with hj | hj | hj | hj
      · have hx : x = 4 * r := by omega
        rw [hx]; exact Or.inl (h_circle v (4 * r) (by omega)).1
      · have hx : x = 4 * r + 1 := by omega
        rw [hx, ← h_res_v_r0]
        exact Or.inl ((h_circle v (4 * r) (by omega)).2.1 (4 * r) (h_circle v (4 * r) (by omega)).1).2.2
      · have hx : x = 4 * r + 2 := by omega
        rw [hx]; exact Or.inr (h_circle v (4 * r + 2) (by omega)).1
      · have hx : x = 4 * r + 3 := by omega
        rw [hx, ← h_res_v_r2]
        exact Or.inr ((h_circle v (4 * r + 2) (by omega)).2.1 (4 * r + 2) (h_circle v (4 * r + 2) (by omega)).1).2.2

    cases h_same02 : sameCircleFlat D v (4 * r) (4 * r + 2) with
    | true =>
        obtain ⟨L₀, hL₀_pos, hL₀_nod, hL₀_0, hL₀_mem, hL₀_step, hL₀_char, hL₀_cb⟩ :=
          h_min_orb v (4 * r) (by omega)
        let d := L₀.length
        have hd_pos : 1 ≤ d := hL₀_pos
        have hcb_4r2 : cb (4 * r + 2) = cb (4 * r) := (h_cb_ports r hr).2.1
        have h4r2_in_L₀ : 4 * r + 2 ∈ L₀ :=
          (hL₀_cb (4 * r + 2) hcb_4r2).mp ((h_same_iff v (4 * r) (4 * r + 2)).mp h_same02)
        rcases List.mem_iff_getElem.mp h4r2_in_L₀ with ⟨s, hs_lt, hs_eq⟩
        have hs_pos : 1 ≤ s := by
          by_contra hs0
          have hs_zero : s = 0 := by omega
          subst hs_zero
          rw [hL₀_0 hs_lt] at hs_eq
          omega
        let L₁ := L₀.take s
        let L₂ := L₀.drop s
        have hL₁_len : L₁.length = s := by simp [L₁, List.length_take]; omega
        have hL₂_len : L₂.length = d - s := by simp [L₂, List.length_drop, d]
        have hL₁_pos : 1 ≤ L₁.length := by omega
        have hL₂_pos : 1 ≤ L₂.length := by omega
        have h_app : L₁ ++ L₂ = L₀ := List.take_append_drop s L₀
        have h_nod_app := hL₀_nod
        rw [← h_app, List.nodup_append] at h_nod_app
        rcases h_nod_app with ⟨hL₁_nod, hL₂_nod, hL₁₂_disj⟩
        have hL₀_eq_0 : ∀ (i : ℕ) (hi : i < d), L₀[i]'hi = 4 * r ↔ i = 0 := by
          intro i hi
          refine ⟨fun heq => h_nodup_inj L₀ hL₀_nod i 0 hi (by omega) (heq.trans (hL₀_0 (by omega)).symm),
                  fun hi0 => by subst hi0; exact hL₀_0 hi⟩
        have hL₀_eq_s : ∀ (i : ℕ) (hi : i < d), L₀[i]'hi = 4 * r + 2 ↔ i = s := by
          intro i hi
          refine ⟨fun heq => h_nodup_inj L₀ hL₀_nod i s hi hs_lt (heq.trans hs_eq.symm),
                  fun his => by subst his; exact hs_eq⟩

        have hL₁_bnd : ∀ x ∈ L₁, x < 4 * n := fun x hx =>
          (hL₀_mem x (h_app ▸ List.mem_append_left L₂ hx)).1
        have hL₁_0 : L₁[0]'(by omega) = 4 * r := by
          simp only [L₁, List.getElem_take]
          exact hL₀_0 (by omega)
        have hL₁_step : ∀ (k : ℕ) (hk : k < L₁.length),
            tau v' (L₁[k]'hk) = L₁[(k + 1) % L₁.length]'(Nat.mod_lt _ (by omega)) := by
          intro k hk
          have hk_s : k < s := by omega
          have hk_d : k < d := by omega
          have h_elem : L₁[k]'hk = L₀[k]'hk_d := by simp [L₁]
          have h_props := hL₀_mem (L₀[k]'hk_d) (List.getElem_mem _)
          rw [h_elem, h_tau_transp _ h_props.1 h_props.2, hL₀_step k hk_d]
          by_cases hk1 : k + 1 < s
          · have hk1_d : k + 1 < d := by omega
            have hmod_d : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt hk1_d
            have hmod_s : (k + 1) % L₁.length = k + 1 := Nat.mod_eq_of_lt (by omega)
            have h_idx : L₀[(k + 1) % d]'(Nat.mod_lt _ (by omega)) = L₀[k + 1]'hk1_d := by congr 1
            have hne0 : L₀[k + 1]'hk1_d ≠ 4 * r := fun h => by have := (hL₀_eq_0 (k + 1) hk1_d).mp h; omega
            have hne2 : L₀[k + 1]'hk1_d ≠ 4 * r + 2 := fun h => by have := (hL₀_eq_s (k + 1) hk1_d).mp h; omega
            rw [h_idx]
            simp only [hne0, hne2, ↓reduceIte]
            symm
            calc L₁[(k + 1) % L₁.length]'(Nat.mod_lt _ (by omega))
                = L₁[k + 1]'(by omega) := by congr 1
              _ = L₀[k + 1]'hk1_d := by simp [L₁]
          · have hk_eq : k + 1 = s := by omega
            have hmod_d : (k + 1) % d = s := by rw [hk_eq]; exact Nat.mod_eq_of_lt hs_lt
            have h_idx : L₀[(k + 1) % d]'(Nat.mod_lt _ (by omega)) = L₀[s]'hs_lt := by congr 1
            have hne20 : 4 * r + 2 ≠ 4 * r := by omega
            rw [h_idx, hs_eq]
            simp only [hne20, ↓reduceIte]
            have hmod_s : (k + 1) % L₁.length = 0 := by rw [hL₁_len, hk_eq, Nat.mod_self]
            symm
            calc L₁[(k + 1) % L₁.length]'(Nat.mod_lt _ (by omega))
                = L₁[0]'(by omega) := by congr 1
              _ = 4 * r := hL₁_0

        have hL₂_bnd : ∀ x ∈ L₂, x < 4 * n := fun x hx =>
          (hL₀_mem x (h_app ▸ List.mem_append_right L₁ hx)).1
        have hL₂_0 : L₂[0]'(by omega) = 4 * r + 2 := by
          simp only [L₂, List.getElem_drop, Nat.add_zero]
          exact hs_eq
        have hL₂_step : ∀ (k : ℕ) (hk : k < L₂.length),
            tau v' (L₂[k]'hk) = L₂[(k + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) := by
          intro k hk
          have hk_ds : k < d - s := by omega
          have hsk_d : s + k < d := by omega
          have h_elem : L₂[k]'hk = L₀[s + k]'hsk_d := by simp [L₂]
          have h_props := hL₀_mem (L₀[s + k]'hsk_d) (List.getElem_mem _)
          rw [h_elem, h_tau_transp _ h_props.1 h_props.2, hL₀_step (s + k) hsk_d]
          by_cases hk1 : k + 1 < d - s
          · have hsk1_d : s + k + 1 < d := by omega
            have hmod_d : (s + k + 1) % d = s + k + 1 := Nat.mod_eq_of_lt hsk1_d
            have h_idx : L₀[(s + k + 1) % d]'(Nat.mod_lt _ (by omega)) = L₀[s + k + 1]'hsk1_d := by congr 1
            have hne0 : L₀[s + k + 1]'hsk1_d ≠ 4 * r := fun h => by have := (hL₀_eq_0 _ hsk1_d).mp h; omega
            have hne2 : L₀[s + k + 1]'hsk1_d ≠ 4 * r + 2 := fun h => by have := (hL₀_eq_s _ hsk1_d).mp h; omega
            rw [h_idx]
            simp only [hne0, hne2, ↓reduceIte]
            have hmod_2 : (k + 1) % L₂.length = k + 1 := Nat.mod_eq_of_lt (by omega)
            symm
            calc L₂[(k + 1) % L₂.length]'(Nat.mod_lt _ (by omega))
                = L₂[k + 1]'(by omega) := by congr 1
              _ = L₀[s + k + 1]'hsk1_d := by simp only [L₂, List.getElem_drop, ← Nat.add_assoc]
          · have hsk_eq : s + k + 1 = d := by omega
            have hmod_d : (s + k + 1) % d = 0 := by rw [hsk_eq, Nat.mod_self]
            have h_idx : L₀[(s + k + 1) % d]'(Nat.mod_lt _ (by omega)) = L₀[0]'(by omega) := by congr 1
            rw [h_idx, hL₀_0 (by omega)]
            simp only [↓reduceIte]
            have hmod_2 : (k + 1) % L₂.length = 0 := by
              have hk_eq : k + 1 = L₂.length := by omega
              rw [hk_eq, Nat.mod_self]
            symm
            calc L₂[(k + 1) % L₂.length]'(Nat.mod_lt _ (by omega))
                = L₂[0]'(by omega) := by congr 1
              _ = 4 * r + 2 := hL₂_0

        have hC1_char : ∀ y : ℕ, y ∈ circleOfFlat D v' (4 * r) ↔
            (y ∈ L₁ ∨ y ∈ L₁.map (sigmaArcFlat D)) := by
          have h := h_cyc_char v' L₁ hL₁_pos hL₁_bnd hL₁_step
          rwa [hL₁_0] at h
        have hC2_char_2 : ∀ y : ℕ, y ∈ circleOfFlat D v' (4 * r + 2) ↔
            (y ∈ L₂ ∨ y ∈ L₂.map (sigmaArcFlat D)) := by
          have h := h_cyc_char v' L₂ hL₂_pos hL₂_bnd hL₂_step
          rwa [hL₂_0] at h
        have h4r2_in_c2 : 4 * r + 2 ∈ circleOfFlat D v' (4 * r + 1) := by
          rw [← h_res_v'_r1]
          exact ((h_circle v' (4 * r + 1) (by omega)).2.1 (4 * r + 1)
            (h_circle v' (4 * r + 1) (by omega)).1).2.2
        have h_c2_eq : ∀ y : ℕ, y ∈ circleOfFlat D v' (4 * r + 1) ↔ y ∈ circleOfFlat D v' (4 * r + 2) := by
          intro y
          have hs12 : sameCircleFlat D v' (4 * r + 1) (4 * r + 2) = true :=
            (h_same_iff v' _ _).mpr h4r2_in_c2
          have hs21 : sameCircleFlat D v' (4 * r + 2) (4 * r + 1) = true := by
            rw [h_same_symm v' (4 * r + 2) (4 * r + 1) (by omega) (by omega)]; exact hs12
          rw [← h_same_iff v' (4 * r + 1) y, ← h_same_iff v' (4 * r + 2) y]
          exact ⟨fun h => h_same_trans v' (4 * r + 2) (4 * r + 1) y (by omega) hs21 h,
                 fun h => h_same_trans v' (4 * r + 1) (4 * r + 2) y (by omega) hs12 h⟩

        have h_c12_disj : ∀ y : ℕ, y ∈ circleOfFlat D v' (4 * r) → y ∉ circleOfFlat D v' (4 * r + 1) := by
          intro y hy1 hy2
          rw [hC1_char] at hy1
          rw [h_c2_eq, hC2_char_2] at hy2
          rcases hy1 with hyL₁ | hyM₁
          · have hy_cb : cb y = cb (4 * r) := (hL₀_mem y (h_app ▸ List.mem_append_left L₂ hyL₁)).2
            rcases hy2 with hyL₂ | hyM₂
            · exact hL₁₂_disj y hyL₁ y hyL₂ rfl
            · rcases List.mem_map.mp hyM₂ with ⟨z, hzL₂, rfl⟩
              have hz_props := hL₀_mem z (h_app ▸ List.mem_append_right L₁ hzL₂)
              have h := h_cb_arc z hz_props.1
              rw [hz_props.2, hy_cb] at h
              cases cb (4 * r) <;> simp at h
          · rcases List.mem_map.mp hyM₁ with ⟨z₁, hzL₁, rfl⟩
            have hz₁_props := hL₀_mem z₁ (h_app ▸ List.mem_append_left L₂ hzL₁)
            rcases hy2 with hyL₂ | hyM₂
            · have hy_cb : cb (sigmaArcFlat D z₁) = cb (4 * r) :=
                (hL₀_mem _ (h_app ▸ List.mem_append_right L₁ hyL₂)).2
              have h := h_cb_arc z₁ hz₁_props.1
              rw [hz₁_props.2, hy_cb] at h
              cases cb (4 * r) <;> simp at h
            · rcases List.mem_map.mp hyM₂ with ⟨z₂, hzL₂, heq⟩
              have hz₂_props := hL₀_mem z₂ (h_app ▸ List.mem_append_right L₁ hzL₂)
              have h_ap := congrArg (sigmaArcFlat D) heq
              rw [(h_arc z₂ hz₂_props.1).2, (h_arc z₁ hz₁_props.1).2] at h_ap
              exact hL₁₂_disj z₁ hzL₁ z₂ hzL₂ h_ap.symm

        have h_same_v'_01 : sameCircleFlat D v' (4 * r) (4 * r + 1) = false :=
          Bool.eq_false_iff.mpr (fun h =>
            h_c12_disj (4 * r + 1) ((h_same_iff v' _ _).mp h) (h_circle v' (4 * r + 1) (by omega)).1)

        have h_union_split : ∀ x : ℕ, x ∈ circleOfFlat D v (4 * r) ↔
            x ∈ circleOfFlat D v' (4 * r) ∨ x ∈ circleOfFlat D v' (4 * r + 1) := by
          intro x
          rw [hL₀_char, hC1_char, h_c2_eq, hC2_char_2, ← h_app, List.map_append,
            List.mem_append, List.mem_append]
          tauto

        have h_all4_in_Cv : ∀ z : ℕ, z / 4 = r → z ∈ circleOfFlat D v (4 * r) := by
          intro z hzdiv
          rcases h_ports_in_v02 z hzdiv with hz0 | hz2
          · exact hz0
          · exact (h_same_iff v (4 * r) z).mp
              (h_same_trans v (4 * r) (4 * r + 2) z (by omega) h_same02 ((h_same_iff v _ _).mpr hz2))

        have h_pass_split : ∀ q < 4 * n, q ∉ circleOfFlat D v (4 * r) →
            ∀ x : ℕ, x ∈ circleOfFlat D v' q ↔ x ∈ circleOfFlat D v q := by
          intro q hq hq_not x
          have hav_v : ∀ z ∈ circleOfFlat D v q, z / 4 ≠ r := by
            intro z hz hzdiv
            have hz_in : z ∈ circleOfFlat D v (4 * r) := h_all4_in_Cv z hzdiv
            have hz_lt : z < 4 * n := ((h_circle v q hq).2.1 z hz).1
            have h1 : sameCircleFlat D v (4 * r) z = true := (h_same_iff v _ _).mpr hz_in
            have h2 : sameCircleFlat D v z q = true := by
              rw [h_same_symm v z q hz_lt hq]; exact (h_same_iff v q z).mpr hz
            exact hq_not ((h_same_iff v (4 * r) q).mp (h_same_trans v (4 * r) z q (by omega) h1 h2))
          have hav_v' : ∀ z ∈ circleOfFlat D v' q, z / 4 ≠ r := by
            intro z hz hzdiv
            have hz_in : z ∈ circleOfFlat D v (4 * r) := h_all4_in_Cv z hzdiv
            have hz_lt : z < 4 * n := ((h_circle v' q hq).2.1 z hz).1
            rcases (h_union_split z).mp hz_in with hz1 | hz2
            · have h1 : sameCircleFlat D v' (4 * r) z = true := (h_same_iff v' _ _).mpr hz1
              have h2 : sameCircleFlat D v' z q = true := by
                rw [h_same_symm v' z q hz_lt hq]; exact (h_same_iff v' q z).mpr hz
              have hq1 : q ∈ circleOfFlat D v' (4 * r) :=
                (h_same_iff v' _ _).mp (h_same_trans v' (4 * r) z q (by omega) h1 h2)
              exact hq_not ((h_union_split q).mpr (Or.inl hq1))
            · have h1 : sameCircleFlat D v' (4 * r + 1) z = true := (h_same_iff v' _ _).mpr hz2
              have h2 : sameCircleFlat D v' z q = true := by
                rw [h_same_symm v' z q hz_lt hq]; exact (h_same_iff v' q z).mpr hz
              have hq2 : q ∈ circleOfFlat D v' (4 * r + 1) :=
                (h_same_iff v' _ _).mp (h_same_trans v' (4 * r + 1) z q (by omega) h1 h2)
              exact hq_not ((h_union_split q).mpr (Or.inr hq2))
          exact ⟨h_passive_sub v' v q hq h_res_eq_off hav_v' x,
                 h_passive_sub v v' q hq (fun p hp hp_ne => (h_res_eq_off p hp hp_ne).symm) hav_v x⟩

        have h_count_split : ((circleRepsFlat D v').length : ℤ) =
            ((circleRepsFlat D v).length : ℤ) + 1 := by
          let C_act := circleOfFlat D v (4 * r)
          have h_rest := h_rest_eq C_act h_pass_split
          obtain ⟨r₀, hr₀_mem, hr₀_in, hr₀_uniq⟩ := h_unique_rep v (4 * r) (by omega)
          obtain ⟨r₁, hr₁_mem, hr₁_in, hr₁_uniq⟩ := h_unique_rep v' (4 * r) (by omega)
          obtain ⟨r₂, hr₂_mem, hr₂_in, hr₂_uniq⟩ := h_unique_rep v' (4 * r + 1) (by omega)
          have hr₁₂_ne : r₁ ≠ r₂ := fun heq => h_c12_disj r₁ hr₁_in (heq ▸ hr₂_in)
          have h_act_v : ((circleRepsFlat D v).filter (fun p => C_act.contains p)).Perm [r₀] := by
            rw [List.perm_ext_iff_of_nodup
              (List.Nodup.filter _ (h_reps v).1) (List.nodup_singleton r₀)]
            intro p
            rw [List.mem_filter, List.contains_iff_mem, List.mem_singleton]
            exact ⟨fun h => hr₀_uniq p h.1 h.2, fun hp_eq => by subst hp_eq; exact ⟨hr₀_mem, hr₀_in⟩⟩
          have h_act_v' : ((circleRepsFlat D v').filter (fun p => C_act.contains p)).Perm [r₁, r₂] := by
            have hnod12 : ([r₁, r₂] : List ℕ).Nodup := by simp [hr₁₂_ne]
            rw [List.perm_ext_iff_of_nodup
              (List.Nodup.filter _ (h_reps v').1) hnod12]
            intro p
            rw [List.mem_filter, List.contains_iff_mem, List.mem_cons, List.mem_singleton]
            constructor
            · rintro ⟨hp_mem, hp_in⟩
              rcases (h_union_split p).mp hp_in with hp1 | hp2
              · exact Or.inl (hr₁_uniq p hp_mem hp1)
              · exact Or.inr (hr₂_uniq p hp_mem hp2)
            · rintro (hp_eq | hp_eq)
              · rw [hp_eq]; exact ⟨hr₁_mem, (h_union_split r₁).mpr (Or.inl hr₁_in)⟩
              · rw [hp_eq]; exact ⟨hr₂_mem, (h_union_split r₂).mpr (Or.inr hr₂_in)⟩
          have hl_v := h_filter_len_split (circleRepsFlat D v) (fun p => C_act.contains p)
          have hl_v' := h_filter_len_split (circleRepsFlat D v') (fun p => C_act.contains p)
          rw [h_act_v.length_eq] at hl_v
          rw [h_act_v'.length_eq, h_rest] at hl_v'
          simp only [List.length_cons, List.length_nil] at hl_v hl_v'
          omega

        refine ⟨?_, h_clause2, fun hf => by simp at hf, fun _ =>
          ⟨h_same_v'_01, h4r2_in_c2, h_union_split, h_pass_split⟩⟩
        simp only [↓reduceIte]
        exact h_count_split

    | false =>
        obtain ⟨L₁, hL₁_pos, hL₁_nod, hL₁_0, hL₁_mem, hL₁_step, hL₁_char, _⟩ :=
          h_min_orb v (4 * r) (by omega)
        obtain ⟨L₂, hL₂_pos, hL₂_nod, hL₂_0, hL₂_mem, hL₂_step, hL₂_char, _⟩ :=
          h_min_orb v (4 * r + 2) (by omega)
        let d₁ := L₁.length
        let d₂ := L₂.length
        have h_Cv_disj : ∀ y : ℕ, y ∈ circleOfFlat D v (4 * r) → y ∉ circleOfFlat D v (4 * r + 2) := by
          intro y hy0 hy2
          have hy_lt : y < 4 * n := ((h_circle v (4 * r) (by omega)).2.1 y hy0).1
          have h1 : sameCircleFlat D v (4 * r) y = true := (h_same_iff v _ _).mpr hy0
          have h2 : sameCircleFlat D v y (4 * r + 2) = true := by
            rw [h_same_symm v y (4 * r + 2) hy_lt (by omega)]; exact (h_same_iff v _ _).mpr hy2
          have h3 := h_same_trans v (4 * r) y (4 * r + 2) (by omega) h1 h2
          rw [h_same02] at h3; cases h3
        have hL₁₂_disj : ∀ x ∈ L₁, ∀ y ∈ L₂, x ≠ y := by
          intro x hx y hy rfl
          exact h_Cv_disj x ((hL₁_char x).mpr (Or.inl hx)) ((hL₂_char x).mpr (Or.inl hy))
        have hL₁_eq_0 : ∀ (i : ℕ) (hi : i < d₁), L₁[i]'hi = 4 * r ↔ i = 0 := by
          intro i hi
          refine ⟨fun heq => h_nodup_inj L₁ hL₁_nod i 0 hi (by omega) (heq.trans (hL₁_0 (by omega)).symm),
                  fun hi0 => by subst hi0; exact hL₁_0 hi⟩
        have hL₁_ne_2 : ∀ (i : ℕ) (hi : i < d₁), L₁[i]'hi ≠ 4 * r + 2 :=
          fun i hi heq => hL₁₂_disj _ (List.getElem_mem _) (4 * r + 2)
            (hL₂_0 (by omega) ▸ List.getElem_mem _) heq
        have hL₂_eq_0 : ∀ (j : ℕ) (hj : j < d₂), L₂[j]'hj = 4 * r + 2 ↔ j = 0 := by
          intro j hj
          refine ⟨fun heq => h_nodup_inj L₂ hL₂_nod j 0 hj (by omega) (heq.trans (hL₂_0 (by omega)).symm),
                  fun hj0 => by subst hj0; exact hL₂_0 hj⟩
        have hL₂_ne_0 : ∀ (j : ℕ) (hj : j < d₂), L₂[j]'hj ≠ 4 * r :=
          fun j hj heq => hL₁₂_disj (4 * r) (hL₁_0 (by omega) ▸ List.getElem_mem _)
            _ (List.getElem_mem _) heq.symm
        have hcb_4r2 : cb (4 * r + 2) = cb (4 * r) := (h_cb_ports r hr).2.1

        let Lm := L₁ ++ L₂
        have hLm_len : Lm.length = d₁ + d₂ := List.length_append
        have hLm_pos : 1 ≤ Lm.length := by omega
        have hLm_bnd : ∀ x ∈ Lm, x < 4 * n := by
          intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (hL₁_mem x hx1).1
          · exact (hL₂_mem x hx2).1
        have hLm_0 : Lm[0]'(by omega) = 4 * r := by
          have h0_lt : 0 < L₁.length := by omega
          simp only [Lm, List.getElem_append, h0_lt, ↓reduceDIte]
          exact hL₁_0 h0_lt
        have hLm_step : ∀ (k : ℕ) (hk : k < Lm.length),
            tau v' (Lm[k]'hk) = Lm[(k + 1) % Lm.length]'(Nat.mod_lt _ (by omega)) := by
          intro k hk
          by_cases hk_d1 : k < L₁.length
          · have h_elem : Lm[k]'hk = L₁[k]'hk_d1 := by
              simp only [Lm, List.getElem_append, hk_d1, ↓reduceDIte]
            have h_props := hL₁_mem (L₁[k]'hk_d1) (List.getElem_mem _)
            rw [h_elem, h_tau_transp _ h_props.1 h_props.2, hL₁_step k hk_d1]
            by_cases hk1 : k + 1 < L₁.length
            · have hmod1 : (k + 1) % d₁ = k + 1 := Nat.mod_eq_of_lt hk1
              have h_idx : L₁[(k + 1) % d₁]'(Nat.mod_lt _ (by omega)) = L₁[k + 1]'hk1 := by congr 1
              have hne0 : L₁[k + 1]'hk1 ≠ 4 * r := fun h => by have := (hL₁_eq_0 _ hk1).mp h; omega
              have hne2 : L₁[k + 1]'hk1 ≠ 4 * r + 2 := hL₁_ne_2 (k + 1) hk1
              rw [h_idx]
              simp only [hne0, hne2, ↓reduceIte]
              have hmod_m : (k + 1) % Lm.length = k + 1 := Nat.mod_eq_of_lt (by omega)
              symm
              calc Lm[(k + 1) % Lm.length]'(Nat.mod_lt _ (by omega))
                  = Lm[k + 1]'(by omega) := by congr 1
                _ = L₁[k + 1]'hk1 := by simp only [Lm, List.getElem_append, hk1, ↓reduceDIte]
            · have hk_eq : k + 1 = d₁ := by omega
              have hmod1 : (k + 1) % d₁ = 0 := by rw [hk_eq, Nat.mod_self]
              have h_idx : L₁[(k + 1) % d₁]'(Nat.mod_lt _ (by omega)) = L₁[0]'(by omega) := by congr 1
              rw [h_idx, hL₁_0 (by omega)]
              simp only [↓reduceIte]
              have hmod_m : (k + 1) % Lm.length = d₁ := by rw [hk_eq]; exact Nat.mod_eq_of_lt (by omega)
              have hnot_lt : ¬ (d₁ < L₁.length) := by omega
              symm
              calc Lm[(k + 1) % Lm.length]'(Nat.mod_lt _ (by omega))
                  = Lm[d₁]'(by omega) := by congr 1
                _ = L₂[d₁ - L₁.length]'(by omega) := by simp only [Lm, List.getElem_append, hnot_lt, ↓reduceDIte]
                _ = L₂[0]'(by omega) := by congr 1; omega
                _ = 4 * r + 2 := hL₂_0 (by omega)
          · let j := k - d₁
            have hj_d2 : j < d₂ := by omega
            have h_elem : Lm[k]'hk = L₂[j]'hj_d2 := by
              simp only [Lm, List.getElem_append, hk_d1, ↓reduceDIte]
              rfl
            have h_props := hL₂_mem (L₂[j]'hj_d2) (List.getElem_mem _)
            have h_cb_j : cb (L₂[j]'hj_d2) = cb (4 * r) := h_props.2.trans hcb_4r2
            rw [h_elem, h_tau_transp _ h_props.1 h_cb_j, hL₂_step j hj_d2]
            by_cases hj1 : j + 1 < d₂
            · have hmod2 : (j + 1) % d₂ = j + 1 := Nat.mod_eq_of_lt hj1
              have h_idx : L₂[(j + 1) % d₂]'(Nat.mod_lt _ (by omega)) = L₂[j + 1]'hj1 := by congr 1
              have hne0 : L₂[j + 1]'hj1 ≠ 4 * r := hL₂_ne_0 (j + 1) hj1
              have hne2 : L₂[j + 1]'hj1 ≠ 4 * r + 2 := fun h => by have := (hL₂_eq_0 _ hj1).mp h; omega
              rw [h_idx]
              simp only [hne0, hne2, ↓reduceIte]
              have hmod_m : (k + 1) % Lm.length = k + 1 := Nat.mod_eq_of_lt (by omega)
              have hnot_lt : ¬ (k + 1 < L₁.length) := by omega
              symm
              calc Lm[(k + 1) % Lm.length]'(Nat.mod_lt _ (by omega))
                  = Lm[k + 1]'(by omega) := by congr 1
                _ = L₂[k + 1 - L₁.length]'(by omega) := by simp only [Lm, List.getElem_append, hnot_lt, ↓reduceDIte]
                _ = L₂[j + 1]'hj1 := by congr 1; omega
            · have hj_eq : j + 1 = d₂ := by omega
              have hmod2 : (j + 1) % d₂ = 0 := by rw [hj_eq, Nat.mod_self]
              have h_idx : L₂[(j + 1) % d₂]'(Nat.mod_lt _ (by omega)) = L₂[0]'(by omega) := by congr 1
              have hne20 : 4 * r + 2 ≠ 4 * r := by omega
              rw [h_idx, hL₂_0 (by omega)]
              simp only [hne20, ↓reduceIte]
              have hk1_m : k + 1 = Lm.length := by omega
              have hmod_m : (k + 1) % Lm.length = 0 := by rw [hk1_m, Nat.mod_self]
              symm
              calc Lm[(k + 1) % Lm.length]'(Nat.mod_lt _ (by omega))
                  = Lm[0]'(by omega) := by congr 1
                _ = 4 * r := hLm_0

        have h_union_merge : ∀ x : ℕ, x ∈ circleOfFlat D v' (4 * r) ↔
            x ∈ circleOfFlat D v (4 * r) ∨ x ∈ circleOfFlat D v (4 * r + 2) := by
          have hCm_char : ∀ y : ℕ, y ∈ circleOfFlat D v' (4 * r) ↔
              (y ∈ Lm ∨ y ∈ Lm.map (sigmaArcFlat D)) := by
            have h := h_cyc_char v' Lm hLm_pos hLm_bnd hLm_step
            rwa [hLm_0] at h
          intro x
          rw [hCm_char, hL₁_char, hL₂_char]
          simp only [Lm, List.map_append, List.mem_append]
          tauto

        have h_pass_merge : ∀ q < 4 * n, q ∉ circleOfFlat D v' (4 * r) →
            ∀ x : ℕ, x ∈ circleOfFlat D v' q ↔ x ∈ circleOfFlat D v q := by
          intro q hq hq_not x
          have hav_v : ∀ z ∈ circleOfFlat D v q, z / 4 ≠ r := by
            intro z hz hzdiv
            have hz_lt : z < 4 * n := ((h_circle v q hq).2.1 z hz).1
            rcases h_ports_in_v02 z hzdiv with hz0 | hz2
            · have h1 : sameCircleFlat D v (4 * r) z = true := (h_same_iff v _ _).mpr hz0
              have h2 : sameCircleFlat D v z q = true := by
                rw [h_same_symm v z q hz_lt hq]; exact (h_same_iff v q z).mpr hz
              have hq0 : q ∈ circleOfFlat D v (4 * r) :=
                (h_same_iff v _ _).mp (h_same_trans v (4 * r) z q (by omega) h1 h2)
              exact hq_not ((h_union_merge q).mpr (Or.inl hq0))
            · have h1 : sameCircleFlat D v (4 * r + 2) z = true := (h_same_iff v _ _).mpr hz2
              have h2 : sameCircleFlat D v z q = true := by
                rw [h_same_symm v z q hz_lt hq]; exact (h_same_iff v q z).mpr hz
              have hq2 : q ∈ circleOfFlat D v (4 * r + 2) :=
                (h_same_iff v _ _).mp (h_same_trans v (4 * r + 2) z q (by omega) h1 h2)
              exact hq_not ((h_union_merge q).mpr (Or.inr hq2))
          have hav_v' : ∀ z ∈ circleOfFlat D v' q, z / 4 ≠ r := by
            intro z hz hzdiv
            have hz_lt : z < 4 * n := ((h_circle v' q hq).2.1 z hz).1
            have hz_in : z ∈ circleOfFlat D v' (4 * r) :=
              (h_union_merge z).mpr (h_ports_in_v02 z hzdiv)
            have h1 : sameCircleFlat D v' (4 * r) z = true := (h_same_iff v' _ _).mpr hz_in
            have h2 : sameCircleFlat D v' z q = true := by
              rw [h_same_symm v' z q hz_lt hq]; exact (h_same_iff v' q z).mpr hz
            exact hq_not ((h_same_iff v' (4 * r) q).mp (h_same_trans v' (4 * r) z q (by omega) h1 h2))
          exact ⟨h_passive_sub v' v q hq h_res_eq_off hav_v' x,
                 h_passive_sub v v' q hq (fun p hp hp_ne => (h_res_eq_off p hp hp_ne).symm) hav_v x⟩

        have h_count_merge : ((circleRepsFlat D v').length : ℤ) =
            ((circleRepsFlat D v).length : ℤ) + (-1) := by
          let C_act := circleOfFlat D v' (4 * r)
          have h_rest := h_rest_eq C_act h_pass_merge
          obtain ⟨rA, hrA_mem, hrA_in, hrA_uniq⟩ := h_unique_rep v (4 * r) (by omega)
          obtain ⟨rB, hrB_mem, hrB_in, hrB_uniq⟩ := h_unique_rep v (4 * r + 2) (by omega)
          obtain ⟨rm, hrm_mem, hrm_in, hrm_uniq⟩ := h_unique_rep v' (4 * r) (by omega)
          have hrAB_ne : rA ≠ rB := fun heq => h_Cv_disj rA hrA_in (heq ▸ hrB_in)
          have h_act_v : ((circleRepsFlat D v).filter (fun p => C_act.contains p)).Perm [rA, rB] := by
            have hnodAB : ([rA, rB] : List ℕ).Nodup := by simp [hrAB_ne]
            rw [List.perm_ext_iff_of_nodup
              (List.Nodup.filter _ (h_reps v).1) hnodAB]
            intro p
            rw [List.mem_filter, List.contains_iff_mem, List.mem_cons, List.mem_singleton]
            constructor
            · rintro ⟨hp_mem, hp_in⟩
              rcases (h_union_merge p).mp hp_in with hpA | hpB
              · exact Or.inl (hrA_uniq p hp_mem hpA)
              · exact Or.inr (hrB_uniq p hp_mem hpB)
            · rintro (hp_eq | hp_eq)
              · rw [hp_eq]; exact ⟨hrA_mem, (h_union_merge rA).mpr (Or.inl hrA_in)⟩
              · rw [hp_eq]; exact ⟨hrB_mem, (h_union_merge rB).mpr (Or.inr hrB_in)⟩
          have h_act_v' : ((circleRepsFlat D v').filter (fun p => C_act.contains p)).Perm [rm] := by
            rw [List.perm_ext_iff_of_nodup
              (List.Nodup.filter _ (h_reps v').1) (List.nodup_singleton rm)]
            intro p
            rw [List.mem_filter, List.contains_iff_mem, List.mem_singleton]
            exact ⟨fun h => hrm_uniq p h.1 h.2, fun hp_eq => by subst hp_eq; exact ⟨hrm_mem, hrm_in⟩⟩
          have hl_v := h_filter_len_split (circleRepsFlat D v) (fun p => C_act.contains p)
          have hl_v' := h_filter_len_split (circleRepsFlat D v') (fun p => C_act.contains p)
          rw [h_act_v.length_eq] at hl_v
          rw [h_act_v'.length_eq, h_rest] at hl_v'
          simp only [List.length_cons, List.length_nil] at hl_v hl_v'
          omega

        refine ⟨?_, h_clause2, fun _ => ⟨h_union_merge, h_pass_merge⟩, fun ht => by simp at ht⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact h_count_merge

  have h_part4 : ∀ (L₀ : CheckerboardLink),
      L₀.numFree = 0 →
      WellFormedCircleSpec L₀.crossings →
      (∀ (v : List Bool) (r : ℕ),
        v.length = L₀.crossings.length → r < L₀.crossings.length →
        v.getD r false = false → ResolutionSurgerySpec L₀.crossings v r) →
      ∀ (v κ : List Bool),
        isValidLeeGen L₀.crossings (v, κ) = true →
        linkLeeDiff L₀ (psiBasis L₀ v κ) =
          ((List.range L₀.crossings.length).map (fun r =>
            muEdgeCoeff L₀.crossings v κ r • psiBasis L₀ (v.set r true) κ)).sum := by
    clear L hL hf hn h_part1 h_part2 h_part3
    intro L hf hWFC hSurg v κ hvκ
    rcases hWFC with ⟨h_arc, h_res, h_circle, h_same_symm, h_same_trans, h_reps,
      h_const, h_bool_lists, h_lbls_nodup, h_lbls_mem, _, h_gens_mem⟩
    set D := L.crossings
    set n := D.length

    have h_getD_lt : ∀ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length),
        l.getD i d = l[i]'hi := by
      intro α l i d hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl

    have h_setC_len : ∀ (C : List ℕ) (b : Bool) (f : List Bool),
        (setCircleLabelFlat n C b f).length = 4 * n := by
      intro C b f
      simp [setCircleLabelFlat]

    have h_setC_getD : ∀ (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ), p < 4 * n →
        (setCircleLabelFlat n C b f).getD p false =
          if C.contains p then b else f.getD p false := by
      intro C b f p hp
      rw [h_getD_lt _ p false (by rw [h_setC_len]; exact hp)]
      simp [setCircleLabelFlat]

    have h_same_iff : ∀ (w : List Bool) (a b : ℕ),
        sameCircleFlat D w a b = true ↔ b ∈ circleOfFlat D w a := by
      intro w a b
      unfold sameCircleFlat
      exact List.contains_iff_mem

    have h_rat_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (fn : α → ℚ),
        (xs.map (fun x => c * fn x)).sum = c * (xs.map fn).sum := by
      intro α c xs fn
      induction xs with
      | nil => simp
      | cons _ _ ih => simp [mul_add, ih]

    have h_int_cast_sum : ∀ {α : Type} (xs : List α) (fn : α → ℤ),
        (((xs.map fn).sum : ℤ) : ℚ) = (xs.map (fun x => (fn x : ℚ))).sum := by
      intro α xs fn
      induction xs with
      | nil => simp
      | cons _ _ ih => simp [ih]

    have h_sum_zero : ∀ {α : Type} (xs : List α) (fn : α → ℚ),
        (∀ x ∈ xs, fn x = 0) → (xs.map fn).sum = 0 := by
      intro α xs fn hzero
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
          rw [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
          exact ih (fun x hx => hzero x (by simp [hx]))

    have h_sum_single : ∀ {α : Type} (xs : List α) (x₀ : α) (fn : α → ℚ),
        xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → fn x = 0) →
        (xs.map fn).sum = fn x₀ := by
      intro α xs x₀ fn hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not, htl_nodup⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases heq : x₀ = hd
          · subst heq
            rw [h_sum_zero tl fn (fun x hx => hzero x (by simp [hx]) (fun h => hhd_not (h ▸ hx))), add_zero]
          · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
            rw [hzero hd (by simp) (Ne.symm heq), zero_add]
            exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

    have h_sum_pair : ∀ {α : Type} [DecidableEq α] (xs : List α) (x₁ x₂ : α) (fn : α → ℚ),
        xs.Nodup → x₁ ∈ xs → x₂ ∈ xs → x₁ ≠ x₂ →
        (∀ x ∈ xs, x ≠ x₁ → x ≠ x₂ → fn x = 0) →
        (xs.map fn).sum = fn x₁ + fn x₂ := by
      intro α _ xs x₁ x₂ fn hnod hx₁ hx₂ hne hzero
      have h_split : xs.map fn =
          xs.map (fun x => (if x = x₁ then fn x₁ else 0) + (if x = x₂ then fn x₂ else 0)) := by
        apply List.map_congr_left
        intro x hx
        by_cases h1 : x = x₁
        · subst h1; simp [hne]
        · by_cases h2 : x = x₂
          · subst h2; simp [h1]
          · simp [h1, h2, hzero x hx h1 h2]
      rw [h_split, List.sum_map_add]
      rw [h_sum_single xs x₁ (fun x => if x = x₁ then fn x₁ else 0) hnod hx₁ (fun x _ h => by simp [h])]
      rw [h_sum_single xs x₂ (fun x => if x = x₂ then fn x₂ else 0) hnod hx₂ (fun x _ h => by simp [h])]
      simp

    have h_flatMap_single : ∀ {α β : Type} (xs : List α) (x₀ : α) (G : α → List β) (fn : α → β → ℚ),
        xs.Nodup → x₀ ∈ xs →
        (∀ u ∈ xs, u ≠ x₀ → ∀ b ∈ G u, fn u b = 0) →
        ((xs.flatMap (fun u => (G u).map (fn u)))).sum = ((G x₀).map (fn x₀)).sum := by
      intro α β xs x₀ G fn hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not, htl_nodup⟩
          simp only [List.flatMap_cons, List.sum_append]
          by_cases heq : x₀ = hd
          · subst heq
            have h_tl : ((tl.flatMap (fun u => (G u).map (fn u)))).sum = 0 := by
              have h_all : ∀ y ∈ tl.flatMap (fun u => (G u).map (fn u)), y = 0 := by
                intro y hy
                rcases List.mem_flatMap.mp hy with ⟨u, hu, hy_u⟩
                rcases List.mem_map.mp hy_u with ⟨b, hb, rfl⟩
                exact hzero u (by simp [hu]) (fun h => hhd_not (h ▸ hu)) b hb
              revert h_all
              induction (tl.flatMap (fun u => (G u).map (fn u))) with
              | nil => intro _; rfl
              | cons z zs ihz =>
                  intro h_all
                  rw [List.sum_cons, h_all z (by simp), zero_add]
                  exact ihz (fun w hw => h_all w (by simp [hw]))
            rw [h_tl, add_zero]
          · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
            rw [h_sum_zero (G hd) (fn hd) (fun b hb => hzero hd (by simp) (Ne.symm heq) b hb), zero_add]
            exact ih htl_nodup hx₀_tl (fun u hu hne b hb => hzero u (by simp [hu]) hne b hb)

    have h_eval_sum : ∀ {α : Type} (xs : List α) (F : α → LinkLeeGen → ℚ) (g₀ : LinkLeeGen),
        ((xs.map F).sum) g₀ = (xs.map (fun x => F x g₀)).sum := by
      intro α xs F g₀
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [Pi.add_apply, ih]

    have h_sum_comm : ∀ {α β : Type} (xs : List α) (ys : List β) (fn : α → β → ℚ),
        (xs.map (fun x => (ys.map (fun y => fn x y)).sum)).sum =
          (ys.map (fun y => (xs.map (fun x => fn x y)).sum)).sum := by
      intro α β xs ys fn
      induction xs with
      | nil =>
          simp only [List.map_nil, List.sum_nil]
          symm
          exact h_sum_zero ys (fun _ => 0) (fun _ _ => rfl)
      | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

    have h_link_gens_eq : allValidLinkLeeGens L =
        (allValidLeeGens D).map (fun g => (g.1, g.2, ([] : List Bool))) := by
      unfold allValidLinkLeeGens
      rw [hf]
      change (allValidLeeGens D).flatMap (fun g => [(g.1, g.2, ([] : List Bool))]) = _
      induction (allValidLeeGens D) with
      | nil => rfl
      | cons _ _ ih => simp [ih]

    have h_link_gens_blocks : allValidLinkLeeGens L =
        (allBoolLists n).flatMap (fun u =>
          (allCircleLabelingsFlat D u).map (fun f => (u, f, ([] : List Bool)))) := by
      rw [h_link_gens_eq]
      unfold allValidLeeGens
      rw [List.map_flatMap]
      congr 1
      funext u
      rw [List.map_map]
      rfl

    have h_link_gens_cont : ∀ g : LinkLeeGen,
        (allValidLinkLeeGens L).contains g = true ↔
          g.2.2 = [] ∧ isValidLeeGen D (g.1, g.2.1) = true := by
      intro ⟨u, fp, ff⟩
      rw [List.contains_iff_mem, h_link_gens_eq, List.mem_map]
      constructor
      · rintro ⟨⟨u', fp'⟩, hmem, heq⟩
        injection heq with hu hrest
        injection hrest with hfp hff
        subst hu hfp
        exact ⟨hff.symm, (h_gens_mem (u', fp')).mp hmem⟩
      · rintro ⟨rfl, hval⟩
        exact ⟨(u, fp), (h_gens_mem (u, fp)).mpr hval, rfl⟩

    let chi : Bool → Bool → ℚ := fun a b => if (!a) && b then (-1 : ℚ) else 1

    have h_psi_on_valid : ∀ (u κ' f : List Bool),
        isValidLeeGen D (u, f) = true →
        psiBasis L u κ' (u, f, []) =
          ((circleRepsFlat D u).map (fun p => chi (κ'.getD p false) (f.getD p false))).prod := by
      intro u κ' f hval
      have hcont : (allValidLinkLeeGens L).contains (u, f, []) = true :=
        (h_link_gens_cont (u, f, [])).mpr ⟨rfl, hval⟩
      unfold psiBasis
      rw [hcont]
      simp [chi, D]

    have h_unique_rep : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
        ∃ r₀ ∈ circleRepsFlat D w,
          r₀ ∈ circleOfFlat D w p ∧
          ∀ r' ∈ circleRepsFlat D w, r' ∈ circleOfFlat D w p → r' = r₀ := by
      intro w p hp
      obtain ⟨r₀, hr₀_mem, hr₀_p⟩ := (h_reps w).2.2.2 p hp
      have hr₀_lt : r₀ < 4 * n := (h_reps w).2.1 r₀ hr₀_mem
      have hp_r₀ : sameCircleFlat D w p r₀ = true := by
        rw [h_same_symm w p r₀ hp hr₀_lt]; exact hr₀_p
      refine ⟨r₀, hr₀_mem, (h_same_iff w p r₀).mp hp_r₀, ?_⟩
      intro r' hr'_mem hr'_in
      by_contra hne
      have h_pr' : sameCircleFlat D w p r' = true := (h_same_iff w p r').mpr hr'_in
      have h_r₀r' : sameCircleFlat D w r₀ r' = true := h_same_trans w r₀ p r' hr₀_lt hr₀_p h_pr'
      have h_false := (h_reps w).2.2.1 r₀ hr₀_mem r' hr'_mem (Ne.symm hne)
      rw [h_false] at h_r₀r'; cases h_r₀r'

    have h_prod_factor1 : ∀ (w : List Bool) (C_act : List ℕ) (r₀ : ℕ) (G : ℕ → ℚ),
        r₀ ∈ circleRepsFlat D w →
        r₀ ∈ C_act →
        (∀ p ∈ circleRepsFlat D w, p ∈ C_act → p = r₀) →
        ((circleRepsFlat D w).map G).prod =
          G r₀ * (((circleRepsFlat D w).filter (fun p => !C_act.contains p)).map G).prod := by
      intro w C_act r₀ G hr₀_mem hr₀_in hr₀_uniq
      let rest := (circleRepsFlat D w).filter (fun p => !C_act.contains p)
      have hr₀_not_rest : r₀ ∉ rest := by
        simp [rest, hr₀_in]
      have hnod : (r₀ :: rest).Nodup :=
        List.nodup_cons.mpr ⟨hr₀_not_rest, List.Nodup.filter _ (h_reps w).1⟩
      have hperm : (circleRepsFlat D w).Perm (r₀ :: rest) := by
        rw [List.perm_ext_iff_of_nodup (h_reps w).1 hnod]
        intro p
        simp only [rest, List.mem_cons, List.mem_filter, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        constructor
        · intro hp_mem
          by_cases hp_in : p ∈ C_act
          · exact Or.inl (hr₀_uniq p hp_mem hp_in)
          · exact Or.inr ⟨hp_mem, hp_in⟩
        · rintro (rfl | ⟨hp_mem, _⟩)
          · exact hr₀_mem
          · exact hp_mem
      rw [(hperm.map G).prod_eq, List.map_cons, List.prod_cons]

    have h_prod_factor2 : ∀ (w : List Bool) (C_act : List ℕ) (r₁ r₂ : ℕ) (G : ℕ → ℚ),
        r₁ ∈ circleRepsFlat D w → r₂ ∈ circleRepsFlat D w → r₁ ≠ r₂ →
        r₁ ∈ C_act → r₂ ∈ C_act →
        (∀ p ∈ circleRepsFlat D w, p ∈ C_act → p = r₁ ∨ p = r₂) →
        ((circleRepsFlat D w).map G).prod =
          G r₁ * G r₂ * (((circleRepsFlat D w).filter (fun p => !C_act.contains p)).map G).prod := by
      intro w C_act r₁ r₂ G hr₁_mem hr₂_mem hr₁₂_ne hr₁_in hr₂_in hr₁₂_uniq
      let rest := (circleRepsFlat D w).filter (fun p => !C_act.contains p)
      have hr₁_not_rest : r₁ ∉ rest := by simp [rest, hr₁_in]
      have hr₂_not_rest : r₂ ∉ rest := by simp [rest, hr₂_in]
      have hnod : (r₁ :: r₂ :: rest).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ⟨hr₂_not_rest, List.Nodup.filter _ (h_reps w).1⟩⟩
        simp [hr₁₂_ne, hr₁_not_rest]
      have hperm : (circleRepsFlat D w).Perm (r₁ :: r₂ :: rest) := by
        rw [List.perm_ext_iff_of_nodup (h_reps w).1 hnod]
        intro p
        simp only [rest, List.mem_cons, List.mem_filter, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        constructor
        · intro hp_mem
          by_cases hp_in : p ∈ C_act
          · rcases hr₁₂_uniq p hp_mem hp_in with hp1 | hp2
            · exact Or.inl hp1
            · exact Or.inr (Or.inl hp2)
          · exact Or.inr (Or.inr ⟨hp_mem, hp_in⟩)
        · rintro (hp1 | hp2 | ⟨hp_mem, _⟩)
          · rw [hp1]; exact hr₁_mem
          · rw [hp2]; exact hr₂_mem
          · exact hp_mem
      rw [(hperm.map G).prod_eq, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc]

    have hv_len : v.length = n := by
      have hvκ' := hvκ
      unfold isValidLeeGen at hvκ'
      simp only [Bool.and_eq_true, beq_iff_eq] at hvκ'
      exact hvκ'.1.1

    have hv_bool : v ∈ allBoolLists n := ((h_bool_lists n).2 v).mpr hv_len

    funext g'
    cases hg'_cont : (allValidLinkLeeGens L).contains g' with
    | false =>
        unfold linkLeeDiff
        rw [hg'_cont]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h_eval_sum]
        symm
        apply h_sum_zero (List.range n)
        intro r _
        simp only [Pi.smul_apply, smul_eq_mul, psiBasis]
        rw [hg'_cont]
        simp
    | true =>
        rcases g' with ⟨v_t, f', ff'⟩
        obtain ⟨rfl, hvf'_val⟩ := (h_link_gens_cont (v_t, f', ff')).mp hg'_cont
        have hf'_len : f'.length = 4 * n := by
          have h := hvf'_val
          unfold isValidLeeGen at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
        unfold linkLeeDiff
        rw [hg'_cont, h_eval_sum]
        simp only [↓reduceIte]
        rw [h_link_gens_blocks, List.map_flatMap]
        have h_rw_blk : (fun u =>
            List.map (fun g => psiBasis L v κ g * (linkLeeDiffCoeffInt L g (v_t, f', []) : ℚ))
              (List.map (fun f => (u, f, ([] : List Bool))) (allCircleLabelingsFlat D u))) =
            (fun u => (allCircleLabelingsFlat D u).map (fun f =>
              psiBasis L v κ (u, f, []) * (linkLeeDiffCoeffInt L (u, f, []) (v_t, f', []) : ℚ))) := by
          funext u; rw [List.map_map]; rfl
        rw [h_rw_blk]
        rw [h_flatMap_single (allBoolLists n) v (allCircleLabelingsFlat D)
          (fun u f => psiBasis L v κ (u, f, []) * (linkLeeDiffCoeffInt L (u, f, []) (v_t, f', []) : ℚ))
          (h_bool_lists n).1 hv_bool
          (fun u _ hne f _ => by
            unfold psiBasis
            have hbeq : ((u, f, ([] : List Bool)).1 == v) = false := beq_false_of_ne hne
            simp [hbeq])]
        have h_expand_f : (allCircleLabelingsFlat D v).map (fun f =>
              psiBasis L v κ (v, f, []) * (linkLeeDiffCoeffInt L (v, f, []) (v_t, f', []) : ℚ)) =
            (allCircleLabelingsFlat D v).map (fun f =>
              ((List.range n).map (fun r =>
                psiBasis L v κ (v, f, []) * (leeEdgeCoeffInt D (v, f) (v_t, f') r : ℚ))).sum) := by
          apply List.map_congr_left
          intro f hf_mem
          have hf_val : isValidLeeGen D (v, f) = true := (h_lbls_mem v f hv_len).mp hf_mem
          unfold linkLeeDiffCoeffInt leeDiffCoeffInt
          simp only [beq_self_eq_true, ↓reduceIte]
          change psiBasis L v κ (v, f, []) *
            (((if isValidLeeGen D (v, f) = true then
                ((List.range n).map (fun r => leeEdgeCoeffInt D (v, f) (v_t, f') r)).sum
              else 0 : ℤ) : ℚ)) = _
          rw [hf_val]
          simp only [↓reduceIte]
          rw [h_int_cast_sum, ← h_rat_sum_mul]
        rw [h_expand_f, h_sum_comm]
        congr 1
        apply List.map_congr_left
        intro r hr_mem
        have hr : r < n := List.mem_range.mp hr_mem
        simp only [Pi.smul_apply, smul_eq_mul]
        cases hvr : v.getD r false with
        | true =>
            have h_mu : muEdgeCoeff D v κ r = 0 := by
              unfold muEdgeCoeff
              simp only [hr, hvr, Bool.true_or, ↓reduceIte, n]
            rw [h_mu, zero_mul]
            apply h_sum_zero (allCircleLabelingsFlat D v)
            intro f _
            dsimp only [leeEdgeCoeffInt]
            rw [hvr]
            simp
        | false =>
            set v' := v.set r true
            by_cases hv_eq : v_t = v'
            · subst hv_eq
              have hv'_len : v'.length = n := by simp [v', hv_len]
              have hv'_getD : ∀ r' < n, v'.getD r' false = if r = r' then true else v.getD r' false := by
                intro r' hr'
                rw [h_getD_lt v' r' false (by omega), List.getElem_set]
                by_cases heq : r = r'
                · simp [heq]
                · simp only [heq, ↓reduceIte]
                  exact (h_getD_lt v r' false (by omega)).symm
              have hv'_r : v'.getD r false = true := by rw [hv'_getD r hr]; simp
              have h_res_eq_off : ∀ p < 4 * n, p / 4 ≠ r → sigmaResFlat v' p = sigmaResFlat v p := by
                intro p _ hne
                dsimp only [sigmaResFlat]
                rw [hv'_getD (p / 4) (by omega)]
                have hne' : ¬ (r = p / 4) := fun h => hne h.symm
                simp only [hne', ↓reduceIte]
              have h_res_v_r0 : sigmaResFlat v (4 * r) = 4 * r + 1 := by
                dsimp only [sigmaResFlat]
                have hd : (4 * r) / 4 = r := by omega
                have hm : (4 * r) % 4 = 0 := by omega
                rw [hd, hm, hvr]
                rfl
              have h_res_v_r2 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by
                dsimp only [sigmaResFlat]
                have hd : (4 * r + 2) / 4 = r := by omega
                have hm : (4 * r + 2) % 4 = 2 := by omega
                rw [hd, hm, hvr]
                rfl
              have h_ports_in_v02 : ∀ x : ℕ, x / 4 = r →
                  x ∈ circleOfFlat D v (4 * r) ∨ x ∈ circleOfFlat D v (4 * r + 2) := by
                intro x _
                have hj : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
                rcases hj with hj | hj | hj | hj
                · have hx : x = 4 * r := by omega
                  rw [hx]; exact Or.inl (h_circle v (4 * r) (by omega)).1
                · have hx : x = 4 * r + 1 := by omega
                  rw [hx, ← h_res_v_r0]
                  exact Or.inl ((h_circle v (4 * r) (by omega)).2.1 (4 * r) (h_circle v (4 * r) (by omega)).1).2.2
                · have hx : x = 4 * r + 2 := by omega
                  rw [hx]; exact Or.inr (h_circle v (4 * r + 2) (by omega)).1
                · have hx : x = 4 * r + 3 := by omega
                  rw [hx, ← h_res_v_r2]
                  exact Or.inr ((h_circle v (4 * r + 2) (by omega)).2.1 (4 * r + 2) (h_circle v (4 * r + 2) (by omega)).1).2.2
              have h_rest_eq : ∀ (C_act : List ℕ),
                  (∀ p < 4 * n, p ∉ C_act →
                    ∀ x : ℕ, x ∈ circleOfFlat D v' p ↔ x ∈ circleOfFlat D v p) →
                  (circleRepsFlat D v').filter (fun p => !C_act.contains p) =
                    (circleRepsFlat D v).filter (fun p => !C_act.contains p) := by
                intro C_act h_eq_off
                unfold circleRepsFlat
                rw [List.filter_filter, List.filter_filter]
                apply List.filter_congr
                intro p hp
                have hp_lt : p < 4 * n := List.mem_range.mp hp
                cases hcont : C_act.contains p with
                | true => simp
                | false =>
                    simp only [Bool.not_false, Bool.true_and]
                    have hp_not : p ∉ C_act := fun hm => by rw [List.contains_iff_mem.mpr hm] at hcont; cases hcont
                    have h_fn : (fun q => sameCircleFlat D v' p q) = (fun q => sameCircleFlat D v p q) := by
                      funext q
                      cases h1 : sameCircleFlat D v' p q <;> cases h2 : sameCircleFlat D v p q
                      · rfl
                      · exfalso
                        have h := (h_eq_off p hp_lt hp_not q).mpr ((h_same_iff v p q).mp h2)
                        rw [← h_same_iff v' p q, h1] at h; cases h
                      · exfalso
                        have h := (h_eq_off p hp_lt hp_not q).mp ((h_same_iff v' p q).mp h1)
                        rw [← h_same_iff v p q, h2] at h; cases h
                      · rfl
                    rw [h_fn]

              obtain ⟨_, h_κ_surg, h_merge_spec, h_split_spec⟩ := hSurg v r hv_len hr hvr
              let sgn : ℚ := (koszulSignInt v r : ℚ)

              cases h_same : sameCircleFlat D v (4 * r) (4 * r + 2) with
              | true =>
                  obtain ⟨h_c12_false, h4r2_in_c2, h_union_split, h_pass_split⟩ := h_split_spec h_same
                  let C0 := circleOfFlat D v (4 * r)
                  let c1 := circleOfFlat D v' (4 * r)
                  let c2 := circleOfFlat D v' (4 * r + 1)
                  have h4r_in_C0 : 4 * r ∈ C0 := (h_circle v (4 * r) (by omega)).1
                  have h4r2_in_C0 : 4 * r + 2 ∈ C0 := (h_same_iff v (4 * r) (4 * r + 2)).mp h_same
                  have hκ02 : κ.getD (4 * r) false = κ.getD (4 * r + 2) false :=
                    (h_const v κ hvκ (4 * r) (by omega) (4 * r + 2) h4r2_in_C0).symm
                  have hv'κ_val : isValidLeeGen D (v', κ) = true := h_κ_surg κ hvκ hκ02
                  have h_mu_val : muEdgeCoeff D v κ r = sgn := by
                    unfold muEdgeCoeff
                    have hbne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = false := by
                      rw [hκ02]; simp
                    simp only [hr, hvr, hbne, h_same, Bool.or_self, Bool.false_eq_true,
                      Bool.not_true, ↓reduceIte, sgn, n]
                  have h4r_in_c1 : 4 * r ∈ c1 := (h_circle v' (4 * r) (by omega)).1
                  have h4r1_in_c2 : 4 * r + 1 ∈ c2 := (h_circle v' (4 * r + 1) (by omega)).1
                  have h_c12_disj : ∀ x : ℕ, x ∈ c1 → x ∉ c2 := by
                    intro x hx1 hx2
                    have hx_lt : x < 4 * n := ((h_circle v' (4 * r) (by omega)).2.1 x hx1).1
                    have h1 : sameCircleFlat D v' (4 * r) x = true := (h_same_iff v' _ _).mpr hx1
                    have h2 : sameCircleFlat D v' x (4 * r + 1) = true := by
                      rw [h_same_symm v' x (4 * r + 1) hx_lt (by omega)]; exact (h_same_iff v' _ _).mpr hx2
                    have h3 := h_same_trans v' (4 * r) x (4 * r + 1) (by omega) h1 h2
                    rw [h_c12_false] at h3; cases h3

                  let b1 := f'.getD (4 * r) false
                  let b2 := f'.getD (4 * r + 1) false
                  let b0_star := (b1 != b2)
                  let f0 := setCircleLabelFlat n C0 b0_star f'

                  have hf0_val : isValidLeeGen D (v, f0) = true := by
                    unfold isValidLeeGen
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
                    refine ⟨⟨hv_len, h_setC_len C0 b0_star f'⟩, ?_⟩
                    have hf'_v : isValidLeeGen D (v', f') = true := hvf'_val
                    unfold isValidLeeGen at hf'_v
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hf'_v
                    intro p hp
                    have harc_lt : sigmaArcFlat D p < 4 * n := (h_arc p hp).1
                    have hres_lt : sigmaResFlat v p < 4 * n := (h_res v p hp).1
                    rw [h_setC_getD C0 b0_star f' p hp,
                        h_setC_getD C0 b0_star f' _ harc_lt,
                        h_setC_getD C0 b0_star f' _ hres_lt]
                    cases hp_c : C0.contains p with
                    | true =>
                        have hp_in : p ∈ C0 := List.contains_iff_mem.mp hp_c
                        have ha_in : sigmaArcFlat D p ∈ C0 := ((h_circle v (4 * r) (by omega)).2.1 p hp_in).2.1
                        have hr_in : sigmaResFlat v p ∈ C0 := ((h_circle v (4 * r) (by omega)).2.1 p hp_in).2.2
                        rw [List.contains_iff_mem.mpr ha_in, List.contains_iff_mem.mpr hr_in]
                        exact ⟨rfl, rfl⟩
                    | false =>
                        have hp_not : p ∉ C0 := fun hm => by rw [List.contains_iff_mem.mpr hm] at hp_c; cases hp_c
                        have ha_not : C0.contains (sigmaArcFlat D p) = false := by
                          apply Bool.eq_false_iff.mpr
                          intro hc
                          have h_back := ((h_circle v (4 * r) (by omega)).2.1 _ (List.contains_iff_mem.mp hc)).2.1
                          rw [(h_arc p hp).2] at h_back
                          exact hp_not h_back
                        have hr_not : C0.contains (sigmaResFlat v p) = false := by
                          apply Bool.eq_false_iff.mpr
                          intro hc
                          have h_back := ((h_circle v (4 * r) (by omega)).2.1 _ (List.contains_iff_mem.mp hc)).2.2
                          rw [(h_res v p hp).2] at h_back
                          exact hp_not h_back
                        have hp_div : p / 4 ≠ r := by
                          intro hdiv
                          apply hp_not
                          rcases h_ports_in_v02 p hdiv with h0 | h2
                          · exact h0
                          · exact (h_same_iff v (4 * r) p).mp
                              (h_same_trans v (4 * r) (4 * r + 2) p (by omega) h_same ((h_same_iff v _ _).mpr h2))
                        rw [ha_not, hr_not, ← h_res_eq_off p hp hp_div]
                        exact hf'_v.2 p hp
                  have hf0_mem : f0 ∈ allCircleLabelingsFlat D v := (h_lbls_mem v f0 hv_len).mpr hf0_val

                  have h_gout_iff : ∀ f ∈ allCircleLabelingsFlat D v, ∀ a1 a2 : Bool,
                      setCircleLabelFlat n c1 a1 (setCircleLabelFlat n c2 a2 f) = f' ↔
                        (a1 = b1 ∧ a2 = b2 ∧ ∀ q < 4 * n, q ∉ C0 → f.getD q false = f'.getD q false) := by
                    intro f hf_mem a1 a2
                    constructor
                    · intro heq
                      have heq0 := congrArg (fun l => l.getD (4 * r) false) heq
                      rw [h_setC_getD c1 a1 _ (4 * r) (by omega), List.contains_iff_mem.mpr h4r_in_c1] at heq0
                      have heq1 := congrArg (fun l => l.getD (4 * r + 1) false) heq
                      have hc1_not_4r1 : c1.contains (4 * r + 1) = false :=
                        Bool.eq_false_iff.mpr (fun hc => h_c12_disj _ (List.contains_iff_mem.mp hc) h4r1_in_c2)
                      rw [h_setC_getD c1 a1 _ (4 * r + 1) (by omega), hc1_not_4r1,
                          h_setC_getD c2 a2 f (4 * r + 1) (by omega), List.contains_iff_mem.mpr h4r1_in_c2] at heq1
                      refine ⟨by simpa [b1] using heq0, by simpa [b2] using heq1, ?_⟩
                      intro q hq hq_not
                      have hq_not1 : c1.contains q = false :=
                        Bool.eq_false_iff.mpr (fun hc => hq_not ((h_union_split q).mpr (Or.inl (List.contains_iff_mem.mp hc))))
                      have hq_not2 : c2.contains q = false :=
                        Bool.eq_false_iff.mpr (fun hc => hq_not ((h_union_split q).mpr (Or.inr (List.contains_iff_mem.mp hc))))
                      have heqq := congrArg (fun l => l.getD q false) heq
                      rw [h_setC_getD c1 a1 _ q hq, hq_not1, h_setC_getD c2 a2 f q hq, hq_not2] at heqq
                      simpa using heqq
                    · rintro ⟨rfl, rfl, h_off⟩
                      apply List.ext_getElem (by rw [h_setC_len, hf'_len])
                      intro q hq₁ hq₂
                      have hq : q < 4 * n := by rw [hf'_len] at hq₂; exact hq₂
                      rw [← h_getD_lt _ q false hq₁, ← h_getD_lt f' q false hq₂]
                      rw [h_setC_getD c1 b1 _ q hq]
                      cases hc1_q : c1.contains q with
                      | true =>
                          exact (h_const v' f' hvf'_val (4 * r) (by omega) q (List.contains_iff_mem.mp hc1_q)).symm
                      | false =>
                          rw [h_setC_getD c2 b2 f q hq]
                          cases hc2_q : c2.contains q with
                          | true =>
                              exact (h_const v' f' hvf'_val (4 * r + 1) (by omega) q (List.contains_iff_mem.mp hc2_q)).symm
                          | false =>
                              have hq_not : q ∉ C0 := by
                                intro h_in
                                rcases (h_union_split q).mp h_in with h1 | h2
                                · rw [List.contains_iff_mem.mpr h1] at hc1_q; cases hc1_q
                                · rw [List.contains_iff_mem.mpr h2] at hc2_q; cases hc2_q
                              exact h_off q hq hq_not

                  have h_edge_split : ∀ f ∈ allCircleLabelingsFlat D v,
                      (leeEdgeCoeffInt D (v, f) (v', f') r : ℚ) = if f = f0 then sgn else 0 := by
                    intro f hf_mem
                    have hf_val : isValidLeeGen D (v, f) = true := (h_lbls_mem v f hv_len).mp hf_mem
                    have hf_len : f.length = 4 * n := by
                      have h := hf_val; unfold isValidLeeGen at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
                    dsimp only [leeEdgeCoeffInt]
                    rw [hvr, h_same]
                    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
                    by_cases h_eq_f0 : f = f0
                    · subst h_eq_f0
                      have hf0_at_0 : f0.getD (4 * r) false = b0_star := by
                        rw [h_setC_getD C0 b0_star f' (4 * r) (by omega), List.contains_iff_mem.mpr h4r_in_C0]
                        rfl
                      have hf0_off : ∀ q < 4 * n, q ∉ C0 → f0.getD q false = f'.getD q false := by
                        intro q hq hq_not
                        have hq_f : C0.contains q = false :=
                          Bool.eq_false_iff.mpr (fun hc => hq_not (List.contains_iff_mem.mp hc))
                        rw [h_setC_getD C0 b0_star f' q hq, hq_f]
                        rfl
                      rw [hf0_at_0]
                      cases hb1 : b1 <;> cases hb2 : b2
                      · have hb0s : b0_star = false := by simp [b0_star, hb1, hb2]
                        rw [hb0s]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        have h_yes : f' = setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 false f0) :=
                          ((h_gout_iff f0 hf0_mem false false).mpr ⟨hb1.symm, hb2.symm, hf0_off⟩).symm
                        have h_no : f' ≠ setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 true f0) :=
                          fun h => by have ⟨h1, _, _⟩ := (h_gout_iff f0 hf0_mem true true).mp h.symm; rw [hb1] at h1; cases h1
                        have hb_yes : ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) false
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) false f0))) = true :=
                          beq_iff_eq.mpr (Prod.ext rfl h_yes)
                        have hb_no : ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) true
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) true f0))) = false :=
                          beq_false_of_ne (fun h => h_no (Prod.mk.inj h).2)
                        rw [hb_yes, hb_no]
                        simp [sgn]
                      · have hb0s : b0_star = true := by simp [b0_star, hb1, hb2]
                        rw [hb0s]
                        simp only [↓reduceIte]
                        have h_no : f' ≠ setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 false f0) :=
                          fun h => by have ⟨h1, _, _⟩ := (h_gout_iff f0 hf0_mem true false).mp h.symm; rw [hb1] at h1; cases h1
                        have h_yes : f' = setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 true f0) :=
                          ((h_gout_iff f0 hf0_mem false true).mpr ⟨hb1.symm, hb2.symm, hf0_off⟩).symm
                        have hb_no : ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) true
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) false f0))) = false :=
                          beq_false_of_ne (fun h => h_no (Prod.mk.inj h).2)
                        have hb_yes : ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) false
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) true f0))) = true :=
                          beq_iff_eq.mpr (Prod.ext rfl h_yes)
                        rw [hb_no, hb_yes]
                        simp [sgn]
                      · have hb0s : b0_star = true := by simp [b0_star, hb1, hb2]
                        rw [hb0s]
                        simp only [↓reduceIte]
                        have h_yes : f' = setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 false f0) :=
                          ((h_gout_iff f0 hf0_mem true false).mpr ⟨hb1.symm, hb2.symm, hf0_off⟩).symm
                        have h_no : f' ≠ setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 true f0) :=
                          fun h => by have ⟨h1, _, _⟩ := (h_gout_iff f0 hf0_mem false true).mp h.symm; rw [hb1] at h1; cases h1
                        have hb_yes : ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) true
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) false f0))) = true :=
                          beq_iff_eq.mpr (Prod.ext rfl h_yes)
                        have hb_no : ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) false
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) true f0))) = false :=
                          beq_false_of_ne (fun h => h_no (Prod.mk.inj h).2)
                        rw [hb_yes, hb_no]
                        simp [sgn]
                      · have hb0s : b0_star = false := by simp [b0_star, hb1, hb2]
                        rw [hb0s]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        have h_no : f' ≠ setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 false f0) :=
                          fun h => by have ⟨h1, _, _⟩ := (h_gout_iff f0 hf0_mem false false).mp h.symm; rw [hb1] at h1; cases h1
                        have h_yes : f' = setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 true f0) :=
                          ((h_gout_iff f0 hf0_mem true true).mpr ⟨hb1.symm, hb2.symm, hf0_off⟩).symm
                        have hb_no : ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) false
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) false f0))) = false :=
                          beq_false_of_ne (fun h => h_no (Prod.mk.inj h).2)
                        have hb_yes : ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) true
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) true f0))) = true :=
                          beq_iff_eq.mpr (Prod.ext rfl h_yes)
                        rw [hb_no, hb_yes]
                        simp [sgn]
                    · have h_not_gout : ∀ a1 a2 : Bool, (a1 != a2) = f.getD (4 * r) false →
                          ((v', f') == (v.set r true, setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r)) a1
                            (setCircleLabelFlat D.length (circleOfFlat D (v.set r true) (4 * r + 1)) a2 f))) = false := by
                        intro a1 a2 ha12
                        apply beq_false_of_ne
                        intro heq
                        have ⟨ha1, ha2, hoff⟩ := (h_gout_iff f hf_mem a1 a2).mp (Prod.mk.inj heq).2.symm
                        apply h_eq_f0
                        apply List.ext_getElem (hf_len.trans (h_setC_len C0 b0_star f').symm)
                        intro q hq₁ hq₂
                        have hq : q < 4 * n := by rw [hf_len] at hq₁; exact hq₁
                        rw [← h_getD_lt f q false hq₁, ← h_getD_lt f0 q false hq₂]
                        rw [h_setC_getD C0 b0_star f' q hq]
                        cases hc_q : C0.contains q with
                        | true =>
                            rw [h_const v f hf_val (4 * r) (by omega) q (List.contains_iff_mem.mp hc_q)]
                            rw [← ha12, ha1, ha2]
                            rfl
                        | false =>
                            have hq_not : q ∉ C0 := fun hm => by rw [List.contains_iff_mem.mpr hm] at hc_q; cases hc_q
                            exact hoff q hq hq_not
                      cases hb0 : f.getD (4 * r) false
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [h_not_gout false false (by rw [hb0]; rfl), h_not_gout true true (by rw [hb0]; rfl)]
                        simp [h_eq_f0]
                      · simp only [↓reduceIte]
                        rw [h_not_gout true false (by rw [hb0]; rfl), h_not_gout false true (by rw [hb0]; rfl)]
                        simp [h_eq_f0]

                  have h_lhs_rw : (allCircleLabelingsFlat D v).map (fun f =>
                        psiBasis L v κ (v, f, []) * (leeEdgeCoeffInt D (v, f) (v', f') r : ℚ)) =
                      (allCircleLabelingsFlat D v).map (fun f =>
                        if f = f0 then psiBasis L v κ (v, f0, []) * sgn else 0) := by
                    apply List.map_congr_left
                    intro f hf_mem
                    rw [h_edge_split f hf_mem]
                    split_ifs with heq
                    · subst heq; rfl
                    · simp
                  rw [h_lhs_rw, h_sum_single (allCircleLabelingsFlat D v) f0 _
                    (h_lbls_nodup v) hf0_mem (fun f _ hne => by simp [hne])]
                  simp only [↓reduceIte]
                  rw [h_mu_val, h_psi_on_valid v κ f0 hf0_val, h_psi_on_valid v' κ f' hvf'_val]

                  obtain ⟨r0, hr0_mem, hr0_in, hr0_uniq⟩ := h_unique_rep v (4 * r) (by omega)
                  obtain ⟨r1, hr1_mem, hr1_in, hr1_uniq⟩ := h_unique_rep v' (4 * r) (by omega)
                  obtain ⟨r2, hr2_mem, hr2_in, hr2_uniq⟩ := h_unique_rep v' (4 * r + 1) (by omega)
                  have hr12_ne : r1 ≠ r2 := fun heq => h_c12_disj r1 hr1_in (heq ▸ hr2_in)
                  rw [h_prod_factor1 v C0 r0 _ hr0_mem hr0_in hr0_uniq]
                  rw [h_prod_factor2 v' C0 r1 r2 _ hr1_mem hr2_mem hr12_ne
                    ((h_union_split r1).mpr (Or.inl hr1_in))
                    ((h_union_split r2).mpr (Or.inr hr2_in))
                    (fun p hp_mem hp_in => by
                      rcases (h_union_split p).mp hp_in with hp1 | hp2
                      · exact Or.inl (hr1_uniq p hp_mem hp1)
                      · exact Or.inr (hr2_uniq p hp_mem hp2))]
                  rw [h_rest_eq C0 h_pass_split]
                  have h_rest_prod : (((circleRepsFlat D v).filter (fun p => !C0.contains p)).map
                        (fun p => chi (κ.getD p false) (f0.getD p false))).prod =
                      (((circleRepsFlat D v).filter (fun p => !C0.contains p)).map
                        (fun p => chi (κ.getD p false) (f'.getD p false))).prod := by
                    congr 1
                    apply List.map_congr_left
                    intro p hp_mem
                    have hp_flt := List.mem_filter.mp hp_mem
                    have hp_lt : p < 4 * n := (h_reps v).2.1 p hp_flt.1
                    have hp_f : C0.contains p = false := by
                      have h := hp_flt.2
                      cases hc : C0.contains p
                      · rfl
                      · rw [hc] at h; cases h
                    rw [h_setC_getD C0 b0_star f' p hp_lt, hp_f]
                    rfl
                  rw [h_rest_prod]
                  let cr := κ.getD (4 * r) false
                  have hκ_r0 : κ.getD r0 false = cr := h_const v κ hvκ (4 * r) (by omega) r0 hr0_in
                  have hκ_r1 : κ.getD r1 false = cr := h_const v' κ hv'κ_val (4 * r) (by omega) r1 hr1_in
                  have hκ_4r1 : κ.getD (4 * r + 1) false = cr := by
                    have h := h_const v' κ hv'κ_val (4 * r + 1) (by omega) (4 * r + 2) h4r2_in_c2
                    exact h.symm.trans hκ02.symm
                  have hκ_r2 : κ.getD r2 false = cr :=
                    (h_const v' κ hv'κ_val (4 * r + 1) (by omega) r2 hr2_in).trans hκ_4r1
                  have hf0_r0 : f0.getD r0 false = b0_star := by
                    have hr0_lt : r0 < 4 * n := (h_reps v).2.1 r0 hr0_mem
                    rw [h_setC_getD C0 b0_star f' r0 hr0_lt, List.contains_iff_mem.mpr hr0_in]
                    rfl
                  have hf'_r1 : f'.getD r1 false = b1 :=
                    h_const v' f' hvf'_val (4 * r) (by omega) r1 hr1_in
                  have hf'_r2 : f'.getD r2 false = b2 :=
                    h_const v' f' hvf'_val (4 * r + 1) (by omega) r2 hr2_in
                  rw [hκ_r0, hκ_r1, hκ_r2, hf0_r0, hf'_r1, hf'_r2]
                  have h_chi_split : chi cr (b1 != b2) = chi cr b1 * chi cr b2 := by
                    cases cr <;> cases b1 <;> cases b2 <;> norm_num [chi]
                  dsimp only [b0_star]
                  rw [h_chi_split]
                  ring

              | false =>
                  obtain ⟨h_union_merge, h_pass_merge⟩ := h_merge_spec h_same
                  let A := circleOfFlat D v (4 * r)
                  let B := circleOfFlat D v (4 * r + 2)
                  let cm := circleOfFlat D v' (4 * r)
                  have h4r_in_A : 4 * r ∈ A := (h_circle v (4 * r) (by omega)).1
                  have h4r2_in_B : 4 * r + 2 ∈ B := (h_circle v (4 * r + 2) (by omega)).1
                  have h4r_in_cm : 4 * r ∈ cm := (h_circle v' (4 * r) (by omega)).1
                  have h_AB_disj : ∀ x : ℕ, x ∈ A → x ∉ B := by
                    intro x hxA hxB
                    have hx_lt : x < 4 * n := ((h_circle v (4 * r) (by omega)).2.1 x hxA).1
                    have h1 : sameCircleFlat D v (4 * r) x = true := (h_same_iff v _ _).mpr hxA
                    have h2 : sameCircleFlat D v x (4 * r + 2) = true := by
                      rw [h_same_symm v x (4 * r + 2) hx_lt (by omega)]; exact (h_same_iff v _ _).mpr hxB
                    have h3 := h_same_trans v (4 * r) x (4 * r + 2) (by omega) h1 h2
                    rw [h_same] at h3; cases h3

                  let bm := f'.getD (4 * r) false
                  let f_cand : Bool → List Bool := fun b0 =>
                    setCircleLabelFlat n A b0 (setCircleLabelFlat n B (b0 == bm) f')

                  have hfc_val : ∀ b0 : Bool, isValidLeeGen D (v, f_cand b0) = true := by
                    intro b0
                    unfold isValidLeeGen
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
                    refine ⟨⟨hv_len, h_setC_len A b0 _⟩, ?_⟩
                    have hf'_v : isValidLeeGen D (v', f') = true := hvf'_val
                    unfold isValidLeeGen at hf'_v
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hf'_v
                    intro p hp
                    have harc_lt : sigmaArcFlat D p < 4 * n := (h_arc p hp).1
                    have hres_lt : sigmaResFlat v p < 4 * n := (h_res v p hp).1
                    dsimp only [f_cand]
                    rw [h_setC_getD A b0 _ p hp,
                        h_setC_getD A b0 _ _ harc_lt,
                        h_setC_getD A b0 _ _ hres_lt]
                    cases hp_A : A.contains p with
                    | true =>
                        have hp_in : p ∈ A := List.contains_iff_mem.mp hp_A
                        have ha_in : sigmaArcFlat D p ∈ A := ((h_circle v (4 * r) (by omega)).2.1 p hp_in).2.1
                        have hr_in : sigmaResFlat v p ∈ A := ((h_circle v (4 * r) (by omega)).2.1 p hp_in).2.2
                        rw [List.contains_iff_mem.mpr ha_in, List.contains_iff_mem.mpr hr_in]
                        exact ⟨rfl, rfl⟩
                    | false =>
                        have hp_notA : p ∉ A := fun hm => by rw [List.contains_iff_mem.mpr hm] at hp_A; cases hp_A
                        have ha_notA : A.contains (sigmaArcFlat D p) = false := by
                          apply Bool.eq_false_iff.mpr
                          intro hc
                          have h_back := ((h_circle v (4 * r) (by omega)).2.1 _ (List.contains_iff_mem.mp hc)).2.1
                          rw [(h_arc p hp).2] at h_back; exact hp_notA h_back
                        have hr_notA : A.contains (sigmaResFlat v p) = false := by
                          apply Bool.eq_false_iff.mpr
                          intro hc
                          have h_back := ((h_circle v (4 * r) (by omega)).2.1 _ (List.contains_iff_mem.mp hc)).2.2
                          rw [(h_res v p hp).2] at h_back; exact hp_notA h_back
                        rw [ha_notA, hr_notA]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [h_setC_getD B (b0 == bm) f' p hp,
                            h_setC_getD B (b0 == bm) f' _ harc_lt,
                            h_setC_getD B (b0 == bm) f' _ hres_lt]
                        cases hp_B : B.contains p with
                        | true =>
                            have hp_in : p ∈ B := List.contains_iff_mem.mp hp_B
                            have ha_in : sigmaArcFlat D p ∈ B := ((h_circle v (4 * r + 2) (by omega)).2.1 p hp_in).2.1
                            have hr_in : sigmaResFlat v p ∈ B := ((h_circle v (4 * r + 2) (by omega)).2.1 p hp_in).2.2
                            rw [List.contains_iff_mem.mpr ha_in, List.contains_iff_mem.mpr hr_in]
                            exact ⟨rfl, rfl⟩
                        | false =>
                            have hp_notB : p ∉ B := fun hm => by rw [List.contains_iff_mem.mpr hm] at hp_B; cases hp_B
                            have ha_notB : B.contains (sigmaArcFlat D p) = false := by
                              apply Bool.eq_false_iff.mpr
                              intro hc
                              have h_back := ((h_circle v (4 * r + 2) (by omega)).2.1 _ (List.contains_iff_mem.mp hc)).2.1
                              rw [(h_arc p hp).2] at h_back; exact hp_notB h_back
                            have hr_notB : B.contains (sigmaResFlat v p) = false := by
                              apply Bool.eq_false_iff.mpr
                              intro hc
                              have h_back := ((h_circle v (4 * r + 2) (by omega)).2.1 _ (List.contains_iff_mem.mp hc)).2.2
                              rw [(h_res v p hp).2] at h_back; exact hp_notB h_back
                            have hp_div : p / 4 ≠ r := by
                              intro hdiv
                              rcases h_ports_in_v02 p hdiv with hA | hB
                              · exact hp_notA hA
                              · exact hp_notB hB
                            rw [ha_notB, hr_notB, ← h_res_eq_off p hp hp_div]
                            exact hf'_v.2 p hp

                  have hfc_mem : ∀ b0 : Bool, f_cand b0 ∈ allCircleLabelingsFlat D v :=
                    fun b0 => (h_lbls_mem v (f_cand b0) hv_len).mpr (hfc_val b0)

                  have hfc_at_0 : ∀ b0 : Bool, (f_cand b0).getD (4 * r) false = b0 := by
                    intro b0
                    dsimp only [f_cand]
                    rw [h_setC_getD A b0 _ (4 * r) (by omega), List.contains_iff_mem.mpr h4r_in_A]
                    rfl
                  have hfc_at_2 : ∀ b0 : Bool, (f_cand b0).getD (4 * r + 2) false = (b0 == bm) := by
                    intro b0
                    dsimp only [f_cand]
                    have hA_not2 : A.contains (4 * r + 2) = false :=
                      Bool.eq_false_iff.mpr (fun hc => h_AB_disj _ (List.contains_iff_mem.mp hc) h4r2_in_B)
                    rw [h_setC_getD A b0 _ (4 * r + 2) (by omega), hA_not2,
                        h_setC_getD B (b0 == bm) f' (4 * r + 2) (by omega), List.contains_iff_mem.mpr h4r2_in_B]
                    rfl
                  have hfc_ne : f_cand false ≠ f_cand true := by
                    intro heq
                    have h := congrArg (fun l => l.getD (4 * r) false) heq
                    rw [hfc_at_0 false, hfc_at_0 true] at h
                    cases h

                  have h_merge_iff : ∀ f ∈ allCircleLabelingsFlat D v,
                      setCircleLabelFlat n cm (f.getD (4 * r) false == f.getD (4 * r + 2) false) f = f' ↔
                        (f = f_cand false ∨ f = f_cand true) := by
                    intro f hf_mem
                    have hf_val : isValidLeeGen D (v, f) = true := (h_lbls_mem v f hv_len).mp hf_mem
                    have hf_len : f.length = 4 * n := by
                      have h := hf_val; unfold isValidLeeGen at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
                    constructor
                    · intro heq
                      let b0 := f.getD (4 * r) false
                      have heq0 := congrArg (fun l => l.getD (4 * r) false) heq
                      rw [h_setC_getD cm _ f (4 * r) (by omega), List.contains_iff_mem.mpr h4r_in_cm] at heq0
                      have hb_beq : (b0 == f.getD (4 * r + 2) false) = bm := by simpa [b0, bm] using heq0
                      have hb2_eq : f.getD (4 * r + 2) false = (b0 == bm) := by
                        revert hb_beq
                        cases b0 <;> cases f.getD (4 * r + 2) false <;> cases bm <;> simp
                      have hf_eq : f = f_cand b0 := by
                        apply List.ext_getElem (hf_len.trans (h_setC_len A b0 _).symm)
                        intro q hq₁ hq₂
                        have hq : q < 4 * n := by rw [hf_len] at hq₁; exact hq₁
                        rw [← h_getD_lt f q false hq₁, ← h_getD_lt (f_cand b0) q false hq₂]
                        dsimp only [f_cand]
                        rw [h_setC_getD A b0 _ q hq]
                        cases hAq : A.contains q with
                        | true => exact h_const v f hf_val (4 * r) (by omega) q (List.contains_iff_mem.mp hAq)
                        | false =>
                            rw [h_setC_getD B (b0 == bm) f' q hq]
                            cases hBq : B.contains q with
                            | true =>
                                exact (h_const v f hf_val (4 * r + 2) (by omega) q (List.contains_iff_mem.mp hBq)).trans hb2_eq
                            | false =>
                                have hcm_f : cm.contains q = false := by
                                  apply Bool.eq_false_iff.mpr
                                  intro hc
                                  rcases (h_union_merge q).mp (List.contains_iff_mem.mp hc) with hA | hB
                                  · rw [List.contains_iff_mem.mpr hA] at hAq; cases hAq
                                  · rw [List.contains_iff_mem.mpr hB] at hBq; cases hBq
                                have heqq := congrArg (fun l => l.getD q false) heq
                                rw [h_setC_getD cm _ f q hq, hcm_f] at heqq
                                simpa using heqq
                      cases hb0 : b0
                      · rw [hb0] at hf_eq; exact Or.inl hf_eq
                      · rw [hb0] at hf_eq; exact Or.inr hf_eq
                    · have h_fwd : ∀ b0 : Bool,
                          setCircleLabelFlat n cm ((f_cand b0).getD (4 * r) false == (f_cand b0).getD (4 * r + 2) false)
                            (f_cand b0) = f' := by
                        intro b0
                        rw [hfc_at_0 b0, hfc_at_2 b0]
                        have hbm_eq : (b0 == (b0 == bm)) = bm := by cases b0 <;> cases bm <;> rfl
                        rw [hbm_eq]
                        apply List.ext_getElem (by rw [h_setC_len, hf'_len])
                        intro q hq₁ hq₂
                        have hq : q < 4 * n := by rw [hf'_len] at hq₂; exact hq₂
                        rw [← h_getD_lt _ q false hq₁, ← h_getD_lt f' q false hq₂]
                        rw [h_setC_getD cm bm (f_cand b0) q hq]
                        cases hcm_q : cm.contains q with
                        | true =>
                            exact (h_const v' f' hvf'_val (4 * r) (by omega) q (List.contains_iff_mem.mp hcm_q)).symm
                        | false =>
                            have hq_notA : A.contains q = false :=
                              Bool.eq_false_iff.mpr (fun hc => by
                                rw [List.contains_iff_mem.mpr ((h_union_merge q).mpr (Or.inl (List.contains_iff_mem.mp hc)))] at hcm_q
                                cases hcm_q)
                            have hq_notB : B.contains q = false :=
                              Bool.eq_false_iff.mpr (fun hc => by
                                rw [List.contains_iff_mem.mpr ((h_union_merge q).mpr (Or.inr (List.contains_iff_mem.mp hc)))] at hcm_q
                                cases hcm_q)
                            dsimp only [f_cand]
                            rw [h_setC_getD A b0 _ q hq, hq_notA, h_setC_getD B (b0 == bm) f' q hq, hq_notB]
                            rfl
                      rintro (rfl | rfl)
                      · exact h_fwd false
                      · exact h_fwd true

                  have h_edge_merge : ∀ f ∈ allCircleLabelingsFlat D v,
                      (leeEdgeCoeffInt D (v, f) (v', f') r : ℚ) =
                        if f = f_cand false ∨ f = f_cand true then sgn else 0 := by
                    intro f hf_mem
                    dsimp only [leeEdgeCoeffInt]
                    rw [hvr, h_same]
                    simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                    by_cases h_or : f = f_cand false ∨ f = f_cand true
                    · have h_fout := (h_merge_iff f hf_mem).mpr h_or
                      have hbeq : ((v', f') == (v', setCircleLabelFlat n cm (f.getD (4 * r) false == f.getD (4 * r + 2) false) f)) = true :=
                        beq_iff_eq.mpr (congrArg (Prod.mk v') h_fout.symm)
                      rw [hbeq]
                      simp [h_or, sgn]
                    · have h_nfout : setCircleLabelFlat n cm (f.getD (4 * r) false == f.getD (4 * r + 2) false) f ≠ f' :=
                        fun h => h_or ((h_merge_iff f hf_mem).mp h)
                      have hbeq : ((v', f') == (v', setCircleLabelFlat n cm (f.getD (4 * r) false == f.getD (4 * r + 2) false) f)) = false :=
                        beq_false_of_ne (fun h => h_nfout (Prod.mk.inj h).2.symm)
                      rw [hbeq]
                      simp [h_or]

                  have h_lhs_rw : (allCircleLabelingsFlat D v).map (fun f =>
                        psiBasis L v κ (v, f, []) * (leeEdgeCoeffInt D (v, f) (v', f') r : ℚ)) =
                      (allCircleLabelingsFlat D v).map (fun f =>
                        if f = f_cand false ∨ f = f_cand true then psiBasis L v κ (v, f, []) * sgn else 0) := by
                    apply List.map_congr_left
                    intro f hf_mem
                    rw [h_edge_merge f hf_mem]
                    split_ifs <;> simp
                  rw [h_lhs_rw]
                  rw [h_sum_pair (allCircleLabelingsFlat D v) (f_cand false) (f_cand true)
                    (fun f => if f = f_cand false ∨ f = f_cand true then psiBasis L v κ (v, f, []) * sgn else 0)
                    (h_lbls_nodup v) (hfc_mem false) (hfc_mem true) hfc_ne
                    (fun f _ h1 h2 => by simp [h1, h2])]
                  simp only [true_or, or_true, ↓reduceIte]
                  rw [h_psi_on_valid v κ (f_cand false) (hfc_val false),
                      h_psi_on_valid v κ (f_cand true) (hfc_val true)]

                  obtain ⟨rA, hrA_mem, hrA_in, hrA_uniq⟩ := h_unique_rep v (4 * r) (by omega)
                  obtain ⟨rB, hrB_mem, hrB_in, hrB_uniq⟩ := h_unique_rep v (4 * r + 2) (by omega)
                  have hrAB_ne : rA ≠ rB := fun heq => h_AB_disj rA hrA_in (heq ▸ hrB_in)
                  have h_rAB_in_cm : rA ∈ cm ∧ rB ∈ cm :=
                    ⟨(h_union_merge rA).mpr (Or.inl hrA_in), (h_union_merge rB).mpr (Or.inr hrB_in)⟩
                  have h_rAB_uniq : ∀ p ∈ circleRepsFlat D v, p ∈ cm → p = rA ∨ p = rB := by
                    intro p hp_mem hp_in
                    rcases (h_union_merge p).mp hp_in with hpA | hpB
                    · exact Or.inl (hrA_uniq p hp_mem hpA)
                    · exact Or.inr (hrB_uniq p hp_mem hpB)
                  rw [h_prod_factor2 v cm rA rB _ hrA_mem hrB_mem hrAB_ne h_rAB_in_cm.1 h_rAB_in_cm.2 h_rAB_uniq]
                  rw [h_prod_factor2 v cm rA rB _ hrA_mem hrB_mem hrAB_ne h_rAB_in_cm.1 h_rAB_in_cm.2 h_rAB_uniq]

                  let rest := (circleRepsFlat D v).filter (fun p => !cm.contains p)
                  have h_fc_rest : ∀ b0 : Bool,
                      (rest.map (fun p => chi (κ.getD p false) ((f_cand b0).getD p false))).prod =
                        (rest.map (fun p => chi (κ.getD p false) (f'.getD p false))).prod := by
                    intro b0
                    congr 1
                    apply List.map_congr_left
                    intro p hp_mem
                    have hp_flt := List.mem_filter.mp hp_mem
                    have hp_lt : p < 4 * n := (h_reps v).2.1 p hp_flt.1
                    have hp_cm_f : cm.contains p = false := by
                      have h := hp_flt.2
                      cases hc : cm.contains p
                      · rfl
                      · rw [hc] at h; cases h
                    have hp_A_f : A.contains p = false :=
                      Bool.eq_false_iff.mpr (fun hc => by
                        rw [List.contains_iff_mem.mpr ((h_union_merge p).mpr (Or.inl (List.contains_iff_mem.mp hc)))] at hp_cm_f
                        cases hp_cm_f)
                    have hp_B_f : B.contains p = false :=
                      Bool.eq_false_iff.mpr (fun hc => by
                        rw [List.contains_iff_mem.mpr ((h_union_merge p).mpr (Or.inr (List.contains_iff_mem.mp hc)))] at hp_cm_f
                        cases hp_cm_f)
                    dsimp only [f_cand]
                    rw [h_setC_getD A b0 _ p hp_lt, hp_A_f, h_setC_getD B (b0 == bm) f' p hp_lt, hp_B_f]
                    rfl
                  change (_ * _ * (rest.map _).prod) * sgn + (_ * _ * (rest.map _).prod) * sgn = _
                  rw [h_fc_rest false, h_fc_rest true]
                  let c0 := κ.getD (4 * r) false
                  let c2 := κ.getD (4 * r + 2) false
                  have hκ_rA : κ.getD rA false = c0 := h_const v κ hvκ (4 * r) (by omega) rA hrA_in
                  have hκ_rB : κ.getD rB false = c2 := h_const v κ hvκ (4 * r + 2) (by omega) rB hrB_in
                  have hfc_rA : ∀ b0 : Bool, (f_cand b0).getD rA false = b0 := by
                    intro b0
                    exact (h_const v (f_cand b0) (hfc_val b0) (4 * r) (by omega) rA hrA_in).trans (hfc_at_0 b0)
                  have hfc_rB : ∀ b0 : Bool, (f_cand b0).getD rB false = (b0 == bm) := by
                    intro b0
                    exact (h_const v (f_cand b0) (hfc_val b0) (4 * r + 2) (by omega) rB hrB_in).trans (hfc_at_2 b0)
                  rw [hκ_rA, hκ_rB, hfc_rA false, hfc_rB false, hfc_rA true, hfc_rB true]

                  by_cases hc02 : c0 = c2
                  · have hv'κ_val : isValidLeeGen D (v', κ) = true := h_κ_surg κ hvκ hc02
                    have h_mu_val : muEdgeCoeff D v κ r = sgn * (if c0 then 2 else -2) := by
                      unfold muEdgeCoeff
                      have hbne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = false := by
                        change (c0 != c2) = false; simp [hc02]
                      simp only [hr, hvr, hbne, h_same, Bool.or_self, Bool.false_eq_true,
                        Bool.not_false, ↓reduceIte, sgn, c0, n]
                    rw [h_mu_val, h_psi_on_valid v' κ f' hvf'_val]
                    obtain ⟨rm, hrm_mem, hrm_in, hrm_uniq⟩ := h_unique_rep v' (4 * r) (by omega)
                    rw [h_prod_factor1 v' cm rm _ hrm_mem hrm_in hrm_uniq]
                    rw [h_rest_eq cm h_pass_merge]
                    change _ = (sgn * (if c0 = true then 2 else -2)) *
                      (chi (κ.getD rm false) (f'.getD rm false) *
                        (rest.map (fun p => chi (κ.getD p false) (f'.getD p false))).prod)
                    have hκ_rm : κ.getD rm false = c0 := h_const v' κ hv'κ_val (4 * r) (by omega) rm hrm_in
                    have hf'_rm : f'.getD rm false = bm := h_const v' f' hvf'_val (4 * r) (by omega) rm hrm_in
                    rw [hκ_rm, hf'_rm, ← hc02]
                    have h_chi_same : chi c0 false * chi c0 (false == bm) +
                        chi c0 true * chi c0 (true == bm) =
                        (if c0 = true then (2 : ℚ) else -2) * chi c0 bm := by
                      cases c0 <;> cases bm <;> norm_num [chi]
                    let R_rest := (rest.map (fun p => chi (κ.getD p false) (f'.getD p false))).prod
                    calc (chi c0 false * chi c0 (false == bm) * R_rest) * sgn +
                         (chi c0 true * chi c0 (true == bm) * R_rest) * sgn
                        = (chi c0 false * chi c0 (false == bm) + chi c0 true * chi c0 (true == bm)) * R_rest * sgn := by ring
                      _ = ((if c0 = true then (2 : ℚ) else -2) * chi c0 bm) * R_rest * sgn := by rw [h_chi_same]
                      _ = (sgn * (if c0 = true then 2 else -2)) * (chi c0 bm * R_rest) := by ring
                  · have h_mu_zero : muEdgeCoeff D v κ r = 0 := by
                      unfold muEdgeCoeff
                      have hbne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = true :=
                        bne_iff_ne.mpr hc02
                      simp only [hr, hvr, hbne, Bool.or_true, ↓reduceIte, n]
                    rw [h_mu_zero, zero_mul]
                    have h_chi_diff : chi c0 false * chi c2 (false == bm) +
                        chi c0 true * chi c2 (true == bm) = 0 := by
                      revert hc02
                      cases c0 <;> cases c2 <;> cases bm <;> simp [chi]
                    let R_rest := (rest.map (fun p => chi (κ.getD p false) (f'.getD p false))).prod
                    calc (chi c0 false * chi c2 (false == bm) * R_rest) * sgn +
                         (chi c0 true * chi c2 (true == bm) * R_rest) * sgn
                        = (chi c0 false * chi c2 (false == bm) + chi c0 true * chi c2 (true == bm)) * R_rest * sgn := by ring
                      _ = 0 * R_rest * sgn := by rw [h_chi_diff]
                      _ = 0 := by ring

            · have h_rhs_zero : psiBasis L v' κ (v_t, f', []) = 0 := by
                unfold psiBasis
                have hbeq : ((v_t, f', ([] : List Bool)).1 == v') = false := beq_false_of_ne hv_eq
                simp [hbeq]
              rw [h_rhs_zero, mul_zero]
              apply h_sum_zero (allCircleLabelingsFlat D v)
              intro f _
              have h_edge_zero : leeEdgeCoeffInt D (v, f) (v_t, f') r = 0 := by
                dsimp only [leeEdgeCoeffInt]
                rw [hvr]
                have h_ne_pair : ∀ fout : List Bool, ((v_t, f') == (v.set r true, fout)) = false :=
                  fun fout => beq_false_of_ne (fun h => hv_eq (Prod.mk.inj h).1)
                simp only [Bool.false_eq_true, ↓reduceIte, h_ne_pair, add_zero]
                split_ifs <;> rfl
              rw [h_edge_zero]
              simp

  have hWF : IsWellFormedDiagram L.crossings := by
    rcases hL.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf
  have hWFC : WellFormedCircleSpec L.crossings := h_part1 L.crossings hWF
  obtain ⟨h_mem, h_orth, h_exp⟩ := h_part2 L hf hWFC
  have hSurg : ∀ (v : List Bool) (r : ℕ),
      v.length = L.crossings.length → r < L.crossings.length →
      v.getD r false = false → ResolutionSurgerySpec L.crossings v r :=
    fun v r hv hr hvr => h_part3 L hL hWFC v r hv hr hvr
  have h_diff := fun (v κ : List Bool) hvκ => h_part4 L hf hWFC hSurg v κ hvκ
  rcases hWFC with ⟨_, _, _, _, _, _, _, _, _, _, h_gens_nodup, h_gens_mem⟩
  refine ⟨⟨h_gens_nodup, h_gens_mem⟩, h_mem, h_orth, h_exp, ?_⟩
  intro v κ hvκ
  refine ⟨h_diff v κ hvκ, ?_⟩
  intro r hr hvr hκ02
  have hv_len : v.length = L.crossings.length := by
    have h := hvκ
    unfold isValidLeeGen at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  obtain ⟨h_cnt, h_κ_surg, _, _⟩ := hSurg v r hv_len hr hvr
  exact ⟨h_κ_surg κ hvκ hκ02, h_cnt⟩

