import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part36

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem two_step_gauss_iso_to_ext_homotopy (M M' : CheckerboardLink) (extM extM' : List ℕ)
    (pivM₁ pivM₂ pivM'₁ pivM'₂ : BlockPivotSpec)
    (Ψ Ψinv : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ))
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hArcM : ∀ p < 4 * M.crossings.length,
      sigmaArcFlat M.crossings p < 4 * M.crossings.length ∧
      sigmaArcFlat M.crossings (sigmaArcFlat M.crossings p) = p)
    (hArcM' : ∀ p < 4 * M'.crossings.length,
      sigmaArcFlat M'.crossings p < 4 * M'.crossings.length ∧
      sigmaArcFlat M'.crossings (sigmaArcFlat M'.crossings p) = p)
    (hComps : M.numSecondComps = M'.numSecondComps ∧ M.numFree = M'.numFree)
    (hExt : extM.length = extM'.length ∧
      (∀ p ∈ extM, p < 4 * M.crossings.length) ∧
      (∀ p' ∈ extM', p' < 4 * M'.crossings.length))
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv)
    (hPivM : ValidBlockPivot (linkComplexOf M) pivM₁ ∧
      PivotPreservesExtColor M (linkComplexOf M) extM pivM₁ ∧
      ValidBlockPivot (gaussRedComplex (linkComplexOf M) pivM₁) pivM₂ ∧
      PivotPreservesExtColor M (gaussRedComplex (linkComplexOf M) pivM₁) extM pivM₂)
    (hPivM' : ValidBlockPivot (linkComplexOf M') pivM'₁ ∧
      PivotPreservesExtColor M' (linkComplexOf M') extM' pivM'₁ ∧
      ValidBlockPivot (gaussRedComplex (linkComplexOf M') pivM'₁) pivM'₂ ∧
      PivotPreservesExtColor M' (gaussRedComplex (linkComplexOf M') pivM'₁) extM' pivM'₂)
    (hIso : FilteredComplexIso
      (gaussRedComplex (gaussRedComplex (linkComplexOf M) pivM₁) pivM₂)
      (gaussRedComplex (gaussRedComplex (linkComplexOf M') pivM'₁) pivM'₂) Ψ Ψinv)
    (hPsiColor : ∀ (κP κP' : ℕ → Bool) (κF : ℕ → Bool) (a : LinkLeeGen → ℚ),
      (∀ g : LinkLeeGen, a g ≠ 0 →
        (gaussRedComplex (gaussRedComplex (linkComplexOf M) pivM₁) pivM₂).gens.contains g = true) →
      (∀ k < extM.length, κP' (extM'.getD k 0) = κP (extM.getD k 0)) →
      ExtColorSupported M extM κP κF a →
      ExtColorSupported M' extM' κP' κF (Ψ a))
    (hOriMatch : ∀ (rootPos : Bool) (σ : List Bool),
      σ.length = M.numSecondComps →
      (∀ k < extM.length,
        portRightCol M' (permissibleOri M' rootPos σ) (extM'.getD k 0) =
          portRightCol M (permissibleOri M rootPos σ) (extM.getD k 0)) ∧
      (∀ u < M.numFree,
        freeRightCol M' (permissibleOri M' rootPos σ) u =
          freeRightCol M (permissibleOri M rootPos σ) u))
    (hOriSep : ∀ (rootPos : Bool) (σ : List Bool),
      σ.length = M.numSecondComps →
      ∀ o₂ : List Bool × List Bool,
        IsValidLinkOri M' o₂ →
        o₂ ≠ permissibleOri M' rootPos σ →
        (∃ p' ∈ extM', portRightCol M' o₂ p' ≠ portRightCol M' (permissibleOri M' rootPos σ) p') ∨
        (∃ u < M'.numFree,
          freeRightCol M' o₂ u ≠ freeRightCol M' (permissibleOri M' rootPos σ) u)) :
    ValidExtHomotopyEquiv M M' :=
by
  rcases hComps with ⟨hSecEq, hFreeEq⟩
  rcases hExt with ⟨_, hExtBdM, _⟩
  rcases hPivM with ⟨hPivM1, hColM1, hPivM2, hColM2⟩
  rcases hPivM' with ⟨hPivM'1, hColM'1, hPivM'2, hColM'2⟩
  rcases hIso with ⟨hPsi_lin, hPsiInv_lin, _, _, hPsi_supp, _,
    hPsi_ch, hPsiInv_ch, hPsi_diff, hPsiInv_diff, hPsi_q, _, hPsiInv_Psi, _⟩

  let CM0 : FilteredChainComplex := linkComplexOf M
  let CM1 : FilteredChainComplex := gaussRedComplex CM0 pivM₁
  let CM2 : FilteredChainComplex := gaussRedComplex CM1 pivM₂
  let CM'0 : FilteredChainComplex := linkComplexOf M'
  let CM'1 : FilteredChainComplex := gaussRedComplex CM'0 pivM'₁
  let CM'2 : FilteredChainComplex := gaussRedComplex CM'1 pivM'₂

  let FM1 := gaussF CM0 pivM₁
  let GM1 := gaussG CM0 pivM₁
  let HM1 := gaussH CM0 pivM₁
  let FM2 := gaussF CM1 pivM₂
  let GM2 := gaussG CM1 pivM₂
  let HM2 := gaussH CM1 pivM₂
  let FM'1 := gaussF CM'0 pivM'₁
  let GM'1 := gaussG CM'0 pivM'₁
  let FM'2 := gaussF CM'1 pivM'₂
  let GM'2 := gaussG CM'1 pivM'₂

  let F₀ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) :=
    fun z => FM'1 (FM'2 (Ψ (GM2 (GM1 z))))
  let G₀ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) :=
    fun w => FM1 (FM2 (Ψinv (GM'2 (GM'1 w))))
  let K : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) :=
    fun z => HM1 z + FM1 (HM2 (GM1 z))

  have ⟨hValM0, hDiffColM⟩ := hLeeValid M hM
  have ⟨hValM'0, hDiffColM'⟩ := hLeeValid M' hM'

  obtain ⟨hValM1, hFM1_lin, hGM1_lin, hHM1_lin,
    hFM1_ch, hGM1_ch, hHM1_ch, hFM1_diff, hGM1_diff,
    _, hFG_M1, _, hGM1_q, hStepM1_col⟩ := hGauss M CM0 pivM₁ hValM0 hPivM1
  obtain ⟨_, hFM2_lin, hGM2_lin, hHM2_lin,
    hFM2_ch, hGM2_ch, hHM2_ch, hFM2_diff, hGM2_diff,
    _, hFG_M2, _, hGM2_q, hStepM2_col⟩ := hGauss M CM1 pivM₂ hValM1 hPivM2
  obtain ⟨hValM'1, hFM'1_lin, hGM'1_lin, _,
    hFM'1_ch, hGM'1_ch, _, hFM'1_diff, hGM'1_diff,
    hGF_M'1, _, hFM'1_q, _, hStepM'1_col⟩ := hGauss M' CM'0 pivM'₁ hValM'0 hPivM'1
  obtain ⟨_, hFM'2_lin, hGM'2_lin, _,
    hFM'2_ch, hGM'2_ch, _, hFM'2_diff, hGM'2_diff,
    hGF_M'2, _, hFM'2_q, _, hStepM'2_col⟩ := hGauss M' CM'1 pivM'₂ hValM'1 hPivM'2

  have hColStepM1 := hStepM1_col extM (fun κP κF z _ hz => hDiffColM extM κP κF z hz) hColM1
  have hColStepM2 := hStepM2_col extM (fun κP κF a ha hz => (hColStepM1 κP κF).2.2 a ha hz) hColM2
  have hColStepM'1 := hStepM'1_col extM' (fun κP κF z _ hz => hDiffColM' extM' κP κF z hz) hColM'1
  have hColStepM'2 := hStepM'2_col extM' (fun κP κF a ha hz => (hColStepM'1 κP κF).2.2 a ha hz) hColM'2

  
  have lin_add : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ u v : LinkLeeGen → ℚ, Φ (u + v) = Φ u + Φ v := by
    intro Φ hΦ u v
    simpa using hΦ u v 1 1

  have lin_sub : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ u v : LinkLeeGen → ℚ, Φ (u - v) = Φ u - Φ v := by
    intro Φ hΦ u v
    have h_eq : u - v = (1 : ℚ) • u + (-1 : ℚ) • v := by
      funext g
      simp [sub_eq_add_neg]
    rw [h_eq, hΦ u v 1 (-1)]
    funext g
    simp [sub_eq_add_neg]

  have lin_comp : ∀ {Ψ₁ Φ₁ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Ψ₁ → IsLinearGenMap Φ₁ → IsLinearGenMap (fun z => Ψ₁ (Φ₁ z)) := by
    intro Ψ₁ Φ₁ hΨ₁ hΦ₁ g₁ g₂ a b
    dsimp only
    rw [hΦ₁, hΨ₁]

  have lin_add_map : ∀ {Φ₁ Ψ₁ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ₁ → IsLinearGenMap Ψ₁ → IsLinearGenMap (fun z => Φ₁ z + Ψ₁ z) := by
    intro Φ₁ Ψ₁ hΦ₁ hΨ₁ g₁ g₂ a b
    funext g
    have h1 := congrFun (hΦ₁ g₁ g₂ a b) g
    have h2 := congrFun (hΨ₁ g₁ g₂ a b) g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linarith

  have chain_add : ∀ (C : FilteredChainComplex) (i : ℤ) (u v : LinkLeeGen → ℚ),
      IsChainOf C i u → IsChainOf C i v → IsChainOf C i (u + v) := by
    intro C i u v hu hv g hne
    by_cases hug : u g = 0
    · simp only [Pi.add_apply, hug, zero_add] at hne
      exact hv g hne
    · exact hu g hug

  have inGenList_eq_of_supp : ∀ (gens : List LinkLeeGen) (z : LinkLeeGen → ℚ),
      (∀ g : LinkLeeGen, z g ≠ 0 → gens.contains g = true) →
      inGenList gens z = z := by
    intro gens z hsupp
    funext g
    unfold inGenList
    cases hc : gens.contains g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hne
      have htrue := hsupp g (Ne.symm hne)
      rw [hc] at htrue
      cases htrue
    · simp only [↓reduceIte]

  have remGens_sub : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec) (g : LinkLeeGen),
      (remGens C piv).contains g = true → C.gens.contains g = true := by
    intro C piv g hg
    unfold remGens at hg
    rw [List.contains_iff_mem] at hg ⊢
    exact (List.mem_filter.mp hg).1

  have gaussF_supp : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec)
      (a : LinkLeeGen → ℚ) (g : LinkLeeGen),
      gaussF C piv a g ≠ 0 → C.gens.contains g = true := by
    intro C piv a g hne
    unfold gaussF at hne
    simp only [Pi.sub_apply] at hne
    by_cases ha₀ : inGenList (remGens C piv) a g = 0
    · rw [ha₀, zero_sub, neg_ne_zero] at hne
      unfold gaussH at hne
      cases hc : C.gens.contains g
      · rw [hc] at hne
        simp at hne
      · rfl
    · unfold inGenList at ha₀
      cases hc : (remGens C piv).contains g
      · rw [hc] at ha₀
        simp at ha₀
      · exact remGens_sub C piv g hc

  have gaussG_supp : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec)
      (x : LinkLeeGen → ℚ) (g : LinkLeeGen),
      gaussG C piv x g ≠ 0 → (remGens C piv).contains g = true := by
    intro C piv x g hne
    unfold gaussG inGenList at hne
    cases hc : (remGens C piv).contains g
    · rw [hc] at hne
      simp at hne
    · rfl

  
  have h_getD_map_range : ∀ {α : Type} (m : ℕ) (f : ℕ → α) (p : ℕ) (d : α),
      p < m → ((List.range m).map f).getD p d = f p := by
    intro α m f p d hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    rfl

  have h_setCircle_getD : ∀ (m : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ),
      p < 4 * m →
      (setCircleLabelFlat m C b f).getD p false = if C.contains p then b else f.getD p false := by
    intro m C b f p hp
    unfold setCircleLabelFlat
    exact h_getD_map_range (4 * m) _ p false hp

  have h_bool_neg_symm : ∀ a b : Bool, a = !b → b = !a := by decide
  have h_beq_neg_both : ∀ a b : Bool, ((!a) == (!b)) = (a == b) := by decide
  have h_beq_neg_left : ∀ a b : Bool, ((!a) == b) = !(a == b) := by decide

  have h_sigmaRes : ∀ (m : ℕ) (v : List Bool) (p : ℕ), p < 4 * m →
      sigmaResFlat v p < 4 * m ∧ sigmaResFlat v (sigmaResFlat v p) = p := by
    intro m v p hp
    have hr : p / 4 < m := by omega
    have hj_cases : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    cases hb : v.getD (p / 4) false
    · rcases hj_cases with hj0 | hj1 | hj2 | hj3
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 1 := by
          simp only [sigmaResFlat, hb, hj0, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 1) % 4 = 1 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 0 := by
          simp only [sigmaResFlat, hb, hj1, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 0) % 4 = 0 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 3 := by
          simp only [sigmaResFlat, hb, hj2, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 3) % 4 = 3 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 2 := by
          simp only [sigmaResFlat, hb, hj3, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 2) % 4 = 2 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
    · rcases hj_cases with hj0 | hj1 | hj2 | hj3
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 3 := by
          simp only [sigmaResFlat, hb, hj0, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 3) % 4 = 3 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 2 := by
          simp only [sigmaResFlat, hb, hj1, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 2) % 4 = 2 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 1 := by
          simp only [sigmaResFlat, hb, hj2, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 1) % 4 = 1 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 0 := by
          simp only [sigmaResFlat, hb, hj3, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 0) % 4 = 0 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, ↓reduceIte]
        omega

  have h_mem_dedupNat : ∀ (xs : List ℕ) (y : ℕ), y ∈ dedupNat xs ↔ y ∈ xs := by
    intro xs
    induction xs with
    | nil =>
        intro y
        simp [dedupNat]
    | cons x tl ih =>
        intro y
        dsimp only [dedupNat]
        split_ifs with hc
        · rw [List.contains_iff_mem, ih x] at hc
          rw [ih y, List.mem_cons]
          exact ⟨fun hy => Or.inr hy, fun h => h.elim (fun heq => heq ▸ hc) id⟩
        · simp [List.mem_cons, ih y]

  have hCircM : ∀ (v : List Bool) (p : ℕ), p < 4 * M.crossings.length →
      sameCircleFlat M.crossings v p p = true ∧
      sameCircleFlat M.crossings v p (sigmaArcFlat M.crossings p) = true ∧
      sameCircleFlat M.crossings v p (sigmaResFlat v p) = true ∧
      (∀ q : ℕ, sameCircleFlat M.crossings v p q = true →
        q < 4 * M.crossings.length ∧ sameCircleFlat M.crossings v q p = true) ∧
      (∀ q r : ℕ, sameCircleFlat M.crossings v p q = true →
        sameCircleFlat M.crossings v q r = true →
        sameCircleFlat M.crossings v p r = true) ∧
      (∀ P : ℕ → Prop, P p →
        (∀ x < 4 * M.crossings.length, P x →
          P (sigmaArcFlat M.crossings x) ∧ P (sigmaResFlat v x)) →
        ∀ q : ℕ, sameCircleFlat M.crossings v p q = true → P q) := by
    set D := M.crossings
    set n := D.length
    intro v
    let F : Finset ℕ → Finset ℕ :=
      fun A => A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat v)
    have h_step_toFinset : ∀ L : List ℕ, (leeStepPortFlat D v L).toFinset = F L.toFinset := by
      intro L
      ext y
      simp [F, leeStepPortFlat, h_mem_dedupNat, List.mem_append, List.mem_map,
        Finset.mem_union, Finset.mem_image]
    have h_iter_toFinset : ∀ (k x : ℕ),
        (((leeStepPortFlat D v)^[k]) [x]).toFinset = (F^[k]) {x} := by
      intro k x
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h_step_toFinset, ih]
    have h_same_iff : ∀ (x y : ℕ), sameCircleFlat D v x y = true ↔ y ∈ (F^[4 * n]) {x} := by
      intro x y
      unfold sameCircleFlat circleOfFlat
      rw [List.contains_iff_mem, ← List.mem_toFinset, h_iter_toFinset]
    have h_sub_F : ∀ A : Finset ℕ, A ⊆ F A := by
      intro A y hy
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have h_mono_F : ∀ {A B : Finset ℕ}, A ⊆ B → F A ⊆ F B := by
      intro A B hAB y hy
      simp only [F, Finset.mem_union, Finset.mem_image] at hy ⊢
      rcases hy with (hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · exact Or.inl (Or.inl (hAB hy))
      · exact Or.inl (Or.inr ⟨x, hAB hx, rfl⟩)
      · exact Or.inr ⟨x, hAB hx, rfl⟩
    have h_iter_props : ∀ (x : ℕ), x < 4 * n → ∀ k : ℕ,
        x ∈ (F^[k]) {x} ∧
        (F^[k]) {x} ⊆ Finset.range (4 * n) ∧
        (∀ P : ℕ → Prop, P x →
          (∀ z < 4 * n, P z → P (sigmaArcFlat D z) ∧ P (sigmaResFlat v z)) →
          ∀ q ∈ (F^[k]) {x}, P q) ∧
        (∀ A : Finset ℕ, x ∈ A → F A ⊆ A → (F^[k]) {x} ⊆ A) := by
      intro x hx k
      induction k with
      | zero =>
          refine ⟨by simp, ?_, ?_, ?_⟩
          · intro q hq
            simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hq
            subst hq
            exact Finset.mem_range.mpr hx
          · intro P hPx _ q hq
            simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hq
            exact hq ▸ hPx
          · intro A hxA _ q hq
            simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hq
            exact hq ▸ hxA
      | succ k ih =>
          rcases ih with ⟨hx_mem, hsub_rng, hind, hleast⟩
          rw [Function.iterate_succ_apply']
          refine ⟨h_sub_F _ hx_mem, ?_, ?_, ?_⟩
          · intro q hq
            simp only [F, Finset.mem_union, Finset.mem_image] at hq
            rcases hq with (hq | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
            · exact hsub_rng hq
            · exact Finset.mem_range.mpr (hArcM z (Finset.mem_range.mp (hsub_rng hz))).1
            · exact Finset.mem_range.mpr (h_sigmaRes n v z (Finset.mem_range.mp (hsub_rng hz))).1
          · intro P hPx hPstep q hq
            simp only [F, Finset.mem_union, Finset.mem_image] at hq
            rcases hq with (hq | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
            · exact hind P hPx hPstep q hq
            · exact (hPstep z (Finset.mem_range.mp (hsub_rng hz)) (hind P hPx hPstep z hz)).1
            · exact (hPstep z (Finset.mem_range.mp (hsub_rng hz)) (hind P hPx hPstep z hz)).2
          · intro A hxA hFA
            exact (h_mono_F (hleast A hxA hFA)).trans hFA
    have h_stab : ∀ x < 4 * n, F ((F^[4 * n]) {x}) = (F^[4 * n]) {x} := by
      intro x hx
      by_contra hne
      have h_step_ne : ∀ j ≤ 4 * n, (F^[j + 1]) {x} ≠ (F^[j]) {x} := by
        intro j hj heq
        have hF_eq : F ((F^[j]) {x}) = (F^[j]) {x} := by
          rw [← Function.iterate_succ_apply' F j {x}, heq]
        have h_const : ∀ d : ℕ, (F^[j + d]) {x} = (F^[j]) {x} := by
          intro d
          induction d with
          | zero => rfl
          | succ d ihd =>
              have h_add : j + (d + 1) = (j + d) + 1 := by omega
              rw [h_add, Function.iterate_succ_apply', ihd, hF_eq]
        have h_at_4n : (F^[4 * n]) {x} = (F^[j]) {x} := by
          have hd := h_const (4 * n - j)
          rwa [Nat.add_sub_of_le hj] at hd
        apply hne
        rw [h_at_4n, hF_eq]
      have h_card_lb : ∀ j ≤ 4 * n, j + 1 ≤ ((F^[j]) {x}).card := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ihj =>
            have hj_le : j ≤ 4 * n := by omega
            have hssub : (F^[j]) {x} ⊂ (F^[j + 1]) {x} := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, (h_step_ne j hj_le).symm⟩
              rw [Function.iterate_succ_apply']
              exact h_sub_F _
            have hlt := Finset.card_lt_card hssub
            have hprev := ihj hj_le
            omega
      have h_lb := h_card_lb (4 * n) (le_refl _)
      have h_ub : ((F^[4 * n]) {x}).card ≤ 4 * n := by
        have h := Finset.card_le_card (h_iter_props x hx (4 * n)).2.1
        rwa [Finset.card_range] at h
      omega
    intro p hp
    have ⟨hp_mem, hp_rng, hp_ind, hp_least⟩ := h_iter_props p hp (4 * n)
    have hp_stab := h_stab p hp
    refine ⟨(h_same_iff p p).mpr hp_mem, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h_same_iff, ← hp_stab]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩))
    · rw [h_same_iff, ← hp_stab]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩)
    · intro q hq_same
      have hq_mem : q ∈ (F^[4 * n]) {p} := (h_same_iff p q).mp hq_same
      have hq_lt : q < 4 * n := Finset.mem_range.mp (hp_rng hq_mem)
      refine ⟨hq_lt, (h_same_iff q p).mpr ?_⟩
      by_contra hp_not_in_q
      let B : Finset ℕ := Finset.range (4 * n) \ (F^[4 * n]) {q}
      have hq_stab := h_stab q hq_lt
      have hFB : F B ⊆ B := by
        intro y hy
        simp only [F, Finset.mem_union, Finset.mem_image] at hy
        rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
        · exact hy
        · simp only [B, Finset.mem_sdiff, Finset.mem_range] at hz ⊢
          have ⟨hz_arc_lt, hz_arc_inv⟩ := hArcM z hz.1
          refine ⟨hz_arc_lt, fun hy_in_q => hz.2 ?_⟩
          rw [← hz_arc_inv, ← hq_stab]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨sigmaArcFlat D z, hy_in_q, rfl⟩))
        · simp only [B, Finset.mem_sdiff, Finset.mem_range] at hz ⊢
          have ⟨hz_res_lt, hz_res_inv⟩ := h_sigmaRes n v z hz.1
          refine ⟨hz_res_lt, fun hy_in_q => hz.2 ?_⟩
          rw [← hz_res_inv, ← hq_stab]
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨sigmaResFlat v z, hy_in_q, rfl⟩)
      have hpB : p ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp, hp_not_in_q⟩
      have hqB : q ∈ B := hp_least B hpB hFB hq_mem
      exact (Finset.mem_sdiff.mp hqB).2 (h_iter_props q hq_lt (4 * n)).1
    · intro q r hqp hqr
      have hq_mem : q ∈ (F^[4 * n]) {p} := (h_same_iff p q).mp hqp
      have hq_lt : q < 4 * n := Finset.mem_range.mp (hp_rng hq_mem)
      have hr_mem : r ∈ (F^[4 * n]) {q} := (h_same_iff q r).mp hqr
      have hsub : (F^[4 * n]) {q} ⊆ (F^[4 * n]) {p} :=
        (h_iter_props q hq_lt (4 * n)).2.2.2 ((F^[4 * n]) {p}) hq_mem (le_of_eq hp_stab)
      exact (h_same_iff p r).mpr (hsub hr_mem)
    · intro P hPp hPstep q hqp
      exact hp_ind P hPp hPstep q ((h_same_iff p q).mp hqp)

  have h_reps_spec : ∀ v : List Bool,
      (circleRepsFlat M.crossings v).Nodup ∧
      (∀ r ∈ circleRepsFlat M.crossings v, r < 4 * M.crossings.length) ∧
      (∀ p < 4 * M.crossings.length,
        ∃ r ∈ circleRepsFlat M.crossings v, sameCircleFlat M.crossings v r p = true) ∧
      (∀ r₁ ∈ circleRepsFlat M.crossings v, ∀ r₂ ∈ circleRepsFlat M.crossings v,
        r₁ ≠ r₂ → sameCircleFlat M.crossings v r₁ r₂ = false) := by
    set D := M.crossings
    set n := D.length
    have h_same_fun_eq : ∀ (v : List Bool) (p x : ℕ),
        p < 4 * n → x < 4 * n → sameCircleFlat D v p x = true →
        (fun q => sameCircleFlat D v x q) = (fun q => sameCircleFlat D v p q) := by
      intro v p x hp hx hpx
      funext q
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hxq
        exact ((hCircM v p hp).2.2.2.2.1 x q hpx hxq)
      · intro hpq
        have hxp : sameCircleFlat D v x p = true := ((hCircM v p hp).2.2.2.1 x hpx).2
        exact ((hCircM v x hx).2.2.2.2.1 p q hxp hpq)
    intro v
    let ports := List.range (4 * n)
    have h_lt : ∀ r ∈ circleRepsFlat D v, r < 4 * n := by
      intro r hr
      unfold circleRepsFlat at hr
      exact List.mem_range.mp (List.mem_filter.mp hr).1
    refine ⟨List.Nodup.filter _ List.nodup_range, h_lt, ?_, ?_⟩
    · intro p hp
      have hrefl : sameCircleFlat D v p p = true := (hCircM v p hp).1
      have hnot_none : ports.find? (fun q => sameCircleFlat D v p q) ≠ none := by
        intro hnone
        exact (List.find?_eq_none.mp hnone) p (List.mem_range.mpr hp) hrefl
      cases hfind : ports.find? (fun q => sameCircleFlat D v p q) with
      | none => exact False.elim (hnot_none hfind)
      | some r =>
          have hr_lt : r < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hpr : sameCircleFlat D v p r = true := List.find?_some hfind
          have hrp : sameCircleFlat D v r p = true := ((hCircM v p hp).2.2.2.1 r hpr).2
          have hr_mem : r ∈ circleRepsFlat D v := by
            unfold circleRepsFlat
            rw [List.mem_filter]
            refine ⟨List.mem_range.mpr hr_lt, ?_⟩
            rw [beq_iff_eq, h_same_fun_eq v p r hp hr_lt hpr]
            exact hfind
          exact ⟨r, hr_mem, hrp⟩
    · intro r₁ hr₁ r₂ hr₂ hne
      cases h12 : sameCircleFlat D v r₁ r₂
      · rfl
      · exfalso
        apply hne
        unfold circleRepsFlat at hr₁ hr₂
        rw [List.mem_filter, List.mem_range, beq_iff_eq] at hr₁ hr₂
        have hfeq := h_same_fun_eq v r₁ r₂ hr₁.1 hr₂.1 h12
        have hsome : some r₂ = some r₁ := by
          rw [← hr₂.2, ← hr₁.2, hfeq]
        exact (Option.some.inj hsome).symm

  have hPortConst : ∀ (N : CheckerboardLink),
      IsValidCheckerboardLink N →
      (∀ p < 4 * N.crossings.length,
        sigmaArcFlat N.crossings p < 4 * N.crossings.length ∧
        sigmaArcFlat N.crossings (sigmaArcFlat N.crossings p) = p) →
      ∀ o : List Bool × List Bool, IsValidLinkOri N o →
        ∀ p < 4 * N.crossings.length,
          portRightCol N o (sigmaArcFlat N.crossings p) = portRightCol N o p ∧
          portRightCol N o (sigmaResFlat (oriRes N o) p) = portRightCol N o p := by
    intro N hN hArcN o ho p hp
    rcases hN with ⟨_, _, _, _, _, hCB1, hCB2, _, _, _, _, _⟩
    rcases ho with ⟨_, _, ho_arc, ho_opp⟩
    set D := N.crossings
    set n := D.length
    let cb := fun (q : ℕ) => N.cornerColor.getD q false
    have h_cb_pred : ∀ q < 4 * n, cb (4 * (q / 4) + (q % 4 + 3) % 4) = !cb q := by
      intro q hq
      have hr : q / 4 < n := by omega
      have hj3 : (q % 4 + 3) % 4 < 4 := by omega
      have hmod : ((q % 4 + 3) % 4 + 1) % 4 = q % 4 := by omega
      have hq_eq : 4 * (q / 4) + q % 4 = q := by omega
      have hstep := hCB1 (q / 4) hr ((q % 4 + 3) % 4) hj3
      rw [hmod, hq_eq] at hstep
      exact h_bool_neg_symm (cb q) _ hstep
    have h_prc_eq : ∀ q < 4 * n, portRightCol N o q = (o.1.getD q false == cb q) := by
      intro q hq
      unfold portRightCol
      change (if o.1.getD q false then cb q else cb (4 * (q / 4) + (q % 4 + 3) % 4)) = _
      rw [h_cb_pred q hq]
      cases o.1.getD q false <;> cases cb q <;> rfl
    refine ⟨?_, ?_⟩
    · have hq_lt : sigmaArcFlat D p < 4 * n := (hArcN p hp).1
      rw [h_prc_eq (sigmaArcFlat D p) hq_lt, h_prc_eq p hp]
      have hcb_arc : cb (sigmaArcFlat D p) = !cb p := by
        have hr : p / 4 < n := by omega
        have hj : p % 4 < 4 := by omega
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        have h2 := hCB2 (p / 4) hr (p % 4) hj
        rw [hp_eq] at h2
        exact h2.trans (h_cb_pred p hp)
      rw [ho_arc p hp, hcb_arc, h_beq_neg_both]
    · let v_o := oriRes N o
      have hq_lt : sigmaResFlat v_o p < 4 * n := (h_sigmaRes n v_o p hp).1
      rw [h_prc_eq (sigmaResFlat v_o p) hq_lt, h_prc_eq p hp]
      let r := p / 4
      have hr : r < n := by omega
      have hj_cases : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      have hvo_r : v_o.getD r false = (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) :=
        h_getD_map_range n _ r false hr
      have ho2 : o.1.getD (4 * r + 2) false = !o.1.getD (4 * r) false := by
        simpa using ho_opp r hr 0 (by omega)
      have ho3 : o.1.getD (4 * r + 3) false = !o.1.getD (4 * r + 1) false := by
        simpa using ho_opp r hr 1 (by omega)
      have hc1 : cb (4 * r + 1) = !cb (4 * r) := by
        simpa [cb] using hCB1 r hr 0 (by omega)
      have hc2 : cb (4 * r + 2) = !cb (4 * r + 1) := by
        simpa [cb] using hCB1 r hr 1 (by omega)
      have hc3 : cb (4 * r + 3) = !cb (4 * r + 2) := by
        simpa [cb] using hCB1 r hr 2 (by omega)
      have h_4r0 : 4 * r + 0 = 4 * r := by omega
      rcases hj_cases with hj0 | hj1 | hj2 | hj3
      · have hres : sigmaResFlat v_o p =
            if (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) then 4 * r + 3 else 4 * r + 1 := by
          unfold sigmaResFlat
          change (4 * r + _) = _
          rw [hvo_r, hj0]
          cases (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) <;> rfl
        have hp0 : p = 4 * r := by omega
        rw [hres, hp0]
        split_ifs with hbeq
        · rw [ho3, hc3, hc2, hc1]
          revert hbeq
          generalize o.1.getD (4 * r) false = b0
          generalize o.1.getD (4 * r + 1) false = b1
          generalize cb (4 * r) = c0
          cases b0 <;> cases b1 <;> cases c0 <;> decide
        · rw [hc1]
          revert hbeq
          generalize o.1.getD (4 * r) false = b0
          generalize o.1.getD (4 * r + 1) false = b1
          generalize cb (4 * r) = c0
          cases b0 <;> cases b1 <;> cases c0 <;> decide
      · have hres : sigmaResFlat v_o p =
            if (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) then 4 * r + 2 else 4 * r := by
          unfold sigmaResFlat
          change (4 * r + _) = _
          rw [hvo_r, hj1]
          cases (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false)
          · exact h_4r0
          · rfl
        have hp1 : p = 4 * r + 1 := by omega
        rw [hres, hp1]
        split_ifs with hbeq
        · rw [ho2, hc2, hc1]
          revert hbeq
          generalize o.1.getD (4 * r) false = b0
          generalize o.1.getD (4 * r + 1) false = b1
          generalize cb (4 * r) = c0
          cases b0 <;> cases b1 <;> cases c0 <;> decide
        · rw [hc1]
          revert hbeq
          generalize o.1.getD (4 * r) false = b0
          generalize o.1.getD (4 * r + 1) false = b1
          generalize cb (4 * r) = c0
          cases b0 <;> cases b1 <;> cases c0 <;> decide
      · have hres : sigmaResFlat v_o p =
            if (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) then 4 * r + 1 else 4 * r + 3 := by
          unfold sigmaResFlat
          change (4 * r + _) = _
          rw [hvo_r, hj2]
          cases (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) <;> rfl
        have hp2 : p = 4 * r + 2 := by omega
        rw [hres, hp2]
        split_ifs with hbeq
        · rw [ho2, hc2, hc1]
          revert hbeq
          generalize o.1.getD (4 * r) false = b0
          generalize o.1.getD (4 * r + 1) false = b1
          generalize cb (4 * r) = c0
          cases b0 <;> cases b1 <;> cases c0 <;> decide
        · rw [ho3, ho2, hc3, hc2, hc1]
          revert hbeq
          generalize o.1.getD (4 * r) false = b0
          generalize o.1.getD (4 * r + 1) false = b1
          generalize cb (4 * r) = c0
          cases b0 <;> cases b1 <;> cases c0 <;> decide
      · have hres : sigmaResFlat v_o p =
            if (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) then 4 * r else 4 * r + 2 := by
          unfold sigmaResFlat
          change (4 * r + _) = _
          rw [hvo_r, hj3]
          cases (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false)
          · rfl
          · exact h_4r0
        have hp3 : p = 4 * r + 3 := by omega
        rw [hres, hp3]
        split_ifs with hbeq
        · rw [ho3, hc3, hc2, hc1]
          revert hbeq
          generalize o.1.getD (4 * r) false = b0
          generalize o.1.getD (4 * r + 1) false = b1
          generalize cb (4 * r) = c0
          cases b0 <;> cases b1 <;> cases c0 <;> decide
        · rw [ho3, ho2, hc3, hc2, hc1]
          revert hbeq
          generalize o.1.getD (4 * r) false = b0
          generalize o.1.getD (4 * r + 1) false = b1
          generalize cb (4 * r) = c0
          cases b0 <;> cases b1 <;> cases c0 <;> decide

  have hPermValidM : ∀ (rootPos : Bool) (σ : List Bool),
      IsValidLinkOri M (permissibleOri M rootPos σ) := by
    rcases hM with ⟨hM_wf_or, _, _, _, _, _, _, hPSC_arc, hPSC_opp, _, _, _⟩
    set D := M.crossings
    set n := D.length
    intro rootPos σ
    let signs := rootPos :: σ
    let o := permissibleOri M rootPos σ
    have ho_getD : ∀ p < 4 * n,
        o.1.getD p false = (refPortIn D p == signs.getD (M.portSurfComp.getD p 0) false) :=
      fun p hp => h_getD_map_range (4 * n) _ p false hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [o, permissibleOri]
      rw [List.length_map, List.length_range]
    · dsimp only [o, permissibleOri]
      rw [List.length_map, List.length_range]
    · intro p hp
      have hp' : p < 4 * n := hp
      have hRefFlip : refPortIn D (sigmaArcFlat D p) = !refPortIn D p := by
        rcases hM_wf_or with ⟨hn0, _⟩ | ⟨_, hflip⟩
        · omega
        · exact hflip p hp'
      have hq_lt : sigmaArcFlat D p < 4 * n := (hArcM p hp').1
      rw [ho_getD (sigmaArcFlat D p) hq_lt, ho_getD p hp',
        hRefFlip, hPSC_arc p hp', h_beq_neg_left]
    · intro r hr j hj
      have hr' : r < n := hr
      have hp1_lt : 4 * r + j < 4 * n := by omega
      have hp2_lt : 4 * r + (j + 2) % 4 < 4 * n := by omega
      rw [ho_getD (4 * r + (j + 2) % 4) hp2_lt, ho_getD (4 * r + j) hp1_lt,
        hPSC_opp r hr' j hj]
      have href_opp : refPortIn D (4 * r + (j + 2) % 4) = !refPortIn D (4 * r + j) := by
        have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        unfold refPortIn
        rcases hj_cases with rfl | rfl | rfl | rfl
        · have hm1 : (4 * r + 2) % 4 = 2 := by omega
          have hm2 : (4 * r + 0) % 4 = 0 := by omega
          simp only [Nat.reduceAdd, Nat.reduceMod, hm1, hm2]; rfl
        · have hd1 : (4 * r + 3) / 4 = r := by omega
          have hm1 : (4 * r + 3) % 4 = 3 := by omega
          have hd2 : (4 * r + 1) / 4 = r := by omega
          have hm2 : (4 * r + 1) % 4 = 1 := by omega
          simp only [Nat.reduceAdd, Nat.reduceMod, hd1, hm1, hd2, hm2, Bool.not_not]
        · have hm1 : (4 * r + 0) % 4 = 0 := by omega
          have hm2 : (4 * r + 2) % 4 = 2 := by omega
          simp only [Nat.reduceAdd, Nat.reduceMod, hm1, hm2]; rfl
        · have hd1 : (4 * r + 1) / 4 = r := by omega
          have hm1 : (4 * r + 1) % 4 = 1 := by omega
          have hd2 : (4 * r + 3) / 4 = r := by omega
          have hm2 : (4 * r + 3) % 4 = 3 := by omega
          simp only [Nat.reduceAdd, Nat.reduceMod, hd1, hm1, hd2, hm2]
      rw [href_opp, h_beq_neg_left]

  
  have list_sum_zero_of_all_zero : ∀ {α : Type} (xs : List α) (f : α → ℚ),
      (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
    intro α xs f hzero
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
        exact ih (fun x hx => hzero x (by simp [hx]))

  have list_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro α c xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]

  have list_sum_mul_right : ∀ {α : Type} (xs : List α) (f : α → ℚ) (c : ℚ),
      (xs.map (fun x => f x * c)).sum = (xs.map f).sum * c := by
    intro α xs f c
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [add_mul, ih]

  have sum_flatMap : ∀ {α β : Type} (xs : List α) (ys : α → List β) (F : β → ℚ),
      ((xs.flatMap ys).map F).sum = (xs.map (fun x => ((ys x).map F).sum)).sum := by
    intro α β xs ys F
    induction xs with
    | nil => rfl
    | cons x tl ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, ih]

  have list_map_prod_mul : ∀ {α : Type} (xs : List α) (A B : α → ℚ),
      (xs.map A).prod * (xs.map B).prod = (xs.map (fun x => A x * B x)).prod := by
    intro α xs A B
    induction xs with
    | nil => simp
    | cons x tl ih =>
        simp only [List.map_cons, List.prod_cons, ← ih]
        ring

  have chi_orth : ∀ b₁ b₂ : Bool, b₁ ≠ b₂ →
      ((if (!b₁) && false then (-1 : ℚ) else 1) * (if (!b₂) && false then (-1 : ℚ) else 1)) +
      ((if (!b₁) && true then (-1 : ℚ) else 1) * (if (!b₂) && true then (-1 : ℚ) else 1)) = 0 := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact False.elim (hne rfl)
    · norm_num
    · norm_num
    · exact False.elim (hne rfl)

  have allBoolLists_sum_prod : ∀ (k : ℕ) (ψ : ℕ → Bool → ℚ),
      (((allBoolLists k).map (fun bs =>
        ((List.range k).map (fun u => ψ u (bs.getD u false))).prod)).sum) =
      ((List.range k).map (fun u => ψ u false + ψ u true)).prod := by
    intro k
    induction k with
    | zero =>
        intro ψ
        simp [allBoolLists]
    | succ k ih =>
        intro ψ
        have h_cons_prod : ∀ (s : Bool) (bs : List Bool),
            ((List.range (k + 1)).map (fun u => ψ u ((s :: bs).getD u false))).prod =
              ψ 0 s * ((List.range k).map (fun u => ψ (u + 1) (bs.getD u false))).prod := by
          intro s bs
          rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
          rfl
        unfold allBoolLists
        rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h_false : (allBoolLists k).map
            ((fun bs => ((List.range (k + 1)).map (fun u => ψ u (bs.getD u false))).prod) ∘
              (fun bs => false :: bs)) =
            (allBoolLists k).map (fun bs =>
              ψ 0 false * ((List.range k).map (fun u => ψ (u + 1) (bs.getD u false))).prod) := by
          apply List.map_congr_left
          intro bs _
          exact h_cons_prod false bs
        have h_true : (allBoolLists k).map
            ((fun bs => ((List.range (k + 1)).map (fun u => ψ u (bs.getD u false))).prod) ∘
              (fun bs => true :: bs)) =
            (allBoolLists k).map (fun bs =>
              ψ 0 true * ((List.range k).map (fun u => ψ (u + 1) (bs.getD u false))).prod) := by
          apply List.map_congr_left
          intro bs _
          exact h_cons_prod true bs
        rw [h_false, h_true, list_sum_mul, list_sum_mul, ih (fun u b => ψ (u + 1) b), ← add_mul]
        rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
        rfl

  have circleLabelings_sum_prod : ∀ (v : List Bool) (rs : List ℕ) (φ : ℕ → Bool → ℚ),
      rs.Nodup →
      (∀ r ∈ rs, r < 4 * M.crossings.length) →
      (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ → sameCircleFlat M.crossings v r₁ r₂ = false) →
      let n := M.crossings.length
      let fl := rs.foldr
        (fun rep acc =>
          let c := circleOfFlat M.crossings v rep
          acc.map (fun f => setCircleLabelFlat n c false f) ++
          acc.map (fun f => setCircleLabelFlat n c true f))
        [List.replicate (4 * n) false]
      ((fl.map (fun fp => (rs.map (fun p => φ p (fp.getD p false))).prod)).sum) =
        (rs.map (fun p => φ p false + φ p true)).prod := by
    set D := M.crossings
    set n := D.length
    intro v rs φ hrs_nd hrs_lt hrs_disj
    let stepFn := fun (rep : ℕ) (acc : List (List Bool)) =>
      let c := circleOfFlat D v rep
      acc.map (fun f => setCircleLabelFlat n c false f) ++
      acc.map (fun f => setCircleLabelFlat n c true f)
    change (((rs.foldr stepFn [List.replicate (4 * n) false]).map
      (fun fp => (rs.map (fun p => φ p (fp.getD p false))).prod)).sum) = _
    induction rs with
    | nil =>
        simp
    | cons rep tl ih =>
        rw [List.nodup_cons] at hrs_nd
        rcases hrs_nd with ⟨hrep_not_mem, htl_nd⟩
        have hrep_lt : rep < 4 * n := hrs_lt rep (by simp)
        have hrep_refl : sameCircleFlat D v rep rep = true := (hCircM v rep hrep_lt).1
        have htl_lt : ∀ r ∈ tl, r < 4 * n := fun r hr => hrs_lt r (by simp [hr])
        have htl_disj : ∀ r₁ ∈ tl, ∀ r₂ ∈ tl, r₁ ≠ r₂ → sameCircleFlat D v r₁ r₂ = false :=
          fun r₁ hr₁ r₂ hr₂ => hrs_disj r₁ (by simp [hr₁]) r₂ (by simp [hr₂])
        let fl_tl := tl.foldr stepFn [List.replicate (4 * n) false]
        let c := circleOfFlat D v rep
        have hc_eq : ∀ q, c.contains q = sameCircleFlat D v rep q := fun _ => rfl
        have h_eval_cons : ∀ (b : Bool) (f : List Bool),
            ((rep :: tl).map (fun p => φ p ((setCircleLabelFlat n c b f).getD p false))).prod =
              φ rep b * (tl.map (fun p => φ p (f.getD p false))).prod := by
          intro b f
          simp only [List.map_cons, List.prod_cons]
          congr 1
          · rw [h_setCircle_getD n c b f rep hrep_lt, hc_eq rep, hrep_refl]
            simp only [↓reduceIte]
          · congr 1
            apply List.map_congr_left
            intro p hp
            have hp_lt : p < 4 * n := htl_lt p hp
            have hrep_ne : rep ≠ p := fun h => hrep_not_mem (h ▸ hp)
            have hcp_f : sameCircleFlat D v rep p = false :=
              hrs_disj rep (by simp) p (by simp [hp]) hrep_ne
            rw [h_setCircle_getD n c b f p hp_lt, hc_eq p, hcp_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
        change (((stepFn rep fl_tl).map
          (fun fp => ((rep :: tl).map (fun p => φ p (fp.getD p false))).prod)).sum) = _
        dsimp only [stepFn]
        rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h_false : fl_tl.map
            ((fun fp => ((rep :: tl).map (fun p => φ p (fp.getD p false))).prod) ∘
              (fun f => setCircleLabelFlat n c false f)) =
            fl_tl.map (fun f => φ rep false * (tl.map (fun p => φ p (f.getD p false))).prod) := by
          apply List.map_congr_left
          intro f _
          exact h_eval_cons false f
        have h_true : fl_tl.map
            ((fun fp => ((rep :: tl).map (fun p => φ p (fp.getD p false))).prod) ∘
              (fun f => setCircleLabelFlat n c true f)) =
            fl_tl.map (fun f => φ rep true * (tl.map (fun p => φ p (f.getD p false))).prod) := by
          apply List.map_congr_left
          intro f _
          exact h_eval_cons true f
        rw [h_false, h_true, list_sum_mul, list_sum_mul, ih htl_nd htl_lt htl_disj, ← add_mul]
        simp only [List.map_cons, List.prod_cons]

  have hz_M_col : ∀ (rootPos : Bool) (σ : List Bool),
      ExtColorSupported M extM
        (portRightCol M (permissibleOri M rootPos σ))
        (freeRightCol M (permissibleOri M rootPos σ))
        (canonicalCocycle M (permissibleOri M rootPos σ)) := by
    intro rootPos σ
    let o₁ := permissibleOri M rootPos σ
    have ho₁ : IsValidLinkOri M o₁ := hPermValidM rootPos σ
    have hprc_const := hPortConst M hM hArcM o₁ ho₁
    intro v cPort cFree hcPort hDis
    unfold innerLinkLee
    by_cases hv_eq : v = oriRes M o₁
    · subst hv_eq
      set D := M.crossings
      set n := D.length
      let v₀ := oriRes M o₁
      let φ_P : ℕ → Bool → ℚ := fun p b =>
        (if (!cPort p) && b then (-1 : ℚ) else 1) *
        (if (!portRightCol M o₁ p) && b then (-1 : ℚ) else 1)
      let φ_F : ℕ → Bool → ℚ := fun u b =>
        (if (!cFree u) && b then (-1 : ℚ) else 1) *
        (if (!freeRightCol M o₁ u) && b then (-1 : ℚ) else 1)
      let P_val : List Bool → ℚ := fun fp =>
        ((circleRepsFlat D v₀).map (fun p => φ_P p (fp.getD p false))).prod
      let F_val : List Bool → ℚ := fun ff =>
        ((List.range M.numFree).map (fun u => φ_F u (ff.getD u false))).prod
      let S_port : ℚ := ((allCircleLabelingsFlat D v₀).map P_val).sum
      let S_free : ℚ := ((allBoolLists M.numFree).map F_val).sum
      unfold allValidLinkLeeGens
      rw [sum_flatMap]
      unfold allValidLeeGens
      rw [sum_flatMap]
      apply list_sum_zero_of_all_zero
      intro v' hv'_mem
      rw [List.map_map]
      by_cases hv'_eq : v' = v₀
      · subst hv'_eq
        have h_fp_map : (allCircleLabelingsFlat D v₀).map
            ((fun g₀ : LeeGen => (((allBoolLists M.numFree).map (fun ff => (g₀.1, g₀.2, ff))).map
              (fun g => leeStateVec M v₀ cPort cFree g * canonicalCocycle M o₁ g)).sum) ∘
              (fun fp => (v₀, fp))) =
            (allCircleLabelingsFlat D v₀).map (fun fp => P_val fp * S_free) := by
          apply List.map_congr_left
          intro fp hfp_mem
          dsimp only [Function.comp_apply]
          rw [List.map_map]
          have h_ff_map : (allBoolLists M.numFree).map
              ((fun g => leeStateVec M v₀ cPort cFree g * canonicalCocycle M o₁ g) ∘
                (fun ff => (v₀, fp, ff))) =
              (allBoolLists M.numFree).map (fun ff => P_val fp * F_val ff) := by
            apply List.map_congr_left
            intro ff hff_mem
            dsimp only [Function.comp_apply]
            have hg₀_mem : (v₀, fp) ∈ allValidLeeGens D :=
              List.mem_flatMap.mpr ⟨v₀, hv'_mem, List.mem_map.mpr ⟨fp, hfp_mem, rfl⟩⟩
            have hg_mem : (v₀, fp, ff) ∈ allValidLinkLeeGens M :=
              List.mem_flatMap.mpr ⟨(v₀, fp), hg₀_mem, List.mem_map.mpr ⟨ff, hff_mem, rfl⟩⟩
            have hg_cont : (allValidLinkLeeGens M).contains (v₀, fp, ff) = true :=
              List.contains_iff_mem.mpr hg_mem
            have hbeq_v₀ : (v₀ == v₀) = true := beq_self_eq_true v₀
            unfold leeStateVec canonicalCocycle
            change (if (allValidLinkLeeGens M).contains (v₀, fp, ff) && (v₀ == v₀) then _ else 0) *
                (if (allValidLinkLeeGens M).contains (v₀, fp, ff) && (v₀ == v₀) then _ else 0) = _
            rw [hg_cont, hbeq_v₀]
            simp only [Bool.and_self, ↓reduceIte]
            rw [mul_mul_mul_comm, list_map_prod_mul, list_map_prod_mul]
          rw [h_ff_map, list_sum_mul]
        rw [h_fp_map, list_sum_mul_right]
        change S_port * S_free = 0
        rcases hDis with ⟨p_star, hp_mem, hp_ne⟩ | ⟨u₀, hu₀_lt, hu₀_ne⟩
        · have hp_lt : p_star < 4 * n := hExtBdM p_star hp_mem
          obtain ⟨hrs_nd, hrs_lt, hrs_cov, hrs_disj⟩ := h_reps_spec v₀
          obtain ⟨p₀, hp₀_rep, hp₀_star⟩ := hrs_cov p_star hp_lt
          have hp₀_lt : p₀ < 4 * n := hrs_lt p₀ hp₀_rep
          have hcPort_eq : cPort p_star = cPort p₀ := by
            apply (hCircM v₀ p₀ hp₀_lt).2.2.2.2.2 (fun z => cPort z = cPort p₀) rfl
            · intro z hz hcz
              exact ⟨(hcPort z hz).1.trans hcz, (hcPort z hz).2.trans hcz⟩
            · exact hp₀_star
          have hprc_eq : portRightCol M o₁ p_star = portRightCol M o₁ p₀ := by
            apply (hCircM v₀ p₀ hp₀_lt).2.2.2.2.2
              (fun z => portRightCol M o₁ z = portRightCol M o₁ p₀) rfl
            · intro z hz hpz
              have hstep := hprc_const z hz
              exact ⟨hstep.1.trans hpz, hstep.2.trans hpz⟩
            · exact hp₀_star
          have hp₀_ne : cPort p₀ ≠ portRightCol M o₁ p₀ := by
            intro heq
            exact hp_ne (hcPort_eq.trans (heq.trans hprc_eq.symm))
          have hS_port_eq : S_port =
              ((circleRepsFlat D v₀).map (fun p => φ_P p false + φ_P p true)).prod :=
            circleLabelings_sum_prod v₀ (circleRepsFlat D v₀) φ_P hrs_nd hrs_lt hrs_disj
          have hS_port_zero : S_port = 0 := by
            rw [hS_port_eq]
            apply List.prod_eq_zero
            rw [List.mem_map]
            exact ⟨p₀, hp₀_rep, chi_orth (cPort p₀) (portRightCol M o₁ p₀) hp₀_ne⟩
          rw [hS_port_zero, zero_mul]
        · have hS_free_eq : S_free =
              ((List.range M.numFree).map (fun u => φ_F u false + φ_F u true)).prod :=
            allBoolLists_sum_prod M.numFree φ_F
          have hS_free_zero : S_free = 0 := by
            rw [hS_free_eq]
            apply List.prod_eq_zero
            rw [List.mem_map]
            exact ⟨u₀, List.mem_range.mpr hu₀_lt,
              chi_orth (cFree u₀) (freeRightCol M o₁ u₀) hu₀_ne⟩
          rw [hS_free_zero, mul_zero]
      · apply list_sum_zero_of_all_zero
        intro fp _
        dsimp only [Function.comp_apply]
        rw [List.map_map]
        apply list_sum_zero_of_all_zero
        intro ff _
        dsimp only [Function.comp_apply]
        have hbeq_f : (v' == v₀) = false := beq_false_of_ne hv'_eq
        unfold leeStateVec
        change (if (allValidLinkLeeGens M).contains (v', fp, ff) && (v' == v₀) then _ else 0) * _ = 0
        rw [hbeq_f, Bool.and_false]
        simp
    · apply list_sum_zero_of_all_zero
      intro ⟨v', fp, ff⟩ _
      by_cases hv' : v' = v
      · subst hv'
        have hbeq_f : (v' == oriRes M o₁) = false := beq_false_of_ne hv_eq
        unfold canonicalCocycle
        change _ * (if (allValidLinkLeeGens M).contains (v', fp, ff) &&
            (v' == oriRes M o₁) then _ else 0) = 0
        rw [hbeq_f, Bool.and_false]
        simp
      · have hbeq_f : (v' == v) = false := beq_false_of_ne hv'
        unfold leeStateVec
        change (if (allValidLinkLeeGens M).contains (v', fp, ff) && (v' == v) then _ else 0) * _ = 0
        rw [hbeq_f, Bool.and_false]
        simp

  
  refine ⟨hValM'0.2.2.2.2.2.1, hSecEq, F₀, G₀, K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    exact lin_comp hFM'1_lin (lin_comp hFM'2_lin (lin_comp hPsi_lin (lin_comp hGM2_lin hGM1_lin)))
  · 
    exact lin_comp hFM1_lin (lin_comp hFM2_lin (lin_comp hPsiInv_lin (lin_comp hGM'2_lin hGM'1_lin)))
  · 
    exact lin_add_map hHM1_lin (lin_comp hFM1_lin (lin_comp hHM2_lin hGM1_lin))
  · 
    intro i z hz
    exact hFM'1_ch i _ (hFM'2_ch i _ (hPsi_ch i _ (hGM2_ch i _ (hGM1_ch i z hz))))
  · 
    intro i w hw
    exact hFM1_ch i _ (hFM2_ch i _ (hPsiInv_ch i _ (hGM'2_ch i _ (hGM'1_ch i w hw))))
  · 
    intro i z hz
    exact chain_add CM0 (i - 1) (HM1 z) (FM1 (HM2 (GM1 z)))
      (hHM1_ch i z hz)
      (hFM1_ch (i - 1) (HM2 (GM1 z)) (hHM2_ch i (GM1 z) (hGM1_ch i z hz)))
  · 
    intro z
    change CM'0.diff (FM'1 (FM'2 (Ψ (GM2 (GM1 z))))) =
      FM'1 (FM'2 (Ψ (GM2 (GM1 (CM0.diff z)))))
    rw [hFM'1_diff, hFM'2_diff, hPsi_diff, hGM2_diff, hGM1_diff]
  · 
    intro w
    change CM0.diff (FM1 (FM2 (Ψinv (GM'2 (GM'1 w))))) =
      FM1 (FM2 (Ψinv (GM'2 (GM'1 (CM'0.diff w)))))
    rw [hFM1_diff, hFM2_diff, hPsiInv_diff, hGM'2_diff, hGM'1_diff]
  · 
    intro q₀ z _ hq g' hne
    have hq1 : ∀ g₁, GM1 z g₁ ≠ 0 → q₀ ≤ CM0.qGr g₁ :=
      hGM1_q q₀ z (fun g _ hg => hq g hg)
    have hq2 : ∀ g₂, GM2 (GM1 z) g₂ ≠ 0 → q₀ ≤ CM1.qGr g₂ :=
      hGM2_q q₀ (GM1 z) (fun g₁ _ hg₁ => hq1 g₁ hg₁)
    have hq3 : ∀ g'₂, Ψ (GM2 (GM1 z)) g'₂ ≠ 0 → q₀ ≤ CM'2.qGr g'₂ :=
      hPsi_q q₀ (GM2 (GM1 z)) (fun g₂ _ hg₂ => hq2 g₂ hg₂)
    have hq4 : ∀ g'₁, FM'2 (Ψ (GM2 (GM1 z))) g'₁ ≠ 0 → q₀ ≤ CM'1.qGr g'₁ :=
      hFM'2_q q₀ (Ψ (GM2 (GM1 z))) (fun g'₂ _ hg'₂ => hq3 g'₂ hg'₂)
    exact hFM'1_q q₀ (FM'2 (Ψ (GM2 (GM1 z)))) (fun g'₁ _ hg'₁ => hq4 g'₁ hg'₁) g' hne
  · 
    intro i z hz
    let a₁ := GM1 z
    let a₂ := GM2 a₁
    let b₂ := Ψ a₂
    let b₁ := FM'2 b₂
    have h_ret1 : GM'1 (FM'1 b₁) = b₁ := by
      dsimp only [GM'1, FM'1]
      rw [hGF_M'1]
      exact inGenList_eq_of_supp (remGens CM'0 pivM'₁) b₁ (gaussF_supp CM'1 pivM'₂ b₂)
    have h_ret2 : GM'2 (FM'2 b₂) = b₂ := by
      dsimp only [GM'2, FM'2]
      rw [hGF_M'2]
      exact inGenList_eq_of_supp (remGens CM'1 pivM'₂) b₂ (hPsi_supp a₂)
    have h_ret3 : Ψinv (Ψ a₂) = a₂ := by
      rw [hPsiInv_Psi]
      exact inGenList_eq_of_supp CM2.gens a₂ (gaussG_supp CM1 pivM₂ a₁)
    have h_in1 : inGenList CM1.gens a₁ = a₁ :=
      inGenList_eq_of_supp CM1.gens a₁ (gaussG_supp CM0 pivM₁ z)
    have h_in0 : inGenList CM0.gens z = z :=
      inGenList_eq_of_supp CM0.gens z (fun g hg => (hz g hg).1)
    have h_fg2 : FM2 (GM2 a₁) = a₁ - CM1.diff (HM2 a₁) - HM2 (GM1 (CM0.diff z)) := by
      have h := hFG_M2 a₁
      rw [h_in1, hGM1_diff z] at h
      funext g
      have hg := congrFun h g
      simp only [Pi.sub_apply, Pi.add_apply] at hg ⊢
      linarith
    have h_fg1 : FM1 a₁ = z - CM0.diff (HM1 z) - HM1 (CM0.diff z) := by
      have h := hFG_M1 z
      rw [h_in0] at h
      funext g
      have hg := congrFun h g
      simp only [Pi.sub_apply, Pi.add_apply] at hg ⊢
      linarith
    change FM1 (FM2 (Ψinv (GM'2 (GM'1 (FM'1 b₁))))) = z - CM0.diff (K z) - K (CM0.diff z)
    rw [h_ret1]
    change FM1 (FM2 (Ψinv (GM'2 (FM'2 b₂)))) = z - CM0.diff (K z) - K (CM0.diff z)
    rw [h_ret2, h_ret3]
    change FM1 (FM2 (GM2 a₁)) = z - CM0.diff (K z) - K (CM0.diff z)
    rw [h_fg2,
      lin_sub (show IsLinearGenMap FM1 from hFM1_lin),
      lin_sub (show IsLinearGenMap FM1 from hFM1_lin),
      ← (show ∀ a, CM0.diff (FM1 a) = FM1 (CM1.diff a) from hFM1_diff),
      h_fg1]
    have h_dK : CM0.diff (K z) = CM0.diff (HM1 z) + CM0.diff (FM1 (HM2 (GM1 z))) :=
      lin_add hValM0.2.1 (HM1 z) (FM1 (HM2 (GM1 z)))
    rw [h_dK]
    funext g
    dsimp only [K, a₁]
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  · 
    intro rootPos σ hσ o₂ ho₂ hne
    let o₁ := permissibleOri M rootPos σ
    let o'₁ := permissibleOri M' rootPos σ
    let z_M := canonicalCocycle M o₁
    let κP := portRightCol M o₁
    let κP' := portRightCol M' o'₁
    let κF := freeRightCol M o₁
    let κF' := freeRightCol M' o'₁
    have hz_M_supp : ∀ g : LinkLeeGen, z_M g ≠ 0 → CM0.gens.contains g = true := by
      intro g hne_z
      dsimp only [z_M] at hne_z
      unfold canonicalCocycle at hne_z
      split_ifs at hne_z with hc
      · change (allValidLinkLeeGens M).contains g = true
        cases hg : (allValidLinkLeeGens M).contains g
        · rw [hg] at hc
          cases hc
        · rfl
      · exact False.elim (hne_z rfl)
    have hGM1_col : ExtColorSupported M extM κP κF (GM1 z_M) :=
      (hColStepM1 κP κF).2.1 z_M hz_M_supp (hz_M_col rootPos σ)
    have hGM2_col : ExtColorSupported M extM κP κF (GM2 (GM1 z_M)) :=
      (hColStepM2 κP κF).2.1 (GM1 z_M) (gaussG_supp CM0 pivM₁ z_M) hGM1_col
    have hPsi_col : ExtColorSupported M' extM' κP' κF (Ψ (GM2 (GM1 z_M))) :=
      hPsiColor κP κP' κF (GM2 (GM1 z_M))
        (gaussG_supp CM1 pivM₂ (GM1 z_M))
        (hOriMatch rootPos σ hσ).1
        hGM2_col
    have hFM'2_col : ExtColorSupported M' extM' κP' κF (FM'2 (Ψ (GM2 (GM1 z_M)))) :=
      (hColStepM'2 κP' κF).1 (Ψ (GM2 (GM1 z_M))) (hPsi_supp (GM2 (GM1 z_M))) hPsi_col
    have hF0_col : ExtColorSupported M' extM' κP' κF (F₀ z_M) :=
      (hColStepM'1 κP' κF).1 (FM'2 (Ψ (GM2 (GM1 z_M))))
        (gaussF_supp CM'1 pivM'₂ (Ψ (GM2 (GM1 z_M)))) hFM'2_col
    have hDis' : (∃ p' ∈ extM', portRightCol M' o₂ p' ≠ κP' p') ∨
        (∃ u < M'.numFree, freeRightCol M' o₂ u ≠ κF u) := by
      rcases hOriSep rootPos σ hσ o₂ ho₂ hne with ⟨p', hp', hne_p'⟩ | ⟨u, hu', hne_u⟩
      · exact Or.inl ⟨p', hp', hne_p'⟩
      · have hu : u < M.numFree := hFreeEq.symm ▸ hu'
        have hmatch_u : κF' u = κF u := (hOriMatch rootPos σ hσ).2 u hu
        refine Or.inr ⟨u, hu', ?_⟩
        rw [← hmatch_u]
        exact hne_u
    exact hF0_col (oriRes M' o₂) (portRightCol M' o₂) (freeRightCol M' o₂)
      (hPortConst M' hM' hArcM' o₂ ho₂) hDis'


theorem r3_boundary_arc_and_ori_props (base L_lhs L_rhs : CheckerboardLink)
    (a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ : ℕ) (c₀ : Bool) (s₁ s₂ s₃ : ℕ)
    (hLhs : IsValidCheckerboardLink L_lhs)
    (hRhs : IsValidCheckerboardLink L_rhs)
    (hm : List.Nodup [m₁, m₂, m₃] ∧
      ∀ m ∈ [m₁, m₂, m₃], m ∉ diagramAllArcsFlat base.crossings ∧ m ∉ [a₁, a₂, a₃, b₁, b₂, b₃])
    (hPair : mkR3Pair base a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ = (L_lhs, L_rhs)) :
    let n := base.crossings.length
    R3DiagramPairingSpec n L_lhs L_rhs ∧
    ((r3ExtPortsL n).length = 4 * n + 6 ∧
     (r3ExtPortsR n).length = 4 * n + 6 ∧
     (∀ p ∈ r3ExtPortsL n, p < 4 * L_lhs.crossings.length) ∧
     (∀ p' ∈ r3ExtPortsR n, p' < 4 * L_rhs.crossings.length)) ∧
    (∀ (rootPos : Bool) (σ : List Bool),
      (∀ k < 4 * n + 6,
        portRightCol L_rhs (permissibleOri L_rhs rootPos σ) ((r3ExtPortsR n).getD k 0) =
          portRightCol L_lhs (permissibleOri L_lhs rootPos σ) ((r3ExtPortsL n).getD k 0)) ∧
      (∀ u < L_lhs.numFree,
        freeRightCol L_rhs (permissibleOri L_rhs rootPos σ) u =
          freeRightCol L_lhs (permissibleOri L_lhs rootPos σ) u)) ∧
    (∀ (rootPos : Bool) (σ : List Bool),
      ∀ o₂ : List Bool × List Bool,
        IsValidLinkOri L_rhs o₂ →
        o₂ ≠ permissibleOri L_rhs rootPos σ →
        (∃ p' ∈ r3ExtPortsR n,
          portRightCol L_rhs o₂ p' ≠ portRightCol L_rhs (permissibleOri L_rhs rootPos σ) p') ∨
        (∃ u < L_rhs.numFree,
          freeRightCol L_rhs o₂ u ≠ freeRightCol L_rhs (permissibleOri L_rhs rootPos σ) u)) ∧
    (∀ (rootPos : Bool) (σ : List Bool),
      ∀ o₂ : List Bool × List Bool,
        IsValidLinkOri L_lhs o₂ →
        o₂ ≠ permissibleOri L_lhs rootPos σ →
        (∃ p ∈ r3ExtPortsL n,
          portRightCol L_lhs o₂ p ≠ portRightCol L_lhs (permissibleOri L_lhs rootPos σ) p) ∨
        (∃ u < L_lhs.numFree,
          freeRightCol L_lhs o₂ u ≠ freeRightCol L_lhs (permissibleOri L_lhs rootPos σ) u)) :=
by
  have _ := hm.1
  intro n
  have h_getD_range : ∀ (m p d : ℕ), p < m → (List.range m).getD p d = p := by
    intro m p d hp
    have hlen : p < (List.range m).length := by simp [hp]
    rw [List.getD_eq_getElem _ d hlen, List.getElem_range]
  have h_getD_map_range : ∀ {α : Type} (m : ℕ) (f : ℕ → α) (d : α) (p : ℕ),
      p < m → ((List.range m).map f).getD p d = f p := by
    intro α m f d p hp
    have hlen : p < ((List.range m).map f).length := by simp [hp]
    rw [List.getD_eq_getElem _ d hlen, List.getElem_map, List.getElem_range]
  have hArcsLen : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c tl ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil] at ih ⊢
        omega

  
  let lhsCr : PlanarDiagram :=
    [(a₁, m₁, m₂, a₂, true), (m₂, m₃, b₃, a₃, true), (m₁, b₁, b₂, m₃, true)]
  let rhsCr : PlanarDiagram :=
    [(a₂, m₁, m₂, a₃, true), (a₁, b₁, m₃, m₁, true), (m₃, b₂, b₃, m₂, true)]
  let lhsCb : List Bool := [!c₀, c₀, !c₀, c₀, c₀, !c₀, c₀, !c₀, !c₀, c₀, !c₀, c₀]
  let rhsCb : List Bool := [c₀, !c₀, c₀, !c₀, !c₀, c₀, !c₀, c₀, c₀, !c₀, c₀, !c₀]
  let lhsSc : List ℕ := [s₁, s₂, s₁, s₂, s₁, s₃, s₁, s₃, s₂, s₃, s₂, s₃]
  let rhsSc : List ℕ := [s₂, s₃, s₂, s₃, s₁, s₃, s₁, s₃, s₁, s₂, s₁, s₂]
  have hPairInj := Prod.mk.inj hPair
  have hL_eq : L_lhs = { base with
      crossings := base.crossings ++ lhsCr
      cornerColor := base.cornerColor ++ lhsCb
      portSurfComp := base.portSurfComp ++ lhsSc } := hPairInj.1.symm
  have hR_eq : L_rhs = { base with
      crossings := base.crossings ++ rhsCr
      cornerColor := base.cornerColor ++ rhsCb
      portSurfComp := base.portSurfComp ++ rhsSc } := hPairInj.2.symm
  have hL_cr : L_lhs.crossings = base.crossings ++ lhsCr := by rw [hL_eq]
  have hR_cr : L_rhs.crossings = base.crossings ++ rhsCr := by rw [hR_eq]
  have hL_cb : L_lhs.cornerColor = base.cornerColor ++ lhsCb := by rw [hL_eq]
  have hR_cb : L_rhs.cornerColor = base.cornerColor ++ rhsCb := by rw [hR_eq]
  have hL_sc : L_lhs.portSurfComp = base.portSurfComp ++ lhsSc := by rw [hL_eq]
  have hR_sc : L_rhs.portSurfComp = base.portSurfComp ++ rhsSc := by rw [hR_eq]
  have hL_nf : L_lhs.numFree = base.numFree := by rw [hL_eq]
  have hR_nf : L_rhs.numFree = base.numFree := by rw [hR_eq]
  have hL_ns : L_lhs.numSecondComps = base.numSecondComps := by rw [hL_eq]
  have hR_ns : L_rhs.numSecondComps = base.numSecondComps := by rw [hR_eq]
  have hL_frc : L_lhs.freeRightColor = base.freeRightColor := by rw [hL_eq]
  have hR_frc : L_rhs.freeRightColor = base.freeRightColor := by rw [hR_eq]
  have hL_fsc : L_lhs.freeSurfComp = base.freeSurfComp := by rw [hL_eq]
  have hR_fsc : L_rhs.freeSurfComp = base.freeSurfComp := by rw [hR_eq]

  have hLenL : L_lhs.crossings.length = n + 3 := by
    rw [hL_cr, List.length_append]
    rfl
  have hLenR : L_rhs.crossings.length = n + 3 := by
    rw [hR_cr, List.length_append]
    rfl
  have hFreeEq : L_lhs.numFree = L_rhs.numFree := hL_nf.trans hR_nf.symm
  have hSecEq : L_lhs.numSecondComps = L_rhs.numSecondComps := hL_ns.trans hR_ns.symm

  have hBaseCbLen : base.cornerColor.length = 4 * n := by
    have h := hLhs.2.1
    rw [hL_cb, List.length_append, hLenL] at h
    have h12 : lhsCb.length = 12 := rfl
    omega
  have hBaseScLen : base.portSurfComp.length = 4 * n := by
    have h := hLhs.2.2.2.1
    rw [hL_sc, List.length_append, hLenL] at h
    have h12 : lhsSc.length = 12 := rfl
    omega
  have hBaseArcsLen : (diagramAllArcsFlat base.crossings).length = 4 * n :=
    hArcsLen base.crossings

  have hBaseCrEq : ∀ r < n,
      L_lhs.crossings.getD r (0, 0, 0, 0, true) =
        L_rhs.crossings.getD r (0, 0, 0, 0, true) := by
    intro r hr
    rw [hL_cr, hR_cr,
      List.getD_append base.crossings lhsCr (0, 0, 0, 0, true) r hr,
      List.getD_append base.crossings rhsCr (0, 0, 0, 0, true) r hr]

  have hTailPos : ∀ k < 3,
      crossingIsPos (L_lhs.crossings.getD (n + k) (0, 0, 0, 0, true)) = true ∧
      crossingIsPos (L_rhs.crossings.getD (n + k) (0, 0, 0, 0, true)) = true := by
    intro k hk
    have hn_le : base.crossings.length ≤ n + k := by omega
    have hsub : (n + k) - base.crossings.length = k := by omega
    rw [hL_cr, hR_cr,
      List.getD_append_right base.crossings lhsCr (0, 0, 0, 0, true) (n + k) hn_le,
      List.getD_append_right base.crossings rhsCr (0, 0, 0, 0, true) (n + k) hn_le,
      hsub]
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

  
  have hwfL : IsWellFormedDiagram L_lhs.crossings := by
    rcases hLhs.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf
  have hwfR : IsWellFormedDiagram L_rhs.crossings := by
    rcases hRhs.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf

  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl [x]
    | cons y tl ih =>
        unfold insertSortedNat
        split_ifs
        · exact List.Perm.refl (x :: y :: tl)
        · exact (ih.cons y).trans (List.Perm.swap x y tl)

  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl []
    | cons x tl ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList tl)).trans (ih.cons x)

  have h_pair_count : ∀ (M a : ℕ),
      List.count a ((List.range M).flatMap (fun k => [k + 1, k + 1])) =
        if 1 ≤ a ∧ a ≤ M then 2 else 0 := by
    intro M a
    induction M with
    | zero => simp; omega
    | succ M ih =>
        rw [List.range_succ, List.flatMap_append, List.count_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.count_cons, List.count_nil, beq_iff_eq]
        by_cases heq : M + 1 = a
        · subst heq
          simp
        · simp only [heq, ↓reduceIte]
          split_ifs <;> omega

  have h_count_map : ∀ (qs : List ℕ) (g : ℕ → ℕ) (v : ℕ),
      List.count v (qs.map g) = (qs.filter (fun q => g q == v)).length := by
    intro qs g v
    induction qs with
    | nil => simp
    | cons q tl ih =>
        simp only [List.map_cons, List.filter_cons, List.count_cons, ih]
        cases h : (g q == v) <;> simp

  have h_mate₀ : ∀ (D : PlanarDiagram), IsWellFormedDiagram D →
      ∀ p < 4 * D.length,
        sigmaArcFlat D p < 4 * D.length ∧
        sigmaArcFlat D p ≠ p ∧
        (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
        (∀ q < 4 * D.length,
          q = sigmaArcFlat D p ↔
            q ≠ p ∧ (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0) := by
    intro D hwf p hp
    let arcs := diagramAllArcsFlat D
    have h_alen : arcs.length = 4 * D.length := hArcsLen D
    have hwf_eq : sortNatList arcs =
        (List.range (2 * D.length)).flatMap (fun k => [k + 1, k + 1]) := by
      unfold IsWellFormedDiagram isWellFormedDiagramBool at hwf
      simp only [Bool.and_eq_true, beq_iff_eq] at hwf
      exact hwf.2
    have h_cnt_all : ∀ a : ℕ, List.count a arcs =
        if 1 ≤ a ∧ a ≤ 2 * D.length then 2 else 0 := by
      intro a
      rw [← List.Perm.count_eq (h_sort_perm arcs), hwf_eq, h_pair_count]
    let lbl := arcs.getD p 0
    have hp_len : p < arcs.length := by omega
    have hlbl_mem : lbl ∈ arcs := by
      dsimp only [lbl]
      rw [List.getD_eq_getElem arcs 0 hp_len]
      exact List.getElem_mem hp_len
    have hlbl_pos : 0 < List.count lbl arcs := List.count_pos_iff.mpr hlbl_mem
    have hlbl_cnt : List.count lbl arcs = 2 := by
      have hc := h_cnt_all lbl
      rw [hc] at hlbl_pos ⊢
      split_ifs at hlbl_pos ⊢
      · rfl
      · omega
    let qs := (List.range (4 * D.length)).filter (fun q => arcs.getD q 0 == lbl)
    have hqs_len : qs.length = 2 := by
      have h_arcs_eq_map : arcs = (List.range (4 * D.length)).map (fun q => arcs.getD q 0) := by
        apply List.ext_getElem
        · simp [h_alen]
        · intro i h₁ _
          rw [List.getElem_map, List.getElem_range]
          exact (List.getD_eq_getElem arcs 0 h₁).symm
      have hcm := h_count_map (List.range (4 * D.length)) (fun q => arcs.getD q 0) lbl
      rw [← h_arcs_eq_map] at hcm
      dsimp only [qs]
      rw [← hcm, hlbl_cnt]
    have hqs_nodup : qs.Nodup := List.Nodup.filter _ List.nodup_range
    have hqs_mem : ∀ q : ℕ, q ∈ qs ↔ q < 4 * D.length ∧ arcs.getD q 0 = lbl := by
      intro q
      simp [qs, List.mem_filter, List.mem_range]
    rcases hqs_eq : qs with _ | ⟨u, _ | ⟨v, _ | ⟨w, tl⟩⟩⟩
    · simp [hqs_eq] at hqs_len
    · simp [hqs_eq] at hqs_len
    · rw [hqs_eq] at hqs_nodup hqs_mem
      have huv_ne : u ≠ v := by simpa using hqs_nodup
      have hu_prop : u < 4 * D.length ∧ arcs.getD u 0 = lbl := (hqs_mem u).mp (by simp)
      have hv_prop : v < 4 * D.length ∧ arcs.getD v 0 = lbl := (hqs_mem v).mp (by simp)
      have hp_uv : p = u ∨ p = v := by simpa using (hqs_mem p).mpr ⟨hp, rfl⟩
      let q₀ := if p = u then v else u
      have hq₀_lt : q₀ < 4 * D.length := by
        dsimp only [q₀]; split_ifs <;> [exact hv_prop.1; exact hu_prop.1]
      have hq₀_ne : q₀ ≠ p := by
        dsimp only [q₀]; split_ifs with hpu
        · subst hpu; exact huv_ne.symm
        · rcases hp_uv with rfl | rfl
          · exact False.elim (hpu rfl)
          · exact huv_ne
      have hq₀_lbl : arcs.getD q₀ 0 = lbl := by
        dsimp only [q₀]; split_ifs <;> [exact hv_prop.2; exact hu_prop.2]
      have hq₀_uniq : ∀ q < 4 * D.length, q ≠ p → arcs.getD q 0 = lbl → q = q₀ := by
        intro q hq_lt hq_ne hq_lbl
        have hq_uv : q = u ∨ q = v := by simpa using (hqs_mem q).mpr ⟨hq_lt, hq_lbl⟩
        dsimp only [q₀]
        rcases hp_uv with rfl | rfl <;> rcases hq_uv with rfl | rfl
        · exact False.elim (hq_ne rfl)
        · simp
        · simp [huv_ne.symm]
        · exact False.elim (hq_ne rfl)
      let pred : ℕ → Bool := fun q => (q != p) && (arcs.getD q 0 == lbl)
      have h_sig_eq : sigmaArcFlat D p = q₀ := by
        change (match (List.range (4 * D.length)).find? pred with
          | some q => q | none => p) = q₀
        rcases hfind : (List.range (4 * D.length)).find? pred with _ | z
        · have hp_true : pred q₀ = true := by
            simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
            exact ⟨hq₀_ne, hq₀_lbl⟩
          exact False.elim (List.find?_eq_none.mp hfind q₀ (List.mem_range.mpr hq₀_lt) hp_true)
        · have hz_mem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hz_pred := List.find?_some hfind
          simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hz_pred
          exact hq₀_uniq z hz_mem hz_pred.1 hz_pred.2
      rw [h_sig_eq]
      refine ⟨hq₀_lt, hq₀_ne, hq₀_lbl, ?_⟩
      intro q hq_lt
      constructor
      · rintro rfl
        exact ⟨hq₀_ne, hq₀_lbl⟩
      · rintro ⟨hq_ne, hq_lbl⟩
        exact hq₀_uniq q hq_lt hq_ne hq_lbl
    · simp [hqs_eq] at hqs_len

  have h_mate : ∀ (D : PlanarDiagram), IsWellFormedDiagram D →
      ∀ p < 4 * D.length,
        sigmaArcFlat D p < 4 * D.length ∧
        sigmaArcFlat D p ≠ p ∧
        (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
        sigmaArcFlat D (sigmaArcFlat D p) = p ∧
        (∀ q < 4 * D.length,
          q = sigmaArcFlat D p ↔
            q ≠ p ∧ (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0) := by
    intro D hwf p hp
    obtain ⟨hq_lt, hq_ne, hq_lbl, hq_iff⟩ := h_mate₀ D hwf p hp
    have h_inv : sigmaArcFlat D (sigmaArcFlat D p) = p :=
      ((h_mate₀ D hwf (sigmaArcFlat D p) hq_lt).2.2.2 p hp).mpr ⟨hq_ne.symm, hq_lbl.symm⟩ |>.symm
    exact ⟨hq_lt, hq_ne, hq_lbl, h_inv, hq_iff⟩

  have hP3_L : ∀ p < 4 * (n + 3),
      sigmaArcFlat L_lhs.crossings p < 4 * (n + 3) ∧
      sigmaArcFlat L_lhs.crossings p ≠ p ∧
      sigmaArcFlat L_lhs.crossings (sigmaArcFlat L_lhs.crossings p) = p := by
    intro p hp
    have hp' : p < 4 * L_lhs.crossings.length := by omega
    obtain ⟨h1, h2, _, h4, _⟩ := h_mate L_lhs.crossings hwfL p hp'
    exact ⟨by omega, h2, h4⟩

  have hP3_R : ∀ p < 4 * (n + 3),
      sigmaArcFlat L_rhs.crossings p < 4 * (n + 3) ∧
      sigmaArcFlat L_rhs.crossings p ≠ p ∧
      sigmaArcFlat L_rhs.crossings (sigmaArcFlat L_rhs.crossings p) = p := by
    intro p hp
    have hp' : p < 4 * L_rhs.crossings.length := by omega
    obtain ⟨h1, h2, _, h4, _⟩ := h_mate L_rhs.crossings hwfR p hp'
    exact ⟨by omega, h2, h4⟩

  
  let extTailL : List ℕ := [4 * n + 0, 4 * n + 3, 4 * n + 7, 4 * n + 9, 4 * n + 10, 4 * n + 6]
  let extTailR : List ℕ := [4 * n + 4, 4 * n + 0, 4 * n + 3, 4 * n + 5, 4 * n + 9, 4 * n + 10]
  have hExtLenL : (r3ExtPortsL n).length = 4 * n + 6 := by
    unfold r3ExtPortsL
    simp
  have hExtLenR : (r3ExtPortsR n).length = 4 * n + 6 := by
    unfold r3ExtPortsR
    simp
  have hExtBdL : ∀ p ∈ r3ExtPortsL n, p < 4 * L_lhs.crossings.length := by
    intro p hp
    unfold r3ExtPortsL at hp
    rw [hLenL]
    simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have hExtBdR : ∀ p' ∈ r3ExtPortsR n, p' < 4 * L_rhs.crossings.length := by
    intro p' hp'
    unfold r3ExtPortsR at hp'
    rw [hLenR]
    simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp'
    omega

  have hNodupR : (r3ExtPortsR n).Nodup := by
    unfold r3ExtPortsR
    apply List.Nodup.append List.nodup_range
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · intro x hx hy
      simp only [List.mem_range] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      omega

  let lhsArcs12 : List ℕ := [a₁, m₁, m₂, a₂, m₂, m₃, b₃, a₃, m₁, b₁, b₂, m₃]
  let rhsArcs12 : List ℕ := [a₂, m₁, m₂, a₃, a₁, b₁, m₃, m₁, m₃, b₂, b₃, m₂]
  have hL_arcs : diagramAllArcsFlat L_lhs.crossings =
      diagramAllArcsFlat base.crossings ++ lhsArcs12 := by
    rw [hL_cr]
    unfold diagramAllArcsFlat
    rw [List.flatMap_append]
    rfl
  have hR_arcs : diagramAllArcsFlat L_rhs.crossings =
      diagramAllArcsFlat base.crossings ++ rhsArcs12 := by
    rw [hR_cr]
    unfold diagramAllArcsFlat
    rw [List.flatMap_append]
    rfl

  have hL_arc_tail : ∀ j : ℕ,
      (diagramAllArcsFlat L_lhs.crossings).getD (4 * n + j) 0 = lhsArcs12.getD j 0 := by
    intro j
    rw [hL_arcs, List.getD_append_right _ _ 0 (4 * n + j) (by omega), hBaseArcsLen,
      Nat.add_sub_cancel_left]
  have hR_arc_tail : ∀ j : ℕ,
      (diagramAllArcsFlat L_rhs.crossings).getD (4 * n + j) 0 = rhsArcs12.getD j 0 := by
    intro j
    rw [hR_arcs, List.getD_append_right _ _ 0 (4 * n + j) (by omega), hBaseArcsLen,
      Nat.add_sub_cancel_left]
  have hL_cb_tail : ∀ j : ℕ,
      L_lhs.cornerColor.getD (4 * n + j) false = lhsCb.getD j false := by
    intro j
    rw [hL_cb, List.getD_append_right _ _ false (4 * n + j) (by omega), hBaseCbLen,
      Nat.add_sub_cancel_left]
  have hR_cb_tail : ∀ j : ℕ,
      L_rhs.cornerColor.getD (4 * n + j) false = rhsCb.getD j false := by
    intro j
    rw [hR_cb, List.getD_append_right _ _ false (4 * n + j) (by omega), hBaseCbLen,
      Nat.add_sub_cancel_left]
  have hL_sc_tail : ∀ j : ℕ,
      L_lhs.portSurfComp.getD (4 * n + j) 0 = lhsSc.getD j 0 := by
    intro j
    rw [hL_sc, List.getD_append_right _ _ 0 (4 * n + j) (by omega), hBaseScLen,
      Nat.add_sub_cancel_left]
  have hR_sc_tail : ∀ j : ℕ,
      L_rhs.portSurfComp.getD (4 * n + j) 0 = rhsSc.getD j 0 := by
    intro j
    rw [hR_sc, List.getD_append_right _ _ 0 (4 * n + j) (by omega), hBaseScLen,
      Nat.add_sub_cancel_left]

  have h_ref_base : ∀ p < 4 * n,
      refPortIn L_rhs.crossings p = refPortIn L_lhs.crossings p := by
    intro p hp
    have hr : p / 4 < n := by omega
    have hrL : p / 4 < L_lhs.crossings.length := by omega
    have hrR : p / 4 < L_rhs.crossings.length := by omega
    unfold refPortIn
    simp only [hrL, hrR, ↓reduceDIte,
      ← List.getD_eq_getElem L_lhs.crossings (0, 0, 0, 0, true) hrL,
      ← List.getD_eq_getElem L_rhs.crossings (0, 0, 0, 0, true) hrR,
      hBaseCrEq (p / 4) hr]

  let posPortIn : ℕ → Bool := fun j =>
    match j % 4 with
    | 0 => true
    | 1 => false
    | 2 => false
    | _ => true
  have hL_ref_tail : ∀ j < 12, refPortIn L_lhs.crossings (4 * n + j) = posPortIn j := by
    intro j hj
    have hdiv : (4 * n + j) / 4 = n + j / 4 := by omega
    have hmod : (4 * n + j) % 4 = j % 4 := by omega
    have hr : (4 * n + j) / 4 < L_lhs.crossings.length := by omega
    have hpos : crossingIsPos (L_lhs.crossings[(4 * n + j) / 4]'hr) = true := by
      rw [← List.getD_eq_getElem L_lhs.crossings (0, 0, 0, 0, true) hr, hdiv]
      exact (hTailPos (j / 4) (by omega)).1
    unfold refPortIn
    simp only [hr, ↓reduceDIte, hpos, hmod]
    rfl
  have hR_ref_tail : ∀ j < 12, refPortIn L_rhs.crossings (4 * n + j) = posPortIn j := by
    intro j hj
    have hdiv : (4 * n + j) / 4 = n + j / 4 := by omega
    have hmod : (4 * n + j) % 4 = j % 4 := by omega
    have hr : (4 * n + j) / 4 < L_rhs.crossings.length := by omega
    have hpos : crossingIsPos (L_rhs.crossings[(4 * n + j) / 4]'hr) = true := by
      rw [← List.getD_eq_getElem L_rhs.crossings (0, 0, 0, 0, true) hr, hdiv]
      exact (hTailPos (j / 4) (by omega)).2
    unfold refPortIn
    simp only [hr, ↓reduceDIte, hpos, hmod]
    rfl

  have hExtL_getD_lt : ∀ k < 4 * n, (r3ExtPortsL n).getD k 0 = k := by
    intro k hk
    unfold r3ExtPortsL
    rw [List.getD_append (List.range (4 * n)) extTailL 0 k (by simp [hk]), h_getD_range (4 * n) k 0 hk]
  have hExtR_getD_lt : ∀ k < 4 * n, (r3ExtPortsR n).getD k 0 = k := by
    intro k hk
    unfold r3ExtPortsR
    rw [List.getD_append (List.range (4 * n)) extTailR 0 k (by simp [hk]), h_getD_range (4 * n) k 0 hk]
  have hExtL_getD_tail : ∀ i : ℕ, (r3ExtPortsL n).getD (4 * n + i) 0 = extTailL.getD i 0 := by
    intro i
    unfold r3ExtPortsL
    rw [List.getD_append_right (List.range (4 * n)) extTailL 0 (4 * n + i) (by simp),
      List.length_range, Nat.add_sub_cancel_left]
  have hExtR_getD_tail : ∀ i : ℕ, (r3ExtPortsR n).getD (4 * n + i) 0 = extTailR.getD i 0 := by
    intro i
    unfold r3ExtPortsR
    rw [List.getD_append_right (List.range (4 * n)) extTailR 0 (4 * n + i) (by simp),
      List.length_range, Nat.add_sub_cancel_left]

  have hExtAlign : ∀ k < 4 * n + 6,
      let pL := (r3ExtPortsL n).getD k 0
      let pR := (r3ExtPortsR n).getD k 0
      (diagramAllArcsFlat L_rhs.crossings).getD pR 0 =
        (diagramAllArcsFlat L_lhs.crossings).getD pL 0 ∧
      refPortIn L_rhs.crossings pR = refPortIn L_lhs.crossings pL ∧
      L_rhs.cornerColor.getD pR false = L_lhs.cornerColor.getD pL false ∧
      L_rhs.portSurfComp.getD pR 0 = L_lhs.portSurfComp.getD pL 0 := by
    intro k hk
    dsimp only
    by_cases hk4 : k < 4 * n
    · rw [hExtL_getD_lt k hk4, hExtR_getD_lt k hk4]
      refine ⟨?_, h_ref_base k hk4, ?_, ?_⟩
      · rw [hR_arcs, hL_arcs,
          List.getD_append _ rhsArcs12 0 k (by omega),
          List.getD_append _ lhsArcs12 0 k (by omega)]
      · rw [hR_cb, hL_cb,
          List.getD_append _ rhsCb false k (by omega),
          List.getD_append _ lhsCb false k (by omega)]
      · rw [hR_sc, hL_sc,
          List.getD_append _ rhsSc 0 k (by omega),
          List.getD_append _ lhsSc 0 k (by omega)]
    · obtain ⟨i, hk_eq⟩ : ∃ i, k = 4 * n + i := ⟨k - 4 * n, by omega⟩
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rw [hk_eq, hExtL_getD_tail i, hExtR_getD_tail i]
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(hR_arc_tail 4).trans (hL_arc_tail 0).symm,
               (hR_ref_tail 4 (by decide)).trans (hL_ref_tail 0 (by decide)).symm,
               (hR_cb_tail 4).trans (hL_cb_tail 0).symm,
               (hR_sc_tail 4).trans (hL_sc_tail 0).symm⟩
      · exact ⟨(hR_arc_tail 0).trans (hL_arc_tail 3).symm,
               (hR_ref_tail 0 (by decide)).trans (hL_ref_tail 3 (by decide)).symm,
               (hR_cb_tail 0).trans (hL_cb_tail 3).symm,
               (hR_sc_tail 0).trans (hL_sc_tail 3).symm⟩
      · exact ⟨(hR_arc_tail 3).trans (hL_arc_tail 7).symm,
               (hR_ref_tail 3 (by decide)).trans (hL_ref_tail 7 (by decide)).symm,
               (hR_cb_tail 3).trans (hL_cb_tail 7).symm,
               (hR_sc_tail 3).trans (hL_sc_tail 7).symm⟩
      · exact ⟨(hR_arc_tail 5).trans (hL_arc_tail 9).symm,
               (hR_ref_tail 5 (by decide)).trans (hL_ref_tail 9 (by decide)).symm,
               (hR_cb_tail 5).trans (hL_cb_tail 9).symm,
               (hR_sc_tail 5).trans (hL_sc_tail 9).symm⟩
      · exact ⟨(hR_arc_tail 9).trans (hL_arc_tail 10).symm,
               (hR_ref_tail 9 (by decide)).trans (hL_ref_tail 10 (by decide)).symm,
               (hR_cb_tail 9).trans (hL_cb_tail 10).symm,
               (hR_sc_tail 9).trans (hL_sc_tail 10).symm⟩
      · exact ⟨(hR_arc_tail 10).trans (hL_arc_tail 6).symm,
               (hR_ref_tail 10 (by decide)).trans (hL_ref_tail 6 (by decide)).symm,
               (hR_cb_tail 10).trans (hL_cb_tail 6).symm,
               (hR_sc_tail 10).trans (hL_sc_tail 6).symm⟩

  have h_pairL : ∀ j₁ j₂ : ℕ, j₁ < 12 → j₂ < 12 → j₁ ≠ j₂ →
      lhsArcs12.getD j₁ 0 = lhsArcs12.getD j₂ 0 →
      sigmaArcFlat L_lhs.crossings (4 * n + j₁) = 4 * n + j₂ := by
    intro j₁ j₂ hj₁ hj₂ hne heq
    symm
    rw [(h_mate L_lhs.crossings hwfL (4 * n + j₁) (by omega)).2.2.2.2 (4 * n + j₂) (by omega)]
    refine ⟨by omega, ?_⟩
    rw [hL_arc_tail j₂, hL_arc_tail j₁, heq]

  have h_pairR : ∀ j₁ j₂ : ℕ, j₁ < 12 → j₂ < 12 → j₁ ≠ j₂ →
      rhsArcs12.getD j₁ 0 = rhsArcs12.getD j₂ 0 →
      sigmaArcFlat L_rhs.crossings (4 * n + j₁) = 4 * n + j₂ := by
    intro j₁ j₂ hj₁ hj₂ hne heq
    symm
    rw [(h_mate L_rhs.crossings hwfR (4 * n + j₁) (by omega)).2.2.2.2 (4 * n + j₂) (by omega)]
    refine ⟨by omega, ?_⟩
    rw [hR_arc_tail j₂, hR_arc_tail j₁, heq]

  have hP4_L :
      sigmaArcFlat L_lhs.crossings (4 * n + 1) = 4 * n + 8 ∧
      sigmaArcFlat L_lhs.crossings (4 * n + 8) = 4 * n + 1 ∧
      sigmaArcFlat L_lhs.crossings (4 * n + 2) = 4 * n + 4 ∧
      sigmaArcFlat L_lhs.crossings (4 * n + 4) = 4 * n + 2 ∧
      sigmaArcFlat L_lhs.crossings (4 * n + 5) = 4 * n + 11 ∧
      sigmaArcFlat L_lhs.crossings (4 * n + 11) = 4 * n + 5 :=
    ⟨h_pairL 1 8 (by decide) (by decide) (by decide) rfl,
     h_pairL 8 1 (by decide) (by decide) (by decide) rfl,
     h_pairL 2 4 (by decide) (by decide) (by decide) rfl,
     h_pairL 4 2 (by decide) (by decide) (by decide) rfl,
     h_pairL 5 11 (by decide) (by decide) (by decide) rfl,
     h_pairL 11 5 (by decide) (by decide) (by decide) rfl⟩

  have hP4_R :
      sigmaArcFlat L_rhs.crossings (4 * n + 1) = 4 * n + 7 ∧
      sigmaArcFlat L_rhs.crossings (4 * n + 7) = 4 * n + 1 ∧
      sigmaArcFlat L_rhs.crossings (4 * n + 2) = 4 * n + 11 ∧
      sigmaArcFlat L_rhs.crossings (4 * n + 11) = 4 * n + 2 ∧
      sigmaArcFlat L_rhs.crossings (4 * n + 6) = 4 * n + 8 ∧
      sigmaArcFlat L_rhs.crossings (4 * n + 8) = 4 * n + 6 :=
    ⟨h_pairR 1 7 (by decide) (by decide) (by decide) rfl,
     h_pairR 7 1 (by decide) (by decide) (by decide) rfl,
     h_pairR 2 11 (by decide) (by decide) (by decide) rfl,
     h_pairR 11 2 (by decide) (by decide) (by decide) rfl,
     h_pairR 6 8 (by decide) (by decide) (by decide) rfl,
     h_pairR 8 6 (by decide) (by decide) (by decide) rfl⟩

  have hP5 : ∀ k < 4 * n + 6, ∃ k' < 4 * n + 6,
      sigmaArcFlat L_lhs.crossings ((r3ExtPortsL n).getD k 0) = (r3ExtPortsL n).getD k' 0 ∧
      sigmaArcFlat L_rhs.crossings ((r3ExtPortsR n).getD k 0) = (r3ExtPortsR n).getD k' 0 := by
    let intL : List ℕ := [4 * n + 1, 4 * n + 2, 4 * n + 4, 4 * n + 5, 4 * n + 8, 4 * n + 11]
    have h_extL_not_int : ∀ k < 4 * n + 6, (r3ExtPortsL n).getD k 0 ∉ intL := by
      intro k hk
      by_cases hk4 : k < 4 * n
      · rw [hExtL_getD_lt k hk4]
        simp only [intL, List.mem_cons, List.not_mem_nil, or_false]
        omega
      · obtain ⟨i, hk_eq⟩ : ∃ i, k = 4 * n + i := ⟨k - 4 * n, by omega⟩
        have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rw [hk_eq, hExtL_getD_tail i]
        rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [extTailL, intL, List.getD];
           simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
             List.mem_cons, List.not_mem_nil, or_false];
           omega)
    have h_not_int_to_extL : ∀ q < 4 * (n + 3), q ∉ intL →
        ∃ k' < 4 * n + 6, q = (r3ExtPortsL n).getD k' 0 := by
      intro q hq hnot
      by_cases hq4 : q < 4 * n
      · exact ⟨q, by omega, (hExtL_getD_lt q hq4).symm⟩
      · simp only [intL, List.mem_cons, List.not_mem_nil, or_false] at hnot
        obtain ⟨d, hq_eq⟩ : ∃ d, q = 4 * n + d := ⟨q - 4 * n, by omega⟩
        rw [hq_eq] at hnot ⊢
        have hd_cases : d = 0 ∨ d = 3 ∨ d = 6 ∨ d = 7 ∨ d = 9 ∨ d = 10 := by omega
        rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨4 * n + 0, by omega, (hExtL_getD_tail 0).symm⟩
        · exact ⟨4 * n + 1, by omega, (hExtL_getD_tail 1).symm⟩
        · exact ⟨4 * n + 5, by omega, (hExtL_getD_tail 5).symm⟩
        · exact ⟨4 * n + 2, by omega, (hExtL_getD_tail 2).symm⟩
        · exact ⟨4 * n + 3, by omega, (hExtL_getD_tail 3).symm⟩
        · exact ⟨4 * n + 4, by omega, (hExtL_getD_tail 4).symm⟩
    intro k hk
    let pL := (r3ExtPortsL n).getD k 0
    have hpL_mem : pL ∈ r3ExtPortsL n := by
      have hk_len : k < (r3ExtPortsL n).length := by omega
      dsimp only [pL]
      rw [List.getD_eq_getElem _ 0 hk_len]
      exact List.getElem_mem hk_len
    have hpL_lt : pL < 4 * L_lhs.crossings.length := hExtBdL pL hpL_mem
    obtain ⟨hqL_lt, hqL_ne, hqL_lbl, hqL_inv, _⟩ := h_mate L_lhs.crossings hwfL pL hpL_lt
    let qL := sigmaArcFlat L_lhs.crossings pL
    have hqL_not_int : qL ∉ intL := by
      intro hmem
      apply h_extL_not_int k hk
      change pL ∈ intL
      rw [← hqL_inv]
      dsimp only [qL] at hmem
      simp only [intL, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with h | h | h | h | h | h <;> rw [h]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP4_L.1))))
      · exact Or.inr (Or.inr (Or.inl hP4_L.2.2.1))
      · exact Or.inr (Or.inl hP4_L.2.2.2.1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hP4_L.2.2.2.2.1))))
      · exact Or.inl hP4_L.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl hP4_L.2.2.2.2.2)))
    obtain ⟨k', hk', hqL_eq⟩ := h_not_int_to_extL qL (by omega) hqL_not_int
    refine ⟨k', hk', hqL_eq, ?_⟩
    have hk'_ne : k' ≠ k := by
      intro heq
      subst heq
      exact hqL_ne hqL_eq
    let pR := (r3ExtPortsR n).getD k 0
    let qR := (r3ExtPortsR n).getD k' 0
    have hk_lenR : k < (r3ExtPortsR n).length := by omega
    have hk'_lenR : k' < (r3ExtPortsR n).length := by omega
    have hpR_lt : pR < 4 * L_rhs.crossings.length := by
      apply hExtBdR
      dsimp only [pR]
      rw [List.getD_eq_getElem _ 0 hk_lenR]
      exact List.getElem_mem hk_lenR
    have hqR_lt : qR < 4 * L_rhs.crossings.length := by
      apply hExtBdR
      dsimp only [qR]
      rw [List.getD_eq_getElem _ 0 hk'_lenR]
      exact List.getElem_mem hk'_lenR
    have hqR_ne : qR ≠ pR := by
      intro heq
      dsimp only [pR, qR] at heq
      rw [List.getD_eq_getElem _ 0 hk'_lenR, List.getD_eq_getElem _ 0 hk_lenR] at heq
      exact hk'_ne (hNodupR.getElem_inj_iff.mp heq)
    have h_arcR_eq :
        (diagramAllArcsFlat L_rhs.crossings).getD qR 0 =
          (diagramAllArcsFlat L_rhs.crossings).getD pR 0 := by
      have ha_k' := (hExtAlign k' hk').1
      have ha_k := (hExtAlign k hk).1
      rw [← hqL_eq] at ha_k'
      exact ha_k'.trans (hqL_lbl.trans ha_k.symm)
    exact ((h_mate L_rhs.crossings hwfR pR hpR_lt).2.2.2.2 qR hqR_lt).mpr
      ⟨hqR_ne, h_arcR_eq⟩ |>.symm

  
  have h_portRightCol_eq : ∀ (M : CheckerboardLink), IsValidCheckerboardLink M →
      ∀ (o : List Bool × List Bool) (p : ℕ), p < 4 * M.crossings.length →
        portRightCol M o p = (o.1.getD p false == M.cornerColor.getD p false) := by
    intro M hM o p hp
    have hCB1 := hM.2.2.2.2.2.1
    have hr : p / 4 < M.crossings.length := by omega
    have hj3 : (p % 4 + 3) % 4 < 4 := by omega
    have hc_step := hCB1 (p / 4) hr ((p % 4 + 3) % 4) hj3
    have hidx : 4 * (p / 4) + ((p % 4 + 3) % 4 + 1) % 4 = p := by omega
    rw [hidx] at hc_step
    unfold portRightCol
    generalize o.1.getD p false = b
    generalize M.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false = c3 at hc_step ⊢
    rw [hc_step]
    cases b <;> cases c3 <;> rfl

  have hOriMatch : ∀ (rootPos : Bool) (σ : List Bool),
      (∀ k < 4 * n + 6,
        portRightCol L_rhs (permissibleOri L_rhs rootPos σ) ((r3ExtPortsR n).getD k 0) =
          portRightCol L_lhs (permissibleOri L_lhs rootPos σ) ((r3ExtPortsL n).getD k 0)) ∧
      (∀ u < L_lhs.numFree,
        freeRightCol L_rhs (permissibleOri L_rhs rootPos σ) u =
          freeRightCol L_lhs (permissibleOri L_lhs rootPos σ) u) := by
    intro rootPos σ
    constructor
    · intro k hk
      let pL := (r3ExtPortsL n).getD k 0
      let pR := (r3ExtPortsR n).getD k 0
      have hk_lenL : k < (r3ExtPortsL n).length := by omega
      have hk_lenR : k < (r3ExtPortsR n).length := by omega
      have hpL_lt : pL < 4 * L_lhs.crossings.length := by
        apply hExtBdL; dsimp only [pL]
        rw [List.getD_eq_getElem _ 0 hk_lenL]; exact List.getElem_mem hk_lenL
      have hpR_lt : pR < 4 * L_rhs.crossings.length := by
        apply hExtBdR; dsimp only [pR]
        rw [List.getD_eq_getElem _ 0 hk_lenR]; exact List.getElem_mem hk_lenR
      obtain ⟨_, href_eq, hcb_eq, hsc_eq⟩ := hExtAlign k hk
      rw [h_portRightCol_eq L_rhs hRhs _ pR hpR_lt,
          h_portRightCol_eq L_lhs hLhs _ pL hpL_lt]
      unfold permissibleOri
      dsimp only
      rw [h_getD_map_range (4 * L_rhs.crossings.length) _ false pR hpR_lt,
          h_getD_map_range (4 * L_lhs.crossings.length) _ false pL hpL_lt,
          href_eq, hsc_eq, hcb_eq]
    · intro u hu
      have huR : u < L_rhs.numFree := by omega
      unfold freeRightCol permissibleOri
      dsimp only
      rw [h_getD_map_range L_rhs.numFree _ false u huR,
          h_getD_map_range L_lhs.numFree _ false u hu,
          hR_fsc, hL_fsc, hR_frc, hL_frc]

  have h_permOri_valid : ∀ (M : CheckerboardLink),
      IsValidCheckerboardLink M →
      1 ≤ M.crossings.length →
      (∀ p < 4 * M.crossings.length, sigmaArcFlat M.crossings p < 4 * M.crossings.length) →
      ∀ (rootPos : Bool) (σ : List Bool), IsValidLinkOri M (permissibleOri M rootPos σ) := by
    intro M hM hnM hSigBd rootPos σ
    have href_arc : ∀ p < 4 * M.crossings.length,
        refPortIn M.crossings (sigmaArcFlat M.crossings p) = !refPortIn M.crossings p := by
      rcases hM.1 with ⟨h0, _⟩ | ⟨_, hflip⟩
      · omega
      · exact hflip
    have hsc_arc := hM.2.2.2.2.2.2.2.1
    have hsc_opp := hM.2.2.2.2.2.2.2.2.1
    refine ⟨by simp [permissibleOri], by simp [permissibleOri], ?_, ?_⟩
    · intro p hp
      have hq : sigmaArcFlat M.crossings p < 4 * M.crossings.length := hSigBd p hp
      unfold permissibleOri
      dsimp only
      rw [h_getD_map_range (4 * M.crossings.length) _ false (sigmaArcFlat M.crossings p) hq,
          h_getD_map_range (4 * M.crossings.length) _ false p hp,
          href_arc p hp, hsc_arc p hp]
      cases refPortIn M.crossings p <;>
        cases (rootPos :: σ).getD (M.portSurfComp.getD p 0) false <;> rfl
    · intro r hr j hj
      have hp1 : 4 * r + (j + 2) % 4 < 4 * M.crossings.length := by omega
      have hp2 : 4 * r + j < 4 * M.crossings.length := by omega
      have href_opp : refPortIn M.crossings (4 * r + (j + 2) % 4) =
          !refPortIn M.crossings (4 * r + j) := by
        have hdiv1 : (4 * r + (j + 2) % 4) / 4 = r := by omega
        have hmod1 : (4 * r + (j + 2) % 4) % 4 = (j + 2) % 4 := by omega
        have hdiv2 : (4 * r + j) / 4 = r := by omega
        have hmod2 : (4 * r + j) % 4 = j := by omega
        unfold refPortIn
        simp only [hdiv1, hmod1, hdiv2, hmod2, hr, ↓reduceDIte]
        have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj_cases with rfl | rfl | rfl | rfl <;>
          cases crossingIsPos (M.crossings[r]'hr) <;> rfl
      unfold permissibleOri
      dsimp only
      rw [h_getD_map_range (4 * M.crossings.length) _ false (4 * r + (j + 2) % 4) hp1,
          h_getD_map_range (4 * M.crossings.length) _ false (4 * r + j) hp2,
          href_opp, hsc_opp r hr j hj]
      cases refPortIn M.crossings (4 * r + j) <;>
        cases (rootPos :: σ).getD (M.portSurfComp.getD (4 * r + j) 0) false <;> rfl

  have h_sep_of_opp_cov :
      ∀ (M : CheckerboardLink) (extM : List ℕ),
        IsValidCheckerboardLink M →
        1 ≤ M.crossings.length →
        (∀ p < 4 * M.crossings.length, sigmaArcFlat M.crossings p < 4 * M.crossings.length) →
        (∀ q ∈ extM, q < 4 * M.crossings.length) →
        (∀ p < 4 * M.crossings.length,
          p ∈ extM ∨ (4 * (p / 4) + (p % 4 + 2) % 4) ∈ extM) →
        ∀ (rootPos : Bool) (σ : List Bool) (o₂ : List Bool × List Bool),
          IsValidLinkOri M o₂ →
          o₂ ≠ permissibleOri M rootPos σ →
          (∃ q ∈ extM, portRightCol M o₂ q ≠ portRightCol M (permissibleOri M rootPos σ) q) ∨
          (∃ u < M.numFree,
            freeRightCol M o₂ u ≠ freeRightCol M (permissibleOri M rootPos σ) u) := by
    intro M extM hM hnM hSigBd hExtBd hOppCov rootPos σ o₂ ho₂ ho₂_ne
    let o₁ := permissibleOri M rootPos σ
    have ho₁ : IsValidLinkOri M o₁ := h_permOri_valid M hM hnM hSigBd rootPos σ
    by_contra h_not_sep
    push Not at h_not_sep
    apply ho₂_ne
    have h_beq_inj : ∀ a b c : Bool, (a == c) = (b == c) → a = b := by
      intro a b c
      cases a <;> cases b <;> cases c <;> decide
    have ho_snd : o₂.2 = o₁.2 := by
      apply List.ext_getElem
      · rw [ho₂.2.1, ho₁.2.1]
      · intro u hu₂ hu₁
        have hu : u < M.numFree := by rw [← ho₂.2.1]; exact hu₂
        rw [← List.getD_eq_getElem o₂.2 false hu₂, ← List.getD_eq_getElem o₁.2 false hu₁]
        exact h_beq_inj _ _ (M.freeRightColor.getD u false) (h_not_sep.2 u hu)
    have h_ext_eq : ∀ q ∈ extM, o₂.1.getD q false = o₁.1.getD q false := by
      intro q hq
      have hq_lt : q < 4 * M.crossings.length := hExtBd q hq
      have hprc := h_not_sep.1 q hq
      rw [h_portRightCol_eq M hM o₂ q hq_lt, h_portRightCol_eq M hM o₁ q hq_lt] at hprc
      exact h_beq_inj _ _ (M.cornerColor.getD q false) hprc
    have ho_fst : o₂.1 = o₁.1 := by
      apply List.ext_getElem
      · rw [ho₂.1, ho₁.1]
      · intro p hp₂ hp₁
        have hp : p < 4 * M.crossings.length := by rw [← ho₂.1]; exact hp₂
        rw [← List.getD_eq_getElem o₂.1 false hp₂, ← List.getD_eq_getElem o₁.1 false hp₁]
        rcases hOppCov p hp with hp_in | hpopp_in
        · exact h_ext_eq p hp_in
        · have h_opp_eq := h_ext_eq (4 * (p / 4) + (p % 4 + 2) % 4) hpopp_in
          have hr : p / 4 < M.crossings.length := by omega
          have hj : p % 4 < 4 := by omega
          have hdivmod : 4 * (p / 4) + p % 4 = p := by omega
          have hflip₂ := ho₂.2.2.2 (p / 4) hr (p % 4) hj
          have hflip₁ := ho₁.2.2.2 (p / 4) hr (p % 4) hj
          rw [hdivmod] at hflip₂ hflip₁
          rw [hflip₂, hflip₁] at h_opp_eq
          have h_not_inj : ∀ a b : Bool, (!a) = (!b) → a = b := by
            intro a b; cases a <;> cases b <;> decide
          exact h_not_inj _ _ h_opp_eq
    exact Prod.ext ho_fst ho_snd

  have hOppCovR : ∀ p < 4 * L_rhs.crossings.length,
      p ∈ r3ExtPortsR n ∨ (4 * (p / 4) + (p % 4 + 2) % 4) ∈ r3ExtPortsR n := by
    intro p hp
    rw [hLenR] at hp
    by_cases hp4 : p < 4 * n
    · exact Or.inl (List.mem_append_left _ (List.mem_range.mpr hp4))
    · obtain ⟨d, hp_eq⟩ : ∃ d, p = 4 * n + d := ⟨p - 4 * n, by omega⟩
      rw [hp_eq]
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
          d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
      unfold r3ExtPortsR
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 1) / 4) + ((4 * n + 1) % 4 + 2) % 4 = 4 * n + 3 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 2) / 4) + ((4 * n + 2) % 4 + 2) % 4 = 4 * n + 0 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 6) / 4) + ((4 * n + 6) % 4 + 2) % 4 = 4 * n + 4 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 7) / 4) + ((4 * n + 7) % 4 + 2) % 4 = 4 * n + 5 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 8) / 4) + ((4 * n + 8) % 4 + 2) % 4 = 4 * n + 10 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 11) / 4) + ((4 * n + 11) % 4 + 2) % 4 = 4 * n + 9 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)

  have hOppCovL : ∀ p < 4 * L_lhs.crossings.length,
      p ∈ r3ExtPortsL n ∨ (4 * (p / 4) + (p % 4 + 2) % 4) ∈ r3ExtPortsL n := by
    intro p hp
    rw [hLenL] at hp
    by_cases hp4 : p < 4 * n
    · exact Or.inl (List.mem_append_left _ (List.mem_range.mpr hp4))
    · obtain ⟨d, hp_eq⟩ : ∃ d, p = 4 * n + d := ⟨p - 4 * n, by omega⟩
      rw [hp_eq]
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
          d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
      unfold r3ExtPortsL
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 1) / 4) + ((4 * n + 1) % 4 + 2) % 4 = 4 * n + 3 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 2) / 4) + ((4 * n + 2) % 4 + 2) % 4 = 4 * n + 0 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 4) / 4) + ((4 * n + 4) % 4 + 2) % 4 = 4 * n + 6 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 5) / 4) + ((4 * n + 5) % 4 + 2) % 4 = 4 * n + 7 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 8) / 4) + ((4 * n + 8) % 4 + 2) % 4 = 4 * n + 10 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · left; exact List.mem_append_right _ (by simp)
      · right; have h : 4 * ((4 * n + 11) / 4) + ((4 * n + 11) % 4 + 2) % 4 = 4 * n + 9 := by omega
        rw [h]; exact List.mem_append_right _ (by simp)

  have hSigBdR : ∀ p < 4 * L_rhs.crossings.length,
      sigmaArcFlat L_rhs.crossings p < 4 * L_rhs.crossings.length :=
    fun p hp => (h_mate L_rhs.crossings hwfR p hp).1
  have hSigBdL : ∀ p < 4 * L_lhs.crossings.length,
      sigmaArcFlat L_lhs.crossings p < 4 * L_lhs.crossings.length :=
    fun p hp => (h_mate L_lhs.crossings hwfL p hp).1

  refine ⟨?_, ⟨hExtLenL, hExtLenR, hExtBdL, hExtBdR⟩, hOriMatch,
    h_sep_of_opp_cov L_rhs (r3ExtPortsR n) hRhs (by omega) hSigBdR hExtBdR hOppCovR,
    h_sep_of_opp_cov L_lhs (r3ExtPortsL n) hLhs (by omega) hSigBdL hExtBdL hOppCovL⟩
  exact ⟨⟨hLenL, hLenR, hFreeEq, hSecEq⟩, ⟨hBaseCrEq, hTailPos⟩,
    ⟨hP3_L, hP3_R⟩, ⟨hP4_L, hP4_R⟩, hP5⟩


theorem r3_tangle_four_tail_circle_spec (n : ℕ) (L_lhs L_rhs : CheckerboardLink)
    (hLhs : IsValidCheckerboardLink L_lhs)
    (hRhs : IsValidCheckerboardLink L_rhs)
    (hCombL : LinkDiagramCombinatorics L_lhs)
    (hCombR : LinkDiagramCombinatorics L_rhs)
    (hSpec : R3DiagramPairingSpec n L_lhs L_rhs) :
    R3SingleSideCircleSpec n L_lhs (r3ExtPortsL n) (r3LoopListL n) (4 * n + 6) ∧
    R3SingleSideCircleSpec n L_rhs (r3ExtPortsR n) (r3LoopListR n) (4 * n + 4) :=
by
  have h_res_shift : ∀ (v₀ tl : List Bool), v₀.length = n → ∀ k : ℕ,
      sigmaResFlat (v₀ ++ tl) (4 * n + k) = 4 * n + sigmaResFlat tl k := by
    intro v₀ tl hv₀ k
    unfold sigmaResFlat
    have hdiv : (4 * n + k) / 4 = n + k / 4 := by omega
    have hmod : (4 * n + k) % 4 = k % 4 := by omega
    have hget : (v₀ ++ tl).getD (n + k / 4) false = tl.getD (k / 4) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega)]
      have hsub : n + k / 4 - v₀.length = k / 4 := by omega
      rw [hsub]
    simp only [hdiv, hmod, hget]
    omega

  have h_res_pref : ∀ (v₀ tl₁ tl₂ : List Bool), v₀.length = n → ∀ p < 4 * n,
      sigmaResFlat (v₀ ++ tl₁) p = sigmaResFlat (v₀ ++ tl₂) p := by
    intro v₀ tl₁ tl₂ hv₀ p hp
    unfold sigmaResFlat
    have hlt : p / 4 < v₀.length := by omega
    have hget : (v₀ ++ tl₁).getD (p / 4) false = (v₀ ++ tl₂).getD (p / 4) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    simp only [hget]

  have h_res_div4 : ∀ (v : List Bool) (p : ℕ), sigmaResFlat v p / 4 = p / 4 := by
    intro v p
    dsimp only [sigmaResFlat]
    have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hj with h | h | h | h <;> split_ifs <;> simp only [h] <;> omega

  have h_res_off : ∀ (v₀ tl : List Bool) (idx : ℕ),
      v₀.length = n →
      (∀ i < 3, i ≠ idx → tl.getD i false = [true, false, true].getD i false) →
      ∀ p < 4 * (n + 3), p / 4 ≠ n + idx →
        sigmaResFlat (v₀ ++ tl) p = sigmaResFlat (v₀ ++ [true, false, true]) p := by
    intro v₀ tl idx hv₀ htl p hp hne
    by_cases hp0 : p < 4 * n
    · exact h_res_pref v₀ tl [true, false, true] hv₀ p hp0
    · obtain ⟨k, rfl⟩ : ∃ k, p = 4 * n + k := ⟨p - 4 * n, by omega⟩
      rw [h_res_shift v₀ tl hv₀ k, h_res_shift v₀ [true, false, true] hv₀ k]
      have hk3 : k / 4 < 3 := by omega
      have hkne : k / 4 ≠ idx := by omega
      dsimp only [sigmaResFlat]
      rw [htl (k / 4) hk3 hkne]

  have step_arc : ∀ (D : PlanarDiagram) (v : List Bool) {a b c : ℕ},
      Relation.ReflTransGen (PortStepRel D v) a b →
      sigmaArcFlat D b = c →
      Relation.ReflTransGen (PortStepRel D v) a c := by
    intro D v a b c hab hbc
    exact hab.tail (Or.inl hbc.symm)

  have step_res_k : ∀ (D : PlanarDiagram) (v₀ tl : List Bool), v₀.length = n →
      ∀ {a k₁ k₂ : ℕ},
        Relation.ReflTransGen (PortStepRel D (v₀ ++ tl)) a (4 * n + k₁) →
        sigmaResFlat tl k₁ = k₂ →
        Relation.ReflTransGen (PortStepRel D (v₀ ++ tl)) a (4 * n + k₂) := by
    intro D v₀ tl hv₀ a k₁ k₂ hab hk
    refine hab.tail (Or.inr ?_)
    rw [h_res_shift v₀ tl hv₀ k₁, hk]

  have single_side : ∀ (M : CheckerboardLink) (extM loopList : List ℕ) (p_em : ℕ),
      LinkDiagramCombinatorics M →
      M.crossings.length = n + 3 →
      loopList.Nodup →
      (∀ p ∈ loopList, 4 * n < p ∧ p < 4 * (n + 3)) →
      (∀ p ∈ extM, p < 4 * (n + 3)) →
      (∀ p < 4 * (n + 3), (p ∈ extM ∧ p ∉ loopList) ∨ (p ∈ loopList ∧ p ∉ extM)) →
      4 * n ∈ extM → 4 * n + 3 ∈ extM → 4 * n + 1 ∈ loopList → 4 * n + 2 ∈ loopList →
      4 * n + 8 ∈ loopList → 4 * n + 11 ∈ loopList → 4 * n + 9 ∈ extM → 4 * n + 10 ∈ extM →
      ((4 * n + 4 ∈ loopList ∧ 4 * n + 5 ∈ loopList ∧
        p_em = 4 * n + 6 ∧ 4 * n + 6 ∈ extM ∧ 4 * n + 7 ∈ extM) ∨
       (4 * n + 6 ∈ loopList ∧ 4 * n + 7 ∈ loopList ∧
        p_em = 4 * n + 4 ∧ 4 * n + 4 ∈ extM ∧ 4 * n + 5 ∈ extM)) →
      (∀ x ∈ loopList, sigmaArcFlat M.crossings x ∈ loopList) →
      (∀ v₀ : List Bool, v₀.length = n →
        let D := M.crossings
        let v₀₀₁ := v₀ ++ [false, false, true]
        let v₁₀₁ := v₀ ++ [true, false, true]
        let v₁₁₁ := v₀ ++ [true, true, true]
        let v₁₀₀ := v₀ ++ [true, false, false]
        (∀ q ∈ loopList, Relation.ReflTransGen (PortStepRel D v₁₀₁) (4 * n + 1) q) ∧
        (∀ q ∈ loopList, Relation.ReflTransGen (PortStepRel D v₀₀₁) (4 * n) q) ∧
        (∀ j < 4, Relation.ReflTransGen (PortStepRel D v₀₀₁) (4 * n) (4 * n + j)) ∧
        (∀ q ∈ loopList, Relation.ReflTransGen (PortStepRel D v₁₁₁) (4 * n + 4) q) ∧
        (∀ j < 4, Relation.ReflTransGen (PortStepRel D v₁₁₁) (4 * n + 4) (4 * (n + 1) + j)) ∧
        (∀ q ∈ loopList, Relation.ReflTransGen (PortStepRel D v₁₀₀) (4 * n + 8) q) ∧
        (∀ j < 4, Relation.ReflTransGen (PortStepRel D v₁₀₀) (4 * n + 8) (4 * (n + 2) + j))) →
      R3SingleSideCircleSpec n M extM loopList p_em := by
    intro M extM loopList p_em hComb hLen hLoopNodup hLoopBnd hExtBnd hPart
      he0 he3 hl1 hl2 hl8 hl11 he9 he10 hMid hArcLoopFwd hChains
    let D := M.crossings
    let N := 4 * (n + 3)
    have h4Len : 4 * D.length = N := by dsimp only [D, N]; rw [hLen]
    rcases hComb with ⟨_, hArcInv, hArcLt₀, _, hRes₀, _, _, hCirc₀, hSymm₀, hTrans₀, hReps₀, _⟩
    have hArcLt : ∀ p : ℕ, p < N ↔ sigmaArcFlat D p < N := by
      intro p; exact h4Len ▸ hArcLt₀ p
    have hResInv : ∀ (v : List Bool) (p : ℕ), sigmaResFlat v (sigmaResFlat v p) = p :=
      fun v p => (hRes₀ v p).1
    have hResLt : ∀ (v : List Bool) (p : ℕ), p < N ↔ sigmaResFlat v p < N := by
      intro v p; exact h4Len ▸ (hRes₀ v p).2
    have hSameIff : ∀ (v : List Bool) (p : ℕ), p < N → ∀ q : ℕ,
        sameCircleFlat D v p q = true ↔ q < N ∧ Relation.ReflTransGen (PortStepRel D v) p q := by
      intro v p hp q
      exact (h4Len ▸ hCirc₀ v p (h4Len.symm ▸ hp) q)
    have hSameRefl : ∀ (v : List Bool) (p : ℕ), p < N → sameCircleFlat D v p p = true := by
      intro v p hp
      exact (hSameIff v p hp p).mpr ⟨hp, .refl⟩
    have hSymm' : ∀ (v : List Bool) {p q : ℕ}, p < N → sameCircleFlat D v p q = true →
        q < N ∧ sameCircleFlat D v q p = true := by
      intro v p q hp h
      have hq : q < N := ((hSameIff v p hp q).mp h).1
      refine ⟨hq, ?_⟩
      rw [hSymm₀ v q p (h4Len.symm ▸ hq) (h4Len.symm ▸ hp)]
      exact h
    have hTrans' : ∀ (v : List Bool) {p q r : ℕ}, p < N →
        sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
        sameCircleFlat D v p r = true := by
      intro v p q r hp hpq hqr
      have hq : q < N := ((hSameIff v p hp q).mp hpq).1
      have hr : r < N := ((hSameIff v q hq r).mp hqr).1
      exact hTrans₀ v p q r (h4Len.symm ▸ hp) (h4Len.symm ▸ hq) (h4Len.symm ▸ hr) hpq hqr
    have hDisj : ∀ p : ℕ, p ∈ extM → p ∈ loopList → False := by
      intro p hpE hpL
      rcases hPart p (hExtBnd p hpE) with ⟨_, hnL⟩ | ⟨_, hnE⟩
      · exact hnL hpL
      · exact hnE hpE
    have hExtIffNotLoop : ∀ p < N, p ∈ extM ↔ p ∉ loopList := by
      intro p hp
      rcases hPart p hp with ⟨hpE, hnL⟩ | ⟨hpL, hnE⟩
      · exact ⟨fun _ => hnL, fun _ => hpE⟩
      · exact ⟨fun h => False.elim (hnE h), fun h => False.elim (h hpL)⟩
    have hArcLoop : ∀ p : ℕ, p ∈ loopList ↔ sigmaArcFlat D p ∈ loopList := by
      intro p
      refine ⟨hArcLoopFwd p, fun h => ?_⟩
      have h' := hArcLoopFwd (sigmaArcFlat D p) h
      rwa [hArcInv p] at h'
    have hArcBoth : ∀ p < N,
        (p ∈ loopList ↔ sigmaArcFlat D p ∈ loopList) ∧
        (p ∈ extM ↔ sigmaArcFlat D p ∈ extM) := by
      intro p hp
      refine ⟨hArcLoop p, ?_⟩
      rw [hExtIffNotLoop p hp, hExtIffNotLoop (sigmaArcFlat D p) ((hArcLt p).mp hp)]
      exact not_congr (hArcLoop p)
    have hMemReps : ∀ (v : List Bool) (r : ℕ),
        r ∈ circleRepsFlat D v ↔ r < N ∧ ∀ q : ℕ, sameCircleFlat D v r q = true → r ≤ q := by
      intro v r
      unfold circleRepsFlat
      rw [h4Len, List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hr, hfind⟩
        refine ⟨hr, ?_⟩
        rw [List.find?_eq_some_iff_append] at hfind
        rcases hfind with ⟨_, as, bs, heq, ha⟩
        have has_lt : as.length < N := by
          have hlen := congrArg List.length heq
          simp at hlen
          omega
        have has_eq : as.length = r := by
          have hget := congrArg (fun l : List ℕ => l[as.length]?) heq
          rw [List.getElem?_range has_lt, List.getElem?_append_right (le_refl _),
            Nat.sub_self] at hget
          simpa using hget
        intro q hsq
        by_contra hlt
        have hqr : q ∈ as := by
          have hget := congrArg (fun l : List ℕ => l[q]?) heq
          rw [List.getElem?_range (by omega), List.getElem?_append_left (by omega)] at hget
          exact List.mem_of_getElem? hget.symm
        have hnot := ha q hqr
        simp [hsq] at hnot
      · rintro ⟨hr, hmin⟩
        refine ⟨hr, ?_⟩
        rw [List.find?_eq_some_iff_append]
        refine ⟨hSameRefl v r hr, List.range r, (List.range N).drop (r + 1), ?_, ?_⟩
        · have hsplit := (List.take_append_drop r (List.range N)).symm
          rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hr),
            List.drop_eq_getElem_cons (by simpa using hr)] at hsplit
          simpa using hsplit
        · intro a ha
          rw [List.mem_range] at ha
          cases hPa : sameCircleFlat D v r a
          · rfl
          · have := hmin a hPa
            omega

    refine ⟨hLen, hLoopNodup, hLoopBnd, hExtBnd, hPart,
      he0, he3, hl1, hl2, hl8, hl11, he9, he10, hMid, hArcBoth, ?_⟩
    intro v₀ hv₀
    let v₀₀₁ := v₀ ++ [false, false, true]
    let v₁₀₁ := v₀ ++ [true, false, true]
    let v₁₁₁ := v₀ ++ [true, true, true]
    let v₁₀₀ := v₀ ++ [true, false, false]
    obtain ⟨hCh101, hCh001L, hCh001C, hCh111L, hCh111C, hCh100L, hCh100C⟩ := hChains v₀ hv₀

    have hResLoopFwd : ∀ x ∈ loopList, sigmaResFlat v₁₀₁ x ∈ loopList := by
      intro x hx
      have hxb := hLoopBnd x hx
      have hxne : x ∉ extM := fun he => hDisj x he hx
      have hk : x = 4 * n + 1 ∨ x = 4 * n + 2 ∨ x = 4 * n + 3 ∨ x = 4 * n + 4 ∨
          x = 4 * n + 5 ∨ x = 4 * n + 6 ∨ x = 4 * n + 7 ∨ x = 4 * n + 8 ∨
          x = 4 * n + 9 ∨ x = 4 * n + 10 ∨ x = 4 * n + 11 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h_res_shift v₀ [true, false, true] hv₀ 1]; exact hl2
      · rw [h_res_shift v₀ [true, false, true] hv₀ 2]; exact hl1
      · exact False.elim (hxne he3)
      · rcases hMid with ⟨_, h5, _, _, _⟩ | ⟨_, _, _, h4e, _⟩
        · rw [h_res_shift v₀ [true, false, true] hv₀ 4]; exact h5
        · exact False.elim (hxne h4e)
      · rcases hMid with ⟨h4, _, _, _, _⟩ | ⟨_, _, _, _, h5e⟩
        · rw [h_res_shift v₀ [true, false, true] hv₀ 5]; exact h4
        · exact False.elim (hxne h5e)
      · rcases hMid with ⟨_, _, _, h6e, _⟩ | ⟨_, h7, _, _, _⟩
        · exact False.elim (hxne h6e)
        · rw [h_res_shift v₀ [true, false, true] hv₀ 6]; exact h7
      · rcases hMid with ⟨_, _, _, _, h7e⟩ | ⟨h6, _, _, _, _⟩
        · exact False.elim (hxne h7e)
        · rw [h_res_shift v₀ [true, false, true] hv₀ 7]; exact h6
      · rw [h_res_shift v₀ [true, false, true] hv₀ 8]; exact hl11
      · exact False.elim (hxne he9)
      · exact False.elim (hxne he10)
      · rw [h_res_shift v₀ [true, false, true] hv₀ 11]; exact hl8

    have hResLoop : ∀ p : ℕ, p ∈ loopList ↔ sigmaResFlat v₁₀₁ p ∈ loopList := by
      intro p
      refine ⟨hResLoopFwd p, fun h => ?_⟩
      have h' := hResLoopFwd (sigmaResFlat v₁₀₁ p) h
      rwa [hResInv v₁₀₁ p] at h'

    have hResExt : ∀ p < N, p ∈ extM ↔ sigmaResFlat v₁₀₁ p ∈ extM := by
      intro p hp
      rw [hExtIffNotLoop p hp, hExtIffNotLoop (sigmaResFlat v₁₀₁ p) ((hResLt v₁₀₁ p).mp hp)]
      exact not_congr (hResLoop p)

    have hWalkLoop : ∀ {x y : ℕ},
        Relation.ReflTransGen (PortStepRel D v₁₀₁) x y → x ∈ loopList → y ∈ loopList := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hstep _ ih =>
        intro hx
        apply ih
        rcases hstep with rfl | rfl
        · exact (hArcLoop _).mp hx
        · exact (hResLoop _).mp hx

    have hWalkExt : ∀ {x y : ℕ},
        Relation.ReflTransGen (PortStepRel D v₁₀₁) x y → x ∈ extM → y ∈ extM := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hstep _ ih =>
        intro hx
        apply ih
        have hxlt : _ < N := hExtBnd _ hx
        rcases hstep with rfl | rfl
        · exact (hArcBoth _ hxlt).2.mp hx
        · exact (hResExt _ hxlt).mp hx

    have hV1 : ∀ q : ℕ, (circleOfFlat D v₁₀₁ (4 * n + 1)).contains q = loopList.contains q := by
      intro q
      apply Bool.eq_iff_iff.mpr
      change sameCircleFlat D v₁₀₁ (4 * n + 1) q = true ↔ loopList.contains q = true
      rw [hSameIff v₁₀₁ (4 * n + 1) (by dsimp only [N]; omega) q, List.contains_iff_mem]
      constructor
      · rintro ⟨_, hw⟩
        exact hWalkLoop hw hl1
      · intro hq
        exact ⟨(hLoopBnd q hq).2, hCh101 q hq⟩

    have hV2 : ∀ p < N, p ∈ loopList ↔ sigmaResFlat v₁₀₁ p ∈ loopList :=
      fun p _ => hResLoop p

    have hV3 : 4 * n + 1 ∈ circleRepsFlat D v₁₀₁ := by
      rw [hMemReps]
      refine ⟨by dsimp only [N]; omega, ?_⟩
      intro q hsq
      have hqL : q ∈ loopList := by
        have h := hV1 q
        change sameCircleFlat D v₁₀₁ (4 * n + 1) q = loopList.contains q at h
        rw [hsq] at h
        exact List.contains_iff_mem.mp h.symm
      have := (hLoopBnd q hqL).1
      omega

    have hV4 : sameCircleFlat D v₁₀₁ (4 * n) (4 * n + 3) = true := by
      rw [hSameIff v₁₀₁ (4 * n) (by dsimp only [N]; omega)]
      refine ⟨by dsimp only [N]; omega, Relation.ReflTransGen.single (Or.inr ?_)⟩
      exact (h_res_shift v₀ [true, false, true] hv₀ 0).symm

    have hV5 : sameCircleFlat D v₁₀₁ (4 * n + 9) (4 * n + 10) = true := by
      rw [hSameIff v₁₀₁ (4 * n + 9) (by dsimp only [N]; omega)]
      refine ⟨by dsimp only [N]; omega, Relation.ReflTransGen.single (Or.inr ?_)⟩
      exact (h_res_shift v₀ [true, false, true] hv₀ 9).symm

    have hV9 : ∀ q : ℕ, (circleOfFlat D v₁₀₁ (4 * n)).contains q = true → q ∉ loopList := by
      intro q hq hqL
      change sameCircleFlat D v₁₀₁ (4 * n) q = true at hq
      have hw := ((hSameIff v₁₀₁ (4 * n) (by dsimp only [N]; omega) q).mp hq).2
      exact hDisj q (hWalkExt hw he0) hqL

    have hV19 : ∀ q : ℕ, (circleOfFlat D v₁₀₁ (4 * n + 9)).contains q = true → q ∉ loopList := by
      intro q hq hqL
      change sameCircleFlat D v₁₀₁ (4 * n + 9) q = true at hq
      have hw := ((hSameIff v₁₀₁ (4 * n + 9) (by dsimp only [N]; omega) q).mp hq).2
      exact hDisj q (hWalkExt hw he9) hqL

    have hV12 : sameCircleFlat D v₁₀₁ (4 * n + 4) (4 * n + 6) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have hw := ((hSameIff v₁₀₁ (4 * n + 4) (by dsimp only [N]; omega) (4 * n + 6)).mp h).2
      rcases hMid with ⟨h4L, _, _, h6E, _⟩ | ⟨h6L, _, _, h4E, _⟩
      · exact hDisj (4 * n + 6) h6E (hWalkLoop hw h4L)
      · exact hDisj (4 * n + 6) (hWalkExt hw h4E) h6L

    have hV17 : ∀ q : ℕ, (circleOfFlat D v₁₀₁ (4 * n + 8)).contains q = loopList.contains q := by
      have h18 : sameCircleFlat D v₁₀₁ (4 * n + 1) (4 * n + 8) = true := by
        have h := hV1 (4 * n + 8)
        change sameCircleFlat D v₁₀₁ (4 * n + 1) (4 * n + 8) = loopList.contains (4 * n + 8) at h
        rw [h, List.contains_iff_mem]
        exact hl8
      have h81 : sameCircleFlat D v₁₀₁ (4 * n + 8) (4 * n + 1) = true :=
        (hSymm' v₁₀₁ (by dsimp only [N]; omega) h18).2
      intro q
      apply Bool.eq_iff_iff.mpr
      rw [← hV1 q]
      change sameCircleFlat D v₁₀₁ (4 * n + 8) q = true ↔
        sameCircleFlat D v₁₀₁ (4 * n + 1) q = true
      exact ⟨fun h => hTrans' v₁₀₁ (by dsimp only [N]; omega) h18 h,
             fun h => hTrans' v₁₀₁ (by dsimp only [N]; omega) h81 h⟩

    have h_alt_bridge : ∀ (v_alt : List Bool) (r_flip p_anc p_start : ℕ),
        (∀ p < N, p / 4 ≠ r_flip → sigmaResFlat v_alt p = sigmaResFlat v₁₀₁ p) →
        (∀ j < 4, 4 * r_flip + j ∈ loopList ∨ 4 * r_flip + j = p_anc ∨
          4 * r_flip + j = sigmaResFlat v₁₀₁ p_anc) →
        p_anc ∈ extM →
        (∃ j₀ < 4, 4 * r_flip + j₀ = p_anc) →
        p_start < N →
        (p_start ∈ loopList ∨ p_start = p_anc) →
        (∀ q ∈ loopList, Relation.ReflTransGen (PortStepRel D v_alt) p_start q) →
        (∀ j < 4, Relation.ReflTransGen (PortStepRel D v_alt) p_start (4 * r_flip + j)) →
        (∀ p ∈ extM, ∀ q ∈ extM, sameCircleFlat D v_alt p q = sameCircleFlat D v₁₀₁ p q) ∧
        (∀ q : ℕ, (circleOfFlat D v_alt p_start).contains q = true ↔
          q ∈ loopList ∨ sameCircleFlat D v₁₀₁ p_anc q = true) := by
      intro v_alt r_flip p_anc p_start hOff hCov hAncExt hAncAt hStLt hSt hReachLoop hReachCr
      have hAncLt : p_anc < N := hExtBnd p_anc hAncExt
      have hAncNotLoop : p_anc ∉ loopList := fun h => hDisj p_anc hAncExt h
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := hAncAt
      have hr_lt : r_flip < n + 3 := by dsimp only [N] at hAncLt; omega
      have hSameStLoop : ∀ q ∈ loopList, sameCircleFlat D v_alt p_start q = true := by
        intro q hq
        exact (hSameIff v_alt p_start hStLt q).mpr ⟨(hLoopBnd q hq).2, hReachLoop q hq⟩
      have hSameStCr : ∀ j < 4, sameCircleFlat D v_alt p_start (4 * r_flip + j) = true := by
        intro j hj
        exact (hSameIff v_alt p_start hStLt (4 * r_flip + j)).mpr
          ⟨by dsimp only [N]; omega, hReachCr j hj⟩
      have hSameStAnc : sameCircleFlat D v_alt p_start p_anc = true := by
        rw [← hj₀_eq]
        exact hSameStCr j₀ hj₀

      have hFwdExt : ∀ {x y : ℕ},
          Relation.ReflTransGen (PortStepRel D v₁₀₁) x y → x ∈ extM →
            sameCircleFlat D v_alt x y = true := by
        intro x y hxy
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro hx
          exact hSameRefl v_alt _ (hExtBnd _ hx)
        | @head a b hstep _ ih =>
          intro ha
          have ha_lt : a < N := hExtBnd a ha
          have hb : b ∈ extM := hWalkExt (.single hstep) ha
          have hb_lt : b < N := hExtBnd b hb
          refine hTrans' v_alt ha_lt ?_ (ih hb)
          rcases hstep with rfl | hres
          · exact (hSameIff v_alt a ha_lt _).mpr ⟨hb_lt, .single (Or.inl rfl)⟩
          · by_cases hdiv : a / 4 = r_flip
            · have ha_eq : a = 4 * r_flip + a % 4 := by omega
              have hb_div : b / 4 = r_flip := by rw [hres, h_res_div4, hdiv]
              have hb_eq : b = 4 * r_flip + b % 4 := by omega
              have hsa : sameCircleFlat D v_alt p_start a = true := by
                rw [ha_eq]; exact hSameStCr (a % 4) (by omega)
              have hsb : sameCircleFlat D v_alt p_start b = true := by
                rw [hb_eq]; exact hSameStCr (b % 4) (by omega)
              exact hTrans' v_alt ha_lt (hSymm' v_alt hStLt hsa).2 hsb
            · exact (hSameIff v_alt a ha_lt b).mpr
                ⟨hb_lt, .single (Or.inr (hres.trans (hOff a ha_lt hdiv).symm))⟩

      let π : ℕ → ℕ := fun x => if x ∈ loopList then p_anc else x
      have hPiLt : ∀ x < N, π x < N := by
        intro x hx; dsimp only [π]; split_ifs <;> assumption
      have hPiExt : ∀ x ∈ extM, π x = x := by
        intro x hx; dsimp only [π]; exact if_neg (fun h => hDisj x hx h)
      have hPiSt : π p_start = p_anc := by
        dsimp only [π]
        rcases hSt with hL | rfl
        · exact if_pos hL
        · exact if_neg hAncNotLoop
      have hPiCrAnc : ∀ j < 4,
          sameCircleFlat D v₁₀₁ p_anc (π (4 * r_flip + j)) = true ∧
          sameCircleFlat D v₁₀₁ (π (4 * r_flip + j)) p_anc = true := by
        intro j hj
        have hf : sameCircleFlat D v₁₀₁ p_anc (π (4 * r_flip + j)) = true := by
          rcases hCov j hj with hL | heq | hres
          · dsimp only [π]; rw [if_pos hL]; exact hSameRefl v₁₀₁ p_anc hAncLt
          · rw [heq, hPiExt p_anc hAncExt]; exact hSameRefl v₁₀₁ p_anc hAncLt
          · have hre : sigmaResFlat v₁₀₁ p_anc ∈ extM := (hResExt p_anc hAncLt).mp hAncExt
            rw [hres, hPiExt _ hre]
            exact (hSameIff v₁₀₁ p_anc hAncLt _).mpr
              ⟨hExtBnd _ hre, .single (Or.inr rfl)⟩
        exact ⟨hf, (hSymm' v₁₀₁ hAncLt hf).2⟩

      have hStepPi : ∀ {a b : ℕ}, a < N → PortStepRel D v_alt a b →
          b < N ∧ sameCircleFlat D v₁₀₁ (π a) (π b) = true := by
        intro a b ha hstep
        have hb : b < N := by
          rcases hstep with rfl | rfl
          · exact (hArcLt a).mp ha
          · exact (hResLt v_alt a).mp ha
        refine ⟨hb, ?_⟩
        rcases hstep with rfl | hres
        · by_cases haL : a ∈ loopList
          · have hbL : sigmaArcFlat D a ∈ loopList := (hArcLoop a).mp haL
            dsimp only [π]; rw [if_pos haL, if_pos hbL]
            exact hSameRefl v₁₀₁ p_anc hAncLt
          · have hbNL : sigmaArcFlat D a ∉ loopList := fun h => haL ((hArcLoop a).mpr h)
            dsimp only [π]; rw [if_neg haL, if_neg hbNL]
            exact (hSameIff v₁₀₁ a ha _).mpr ⟨hb, .single (Or.inl rfl)⟩
        · by_cases hdiv : a / 4 = r_flip
          · have ha_eq : a = 4 * r_flip + a % 4 := by omega
            have hb_div : b / 4 = r_flip := by rw [hres, h_res_div4, hdiv]
            have hb_eq : b = 4 * r_flip + b % 4 := by omega
            have h1 : sameCircleFlat D v₁₀₁ (π a) p_anc = true := by
              rw [ha_eq]; exact (hPiCrAnc (a % 4) (by omega)).2
            have h2 : sameCircleFlat D v₁₀₁ p_anc (π b) = true := by
              rw [hb_eq]; exact (hPiCrAnc (b % 4) (by omega)).1
            exact hTrans' v₁₀₁ (hPiLt a ha) h1 h2
          · have hb_eq : b = sigmaResFlat v₁₀₁ a := hres.trans (hOff a ha hdiv)
            subst hb_eq
            by_cases haL : a ∈ loopList
            · have hbL : sigmaResFlat v₁₀₁ a ∈ loopList := (hResLoop a).mp haL
              dsimp only [π]; rw [if_pos haL, if_pos hbL]
              exact hSameRefl v₁₀₁ p_anc hAncLt
            · have hbNL : sigmaResFlat v₁₀₁ a ∉ loopList := fun h => haL ((hResLoop a).mpr h)
              dsimp only [π]; rw [if_neg haL, if_neg hbNL]
              exact (hSameIff v₁₀₁ a ha _).mpr ⟨hb, .single (Or.inr rfl)⟩

      have hWalkPi : ∀ {x y : ℕ},
          Relation.ReflTransGen (PortStepRel D v_alt) x y → x < N →
            sameCircleFlat D v₁₀₁ (π x) (π y) = true := by
        intro x y hxy
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro hx
          exact hSameRefl v₁₀₁ _ (hPiLt _ hx)
        | head hstep _ ih =>
          intro ha
          obtain ⟨hb, hab⟩ := hStepPi ha hstep
          exact hTrans' v₁₀₁ (hPiLt _ ha) hab (ih hb)

      have hExtEq : ∀ p ∈ extM, ∀ q ∈ extM,
          sameCircleFlat D v_alt p q = sameCircleFlat D v₁₀₁ p q := by
        intro p hp q hq
        have hp_lt : p < N := hExtBnd p hp
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro h
          have hw := ((hSameIff v_alt p hp_lt q).mp h).2
          have hpi := hWalkPi hw hp_lt
          rwa [hPiExt p hp, hPiExt q hq] at hpi
        · intro h
          have hw := ((hSameIff v₁₀₁ p hp_lt q).mp h).2
          exact hFwdExt hw hp

      refine ⟨hExtEq, ?_⟩
      intro q
      change sameCircleFlat D v_alt p_start q = true ↔
        q ∈ loopList ∨ sameCircleFlat D v₁₀₁ p_anc q = true
      constructor
      · intro h
        by_cases hqL : q ∈ loopList
        · exact Or.inl hqL
        · right
          have hw := ((hSameIff v_alt p_start hStLt q).mp h).2
          have hpi := hWalkPi hw hStLt
          have hpi_q : π q = q := if_neg hqL
          rwa [hPiSt, hpi_q] at hpi
      · rintro (hqL | hsq)
        · exact hSameStLoop q hqL
        · have hw := ((hSameIff v₁₀₁ p_anc hAncLt q).mp hsq).2
          have hqE : q ∈ extM := hWalkExt hw hAncExt
          have h_alt_anc_q : sameCircleFlat D v_alt p_anc q = true := by
            rwa [hExtEq p_anc hAncExt q hqE]
          exact hTrans' v_alt hStLt hSameStAnc h_alt_anc_q

    have hBr001 := h_alt_bridge v₀₀₁ n (4 * n) (4 * n)
      (by
        intro p hp hne
        exact h_res_off v₀ [false, false, true] 0 hv₀
          (fun i hi hne0 => by
            have h : i = 1 ∨ i = 2 := by omega
            rcases h with rfl | rfl <;> rfl)
          p hp (by omega))
      (by
        intro j hj
        have h3 : sigmaResFlat v₁₀₁ (4 * n) = 4 * n + 3 :=
          h_res_shift v₀ [true, false, true] hv₀ 0
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl hl1
        · exact Or.inl hl2
        · exact Or.inr (Or.inr h3.symm))
      he0 ⟨0, by omega, by omega⟩ (by dsimp only [N]; omega) (Or.inr rfl) hCh001L hCh001C

    have hBr111 := h_alt_bridge v₁₁₁ (n + 1) p_em (4 * n + 4)
      (by
        intro p hp hne
        exact h_res_off v₀ [true, true, true] 1 hv₀
          (fun i hi hne1 => by
            have h : i = 0 ∨ i = 2 := by omega
            rcases h with rfl | rfl <;> rfl)
          p hp hne)
      (by
        intro j hj
        rcases hMid with ⟨h4L, h5L, rfl, _, _⟩ | ⟨h6L, h7L, rfl, _, _⟩
        · have h7 : sigmaResFlat v₁₀₁ (4 * n + 6) = 4 * n + 7 :=
            h_res_shift v₀ [true, false, true] hv₀ 6
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inl (by simpa [show 4 * (n + 1) + 0 = 4 * n + 4 by omega] using h4L)
          · exact Or.inl (by simpa [show 4 * (n + 1) + 1 = 4 * n + 5 by omega] using h5L)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
        · have h5 : sigmaResFlat v₁₀₁ (4 * n + 4) = 4 * n + 5 :=
            h_res_shift v₀ [true, false, true] hv₀ 4
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inl (by simpa [show 4 * (n + 1) + 2 = 4 * n + 6 by omega] using h6L)
          · exact Or.inl (by simpa [show 4 * (n + 1) + 3 = 4 * n + 7 by omega] using h7L))
      (by rcases hMid with ⟨_, _, rfl, h6E, _⟩ | ⟨_, _, rfl, h4E, _⟩ <;> assumption)
      (by
        rcases hMid with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩
        · exact ⟨2, by omega, by omega⟩
        · exact ⟨0, by omega, by omega⟩)
      (by dsimp only [N]; omega)
      (by
        rcases hMid with ⟨h4L, _, _, _, _⟩ | ⟨_, _, rfl, _, _⟩
        · exact Or.inl h4L
        · exact Or.inr rfl)
      hCh111L hCh111C

    have hBr100 := h_alt_bridge v₁₀₀ (n + 2) (4 * n + 9) (4 * n + 8)
      (by
        intro p hp hne
        exact h_res_off v₀ [true, false, false] 2 hv₀
          (fun i hi hne2 => by
            have h : i = 0 ∨ i = 1 := by omega
            rcases h with rfl | rfl <;> rfl)
          p hp hne)
      (by
        intro j hj
        have h10 : sigmaResFlat v₁₀₁ (4 * n + 9) = 4 * n + 10 :=
          h_res_shift v₀ [true, false, true] hv₀ 9
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inl (by simpa [show 4 * (n + 2) + 0 = 4 * n + 8 by omega] using hl8)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl (by simpa [show 4 * (n + 2) + 3 = 4 * n + 11 by omega] using hl11))
      he9 ⟨1, by omega, by omega⟩ (by dsimp only [N]; omega) (Or.inl hl8) hCh100L hCh100C

    have hV6 : ∀ p ∈ extM, ∀ q ∈ extM,
        sameCircleFlat D v₀₀₁ p q = sameCircleFlat D v₁₀₁ p q ∧
        sameCircleFlat D v₁₁₁ p q = sameCircleFlat D v₁₀₁ p q ∧
        sameCircleFlat D v₁₀₀ p q = sameCircleFlat D v₁₀₁ p q :=
      fun p hp q hq => ⟨hBr001.1 p hp q hq, hBr111.1 p hp q hq, hBr100.1 p hp q hq⟩

    have hV8 : ∀ q : ℕ, (circleOfFlat D v₀₀₁ (4 * n)).contains q = true ↔
        q ∈ loopList ∨ sameCircleFlat D v₁₀₁ (4 * n) q = true := hBr001.2

    have hV7 : sameCircleFlat D v₀₀₁ (4 * n) (4 * n + 2) = true :=
      (hV8 (4 * n + 2)).mpr (Or.inl hl2)

    have hV13 : ∀ q : ℕ, (circleOfFlat D v₁₁₁ (4 * n + 4)).contains q = true ↔
        q ∈ loopList ∨ sameCircleFlat D v₁₀₁ p_em q = true := hBr111.2

    have hV14 : ∀ j < 4, (circleOfFlat D v₁₁₁ (4 * n + 4)).contains (4 * (n + 1) + j) = true := by
      intro j hj
      exact (hSameIff v₁₁₁ (4 * n + 4) (by dsimp only [N]; omega) _).mpr
        ⟨by dsimp only [N]; omega, hCh111C j hj⟩

    have hV18 : ∀ q : ℕ, (circleOfFlat D v₁₀₀ (4 * n + 8)).contains q = true ↔
        q ∈ loopList ∨ sameCircleFlat D v₁₀₁ (4 * n + 9) q = true := hBr100.2

    have hV16 : sameCircleFlat D v₁₀₀ (4 * n + 8) (4 * n + 10) = true := by
      have h := (hSameIff v₁₀₀ (4 * n + 8) (by dsimp only [N]; omega) (4 * (n + 2) + 2)).mpr
        ⟨by dsimp only [N]; omega, hCh100C 2 (by omega)⟩
      simpa [show 4 * (n + 2) + 2 = 4 * n + 10 by omega] using h

    have hV10 : ∀ r ∈ circleRepsFlat D v₀₀₁, r ∈ extM := by
      intro r hr
      obtain ⟨hr_lt, hmin⟩ := (hMemReps v₀₀₁ r).mp hr
      rw [hExtIffNotLoop r hr_lt]
      intro hrL
      have h0r : sameCircleFlat D v₀₀₁ (4 * n) r = true := (hV8 r).mpr (Or.inl hrL)
      have hr0 : sameCircleFlat D v₀₀₁ r (4 * n) = true :=
        (hSymm' v₀₀₁ (by dsimp only [N]; omega) h0r).2
      have := hmin (4 * n) hr0
      have := (hLoopBnd r hrL).1
      omega

    have hLoopRep101 : ∀ r ∈ loopList, r ∈ circleRepsFlat D v₁₀₁ → r = 4 * n + 1 := by
      intro r hrL hrRep
      obtain ⟨_, hmin⟩ := (hMemReps v₁₀₁ r).mp hrRep
      have h1r : sameCircleFlat D v₁₀₁ (4 * n + 1) r = true := by
        have h := hV1 r
        change sameCircleFlat D v₁₀₁ (4 * n + 1) r = loopList.contains r at h
        rw [h, List.contains_iff_mem]
        exact hrL
      have hr1 : sameCircleFlat D v₁₀₁ r (4 * n + 1) = true :=
        (hSymm' v₁₀₁ (by dsimp only [N]; omega) h1r).2
      have := hmin (4 * n + 1) hr1
      have := (hLoopBnd r hrL).1
      omega

    have hV11 : (circleRepsFlat D v₁₀₁).Perm ((4 * n + 1) :: circleRepsFlat D v₀₀₁) := by
      have hNodupRhs : ((4 * n + 1) :: circleRepsFlat D v₀₀₁).Nodup :=
        List.nodup_cons.mpr ⟨fun h => hDisj (4 * n + 1) (hV10 _ h) hl1, (hReps₀ v₀₀₁).1⟩
      apply (List.perm_ext_iff_of_nodup (hReps₀ v₁₀₁).1 hNodupRhs).mpr
      intro r
      rw [List.mem_cons]
      by_cases hrL : r ∈ loopList
      · have hr_not001 : r ∉ circleRepsFlat D v₀₀₁ := fun h => hDisj r (hV10 r h) hrL
        constructor
        · intro hr101
          exact Or.inl (hLoopRep101 r hrL hr101)
        · rintro (rfl | hr001)
          · exact hV3
          · exact False.elim (hr_not001 hr001)
      · have hr_ne1 : r ≠ 4 * n + 1 := fun h => hrL (h ▸ hl1)
        rw [hMemReps v₁₀₁ r, hMemReps v₀₀₁ r]
        by_cases hr_lt : r < N
        · have hrE : r ∈ extM := (hExtIffNotLoop r hr_lt).mpr hrL
          constructor
          · rintro ⟨_, hmin101⟩
            refine Or.inr ⟨hr_lt, ?_⟩
            intro q hsq001
            have hq_lt : q < N := ((hSameIff v₀₀₁ r hr_lt q).mp hsq001).1
            by_cases hqL : q ∈ loopList
            · have h0q : sameCircleFlat D v₀₀₁ (4 * n) q = true := (hV8 q).mpr (Or.inl hqL)
              have hq0 : sameCircleFlat D v₀₀₁ q (4 * n) = true :=
                (hSymm' v₀₀₁ (by dsimp only [N]; omega) h0q).2
              have hr0_001 : sameCircleFlat D v₀₀₁ r (4 * n) = true :=
                hTrans' v₀₀₁ hr_lt hsq001 hq0
              have hr0_101 : sameCircleFlat D v₁₀₁ r (4 * n) = true := by
                rwa [← hBr001.1 r hrE (4 * n) he0]
              have := hmin101 (4 * n) hr0_101
              have := (hLoopBnd q hqL).1
              omega
            · have hqE : q ∈ extM := (hExtIffNotLoop q hq_lt).mpr hqL
              have hsq101 : sameCircleFlat D v₁₀₁ r q = true := by
                rwa [← hBr001.1 r hrE q hqE]
              exact hmin101 q hsq101
          · rintro (rfl | ⟨_, hmin001⟩)
            · exact False.elim (hr_ne1 rfl)
            · refine ⟨hr_lt, ?_⟩
              intro q hsq101
              have hw := ((hSameIff v₁₀₁ r hr_lt q).mp hsq101).2
              have hqE : q ∈ extM := hWalkExt hw hrE
              have hsq001 : sameCircleFlat D v₀₀₁ r q = true := by
                rwa [hBr001.1 r hrE q hqE]
              exact hmin001 q hsq001
        · simp [hr_ne1, hr_lt]

    have hV15 : ∃ (r_em : ℕ) (otherReps : List ℕ),
        r_em ∈ extM ∧
        sameCircleFlat D v₁₀₁ p_em r_em = true ∧
        (∀ r ∈ otherReps, r ∈ extM ∧ (circleOfFlat D v₁₁₁ (4 * n + 4)).contains r = false) ∧
        (circleRepsFlat D v₁₀₁).Perm ((4 * n + 1) :: r_em :: otherReps) ∧
        (circleRepsFlat D v₁₁₁).Perm (min (4 * n + 1) r_em :: otherReps) := by
      have hp_em_ext : p_em ∈ extM := by
        rcases hMid with ⟨_, _, rfl, h6E, _⟩ | ⟨_, _, rfl, h4E, _⟩ <;> assumption
      have hp_em_lt : p_em < N := hExtBnd p_em hp_em_ext
      obtain ⟨r_em, ⟨hr_em_rep, hr_em_same⟩, hr_em_uniq⟩ :=
        (hReps₀ v₁₀₁).2.2 p_em (h4Len.symm ▸ hp_em_lt)
      have hr_em_ext : r_em ∈ extM :=
        hWalkExt (((hSameIff v₁₀₁ p_em hp_em_lt r_em).mp hr_em_same).2) hp_em_ext
      have hr_em_lt : r_em < N := hExtBnd r_em hr_em_ext
      have hr_em_ne1 : r_em ≠ 4 * n + 1 := fun h => hDisj r_em hr_em_ext (h ▸ hl1)
      let otherReps := (circleRepsFlat D v₁₀₁).filter (fun r => decide (r ≠ 4 * n + 1 ∧ r ≠ r_em))
      have hOtherProps : ∀ r ∈ otherReps,
          r ∈ extM ∧ (circleOfFlat D v₁₁₁ (4 * n + 4)).contains r = false := by
        intro r hr
        simp only [otherReps, List.mem_filter, decide_eq_true_eq] at hr
        rcases hr with ⟨hrRep, hr_ne1, hr_ne_em⟩
        have hr_lt : r < N := ((hMemReps v₁₀₁ r).mp hrRep).1
        have hrNL : r ∉ loopList := fun hL => hr_ne1 (hLoopRep101 r hL hrRep)
        have hrE : r ∈ extM := (hExtIffNotLoop r hr_lt).mpr hrNL
        refine ⟨hrE, Bool.eq_false_iff.mpr ?_⟩
        intro hcm
        rcases (hV13 r).mp hcm with hL | hsem
        · exact hrNL hL
        · exact hr_ne_em (hr_em_uniq r ⟨hrRep, hsem⟩)
      have hOtherNodup : otherReps.Nodup := ((hReps₀ v₁₀₁).1).filter _
      have h1_not_other : 4 * n + 1 ∉ otherReps := by
        simp [otherReps]
      have hem_not_other : r_em ∉ otherReps := by
        simp [otherReps]
      have hPerm101 : (circleRepsFlat D v₁₀₁).Perm ((4 * n + 1) :: r_em :: otherReps) := by
        have hNodupR : ((4 * n + 1) :: r_em :: otherReps).Nodup :=
          List.nodup_cons.mpr ⟨by simp [hr_em_ne1.symm, h1_not_other],
            List.nodup_cons.mpr ⟨hem_not_other, hOtherNodup⟩⟩
        apply (List.perm_ext_iff_of_nodup (hReps₀ v₁₀₁).1 hNodupR).mpr
        intro r
        simp only [otherReps, List.mem_cons, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro hr
          by_cases h1 : r = 4 * n + 1
          · exact Or.inl h1
          · by_cases h2 : r = r_em
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨hr, h1, h2⟩)
        · rintro (rfl | rfl | ⟨hr, _, _⟩)
          · exact hV3
          · exact hr_em_rep
          · exact hr
      let m := min (4 * n + 1) r_em
      have hm_cm : (circleOfFlat D v₁₁₁ (4 * n + 4)).contains m = true := by
        rw [hV13 m]
        by_cases hle : 4 * n + 1 ≤ r_em
        · dsimp only [m]; rw [Nat.min_eq_left hle]; exact Or.inl hl1
        · dsimp only [m]; rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; exact Or.inr hr_em_same
      have hm_lt : m < N := (hSymm' v₁₁₁ (by dsimp only [N]; omega) hm_cm).1
      have hm_symm : sameCircleFlat D v₁₁₁ m (4 * n + 4) = true :=
        (hSymm' v₁₁₁ (by dsimp only [N]; omega) hm_cm).2
      have hm_rep : m ∈ circleRepsFlat D v₁₁₁ := by
        rw [hMemReps v₁₁₁ m]
        refine ⟨hm_lt, ?_⟩
        intro q hmq
        have h4q : (circleOfFlat D v₁₁₁ (4 * n + 4)).contains q = true :=
          hTrans' v₁₁₁ (by dsimp only [N]; omega) hm_cm hmq
        rcases (hV13 q).mp h4q with hqL | hsq_em
        · have := (hLoopBnd q hqL).1
          dsimp only [m]
          omega
        · have hrem_pem : sameCircleFlat D v₁₀₁ r_em p_em = true :=
            (hSymm' v₁₀₁ hp_em_lt hr_em_same).2
          have hrem_q : sameCircleFlat D v₁₀₁ r_em q = true :=
            hTrans' v₁₀₁ hr_em_lt hrem_pem hsq_em
          have := ((hMemReps v₁₀₁ r_em).mp hr_em_rep).2 q hrem_q
          dsimp only [m]
          omega
      have hm_not_other : m ∉ otherReps := by
        intro hm_in
        have hfalse := (hOtherProps m hm_in).2
        rw [hm_cm] at hfalse
        exact Bool.noConfusion hfalse
      have hPerm111 : (circleRepsFlat D v₁₁₁).Perm (m :: otherReps) := by
        have hNodupM : (m :: otherReps).Nodup :=
          List.nodup_cons.mpr ⟨hm_not_other, hOtherNodup⟩
        apply (List.perm_ext_iff_of_nodup (hReps₀ v₁₁₁).1 hNodupM).mpr
        intro r
        rw [List.mem_cons]
        by_cases hrcm : (circleOfFlat D v₁₁₁ (4 * n + 4)).contains r = true
        · have hr_not_other : r ∉ otherReps := by
            intro h
            have hf := (hOtherProps r h).2
            rw [hrcm] at hf
            exact Bool.noConfusion hf
          constructor
          · intro hr111
            left
            obtain ⟨hr_lt, hr_min⟩ := (hMemReps v₁₁₁ r).mp hr111
            have hr4 : sameCircleFlat D v₁₁₁ r (4 * n + 4) = true :=
              (hSymm' v₁₁₁ (by dsimp only [N]; omega) hrcm).2
            have hrm : sameCircleFlat D v₁₁₁ r m = true :=
              hTrans' v₁₁₁ hr_lt hr4 hm_cm
            have hmr : sameCircleFlat D v₁₁₁ m r = true :=
              hTrans' v₁₁₁ hm_lt hm_symm hrcm
            have h1 := hr_min m hrm
            have h2 := ((hMemReps v₁₁₁ m).mp hm_rep).2 r hmr
            omega
          · rintro (rfl | h)
            · exact hm_rep
            · exact False.elim (hr_not_other h)
        · have hr_ne_m : r ≠ m := fun h => hrcm (h ▸ hm_cm)
          have hrNL : r ∉ loopList := fun hL => hrcm ((hV13 r).mpr (Or.inl hL))
          have hr_ne1 : r ≠ 4 * n + 1 := fun h => hrNL (h ▸ hl1)
          have hr_not_em : ¬ (sameCircleFlat D v₁₀₁ p_em r = true) :=
            fun h => hrcm ((hV13 r).mpr (Or.inr h))
          have hr_ne_em : r ≠ r_em := fun h => hr_not_em (h ▸ hr_em_same)
          by_cases hr_lt : r < N
          · have hrE : r ∈ extM := (hExtIffNotLoop r hr_lt).mpr hrNL
            have hSameEq : ∀ q : ℕ, sameCircleFlat D v₁₁₁ r q = sameCircleFlat D v₁₀₁ r q := by
              intro q
              apply Bool.eq_iff_iff.mpr
              constructor
              · intro hsq111
                have hq_lt : q < N := ((hSameIff v₁₁₁ r hr_lt q).mp hsq111).1
                have hqNL : q ∉ loopList := by
                  intro hqL
                  have h4q : sameCircleFlat D v₁₁₁ (4 * n + 4) q = true :=
                    (hV13 q).mpr (Or.inl hqL)
                  have hqr : sameCircleFlat D v₁₁₁ q r = true :=
                    (hSymm' v₁₁₁ hr_lt hsq111).2
                  exact hrcm (hTrans' v₁₁₁ (by dsimp only [N]; omega) h4q hqr)
                have hqE : q ∈ extM := (hExtIffNotLoop q hq_lt).mpr hqNL
                rwa [← hBr111.1 r hrE q hqE]
              · intro hsq101
                have hw := ((hSameIff v₁₀₁ r hr_lt q).mp hsq101).2
                have hqE : q ∈ extM := hWalkExt hw hrE
                rwa [hBr111.1 r hrE q hqE]
            have hRepEq : r ∈ circleRepsFlat D v₁₁₁ ↔ r ∈ circleRepsFlat D v₁₀₁ := by
              rw [hMemReps v₁₁₁ r, hMemReps v₁₀₁ r]
              simp only [hSameEq]
            dsimp only [otherReps]
            rw [List.mem_filter, decide_eq_true_eq]
            change r ∈ circleRepsFlat D v₁₁₁ ↔ _
            rw [hRepEq]
            simp [hr_ne_m, hr_ne1, hr_ne_em]
          · rw [hMemReps v₁₁₁ r]
            simp only [otherReps, List.mem_filter, hMemReps v₁₀₁ r, hr_ne_m, hr_lt,
              false_and, false_or]
      exact ⟨r_em, otherReps, hr_em_ext, hr_em_same, hOtherProps, hPerm101, hPerm111⟩

    exact ⟨hV1, hV2, hV3, hV4, hV5, hV6, hV7, hV8, hV9, hV10, hV11,
      hV12, hV13, hV14, hV15, hV16, hV17, hV18, hV19⟩

  rcases hSpec with ⟨⟨hLenL, hLenR, _, _⟩, _, _, ⟨hIntL, hIntR⟩, _⟩
  rcases hIntL with ⟨hL_1_8, hL_8_1, hL_2_4, hL_4_2, hL_5_11, hL_11_5⟩
  rcases hIntR with ⟨hR_1_7, hR_7_1, hR_2_11, hR_11_2, hR_6_8, hR_8_6⟩

  constructor
  · apply single_side L_lhs (r3ExtPortsL n) (r3LoopListL n) (4 * n + 6) hCombL hLenL
    · simp [r3LoopListL]
    · intro p hp
      simp only [r3LoopListL, List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
    · intro p hp
      simp only [r3ExtPortsL, List.mem_append, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      omega
    · intro p hp
      by_cases hp0 : p < 4 * n
      · left
        refine ⟨?_, ?_⟩
        · simp only [r3ExtPortsL, List.mem_append, List.mem_range]; exact Or.inl hp0
        · simp only [r3LoopListL, List.mem_cons, List.not_mem_nil, or_false]; omega
      · have hk : p = 4 * n + 0 ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 ∨
            p = 4 * n + 4 ∨ p = 4 * n + 5 ∨ p = 4 * n + 6 ∨ p = 4 * n + 7 ∨
            p = 4 * n + 8 ∨ p = 4 * n + 9 ∨ p = 4 * n + 10 ∨ p = 4 * n + 11 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [r3ExtPortsL, r3LoopListL] <;> omega
    · simp [r3ExtPortsL]
    · simp [r3ExtPortsL]
    · simp [r3LoopListL]
    · simp [r3LoopListL]
    · simp [r3LoopListL]
    · simp [r3LoopListL]
    · simp [r3ExtPortsL]
    · simp [r3ExtPortsL]
    · left
      refine ⟨by simp [r3LoopListL], by simp [r3LoopListL], rfl,
        by simp [r3ExtPortsL], by simp [r3ExtPortsL]⟩
    · intro x hx
      simp only [r3LoopListL, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hL_1_8]; simp
      · rw [hL_2_4]; simp
      · rw [hL_4_2]; simp
      · rw [hL_5_11]; simp
      · rw [hL_8_1]; simp
      · rw [hL_11_5]; simp
    · intro v₀ hv₀
      let D := L_lhs.crossings
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have s1 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, false, true]))
            (4 * n + 1) (4 * n + 1) := .refl
        have s2 := step_res_k D v₀ [true, false, true] hv₀ s1 rfl
        have s4 := step_arc D _ s2 hL_2_4
        have s5 := step_res_k D v₀ [true, false, true] hv₀ s4 rfl
        have s11 := step_arc D _ s5 hL_5_11
        have s8 := step_res_k D v₀ [true, false, true] hv₀ s11 rfl
        intro q hq
        simp only [r3LoopListL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have s0 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [false, false, true]))
            (4 * n) (4 * n + 0) := .refl
        have s1 := step_res_k D v₀ [false, false, true] hv₀ s0 rfl
        have s8 := step_arc D _ s1 hL_1_8
        have s11 := step_res_k D v₀ [false, false, true] hv₀ s8 rfl
        have s5 := step_arc D _ s11 hL_11_5
        have s4 := step_res_k D v₀ [false, false, true] hv₀ s5 rfl
        have s2 := step_arc D _ s4 hL_4_2
        intro q hq
        simp only [r3LoopListL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have s0 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [false, false, true]))
            (4 * n) (4 * n + 0) := .refl
        have s1 := step_res_k D v₀ [false, false, true] hv₀ s0 rfl
        have s8 := step_arc D _ s1 hL_1_8
        have s11 := step_res_k D v₀ [false, false, true] hv₀ s8 rfl
        have s5 := step_arc D _ s11 hL_11_5
        have s4 := step_res_k D v₀ [false, false, true] hv₀ s5 rfl
        have s2 := step_arc D _ s4 hL_4_2
        have s3 := step_res_k D v₀ [false, false, true] hv₀ s2 rfl
        intro j hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> assumption
      · have s4 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, true, true]))
            (4 * n + 4) (4 * n + 4) := .refl
        have s2 := step_arc D _ s4 hL_4_2
        have s1 := step_res_k D v₀ [true, true, true] hv₀ s2 rfl
        have s8 := step_arc D _ s1 hL_1_8
        have s11 := step_res_k D v₀ [true, true, true] hv₀ s8 rfl
        have s5 := step_arc D _ s11 hL_11_5
        intro q hq
        simp only [r3LoopListL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have s4 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, true, true]))
            (4 * n + 4) (4 * n + 4) := .refl
        have s7 := step_res_k D v₀ [true, true, true] hv₀ s4 rfl
        have s2 := step_arc D _ s4 hL_4_2
        have s1 := step_res_k D v₀ [true, true, true] hv₀ s2 rfl
        have s8 := step_arc D _ s1 hL_1_8
        have s11 := step_res_k D v₀ [true, true, true] hv₀ s8 rfl
        have s5 := step_arc D _ s11 hL_11_5
        have s6 := step_res_k D v₀ [true, true, true] hv₀ s5 rfl
        intro j hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact s4
        · rw [show 4 * (n + 1) + 1 = 4 * n + 5 by omega]; exact s5
        · rw [show 4 * (n + 1) + 2 = 4 * n + 6 by omega]; exact s6
        · rw [show 4 * (n + 1) + 3 = 4 * n + 7 by omega]; exact s7
      · have s8 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, false, false]))
            (4 * n + 8) (4 * n + 8) := .refl
        have s1 := step_arc D _ s8 hL_8_1
        have s2 := step_res_k D v₀ [true, false, false] hv₀ s1 rfl
        have s4 := step_arc D _ s2 hL_2_4
        have s5 := step_res_k D v₀ [true, false, false] hv₀ s4 rfl
        have s11 := step_arc D _ s5 hL_5_11
        intro q hq
        simp only [r3LoopListL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have s8 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, false, false]))
            (4 * n + 8) (4 * n + 8) := .refl
        have s9 := step_res_k D v₀ [true, false, false] hv₀ s8 rfl
        have s1 := step_arc D _ s8 hL_8_1
        have s2 := step_res_k D v₀ [true, false, false] hv₀ s1 rfl
        have s4 := step_arc D _ s2 hL_2_4
        have s5 := step_res_k D v₀ [true, false, false] hv₀ s4 rfl
        have s11 := step_arc D _ s5 hL_5_11
        have s10 := step_res_k D v₀ [true, false, false] hv₀ s11 rfl
        intro j hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact s8
        · rw [show 4 * (n + 2) + 1 = 4 * n + 9 by omega]; exact s9
        · rw [show 4 * (n + 2) + 2 = 4 * n + 10 by omega]; exact s10
        · rw [show 4 * (n + 2) + 3 = 4 * n + 11 by omega]; exact s11

  · apply single_side L_rhs (r3ExtPortsR n) (r3LoopListR n) (4 * n + 4) hCombR hLenR
    · simp [r3LoopListR]
    · intro p hp
      simp only [r3LoopListR, List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
    · intro p hp
      simp only [r3ExtPortsR, List.mem_append, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      omega
    · intro p hp
      by_cases hp0 : p < 4 * n
      · left
        refine ⟨?_, ?_⟩
        · simp only [r3ExtPortsR, List.mem_append, List.mem_range]; exact Or.inl hp0
        · simp only [r3LoopListR, List.mem_cons, List.not_mem_nil, or_false]; omega
      · have hk : p = 4 * n + 0 ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 ∨
            p = 4 * n + 4 ∨ p = 4 * n + 5 ∨ p = 4 * n + 6 ∨ p = 4 * n + 7 ∨
            p = 4 * n + 8 ∨ p = 4 * n + 9 ∨ p = 4 * n + 10 ∨ p = 4 * n + 11 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [r3ExtPortsR, r3LoopListR] <;> omega
    · simp [r3ExtPortsR]
    · simp [r3ExtPortsR]
    · simp [r3LoopListR]
    · simp [r3LoopListR]
    · simp [r3LoopListR]
    · simp [r3LoopListR]
    · simp [r3ExtPortsR]
    · simp [r3ExtPortsR]
    · right
      refine ⟨by simp [r3LoopListR], by simp [r3LoopListR], rfl,
        by simp [r3ExtPortsR], by simp [r3ExtPortsR]⟩
    · intro x hx
      simp only [r3LoopListR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hR_1_7]; simp
      · rw [hR_2_11]; simp
      · rw [hR_6_8]; simp
      · rw [hR_7_1]; simp
      · rw [hR_8_6]; simp
      · rw [hR_11_2]; simp
    · intro v₀ hv₀
      let D := L_rhs.crossings
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have s1 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, false, true]))
            (4 * n + 1) (4 * n + 1) := .refl
        have s2 := step_res_k D v₀ [true, false, true] hv₀ s1 rfl
        have s11 := step_arc D _ s2 hR_2_11
        have s8 := step_res_k D v₀ [true, false, true] hv₀ s11 rfl
        have s6 := step_arc D _ s8 hR_8_6
        have s7 := step_res_k D v₀ [true, false, true] hv₀ s6 rfl
        intro q hq
        simp only [r3LoopListR, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have s0 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [false, false, true]))
            (4 * n) (4 * n + 0) := .refl
        have s1 := step_res_k D v₀ [false, false, true] hv₀ s0 rfl
        have s7 := step_arc D _ s1 hR_1_7
        have s6 := step_res_k D v₀ [false, false, true] hv₀ s7 rfl
        have s8 := step_arc D _ s6 hR_6_8
        have s11 := step_res_k D v₀ [false, false, true] hv₀ s8 rfl
        have s2 := step_arc D _ s11 hR_11_2
        intro q hq
        simp only [r3LoopListR, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have s0 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [false, false, true]))
            (4 * n) (4 * n + 0) := .refl
        have s1 := step_res_k D v₀ [false, false, true] hv₀ s0 rfl
        have s7 := step_arc D _ s1 hR_1_7
        have s6 := step_res_k D v₀ [false, false, true] hv₀ s7 rfl
        have s8 := step_arc D _ s6 hR_6_8
        have s11 := step_res_k D v₀ [false, false, true] hv₀ s8 rfl
        have s2 := step_arc D _ s11 hR_11_2
        have s3 := step_res_k D v₀ [false, false, true] hv₀ s2 rfl
        intro j hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> assumption
      · have s4 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, true, true]))
            (4 * n + 4) (4 * n + 4) := .refl
        have s7 := step_res_k D v₀ [true, true, true] hv₀ s4 rfl
        have s1 := step_arc D _ s7 hR_7_1
        have s2 := step_res_k D v₀ [true, true, true] hv₀ s1 rfl
        have s11 := step_arc D _ s2 hR_2_11
        have s8 := step_res_k D v₀ [true, true, true] hv₀ s11 rfl
        have s6 := step_arc D _ s8 hR_8_6
        intro q hq
        simp only [r3LoopListR, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have s4 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, true, true]))
            (4 * n + 4) (4 * n + 4) := .refl
        have s7 := step_res_k D v₀ [true, true, true] hv₀ s4 rfl
        have s1 := step_arc D _ s7 hR_7_1
        have s2 := step_res_k D v₀ [true, true, true] hv₀ s1 rfl
        have s11 := step_arc D _ s2 hR_2_11
        have s8 := step_res_k D v₀ [true, true, true] hv₀ s11 rfl
        have s6 := step_arc D _ s8 hR_8_6
        have s5 := step_res_k D v₀ [true, true, true] hv₀ s6 rfl
        intro j hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact s4
        · rw [show 4 * (n + 1) + 1 = 4 * n + 5 by omega]; exact s5
        · rw [show 4 * (n + 1) + 2 = 4 * n + 6 by omega]; exact s6
        · rw [show 4 * (n + 1) + 3 = 4 * n + 7 by omega]; exact s7
      · have s8 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, false, false]))
            (4 * n + 8) (4 * n + 8) := .refl
        have s6 := step_arc D _ s8 hR_8_6
        have s7 := step_res_k D v₀ [true, false, false] hv₀ s6 rfl
        have s1 := step_arc D _ s7 hR_7_1
        have s2 := step_res_k D v₀ [true, false, false] hv₀ s1 rfl
        have s11 := step_arc D _ s2 hR_2_11
        intro q hq
        simp only [r3LoopListR, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · have s8 : Relation.ReflTransGen (PortStepRel D (v₀ ++ [true, false, false]))
            (4 * n + 8) (4 * n + 8) := .refl
        have s9 := step_res_k D v₀ [true, false, false] hv₀ s8 rfl
        have s6 := step_arc D _ s8 hR_8_6
        have s7 := step_res_k D v₀ [true, false, false] hv₀ s6 rfl
        have s1 := step_arc D _ s7 hR_7_1
        have s2 := step_res_k D v₀ [true, false, false] hv₀ s1 rfl
        have s11 := step_arc D _ s2 hR_2_11
        have s10 := step_res_k D v₀ [true, false, false] hv₀ s11 rfl
        intro j hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact s8
        · rw [show 4 * (n + 2) + 1 = 4 * n + 9 by omega]; exact s9
        · rw [show 4 * (n + 2) + 2 = 4 * n + 10 by omega]; exact s10
        · rw [show 4 * (n + 2) + 3 = 4 * n + 11 by omega]; exact s11


theorem r3_step1_pivot_and_ext_color (n : ℕ) (M : CheckerboardLink)
    (extM loopList : List ℕ) (p_em : ℕ)
    (hM : IsValidCheckerboardLink M)
    (hComb : LinkDiagramCombinatorics M)
    (hCirc : R3SingleSideCircleSpec n M extM loopList p_em)
    (hValC₀ : IsValidFilteredComplex (linkComplexOf M)) :
    ValidBlockPivot (linkComplexOf M) (r3Piv1 M n) ∧
    PivotPreservesExtColor M (linkComplexOf M) extM (r3Piv1 M n) ∧
    R3Step1Char n M :=
by
  let D := M.crossings
  let C₀ := linkComplexOf M
  let piv₁ := r3Piv1 M n
  rcases hComb with
    ⟨_, _, hArc_lt, _, hRes_props, _, _, hCirc_rel, hSC_symm, hSC_trans,
     _, hValid_const, _, _, ⟨hGens_nodup, hGens_mem_raw⟩, _, _⟩
  rcases hCirc with
    ⟨hDlen, _, hLoop_bounds, hExt_bounds, hPart, h4n_ext, _, h4n1_loop,
     _, _, _, _, _, _, hArc_inv, hCirc_v0⟩

  
  have h_sum_zero : ∀ {α : Type} (xs : List α) (f : α → ℚ),
      (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
    intro α xs f hf
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, hf hd (by simp), zero_add]
      exact ih (fun x hx => hf x (by simp [hx]))

  have h_sum_smul : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro α c xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]

  have h_sum_filter : ∀ {α : Type} (xs : List α) (p : α → Bool) (f : α → ℚ),
      (xs.map (fun x => if p x then f x else 0)).sum = ((xs.filter p).map f).sum := by
    intro α xs p f
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases p hd <;> simp [ih]

  have h_sum_zero_gen : ∀ {α β : Type} [AddCommMonoid β] (xs : List α) (f : α → β),
      (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
    intro α β _ xs f hf
    induction xs with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, hf hd (by simp), zero_add]
      exact ih (fun x hx => hf x (by simp [hx]))

  have h_sum_single : ∀ {α β : Type} [AddCommMonoid β] (xs : List α) (x₀ : α) (f : α → β),
      xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → f x = 0) → (xs.map f).sum = f x₀ := by
    intro α β _ xs x₀ f hnd hmem hzero
    induction xs with
    | nil => cases hmem
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hhd_not_mem, htl_nd⟩
      simp only [List.map_cons, List.sum_cons]
      by_cases h : hd = x₀
      · subst h
        have htl_zero : (tl.map f).sum = 0 :=
          h_sum_zero_gen tl f
            (fun x hx => hzero x (by simp [hx]) (fun heq => hhd_not_mem (heq ▸ hx)))
        rw [htl_zero, add_zero]
      · rcases List.mem_cons.mp hmem with rfl | hmem_tl
        · exact False.elim (h rfl)
        · rw [hzero hd (by simp) h, zero_add]
          exact ih htl_nd hmem_tl (fun x hx hxne => hzero x (by simp [hx]) hxne)

  
  have hLoop_lt : ∀ p ∈ loopList, p < 4 * (n + 3) := fun p hp => (hLoop_bounds p hp).2
  have hExt_not_loop : ∀ p ∈ extM, p ∉ loopList := by
    intro p hp
    rcases hPart p (hExt_bounds p hp) with ⟨_, hnl⟩ | ⟨_, hne⟩
    · exact hnl
    · exact False.elim (hne hp)
  have hNot_loop_ext : ∀ p < 4 * (n + 3), p ∉ loopList → p ∈ extM := by
    intro p hp hnl
    rcases hPart p hp with ⟨he, _⟩ | ⟨hl, _⟩
    · exact he
    · exact False.elim (hnl hl)
  have h4n_lt : 4 * n < 4 * (n + 3) := by omega
  have h4n1_lt : 4 * n + 1 < 4 * (n + 3) := by omega

  
  have hGens_mem : ∀ g : LinkLeeGen,
      C₀.gens.contains g = true ↔
        isValidLeeGen D (g.1, g.2.1) = true ∧ g.2.2.length = M.numFree := by
    intro g
    exact List.contains_iff_mem.trans (hGens_mem_raw g)

  have hGen_lens : ∀ g : LinkLeeGen, C₀.gens.contains g = true →
      g.1.length = n + 3 ∧ g.2.1.length = 4 * (n + 3) ∧ g.2.2.length = M.numFree := by
    intro g hg
    obtain ⟨hval, hff⟩ := (hGens_mem g).mp hg
    unfold isValidLeeGen at hval
    simp only [Bool.and_eq_true, beq_iff_eq] at hval
    rcases hval with ⟨⟨hv_len, hfp_len⟩, _⟩
    rw [hDlen] at hv_len hfp_len
    exact ⟨hv_len, hfp_len, hff⟩

  have hSC_arc : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 3) →
      sigmaArcFlat D p < 4 * (n + 3) ∧ sameCircleFlat D w p (sigmaArcFlat D p) = true := by
    intro w p hp
    have hpD : p < 4 * D.length := by rw [hDlen]; exact hp
    have hqD : sigmaArcFlat D p < 4 * D.length := (hArc_lt p).mp hpD
    refine ⟨by rw [← hDlen]; exact hqD, ?_⟩
    exact (hCirc_rel w p hpD (sigmaArcFlat D p)).mpr
      ⟨hqD, Relation.ReflTransGen.single (Or.inl rfl)⟩

  have hSC_res : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 3) →
      sigmaResFlat w p < 4 * (n + 3) ∧ sameCircleFlat D w p (sigmaResFlat w p) = true := by
    intro w p hp
    have hpD : p < 4 * D.length := by rw [hDlen]; exact hp
    have hqD : sigmaResFlat w p < 4 * D.length := ((hRes_props w p).2).mp hpD
    refine ⟨by rw [← hDlen]; exact hqD, ?_⟩
    exact (hCirc_rel w p hpD (sigmaResFlat w p)).mpr
      ⟨hqD, Relation.ReflTransGen.single (Or.inr rfl)⟩

  have hValidLee_of_const : ∀ (w f : List Bool),
      w.length = n + 3 → f.length = 4 * (n + 3) →
      (∀ p q : ℕ, p < 4 * (n + 3) → q < 4 * (n + 3) →
        sameCircleFlat D w p q = true → f.getD p false = f.getD q false) →
      isValidLeeGen D (w, f) = true := by
    intro w f hw hf hconst
    unfold isValidLeeGen
    rw [hDlen]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨hw, hf⟩, ?_⟩
    intro p hp
    obtain ⟨hq1_lt, hsc1⟩ := hSC_arc w p hp
    obtain ⟨hq2_lt, hsc2⟩ := hSC_res w p hp
    exact ⟨(hconst p (sigmaArcFlat D p) hp hq1_lt hsc1).symm,
           (hconst p (sigmaResFlat w p) hp hq2_lt hsc2).symm⟩

  have hSetCL_len : ∀ (k : ℕ) (C : List ℕ) (β : Bool) (f : List Bool),
      (setCircleLabelFlat k C β f).length = 4 * k := by
    intro k C β f
    simp [setCircleLabelFlat]

  have hSetCL_getD : ∀ (k : ℕ) (C : List ℕ) (β : Bool) (f : List Bool) (p : ℕ),
      p < 4 * k →
      (setCircleLabelFlat k C β f).getD p false =
        if C.contains p then β else f.getD p false := by
    intro k C β f p hp
    rw [List.getD_eq_getElem _ false (by simp [setCircleLabelFlat, hp])]
    simp [setCircleLabelFlat]

  have hSetCL_congr : ∀ (k : ℕ) (C₁ C₂ : List ℕ) (β : Bool) (f : List Bool),
      (∀ q : ℕ, C₁.contains q = C₂.contains q) →
      setCircleLabelFlat k C₁ β f = setCircleLabelFlat k C₂ β f := by
    intro k C₁ C₂ β f hcongr
    unfold setCircleLabelFlat
    apply List.map_congr_left
    intro q _
    rw [hcongr q]

  
  
  
  have hMate_props : ∀ b : LinkLeeGen,
      C₀.gens.contains b = true → piv₁.isB b = true →
      C₀.gens.contains (piv₁.mate b) = true ∧
      piv₁.isB (piv₁.mate b) = false ∧
      b.1 = b.1.take n ++ [false, false, true] ∧
      (piv₁.mate b).1 = b.1.take n ++ [true, false, true] ∧
      (piv₁.mate b).2.2 = b.2.2 ∧
      (piv₁.mate b).2.1 = setCircleLabelFlat (n + 3) loopList false b.2.1 ∧
      (∀ p ∈ loopList, (piv₁.mate b).2.1.getD p false = false) ∧
      (∀ p ∈ extM, (piv₁.mate b).2.1.getD p false = b.2.1.getD p false) := by
    intro b hb_mem hb_isB
    obtain ⟨hb_vlen, hb_fplen, hb_fflen⟩ := hGen_lens b hb_mem
    have hb_valid : isValidLeeGen D (b.1, b.2.1) = true := ((hGens_mem b).mp hb_mem).1
    have hb_drop : b.1.drop n = [false, false, true] := by
      dsimp only [piv₁, r3Piv1] at hb_isB
      exact beq_iff_eq.mp hb_isB
    let v₀ := b.1.take n
    have hv₀_len : v₀.length = n := List.length_take_of_le (by omega)
    let v₀₀₁ := v₀ ++ [false, false, true]
    let v₁₀₁ := v₀ ++ [true, false, true]
    have hb1_eq : b.1 = v₀₀₁ := by
      simpa [v₀, v₀₀₁, hb_drop] using (List.take_append_drop n b.1).symm
    have hset_eq : b.1.set n true = v₁₀₁ := by
      rw [hb1_eq, List.set_append_right _ _ (by omega), hv₀_len, Nat.sub_self]
      rfl
    obtain ⟨hLoopC, _, _, _, _, hSC_ext, _, _, _, _, _, _⟩ := hCirc_v0 v₀ hv₀_len
    have hmate_v : (piv₁.mate b).1 = v₁₀₁ := hset_eq
    have hmate_ff : (piv₁.mate b).2.2 = b.2.2 := rfl
    have hmate_fp : (piv₁.mate b).2.1 = setCircleLabelFlat (n + 3) loopList false b.2.1 := by
      dsimp only [piv₁, r3Piv1]
      rw [hset_eq]
      exact hSetCL_congr (n + 3) _ loopList false b.2.1 hLoopC
    have hmate_not_isB : piv₁.isB (piv₁.mate b) = false := by
      dsimp only [piv₁, r3Piv1]
      rw [hset_eq, List.drop_left' hv₀_len]
      decide
    have hmate_on_loop : ∀ p ∈ loopList, (piv₁.mate b).2.1.getD p false = false := by
      intro p hp
      rw [hmate_fp, hSetCL_getD (n + 3) loopList false b.2.1 p (hLoop_lt p hp),
        List.contains_iff_mem.mpr hp]
      rfl
    have hmate_on_ext : ∀ p ∈ extM, (piv₁.mate b).2.1.getD p false = b.2.1.getD p false := by
      intro p hp
      have hnot_cont : loopList.contains p = false :=
        Bool.eq_false_iff.mpr (fun hc => hExt_not_loop p hp (List.contains_iff_mem.mp hc))
      rw [hmate_fp, hSetCL_getD (n + 3) loopList false b.2.1 p (hExt_bounds p hp), hnot_cont]
      rfl
    have hmate_mem : C₀.gens.contains (piv₁.mate b) = true := by
      rw [hGens_mem]
      refine ⟨?_, by rw [hmate_ff]; exact hb_fflen⟩
      rw [hmate_v, hmate_fp]
      apply hValidLee_of_const v₁₀₁ _ (by simp [v₁₀₁, hv₀_len]) (hSetCL_len _ _ _ _)
      intro p q hp hq hsc101
      have hpD : p < 4 * D.length := by rw [hDlen]; exact hp
      have hqD : q < 4 * D.length := by rw [hDlen]; exact hq
      have h4n1D : 4 * n + 1 < 4 * D.length := by rw [hDlen]; exact h4n1_lt
      by_cases hp_loop : p ∈ loopList
      · have hsc_p : sameCircleFlat D v₁₀₁ (4 * n + 1) p = true := by
          unfold sameCircleFlat
          rw [hLoopC p, List.contains_iff_mem]
          exact hp_loop
        have hsc_q : sameCircleFlat D v₁₀₁ (4 * n + 1) q = true :=
          hSC_trans v₁₀₁ (4 * n + 1) p q h4n1D hpD hqD hsc_p hsc101
        have hq_loop : q ∈ loopList := by
          rw [← List.contains_iff_mem, ← hLoopC q]
          exact hsc_q
        rw [← hmate_fp, hmate_on_loop p hp_loop, hmate_on_loop q hq_loop]
      · have hq_not_loop : q ∉ loopList := by
          intro hq_loop
          have hsc_q : sameCircleFlat D v₁₀₁ (4 * n + 1) q = true := by
            unfold sameCircleFlat
            rw [hLoopC q, List.contains_iff_mem]
            exact hq_loop
          have hsc_qp : sameCircleFlat D v₁₀₁ q p = true := by
            rw [hSC_symm v₁₀₁ q p hqD hpD]
            exact hsc101
          have hsc_p : sameCircleFlat D v₁₀₁ (4 * n + 1) p = true :=
            hSC_trans v₁₀₁ (4 * n + 1) q p h4n1D hqD hpD hsc_q hsc_qp
          apply hp_loop
          rw [← List.contains_iff_mem, ← hLoopC p]
          exact hsc_p
        have hp_ext : p ∈ extM := hNot_loop_ext p hp hp_loop
        have hq_ext : q ∈ extM := hNot_loop_ext q hq hq_not_loop
        have hsc001 : sameCircleFlat D b.1 p q = true := by
          rw [hb1_eq, (hSC_ext p hp_ext q hq_ext).1]
          exact hsc101
        rw [← hmate_fp, hmate_on_ext p hp_ext, hmate_on_ext q hq_ext]
        exact hValid_const b.1 b.2.1 hb_valid p q hpD hqD hsc001
    exact ⟨hmate_mem, hmate_not_isB, hb1_eq, hmate_v, hmate_ff, hmate_fp,
           hmate_on_loop, hmate_on_ext⟩

  have hMate_inj : ∀ b₁ b₂ : LinkLeeGen,
      C₀.gens.contains b₁ = true → C₀.gens.contains b₂ = true →
      piv₁.isB b₁ = true → piv₁.isB b₂ = true →
      piv₁.mate b₁ = piv₁.mate b₂ → b₁ = b₂ := by
    intro b₁ b₂ hb₁ hb₂ hisB₁ hisB₂ hmate_eq
    obtain ⟨hb₁_vlen, hb₁_fplen, _⟩ := hGen_lens b₁ hb₁
    obtain ⟨hb₂_vlen, hb₂_fplen, _⟩ := hGen_lens b₂ hb₂
    obtain ⟨_, _, hb₁_v, hmate₁_v, hmate₁_ff, _, _, hmate₁_ext⟩ := hMate_props b₁ hb₁ hisB₁
    obtain ⟨_, _, hb₂_v, hmate₂_v, hmate₂_ff, _, _, hmate₂_ext⟩ := hMate_props b₂ hb₂ hisB₂
    have hv₀₁_len : (b₁.1.take n).length = n := List.length_take_of_le (by omega)
    have hv₀₂_len : (b₂.1.take n).length = n := List.length_take_of_le (by omega)
    have htake_eq : b₁.1.take n = b₂.1.take n := by
      have hv_eq : (piv₁.mate b₁).1 = (piv₁.mate b₂).1 := congrArg Prod.fst hmate_eq
      rw [hmate₁_v, hmate₂_v] at hv_eq
      have htake := congrArg (List.take n) hv_eq
      rwa [List.take_left' hv₀₁_len, List.take_left' hv₀₂_len] at htake
    have hv_eq : b₁.1 = b₂.1 := by rw [hb₁_v, hb₂_v, htake_eq]
    have hff_eq : b₁.2.2 = b₂.2.2 := by
      rw [← hmate₁_ff, ← hmate₂_ff, hmate_eq]
    have h4n_val : b₁.2.1.getD (4 * n) false = b₂.2.1.getD (4 * n) false := by
      rw [← hmate₁_ext (4 * n) h4n_ext, ← hmate₂_ext (4 * n) h4n_ext, hmate_eq]
    obtain ⟨_, _, _, _, _, _, _, hC001_4n, _, _, _, _⟩ := hCirc_v0 (b₁.1.take n) hv₀₁_len
    have hb₁_val : isValidLeeGen D (b₁.1, b₁.2.1) = true := ((hGens_mem b₁).mp hb₁).1
    have hb₂_val : isValidLeeGen D (b₂.1, b₂.2.1) = true := ((hGens_mem b₂).mp hb₂).1
    have hfp_eq : b₁.2.1 = b₂.2.1 := by
      apply List.ext_getElem (by omega)
      intro p hp₁ hp₂
      have hp_lt : p < 4 * (n + 3) := by omega
      have hpD : p < 4 * D.length := by rw [hDlen]; exact hp_lt
      have h4nD : 4 * n < 4 * D.length := by rw [hDlen]; exact h4n_lt
      rw [← List.getD_eq_getElem b₁.2.1 false hp₁, ← List.getD_eq_getElem b₂.2.1 false hp₂]
      by_cases hp_loop : p ∈ loopList
      · have hsc001 : sameCircleFlat D b₁.1 (4 * n) p = true := by
          rw [hb₁_v]
          exact (hC001_4n p).mpr (Or.inl hp_loop)
        have hsc001_2 : sameCircleFlat D b₂.1 (4 * n) p = true := by
          rwa [← hv_eq]
        rw [(hValid_const b₁.1 b₁.2.1 hb₁_val (4 * n) p h4nD hpD hsc001).symm,
            (hValid_const b₂.1 b₂.2.1 hb₂_val (4 * n) p h4nD hpD hsc001_2).symm,
            h4n_val]
      · have hp_ext : p ∈ extM := hNot_loop_ext p hp_lt hp_loop
        rw [← hmate₁_ext p hp_ext, ← hmate₂_ext p hp_ext, hmate_eq]
    exact Prod.ext hv_eq (Prod.ext hfp_eq hff_eq)

  have hStep1Char : R3Step1Char n M := by
    have hChar1 : ∀ d : LinkLeeGen,
        isPivotD C₀ piv₁ d = true ↔
          C₀.gens.contains d = true ∧
          d.1.drop n = [true, false, true] ∧
          d.2.1.getD (4 * n + 1) false = false := by
      intro d
      unfold isPivotD
      rw [List.any_eq_true]
      constructor
      · rintro ⟨b, hb_in, hcond⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hb_isB, rfl⟩
        have hb_mem : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_in
        obtain ⟨hb_vlen, _, _⟩ := hGen_lens b hb_mem
        have hv₀_len : (b.1.take n).length = n := List.length_take_of_le (by omega)
        obtain ⟨hmate_mem, _, _, hmate_v, _, _, hmate_loop, _⟩ := hMate_props b hb_mem hb_isB
        refine ⟨hmate_mem, ?_, hmate_loop (4 * n + 1) h4n1_loop⟩
        rw [hmate_v, List.drop_left' hv₀_len]
      · rintro ⟨hd_mem, hd_drop, hd_4n1⟩
        obtain ⟨hd_vlen, hd_fplen, hd_fflen⟩ := hGen_lens d hd_mem
        have hd_valid : isValidLeeGen D (d.1, d.2.1) = true := ((hGens_mem d).mp hd_mem).1
        let v₀ := d.1.take n
        have hv₀_len : v₀.length = n := List.length_take_of_le (by omega)
        let v₀₀₁ := v₀ ++ [false, false, true]
        let v₁₀₁ := v₀ ++ [true, false, true]
        have hd1_eq : d.1 = v₁₀₁ := by
          simpa [v₀, v₁₀₁, hd_drop] using (List.take_append_drop n d.1).symm
        obtain ⟨hLoopC, _, _, _, _, hSC_ext, _, hC001_4n, _, _, _, _⟩ := hCirc_v0 v₀ hv₀_len
        let β₀ := d.2.1.getD (4 * n) false
        let fp₀ := setCircleLabelFlat (n + 3) loopList β₀ d.2.1
        let b : LinkLeeGen := (v₀₀₁, fp₀, d.2.2)
        have hfp₀_on_C4n : ∀ x < 4 * (n + 3),
            sameCircleFlat D v₀₀₁ (4 * n) x = true → fp₀.getD x false = β₀ := by
          intro x hx hsc_x
          have hxD : x < 4 * D.length := by rw [hDlen]; exact hx
          have h4nD : 4 * n < 4 * D.length := by rw [hDlen]; exact h4n_lt
          by_cases hx_loop : x ∈ loopList
          · rw [hSetCL_getD (n + 3) loopList β₀ d.2.1 x hx, List.contains_iff_mem.mpr hx_loop]
            rfl
          · have hnot_cont : loopList.contains x = false :=
              Bool.eq_false_iff.mpr (fun hc => hx_loop (List.contains_iff_mem.mp hc))
            rw [hSetCL_getD (n + 3) loopList β₀ d.2.1 x hx, hnot_cont]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsc101_4nx : sameCircleFlat D d.1 (4 * n) x = true := by
              rw [hd1_eq]
              rcases (hC001_4n x).mp hsc_x with hxl | hsc1
              · exact False.elim (hx_loop hxl)
              · exact hsc1
            exact (hValid_const d.1 d.2.1 hd_valid (4 * n) x h4nD hxD hsc101_4nx).symm
        have hb_mem : C₀.gens.contains b = true := by
          rw [hGens_mem]
          refine ⟨?_, hd_fflen⟩
          apply hValidLee_of_const v₀₀₁ fp₀ (by simp [v₀₀₁, hv₀_len]) (hSetCL_len _ _ _ _)
          intro p q hp hq hsc_pq
          have hpD : p < 4 * D.length := by rw [hDlen]; exact hp
          have hqD : q < 4 * D.length := by rw [hDlen]; exact hq
          have h4nD : 4 * n < 4 * D.length := by rw [hDlen]; exact h4n_lt
          by_cases h4np : sameCircleFlat D v₀₀₁ (4 * n) p = true
          · have h4nq : sameCircleFlat D v₀₀₁ (4 * n) q = true :=
              hSC_trans v₀₀₁ (4 * n) p q h4nD hpD hqD h4np hsc_pq
            rw [hfp₀_on_C4n p hp h4np, hfp₀_on_C4n q hq h4nq]
          · have h4nq : ¬ sameCircleFlat D v₀₀₁ (4 * n) q = true := by
              intro h4nq_t
              have hqp : sameCircleFlat D v₀₀₁ q p = true := by
                rw [hSC_symm v₀₀₁ q p hqD hpD]; exact hsc_pq
              exact h4np (hSC_trans v₀₀₁ (4 * n) q p h4nD hqD hpD h4nq_t hqp)
            have hp_not_loop : p ∉ loopList :=
              fun hpl => h4np ((hC001_4n p).mpr (Or.inl hpl))
            have hq_not_loop : q ∉ loopList :=
              fun hql => h4nq ((hC001_4n q).mpr (Or.inl hql))
            have hp_ext : p ∈ extM := hNot_loop_ext p hp hp_not_loop
            have hq_ext : q ∈ extM := hNot_loop_ext q hq hq_not_loop
            have hp_nc : loopList.contains p = false :=
              Bool.eq_false_iff.mpr (fun hc => hp_not_loop (List.contains_iff_mem.mp hc))
            have hq_nc : loopList.contains q = false :=
              Bool.eq_false_iff.mpr (fun hc => hq_not_loop (List.contains_iff_mem.mp hc))
            rw [hSetCL_getD (n + 3) loopList β₀ d.2.1 p hp, hp_nc,
                hSetCL_getD (n + 3) loopList β₀ d.2.1 q hq, hq_nc]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsc101_pq : sameCircleFlat D d.1 p q = true := by
              rw [hd1_eq, ← (hSC_ext p hp_ext q hq_ext).1]
              exact hsc_pq
            exact hValid_const d.1 d.2.1 hd_valid p q hpD hqD hsc101_pq
        have hb_isB : piv₁.isB b = true := by
          dsimp only [piv₁, r3Piv1, b, v₀₀₁]
          rw [List.drop_left' hv₀_len]
          rfl
        obtain ⟨_, _, _, hmate_v, hmate_ff, _, hmate_loop, hmate_ext⟩ :=
          hMate_props b hb_mem hb_isB
        have hmate_eq_d : piv₁.mate b = d := by
          have hv_eq : (piv₁.mate b).1 = d.1 := by
            rw [hmate_v]
            dsimp only [b, v₀₀₁]
            rw [List.take_left' hv₀_len]
            exact hd1_eq.symm
          have hfp_eq : (piv₁.mate b).2.1 = d.2.1 := by
            obtain ⟨_, hmate_fplen, _⟩ := hGen_lens (piv₁.mate b) (hMate_props b hb_mem hb_isB).1
            apply List.ext_getElem (by omega)
            intro p hp₁ hp₂
            have hp_lt : p < 4 * (n + 3) := by omega
            have hpD : p < 4 * D.length := by rw [hDlen]; exact hp_lt
            have h4n1D : 4 * n + 1 < 4 * D.length := by rw [hDlen]; exact h4n1_lt
            rw [← List.getD_eq_getElem _ false hp₁, ← List.getD_eq_getElem _ false hp₂]
            by_cases hp_loop : p ∈ loopList
            · have hsc_4n1_p : sameCircleFlat D d.1 (4 * n + 1) p = true := by
                rw [hd1_eq]
                unfold sameCircleFlat
                rw [hLoopC p, List.contains_iff_mem]
                exact hp_loop
              have hdp : d.2.1.getD p false = false := by
                rw [← hValid_const d.1 d.2.1 hd_valid (4 * n + 1) p h4n1D hpD hsc_4n1_p]
                exact hd_4n1
              rw [hmate_loop p hp_loop, hdp]
            · have hp_ext : p ∈ extM := hNot_loop_ext p hp_lt hp_loop
              have hp_nc : loopList.contains p = false :=
                Bool.eq_false_iff.mpr (fun hc => hp_loop (List.contains_iff_mem.mp hc))
              rw [hmate_ext p hp_ext]
              dsimp only [b, fp₀]
              rw [hSetCL_getD (n + 3) loopList β₀ d.2.1 p hp_lt, hp_nc]
              rfl
          exact Prod.ext hv_eq (Prod.ext hfp_eq hmate_ff)
        refine ⟨b, List.contains_iff_mem.mp hb_mem, ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hb_isB, hmate_eq_d⟩
    refine ⟨hChar1, ?_⟩
    unfold r3Red1Complex gaussRedComplex remGens
    dsimp only [linkComplexOf]
    apply List.filter_congr
    intro g hg_in
    have hg_mem : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_in
    have hpivD_eq :
        isPivotD C₀ piv₁ g =
          ((g.1.drop n == [true, false, true]) && !g.2.1.getD (4 * n + 1) false) := by
      apply Bool.eq_iff_iff.mpr
      rw [hChar1 g]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, hg_mem, true_and]
    change (!piv₁.isB g && !isPivotD C₀ piv₁ g) = _
    rw [hpivD_eq]
    rfl

  
  
  
  have hValidPivot : ValidBlockPivot C₀ piv₁ := by
    refine ⟨?_, hMate_inj, ?_⟩
    · intro b hb_mem hb_isB
      obtain ⟨hb_vlen, _, _⟩ := hGen_lens b hb_mem
      obtain ⟨v₀, hv₀_def⟩ : ∃ v₀ : List Bool, b.1.take n = v₀ := ⟨b.1.take n, rfl⟩
      have hv₀_len : v₀.length = n := by
        rw [← hv₀_def]; exact List.length_take_of_le (by omega)
      obtain ⟨hmate_mem, hmate_not_isB, hb1_eq, hmate_v, hmate_ff, _, hmate_loop, hmate_ext⟩ :=
        hMate_props b hb_mem hb_isB
      rw [hv₀_def] at hb1_eq hmate_v
      obtain ⟨_, _, _, _, _, _, _, _, _, hReps001_ext, hReps_perm, _⟩ :=
        hCirc_v0 v₀ hv₀_len
      have hhom : C₀.homGr (piv₁.mate b) = C₀.homGr b + 1 := by
        dsimp only [C₀, linkComplexOf, linkLeeHomGrading, leeHomGrading]
        rw [hmate_v, hb1_eq, List.filter_append, List.filter_append]
        simp only [List.filter_cons_of_pos, List.filter_cons_of_neg, List.filter_nil,
          List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true,
          not_false_eq_true]
        omega
      have hpgr : leePGrading M.crossings ((piv₁.mate b).1, (piv₁.mate b).2.1) =
          leePGrading M.crossings (b.1, b.2.1) - 1 := by
        unfold leePGrading
        dsimp only
        rw [hmate_v, hb1_eq]
        have hperm_sum := (hReps_perm.map (fun p =>
          if (piv₁.mate b).2.1.getD p false then (1 : ℤ) else -1)).sum_eq
        rw [hperm_sum]
        simp only [List.map_cons, List.sum_cons, hmate_loop (4 * n + 1) h4n1_loop,
          Bool.false_eq_true, ↓reduceIte]
        have htail_eq :
            ((circleRepsFlat M.crossings (v₀ ++ [false, false, true])).map (fun p =>
              if (piv₁.mate b).2.1.getD p false then (1 : ℤ) else -1)) =
            ((circleRepsFlat M.crossings (v₀ ++ [false, false, true])).map (fun p =>
              if b.2.1.getD p false then (1 : ℤ) else -1)) := by
          apply List.map_congr_left
          intro r hr
          rw [hmate_ext r (hReps001_ext r hr)]
        rw [htail_eq]
        omega
      have hqgr : C₀.qGr (piv₁.mate b) = C₀.qGr b := by
        have hhom_raw : linkLeeHomGrading M (piv₁.mate b).1 = linkLeeHomGrading M b.1 + 1 := hhom
        dsimp only [C₀, linkComplexOf]
        unfold linkLeeQuantumGrading linkLeePGrading
        rw [hmate_ff, hpgr, hhom_raw]
        omega
      have hsgn : piv₁.sgn b = 1 ∨ piv₁.sgn b = -1 := by
        dsimp only [piv₁, r3Piv1, koszulSignInt]
        split_ifs
        · exact Or.inl (by norm_num)
        · exact Or.inr (by norm_num)
      exact ⟨hmate_mem, hmate_not_isB, hhom, hqgr, hsgn⟩
    · intro b₁ b₂ hb₁ hb₂ hisB₁ hisB₂
      let m₂ := piv₁.mate b₂
      obtain ⟨hm₂_mem, _, hb₂_v, hm₂_v, hm₂_ff, _, hm₂_loop, _⟩ := hMate_props b₂ hb₂ hisB₂
      obtain ⟨_, _, hb₁_v, hm₁_v, hm₁_ff, hm₁_fp, _, hm₁_ext⟩ := hMate_props b₁ hb₁ hisB₁
      obtain ⟨hb₁_vlen, _, _⟩ := hGen_lens b₁ hb₁
      obtain ⟨hb₂_vlen, _, _⟩ := hGen_lens b₂ hb₂
      have hv₀₁_len : (b₁.1.take n).length = n := List.length_take_of_le (by omega)
      have hv₀₂_len : (b₂.1.take n).length = n := List.length_take_of_le (by omega)
      have hb₁_valid : isValidLeeGen D (b₁.1, b₁.2.1) = true := ((hGens_mem b₁).mp hb₁).1
      
      have hdiff_eval : C₀.diff (deltaLeeGen b₁) m₂ = (linkLeeDiffCoeffInt M b₁ m₂ : ℚ) := by
        have hm₂_cont : (allValidLinkLeeGens M).contains m₂ = true := hm₂_mem
        dsimp only [C₀, linkComplexOf, linkLeeDiff, deltaLeeGen]
        rw [hm₂_cont]
        simp only [↓reduceIte]
        have hsingle := h_sum_single (allValidLinkLeeGens M) b₁
          (fun g => (if g = b₁ then (1 : ℚ) else 0) * (linkLeeDiffCoeffInt M g m₂ : ℚ))
          hGens_nodup (List.contains_iff_mem.mp hb₁)
          (fun g _ hgne => by simp [hgne])
        simpa using hsingle
      rw [hdiff_eval]
      unfold linkLeeDiffCoeffInt
      by_cases hff : b₁.2.2 = b₂.2.2
      · have hff_m2 : (b₁.2.2 == m₂.2.2) = true := by
          rw [hm₂_ff]; exact beq_iff_eq.mpr hff
        rw [hff_m2]
        simp only [↓reduceIte]
        unfold leeDiffCoeffInt
        rw [hb₁_valid]
        simp only [↓reduceIte]
        change ((((List.range D.length).map (fun r =>
          leeEdgeCoeffInt D (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) r)).sum : ℤ) : ℚ) = _
        rw [hDlen]
        have hm₂_drop : m₂.1.drop n = [true, false, true] := by
          rw [hm₂_v, List.drop_left' hv₀₂_len]
        
        have hedge_other : ∀ r ∈ List.range (n + 3), r ≠ n →
            leeEdgeCoeffInt D (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) r = 0 := by
          intro r hr_mem hr_ne
          have hr_lt : r < n + 3 := List.mem_range.mp hr_mem
          have hv_ne : m₂.1 ≠ b₁.1.set r true := by
            intro hveq
            have hdrop_eq : m₂.1.drop n = (b₁.1.set r true).drop n := congrArg (List.drop n) hveq
            rw [hm₂_drop, hb₁_v] at hdrop_eq
            by_cases hr_lt_n : r < n
            · rw [List.set_append_left _ _ (by omega),
                  List.drop_left' (by simp [hv₀₁_len])] at hdrop_eq
              revert hdrop_eq; decide
            · rw [List.set_append_right _ _ (by omega), List.drop_left' hv₀₁_len,
                  hv₀₁_len] at hdrop_eq
              have hdiff_rn : r - n = 1 ∨ r - n = 2 := by omega
              rcases hdiff_rn with h1 | h2
              · rw [h1] at hdrop_eq; revert hdrop_eq; decide
              · rw [h2] at hdrop_eq; revert hdrop_eq; decide
          have hpair_false : ∀ fout : List Bool,
              ((m₂.1, m₂.2.1) == (b₁.1.set r true, fout)) = false := by
            intro fout
            exact Bool.eq_false_iff.mpr (fun heq => hv_ne (congrArg Prod.fst (beq_iff_eq.mp heq)))
          unfold leeEdgeCoeffInt
          dsimp
          split_ifs <;> first | rfl | (exfalso; rw [hpair_false] at *; contradiction)
        have hsum_n :
            ((List.range (n + 3)).map (fun r =>
              leeEdgeCoeffInt D (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) r)).sum =
            leeEdgeCoeffInt D (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) n :=
          h_sum_single (List.range (n + 3)) n _ List.nodup_range
            (List.mem_range.mpr (by omega)) hedge_other
        rw [hsum_n]
        
        obtain ⟨hLoopC₁, _, _, _, _, _, hSC001_0_2, hC001_4n₁, hC101_4n_disj₁, _, _, _⟩ :=
          hCirc_v0 (b₁.1.take n) hv₀₁_len
        have hb₁_getn : b₁.1.getD n false = false := by
          rw [hb₁_v, List.getD_eq_getElem _ false (by simp [hv₀₁_len]),
              List.getElem_append_right (by omega)]
          simp [hv₀₁_len]
        have hsc001_b1 : sameCircleFlat D b₁.1 (4 * n) (4 * n + 2) = true := by
          rw [hb₁_v]; exact hSC001_0_2
        let v' := b₁.1.set n true
        have hv'_eq : v' = b₁.1.take n ++ [true, false, true] := hm₁_v
        let c1 := circleOfFlat D v' (4 * n)
        let c2 := circleOfFlat D v' (4 * n + 1)
        let b0 := b₁.2.1.getD (4 * n) false
        have hfout1 :
            setCircleLabelFlat (n + 3) c1 b0 (setCircleLabelFlat (n + 3) c2 false b₁.2.1) =
              (piv₁.mate b₁).2.1 := by
          have hc2_eq : setCircleLabelFlat (n + 3) c2 false b₁.2.1 = (piv₁.mate b₁).2.1 := by
            rw [hm₁_fp]
            apply hSetCL_congr
            intro q
            dsimp only [c2]
            rw [hv'_eq]
            exact hLoopC₁ q
          rw [hc2_eq]
          obtain ⟨_, hm₁_fplen, _⟩ := hGen_lens (piv₁.mate b₁) (hMate_props b₁ hb₁ hisB₁).1
          apply List.ext_getElem (by rw [hSetCL_len, hm₁_fplen])
          intro p hp₁ hp₂
          have hp_lt : p < 4 * (n + 3) := by rw [hSetCL_len] at hp₁; exact hp₁
          have hpD : p < 4 * D.length := by rw [hDlen]; exact hp_lt
          have h4nD : 4 * n < 4 * D.length := by rw [hDlen]; exact h4n_lt
          rw [← List.getD_eq_getElem _ false hp₁, ← List.getD_eq_getElem _ false hp₂,
              hSetCL_getD (n + 3) c1 b0 (piv₁.mate b₁).2.1 p hp_lt]
          cases hc1p : c1.contains p
          · rfl
          · have hc1p_v : (circleOfFlat D (b₁.1.take n ++ [true, false, true]) (4 * n)).contains p =
                true := by
              rw [← hv'_eq]; exact hc1p
            have hp_not_loop : p ∉ loopList := hC101_4n_disj₁ p hc1p_v
            have hp_ext : p ∈ extM := hNot_loop_ext p hp_lt hp_not_loop
            have hsc001_p : sameCircleFlat D b₁.1 (4 * n) p = true := by
              rw [hb₁_v]
              exact (hC001_4n₁ p).mpr (Or.inr hc1p_v)
            rw [hm₁_ext p hp_ext]
            exact hValid_const b₁.1 b₁.2.1 hb₁_valid (4 * n) p h4nD hpD hsc001_p
        have hfout2_false :
            ((m₂.1, m₂.2.1) ==
              (v', setCircleLabelFlat (n + 3) c1 (!b0)
                (setCircleLabelFlat (n + 3) c2 true b₁.2.1))) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          have hfp2_eq : m₂.2.1 = setCircleLabelFlat (n + 3) c1 (!b0)
              (setCircleLabelFlat (n + 3) c2 true b₁.2.1) :=
            congrArg Prod.snd (beq_iff_eq.mp heq)
          have hval_lhs := hm₂_loop (4 * n + 1) h4n1_loop
          rw [hfp2_eq, hSetCL_getD (n + 3) c1 (!b0) _ (4 * n + 1) h4n1_lt] at hval_lhs
          have hc1_4n1 : c1.contains (4 * n + 1) = false := by
            apply Bool.eq_false_iff.mpr
            intro hc
            have hc_v : (circleOfFlat D (b₁.1.take n ++ [true, false, true]) (4 * n)).contains
                (4 * n + 1) = true := by
              rw [← hv'_eq]; exact hc
            exact hC101_4n_disj₁ (4 * n + 1) hc_v h4n1_loop
          have hc2_4n1 : c2.contains (4 * n + 1) = true := by
            dsimp only [c2]
            rw [hv'_eq, hLoopC₁ (4 * n + 1), List.contains_iff_mem]
            exact h4n1_loop
          rw [hc1_4n1] at hval_lhs
          simp only [Bool.false_eq_true, ↓reduceIte,
            hSetCL_getD (n + 3) c2 true b₁.2.1 (4 * n + 1) h4n1_lt, hc2_4n1] at hval_lhs
          exact Bool.noConfusion hval_lhs
        have hedge_n :
            leeEdgeCoeffInt D (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) n =
              if (m₂.1, m₂.2.1) == ((piv₁.mate b₁).1, (piv₁.mate b₁).2.1) then
                koszulSignInt b₁.1 n
              else 0 := by
          unfold leeEdgeCoeffInt
          dsimp only
          rw [hb₁_getn, hsc001_b1, hDlen]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
          have hv'_mate : v' = (piv₁.mate b₁).1 := rfl
          dsimp only [b0] at hfout1 hfout2_false
          cases hb0_case : b₁.2.1.getD (4 * n) false
          · rw [hb0_case] at hfout1 hfout2_false
            simp only [Bool.not_false] at hfout2_false
            change (if (m₂.1, m₂.2.1) == (v', setCircleLabelFlat (n + 3) c1 false
                (setCircleLabelFlat (n + 3) c2 false b₁.2.1)) then koszulSignInt b₁.1 n else 0) +
              (if (m₂.1, m₂.2.1) == (v', setCircleLabelFlat (n + 3) c1 true
                (setCircleLabelFlat (n + 3) c2 true b₁.2.1)) then koszulSignInt b₁.1 n else 0) = _
            rw [hfout1, hfout2_false]
            simp only [hv'_mate, Bool.false_eq_true, ↓reduceIte, add_zero]
          · rw [hb0_case] at hfout1 hfout2_false
            simp only [Bool.not_true] at hfout2_false
            change (if (m₂.1, m₂.2.1) == (v', setCircleLabelFlat (n + 3) c1 true
                (setCircleLabelFlat (n + 3) c2 false b₁.2.1)) then koszulSignInt b₁.1 n else 0) +
              (if (m₂.1, m₂.2.1) == (v', setCircleLabelFlat (n + 3) c1 false
                (setCircleLabelFlat (n + 3) c2 true b₁.2.1)) then koszulSignInt b₁.1 n else 0) = _
            rw [hfout1, hfout2_false]
            simp only [hv'_mate, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [hedge_n]
        by_cases hb_eq : b₁ = b₂
        · subst hb_eq
          simp [m₂, piv₁, r3Piv1]
        · have hpair_ne : ((m₂.1, m₂.2.1) == ((piv₁.mate b₁).1, (piv₁.mate b₁).2.1)) = false := by
            apply Bool.eq_false_iff.mpr
            intro hp_eq
            obtain ⟨heq1, heq2⟩ := Prod.mk.inj (beq_iff_eq.mp hp_eq)
            have hm_eq : piv₁.mate b₁ = m₂ :=
              Prod.ext heq1.symm (Prod.ext heq2.symm (by rw [hm₁_ff, hm₂_ff, hff]))
            exact hb_eq (hMate_inj b₁ b₂ hb₁ hb₂ hisB₁ hisB₂ hm_eq)
          simp [hb_eq, hpair_ne]
      · have hff_m2 : (b₁.2.2 == m₂.2.2) = false := by
          rw [hm₂_ff]
          exact Bool.eq_false_iff.mpr (fun hc => hff (beq_iff_eq.mp hc))
        have hb_ne : b₁ ≠ b₂ := fun heq => hff (heq ▸ rfl)
        simp [hff_m2, hb_ne]

  
  
  
  have hPresColor : PivotPreservesExtColor M C₀ extM piv₁ := by
    intro κPort κFree z hz_supp hz_ext
    let rem₁ := remGens C₀ piv₁
    have hrem₁_char : ∀ g : LinkLeeGen, C₀.gens.contains g = true →
        rem₁.contains g =
          (!(g.1.drop n == [false, false, true]) &&
           !((g.1.drop n == [true, false, true]) && !g.2.1.getD (4 * n + 1) false)) := by
      intro g hg
      have hrem_eq : rem₁ = (r3Red1Complex M n).gens := rfl
      rw [hrem_eq, hStep1Char.2]
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem, List.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨List.contains_iff_mem.mp hg, h⟩⟩
    
    have h_color_slice :
        ∀ (v : List Bool) (cPort : ℕ → Bool) (cFree : ℕ → Bool),
          (∀ p < 4 * M.crossings.length,
            cPort (sigmaArcFlat D p) = cPort p ∧
            cPort (sigmaResFlat v p) = cPort p) →
          ((∃ p ∈ extM, cPort p ≠ κPort p) ∨
           (∃ u < M.numFree, cFree u ≠ κFree u)) →
          innerLinkLee M (leeStateVec M v cPort cFree) (inGenList rem₁ z) = 0 ∧
          innerLinkLee M (leeStateVec M v cPort cFree) (gaussH C₀ piv₁ z) = 0 := by
      intro v cPort cFree hcInv hDis
      let vec := leeStateVec M v cPort cFree
      have hcPort_const : ∀ p q : ℕ, p < 4 * (n + 3) →
          sameCircleFlat D v p q = true → cPort p = cPort q := by
        intro p q hp hsc
        have hpD : p < 4 * D.length := by rw [hDlen]; exact hp
        obtain ⟨_, hrel⟩ := (hCirc_rel v p hpD q).mp hsc
        have h_ind : ∀ x : ℕ, Relation.ReflTransGen (PortStepRel D v) p x →
            x < 4 * D.length ∧ cPort p = cPort x := by
          intro x hx_rel
          induction hx_rel with
          | refl => exact ⟨hpD, rfl⟩
          | tail _ hstep ih =>
            rcases ih with ⟨hb_lt, hcp_b⟩
            rcases hstep with rfl | rfl
            · exact ⟨(hArc_lt _).mp hb_lt, hcp_b.trans (hcInv _ hb_lt).1.symm⟩
            · exact ⟨((hRes_props v _).2).mp hb_lt, hcp_b.trans (hcInv _ hb_lt).2.symm⟩
        exact (h_ind q hrel).2
      
      have h_loop_ext : ∀ (v₀ : List Bool), v₀.length = n →
          let v₀₀₁ := v₀ ++ [false, false, true]
          let v₁₀₁ := v₀ ++ [true, false, true]
          let cPort_b : Bool → ℕ → Bool := fun β p => if p ∈ loopList then β else cPort p
          let vec_b : Bool → LinkLeeGen → ℚ := fun β => leeStateVec M v₁₀₁ (cPort_b β) cFree
          let extProd : LinkLeeGen → ℚ := fun g =>
            (((circleRepsFlat D v₀₀₁).map (fun p =>
              if (!cPort p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod) *
            (((List.range M.numFree).map (fun u =>
              if (!cFree u) && g.2.2.getD u false then (-1 : ℚ) else 1)).prod)
          (v = v₁₀₁ ∨ v = v₀₀₁) →
          innerLinkLee M (vec_b true) z = 0 ∧
          innerLinkLee M (vec_b false) z = 0 ∧
          (∀ (cP : ℕ → Bool) (g : LinkLeeGen),
            (∀ p ∈ extM, cP p = cPort p) →
            C₀.gens.contains g = true → g.1 = v₁₀₁ →
            leeStateVec M v₁₀₁ cP cFree g =
              (if (!cP (4 * n + 1)) && g.2.1.getD (4 * n + 1) false then (-1 : ℚ) else 1) *
                extProd g) ∧
          (∀ b : LinkLeeGen, C₀.gens.contains b = true → b.1 = v₀₀₁ →
            leeStateVec M v₀₀₁ cPort cFree b = vec_b true (piv₁.mate b)) := by
        intro v₀ hv₀_len v₀₀₁ v₁₀₁ cPort_b vec_b extProd hv_or
        obtain ⟨_, hRes101_loop, _, _, _, hSC_ext, _, _, _, hReps001_ext, hReps_perm, _⟩ :=
          hCirc_v0 v₀ hv₀_len
        have hcPort_b_orth : ∀ β : Bool, innerLinkLee M (vec_b β) z = 0 := by
          intro β
          apply hz_ext v₁₀₁ (cPort_b β) cFree
          · intro p hpD
            have hp : p < 4 * (n + 3) := by rw [← hDlen]; exact hpD
            have hstep_b : ∀ q : ℕ, q < 4 * (n + 3) →
                sameCircleFlat D v₁₀₁ p q = true →
                (p ∈ loopList ↔ q ∈ loopList) →
                cPort_b β q = cPort_b β p := by
              intro q hq hsc101 hloop_iff
              by_cases hpl : p ∈ loopList
              · have hql : q ∈ loopList := hloop_iff.mp hpl
                simp [cPort_b, hpl, hql]
              · have hql : q ∉ loopList := fun hq_in => hpl (hloop_iff.mpr hq_in)
                have hp_ext : p ∈ extM := hNot_loop_ext p hp hpl
                have hq_ext : q ∈ extM := hNot_loop_ext q hq hql
                have hsc_v : sameCircleFlat D v p q = true := by
                  rcases hv_or with rfl | rfl
                  · exact hsc101
                  · rw [(hSC_ext p hp_ext q hq_ext).1]; exact hsc101
                simp only [cPort_b, hpl, hql, ↓reduceIte]
                exact (hcPort_const p q hp hsc_v).symm
            exact ⟨hstep_b (sigmaArcFlat D p) (hSC_arc v₁₀₁ p hp).1 (hSC_arc v₁₀₁ p hp).2
                     (hArc_inv p hp).1,
                   hstep_b (sigmaResFlat v₁₀₁ p) (hSC_res v₁₀₁ p hp).1 (hSC_res v₁₀₁ p hp).2
                     (hRes101_loop p hp)⟩
          · rcases hDis with ⟨p, hp_ext, hp_ne⟩ | hfree_dis
            · refine Or.inl ⟨p, hp_ext, ?_⟩
              simp [cPort_b, hExt_not_loop p hp_ext, hp_ne]
            · exact Or.inr hfree_dis
        have hfactor : ∀ (cP : ℕ → Bool) (g : LinkLeeGen),
            (∀ p ∈ extM, cP p = cPort p) →
            C₀.gens.contains g = true → g.1 = v₁₀₁ →
            leeStateVec M v₁₀₁ cP cFree g =
              (if (!cP (4 * n + 1)) && g.2.1.getD (4 * n + 1) false then (-1 : ℚ) else 1) *
                extProd g := by
          intro cP g hcP_ext hg_mem hg_v
          unfold leeStateVec
          have hg_cont : (allValidLinkLeeGens M).contains g = true := hg_mem
          simp only [hg_cont, hg_v, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          have hperm_prod := (hReps_perm.map (fun p =>
            if (!cP p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod_eq
          change (((circleRepsFlat D v₁₀₁).map (fun p =>
              if (!cP p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod) * _ = _
          rw [hperm_prod]
          simp only [List.map_cons, List.prod_cons]
          have htail_eq :
              ((circleRepsFlat D v₀₀₁).map (fun p =>
                if (!cP p) && g.2.1.getD p false then (-1 : ℚ) else 1)) =
              ((circleRepsFlat D v₀₀₁).map (fun p =>
                if (!cPort p) && g.2.1.getD p false then (-1 : ℚ) else 1)) := by
            apply List.map_congr_left
            intro r hr
            rw [hcP_ext r (hReps001_ext r hr)]
          rw [htail_eq, mul_assoc]
        have hmate_state : ∀ b : LinkLeeGen, C₀.gens.contains b = true → b.1 = v₀₀₁ →
            leeStateVec M v₀₀₁ cPort cFree b = vec_b true (piv₁.mate b) := by
          intro b hb_mem hb_v
          have hb_isB : piv₁.isB b = true := by
            dsimp only [piv₁, r3Piv1]
            rw [hb_v, List.drop_left' hv₀_len]
            rfl
          obtain ⟨hm_mem, _, _, hm_v, hm_ff, _, _, hm_ext⟩ := hMate_props b hb_mem hb_isB
          have hm_v101 : (piv₁.mate b).1 = v₁₀₁ := by
            rw [hm_v, hb_v, List.take_left' hv₀_len]
          have hvecT := hfactor (cPort_b true) (piv₁.mate b)
            (fun p hp => by simp [cPort_b, hExt_not_loop p hp]) hm_mem hm_v101
          have hcT_4n1 : cPort_b true (4 * n + 1) = true := by simp [cPort_b, h4n1_loop]
          dsimp only [vec_b]
          rw [hvecT, hcT_4n1]
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
          unfold leeStateVec
          have hb_cont : (allValidLinkLeeGens M).contains b = true := hb_mem
          simp only [hb_cont, hb_v, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          dsimp only [extProd, D]
          have hpProd_eq :
              ((circleRepsFlat M.crossings v₀₀₁).map (fun p =>
                if (!cPort p) && b.2.1.getD p false then (-1 : ℚ) else 1)) =
              ((circleRepsFlat M.crossings v₀₀₁).map (fun p =>
                if (!cPort p) && (piv₁.mate b).2.1.getD p false then (-1 : ℚ) else 1)) := by
            apply List.map_congr_left
            intro r hr
            rw [hm_ext r (hReps001_ext r hr)]
          rw [hpProd_eq, hm_ff]
        exact ⟨hcPort_b_orth true, hcPort_b_orth false, hfactor, hmate_state⟩

      
      refine ⟨?_, ?_⟩
      · 
        by_cases hv_len : v.length = n + 3
        · by_cases hdrop001 : v.drop n = [false, false, true]
          · 
            unfold innerLinkLee
            apply h_sum_zero
            intro g hg_in
            have hg_mem : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_in
            by_cases hgv : g.1 = v
            · have hrem_g : rem₁.contains g = false := by
                rw [hrem₁_char g hg_mem, hgv, hdrop001]
                rfl
              simp only [inGenList, hrem_g, Bool.false_eq_true, ↓reduceIte, mul_zero]
            · have hgv_b : (g.1 == v) = false :=
                Bool.eq_false_iff.mpr (fun hc => hgv (beq_iff_eq.mp hc))
              simp only [leeStateVec, hgv_b, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, zero_mul]
          · by_cases hdrop101 : v.drop n = [true, false, true]
            · 
              let v₀ := v.take n
              have hv₀_len : v₀.length = n := List.length_take_of_le (by omega)
              let v₁₀₁ := v₀ ++ [true, false, true]
              have hv_eq : v = v₁₀₁ := by
                simpa [v₀, v₁₀₁, hdrop101] using (List.take_append_drop n v).symm
              obtain ⟨horthT, horthF, hfactor, _⟩ := h_loop_ext v₀ hv₀_len (Or.inl hv_eq)
              let cPort_b : Bool → ℕ → Bool := fun β p => if p ∈ loopList then β else cPort p
              let vec_b : Bool → LinkLeeGen → ℚ := fun β => leeStateVec M v₁₀₁ (cPort_b β) cFree
              let η : ℚ := if !cPort (4 * n + 1) then -1 else 1
              have hptwise : ∀ g ∈ allValidLinkLeeGens M,
                  vec g * inGenList rem₁ z g =
                    (η / 2) * (vec_b true g * z g) + (-η / 2) * (vec_b false g * z g) := by
                intro g hg_in
                have hg_mem : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_in
                by_cases hgv : g.1 = v₁₀₁
                · have hg_drop : g.1.drop n = [true, false, true] := by
                    rw [hgv, List.drop_left' hv₀_len]
                  have hvec_g := hfactor cPort g (fun _ _ => rfl) hg_mem hgv
                  have hvecT_g := hfactor (cPort_b true) g
                    (fun p hp => by simp [cPort_b, hExt_not_loop p hp]) hg_mem hgv
                  have hvecF_g := hfactor (cPort_b false) g
                    (fun p hp => by simp [cPort_b, hExt_not_loop p hp]) hg_mem hgv
                  have hcT : cPort_b true (4 * n + 1) = true := by simp [cPort_b, h4n1_loop]
                  have hcF : cPort_b false (4 * n + 1) = false := by simp [cPort_b, h4n1_loop]
                  have hv_vec : vec g = leeStateVec M v₁₀₁ cPort cFree g := by
                    dsimp only [vec]; rw [hv_eq]
                  rw [hv_vec, hvec_g]
                  dsimp only [vec_b]
                  rw [hvecT_g, hvecF_g, hcT, hcF]
                  cases hb4n1 : g.2.1.getD (4 * n + 1) false
                  · have hrem_g : rem₁.contains g = false := by
                      rw [hrem₁_char g hg_mem, hg_drop, hb4n1]
                      rfl
                    simp only [inGenList, hrem_g, Bool.false_eq_true, ↓reduceIte,
                      Bool.and_false, mul_zero]
                    ring
                  · have hrem_g : rem₁.contains g = true := by
                      rw [hrem₁_char g hg_mem, hg_drop, hb4n1]
                      rfl
                    simp only [inGenList, hrem_g, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
                      Bool.not_true, Bool.not_false]
                    dsimp only [η]
                    ring
                · have hgv_b1 : (g.1 == v) = false := by
                    rw [hv_eq]
                    exact Bool.eq_false_iff.mpr (fun hc => hgv (beq_iff_eq.mp hc))
                  have hgv_b2 : (g.1 == v₁₀₁) = false :=
                    Bool.eq_false_iff.mpr (fun hc => hgv (beq_iff_eq.mp hc))
                  dsimp only [vec, vec_b]
                  simp only [leeStateVec, hgv_b1, hgv_b2, Bool.and_false, Bool.false_eq_true,
                    ↓reduceIte, zero_mul, mul_zero, add_zero]
              unfold innerLinkLee
              rw [List.map_congr_left hptwise, List.sum_map_add, h_sum_smul, h_sum_smul]
              change (η / 2) * innerLinkLee M (vec_b true) z +
                  (-η / 2) * innerLinkLee M (vec_b false) z = 0
              rw [horthT, horthF]
              ring
            · 
              have hcongr : ∀ g ∈ allValidLinkLeeGens M,
                  vec g * inGenList rem₁ z g = vec g * z g := by
                intro g hg_in
                have hg_mem : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_in
                by_cases hgv : g.1 = v
                · have h001_f : (g.1.drop n == [false, false, true]) = false := by
                    rw [hgv]
                    exact Bool.eq_false_iff.mpr (fun hc => hdrop001 (beq_iff_eq.mp hc))
                  have h101_f : (g.1.drop n == [true, false, true]) = false := by
                    rw [hgv]
                    exact Bool.eq_false_iff.mpr (fun hc => hdrop101 (beq_iff_eq.mp hc))
                  have hrem_g : rem₁.contains g = true := by
                    rw [hrem₁_char g hg_mem, h001_f, h101_f]
                    rfl
                  simp only [inGenList, hrem_g, ↓reduceIte]
                · have hgv_b : (g.1 == v) = false :=
                    Bool.eq_false_iff.mpr (fun hc => hgv (beq_iff_eq.mp hc))
                  dsimp only [vec]
                  simp only [leeStateVec, hgv_b, Bool.and_false, Bool.false_eq_true,
                    ↓reduceIte, zero_mul]
              unfold innerLinkLee
              rw [List.map_congr_left hcongr]
              exact hz_ext v cPort cFree hcInv hDis
        · 
          unfold innerLinkLee
          apply h_sum_zero
          intro g hg_in
          have hg_mem : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_in
          have hgv : g.1 ≠ v := fun heq => hv_len (heq ▸ (hGen_lens g hg_mem).1)
          have hgv_b : (g.1 == v) = false :=
            Bool.eq_false_iff.mpr (fun hc => hgv (beq_iff_eq.mp hc))
          simp only [leeStateVec, hgv_b, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, zero_mul]
      · 
        by_cases hv_slice : v.length = n + 3 ∧ v.drop n = [false, false, true]
        · rcases hv_slice with ⟨hv_len, hdrop001⟩
          let v₀ := v.take n
          have hv₀_len : v₀.length = n := List.length_take_of_le (by omega)
          let v₀₀₁ := v₀ ++ [false, false, true]
          let v₁₀₁ := v₀ ++ [true, false, true]
          have hv_eq : v = v₀₀₁ := by
            simpa [v₀, v₀₀₁, hdrop001] using (List.take_append_drop n v).symm
          obtain ⟨horthT, horthF, hfactor, hmate_state⟩ := h_loop_ext v₀ hv₀_len (Or.inr hv_eq)
          let cPort_b : Bool → ℕ → Bool := fun β p => if p ∈ loopList then β else cPort p
          let vec_b : Bool → LinkLeeGen → ℚ := fun β => leeStateVec M v₁₀₁ (cPort_b β) cFree
          let s₀ : ℚ := (koszulSignInt v n : ℚ)
          let B_v := C₀.gens.filter (fun b => b.1 == v)
          let D_v := C₀.gens.filter (fun d => (d.1 == v₁₀₁) && !d.2.1.getD (4 * n + 1) false)
          
          have h_to_Bv :
              innerLinkLee M vec (gaussH C₀ piv₁ z) =
                s₀ * ((B_v.map (fun b => vec b * z (piv₁.mate b))).sum) := by
            have hpt : ∀ g ∈ C₀.gens,
                vec g * gaussH C₀ piv₁ z g =
                  if g.1 == v then s₀ * (vec g * z (piv₁.mate g)) else 0 := by
              intro g hg_in
              have hg_mem : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_in
              cases hgv_b : (g.1 == v)
              · dsimp only [vec]
                simp only [leeStateVec, hgv_b, Bool.and_false, Bool.false_eq_true,
                  ↓reduceIte, zero_mul]
              · have hgv : g.1 = v := beq_iff_eq.mp hgv_b
                have hisB_g : piv₁.isB g = true := by
                  dsimp only [piv₁, r3Piv1]
                  rw [hgv, hdrop001]
                  rfl
                have hm_mem : C₀.gens.contains (piv₁.mate g) = true :=
                  (hMate_props g hg_mem hisB_g).1
                have hsgn_g : piv₁.sgn g = s₀ := by
                  dsimp only [piv₁, r3Piv1, s₀]
                  rw [hgv]
                dsimp only [gaussH, inGenList]
                rw [hg_mem, hisB_g, hm_mem, hsgn_g]
                simp only [Bool.and_self, ↓reduceIte]
                ring
            unfold innerLinkLee
            change ((C₀.gens.map (fun g => vec g * gaussH C₀ piv₁ z g)).sum) = _
            rw [List.map_congr_left hpt, h_sum_filter, h_sum_smul]
          
          have hPerm_BD : (B_v.map piv₁.mate).Perm D_v := by
            have hBv_nd : B_v.Nodup := hGens_nodup.filter _
            have hDv_nd : D_v.Nodup := hGens_nodup.filter _
            have hmap_nd : (B_v.map piv₁.mate).Nodup := by
              apply hBv_nd.map_on
              intro b₁ hb₁_in b₂ hb₂_in hmeq
              rw [List.mem_filter] at hb₁_in hb₂_in
              have hb₁_mem : C₀.gens.contains b₁ = true := List.contains_iff_mem.mpr hb₁_in.1
              have hb₂_mem : C₀.gens.contains b₂ = true := List.contains_iff_mem.mpr hb₂_in.1
              have hisB₁ : piv₁.isB b₁ = true := by
                dsimp only [piv₁, r3Piv1]
                rw [beq_iff_eq.mp hb₁_in.2, hdrop001]; rfl
              have hisB₂ : piv₁.isB b₂ = true := by
                dsimp only [piv₁, r3Piv1]
                rw [beq_iff_eq.mp hb₂_in.2, hdrop001]; rfl
              exact hMate_inj b₁ b₂ hb₁_mem hb₂_mem hisB₁ hisB₂ hmeq
            rw [List.perm_ext_iff_of_nodup hmap_nd hDv_nd]
            intro d
            rw [List.mem_map, List.mem_filter]
            constructor
            · rintro ⟨b, hb_in, rfl⟩
              rw [List.mem_filter] at hb_in
              have hb_mem : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_in.1
              have hb_v : b.1 = v := beq_iff_eq.mp hb_in.2
              have hisB_b : piv₁.isB b = true := by
                dsimp only [piv₁, r3Piv1]; rw [hb_v, hdrop001]; rfl
              obtain ⟨hm_mem, _, _, hm_v, _, _, hm_loop, _⟩ := hMate_props b hb_mem hisB_b
              have hm_v101 : (piv₁.mate b).1 = v₁₀₁ := by
                rw [hm_v, hb_v, hv_eq, List.take_left' hv₀_len]
              refine ⟨List.contains_iff_mem.mp hm_mem, ?_⟩
              simp only [hm_v101, beq_self_eq_true, hm_loop (4 * n + 1) h4n1_loop,
                Bool.not_false, Bool.and_self]
            · rintro ⟨hd_in, hd_cond⟩
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hd_cond
              rcases hd_cond with ⟨hd_v101, hd_4n1⟩
              have hd_mem : C₀.gens.contains d = true := List.contains_iff_mem.mpr hd_in
              have hd_drop : d.1.drop n = [true, false, true] := by
                rw [hd_v101, List.drop_left' hv₀_len]
              have hpivD : isPivotD C₀ piv₁ d = true :=
                (hStep1Char.1 d).mpr ⟨hd_mem, hd_drop, hd_4n1⟩
              unfold isPivotD at hpivD
              rw [List.any_eq_true] at hpivD
              obtain ⟨b, hb_in, hb_cond⟩ := hpivD
              simp only [Bool.and_eq_true, beq_iff_eq] at hb_cond
              rcases hb_cond with ⟨hisB_b, hmate_bd⟩
              have hb_mem : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_in
              obtain ⟨hb_vlen, _, _⟩ := hGen_lens b hb_mem
              have hbtake_len : (b.1.take n).length = n := List.length_take_of_le (by omega)
              obtain ⟨_, _, hb_v_eq, hm_v_eq, _, _, _, _⟩ := hMate_props b hb_mem hisB_b
              have hbtake : b.1.take n = v₀ := by
                have hv_eq_d : (piv₁.mate b).1 = v₁₀₁ := by rw [hmate_bd, hd_v101]
                rw [hm_v_eq] at hv_eq_d
                have ht := congrArg (List.take n) hv_eq_d
                rwa [List.take_left' hbtake_len, List.take_left' hv₀_len] at ht
              have hb_v_final : b.1 = v := by
                rw [hb_v_eq, hbtake, hv_eq]
              refine ⟨b, List.mem_filter.mpr ⟨hb_in, beq_iff_eq.mpr hb_v_final⟩, hmate_bd⟩
          
          have hBv_eq_Dv :
              (B_v.map (fun b => vec b * z (piv₁.mate b))).sum =
                (D_v.map (fun d => vec_b true d * z d)).sum := by
            have hcongr_Bv : ∀ b ∈ B_v,
                vec b * z (piv₁.mate b) = vec_b true (piv₁.mate b) * z (piv₁.mate b) := by
              intro b hb_in
              rw [List.mem_filter] at hb_in
              have hb_mem : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_in.1
              have hb_v001 : b.1 = v₀₀₁ := by
                rw [beq_iff_eq.mp hb_in.2, hv_eq]
              have hvec_b : vec b = leeStateVec M v₀₀₁ cPort cFree b := by
                dsimp only [vec]; rw [hv_eq]
              rw [hvec_b, hmate_state b hb_mem hb_v001]
            rw [List.map_congr_left hcongr_Bv]
            have hmap_comp :
                B_v.map (fun b => vec_b true (piv₁.mate b) * z (piv₁.mate b)) =
                  (B_v.map piv₁.mate).map (fun d => vec_b true d * z d) := by
              rw [List.map_map]; rfl
            rw [hmap_comp]
            exact (hPerm_BD.map (fun d => vec_b true d * z d)).sum_eq
          have hDv_hadamard :
              (D_v.map (fun d => vec_b true d * z d)).sum =
                (1 / 2 : ℚ) * innerLinkLee M (vec_b true) z +
                  (1 / 2 : ℚ) * innerLinkLee M (vec_b false) z := by
            rw [← h_sum_filter]
            have hpt : ∀ g ∈ C₀.gens,
                (if (g.1 == v₁₀₁) && !g.2.1.getD (4 * n + 1) false then vec_b true g * z g else 0) =
                  (1 / 2 : ℚ) * (vec_b true g * z g) + (1 / 2 : ℚ) * (vec_b false g * z g) := by
              intro g hg_in
              have hg_mem : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_in
              by_cases hgv : g.1 = v₁₀₁
              · have hvecT_g := hfactor (cPort_b true) g
                  (fun p hp => by simp [cPort_b, hExt_not_loop p hp]) hg_mem hgv
                have hvecF_g := hfactor (cPort_b false) g
                  (fun p hp => by simp [cPort_b, hExt_not_loop p hp]) hg_mem hgv
                have hcT : cPort_b true (4 * n + 1) = true := by simp [cPort_b, h4n1_loop]
                have hcF : cPort_b false (4 * n + 1) = false := by simp [cPort_b, h4n1_loop]
                dsimp only [vec_b]
                rw [hvecT_g, hvecF_g, hcT, hcF]
                simp only [hgv, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.not_false]
                cases g.2.1.getD (4 * n + 1) false <;>
                  simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true,
                    Bool.and_false, Bool.and_true, ↓reduceIte] <;> ring
              · have hgv_b : (g.1 == v₁₀₁) = false :=
                  Bool.eq_false_iff.mpr (fun hc => hgv (beq_iff_eq.mp hc))
                dsimp only [vec_b]
                simp only [leeStateVec, hgv_b, Bool.false_and, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, add_zero]
            rw [List.map_congr_left hpt, List.sum_map_add, h_sum_smul, h_sum_smul]
            rfl
          rw [h_to_Bv, hBv_eq_Dv, hDv_hadamard, horthT, horthF]
          ring
        · 
          unfold innerLinkLee
          apply h_sum_zero
          intro g hg_in
          have hg_mem : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_in
          cases hisB_g : piv₁.isB g
          · simp only [gaussH, hisB_g, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
          · have hg_drop : g.1.drop n = [false, false, true] := by
              dsimp only [piv₁, r3Piv1] at hisB_g
              exact beq_iff_eq.mp hisB_g
            have hgv : g.1 ≠ v := fun heq =>
              hv_slice ⟨heq ▸ (hGen_lens g hg_mem).1, heq ▸ hg_drop⟩
            have hgv_b : (g.1 == v) = false :=
              Bool.eq_false_iff.mpr (fun hc => hgv (beq_iff_eq.mp hc))
            simp only [leeStateVec, hgv_b, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, zero_mul]
    exact ⟨fun v cPort cFree hcInv hDis => (h_color_slice v cPort cFree hcInv hDis).1,
           fun v cPort cFree hcInv hDis => (h_color_slice v cPort cFree hcInv hDis).2⟩

  exact ⟨hValidPivot, hPresColor, hStep1Char⟩


theorem r3_step2_pivot_and_ext_color (n : ℕ) (M : CheckerboardLink)
    (extM loopList : List ℕ) (p_em : ℕ)
    (hM : IsValidCheckerboardLink M)
    (hComb : LinkDiagramCombinatorics M)
    (hCirc : R3SingleSideCircleSpec n M extM loopList p_em)
    (hStep1 : R3Step1Char n M)
    (hValC₀ : IsValidFilteredComplex (linkComplexOf M))
    (hPiv1 : ValidBlockPivot (linkComplexOf M) (r3Piv1 M n))
    (hGS1 : GaussStepProps M (linkComplexOf M) (r3Piv1 M n)) :
    (∀ b : LinkLeeGen,
      (r3Red1Complex M n).gens.contains b = true →
      (r3Piv2 M n).isB b = true →
      gaussF (linkComplexOf M) (r3Piv1 M n) (deltaLeeGen b) = deltaLeeGen b) ∧
    ValidBlockPivot (r3Red1Complex M n) (r3Piv2 M n) ∧
    PivotPreservesExtColor M (r3Red1Complex M n) extM (r3Piv2 M n) ∧
    (r3Red2Complex M n).gens =
      (allValidLinkLeeGens M).filter (fun g => isR3SurvTail (g.1.drop n)) :=
by
  let _ := hM
  let _ := hValC₀
  let _ := hPiv1
  let D := M.crossings
  let C₀ := linkComplexOf M
  let piv₁ := r3Piv1 M n
  let C₁ := r3Red1Complex M n
  let piv₂ := r3Piv2 M n
  let C₂ := r3Red2Complex M n

  rcases hComb with ⟨_hArcsLen, _hArcInv, hArcLtIff, _hArcGe, hResProps,
    _hArcIcc, _hArcEqIff, hCircReach, hScSymm₀, hScTrans₀,
    _hRepsProps, hValidConst₀, _hBoolLists, _hValidLeeGens,
    ⟨hAllNodup, hAllMem⟩, _hPermOri, _hOriConst⟩

  rcases hCirc with ⟨hDLen, _hLoopNodup, hLoopBd, hExtBd, hPart,
    _h4n_ext, _h4n3_ext, h4n1_loop, _h4n2_loop, _h4n8_loop, _h4n11_loop,
    _h4n9_ext, _h4n10_ext, hEmDisj, hArcLoopExt, hV0⟩

  rcases hStep1 with ⟨hPivD1_iff, hC1Gens_eq⟩
  rcases hGS1 with ⟨_hValC1, _, _, _, _, _, _, hGS1_Fdiff, _⟩

  have h_arc_lt : ∀ p < 4 * (n + 3), sigmaArcFlat D p < 4 * (n + 3) := by
    intro p hp
    have h := hArcLtIff p
    rw [hDLen] at h
    exact h.mp hp

  have h_res_lt : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 3) → sigmaResFlat w p < 4 * (n + 3) := by
    intro w p hp
    have h := (hResProps w p).2
    rw [hDLen] at h
    exact h.mp hp

  have h_sc_refl : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 3) → sameCircleFlat D w p p = true := by
    intro w p hp
    unfold sameCircleFlat
    have h := hCircReach w p (by omega) p
    rw [hDLen] at h
    exact h.mpr ⟨hp, Relation.ReflTransGen.refl⟩

  have h_sc_arc : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 3) →
      sameCircleFlat D w p (sigmaArcFlat D p) = true := by
    intro w p hp
    unfold sameCircleFlat
    have h := hCircReach w p (by omega) (sigmaArcFlat D p)
    rw [hDLen] at h
    exact h.mpr ⟨h_arc_lt p hp, Relation.ReflTransGen.single (Or.inl rfl)⟩

  have h_sc_res : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 3) →
      sameCircleFlat D w p (sigmaResFlat w p) = true := by
    intro w p hp
    unfold sameCircleFlat
    have h := hCircReach w p (by omega) (sigmaResFlat w p)
    rw [hDLen] at h
    exact h.mpr ⟨h_res_lt w p hp, Relation.ReflTransGen.single (Or.inr rfl)⟩

  have h_sc_symm : ∀ (w : List Bool) (p q : ℕ),
      p < 4 * (n + 3) → q < 4 * (n + 3) →
      sameCircleFlat D w p q = sameCircleFlat D w q p := by
    intro w p q hp hq
    exact hScSymm₀ w p q (by omega) (by omega)

  have h_sc_trans : ∀ (w : List Bool) (p q r : ℕ),
      p < 4 * (n + 3) → q < 4 * (n + 3) → r < 4 * (n + 3) →
      sameCircleFlat D w p q = true → sameCircleFlat D w q r = true →
      sameCircleFlat D w p r = true := by
    intro w p q r hp hq hr h1 h2
    exact hScTrans₀ w p q r (by omega) (by omega) (by omega) h1 h2

  have h_valid_const : ∀ (w f : List Bool), isValidLeeGen D (w, f) = true →
      ∀ p q : ℕ, p < 4 * (n + 3) → q < 4 * (n + 3) →
        sameCircleFlat D w p q = true → f.getD p false = f.getD q false := by
    intro w f hv p q hp hq hsc
    exact hValidConst₀ w f hv p q (by omega) (by omega) hsc

  have h_validLee_iff : ∀ (v f : List Bool),
      isValidLeeGen D (v, f) = true ↔
        v.length = n + 3 ∧
        f.length = 4 * (n + 3) ∧
        ∀ p < 4 * (n + 3),
          f.getD (sigmaArcFlat D p) false = f.getD p false ∧
          f.getD (sigmaResFlat v p) false = f.getD p false := by
    intro v f
    unfold isValidLeeGen
    rw [hDLen]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    tauto

  have h_c0_iff : ∀ g : LinkLeeGen,
      C₀.gens.contains g = true ↔
        isValidLeeGen D (g.1, g.2.1) = true ∧ g.2.2.length = M.numFree := by
    intro g
    change (allValidLinkLeeGens M).contains g = true ↔ _
    rw [List.contains_iff_mem, hAllMem]

  have h_setLbl_len : ∀ (C : List ℕ) (val : Bool) (f : List Bool),
      (setCircleLabelFlat (n + 3) C val f).length = 4 * (n + 3) := by
    intro C val f
    simp [setCircleLabelFlat]

  have h_setLbl_getD : ∀ (C : List ℕ) (val : Bool) (f : List Bool) (p : ℕ),
      p < 4 * (n + 3) →
      (setCircleLabelFlat (n + 3) C val f).getD p false =
        if C.contains p then val else f.getD p false := by
    intro C val f p hp
    unfold setCircleLabelFlat
    have hlen : p < ((List.range (4 * (n + 3))).map
        (fun q => if C.contains q then val else f.getD q false)).length := by
      simp [hp]
    rw [List.getD_eq_getElem _ false hlen, List.getElem_map, List.getElem_range]

  have h_delta_sum : ∀ (xs : List LinkLeeGen) (b : LinkLeeGen) (f : LinkLeeGen → ℚ),
      xs.Nodup → b ∈ xs →
      ((xs.map (fun g => deltaLeeGen b g * f g)).sum) = f b := by
    intro xs b f hnd hmem
    induction xs with
    | nil => cases hmem
    | cons x tl ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hx_not_mem, hnd_tl⟩
        simp only [List.mem_cons] at hmem
        simp only [List.map_cons, List.sum_cons]
        by_cases hbx : x = b
        · subst hbx
          have h_zero : (tl.map (fun g => deltaLeeGen x g * f g)).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            rcases List.mem_map.mp hy with ⟨g, hg_mem, rfl⟩
            have hne : g ≠ x := fun h => hx_not_mem (h ▸ hg_mem)
            simp [deltaLeeGen, hne]
          rw [h_zero]
          simp [deltaLeeGen]
        · have hmem_tl : b ∈ tl := hmem.resolve_left (Ne.symm hbx)
          rw [ih hnd_tl hmem_tl]
          simp [deltaLeeGen, hbx]

  have h_sum_filter : ∀ {α : Type} (xs : List α) (p : α → Bool) (f : α → ℚ),
      ((xs.map (fun x => if p x then f x else 0)).sum) = (((xs.filter p).map f).sum) := by
    intro α xs p f
    induction xs with
    | nil => simp
    | cons x tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p x <;> simp [ih]

  have h_rat_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro α c xs f
    induction xs with
    | nil => simp
    | cons x tl ih => simp [mul_add, ih]

  have h_pem_ext : p_em ∈ extM := by
    rcases hEmDisj with ⟨_, _, rfl, h6, _⟩ | ⟨_, _, rfl, h4, _⟩
    · exact h6
    · exact h4

  have h_pem_lt : p_em < 4 * (n + 3) := hExtBd p_em h_pem_ext

  have h_ext_not_loop : ∀ p ∈ extM, p ∉ loopList := by
    intro p hp
    rcases hPart p (hExtBd p hp) with ⟨_, hnl⟩ | ⟨_, hne⟩
    · exact hnl
    · exact False.elim (hne hp)

  have h_not_loop_ext : ∀ p < 4 * (n + 3), p ∉ loopList → p ∈ extM := by
    intro p hp hnl
    rcases hPart p hp with ⟨he, _⟩ | ⟨hl, _⟩
    · exact he
    · exact False.elim (hnl hl)

  have h_pem_not_loop : p_em ∉ loopList := h_ext_not_loop p_em h_pem_ext

  
  
  
  have h_c1_to_c0 : ∀ g : LinkLeeGen,
      C₁.gens.contains g = true → C₀.gens.contains g = true := by
    intro g hg
    change (r3Red1Complex M n).gens.contains g = true at hg
    rw [hC1Gens_eq, List.contains_iff_mem, List.mem_filter] at hg
    change (allValidLinkLeeGens M).contains g = true
    exact List.contains_iff_mem.mpr hg.1

  have h_c0_b2_to_c1 : ∀ g : LinkLeeGen,
      C₀.gens.contains g = true → piv₂.isB g = true → C₁.gens.contains g = true := by
    intro g hg0 hgb
    change (r3Red1Complex M n).gens.contains g = true
    rw [hC1Gens_eq, List.contains_iff_mem, List.mem_filter]
    have hmem : g ∈ allValidLinkLeeGens M := List.contains_iff_mem.mp hg0
    have hb_pair : g.1.drop n = [true, false, true] ∧ g.2.1.getD (4 * n + 1) false = true := by
      simpa [piv₂, r3Piv2, Bool.and_eq_true, beq_iff_eq] using hgb
    refine ⟨hmem, ?_⟩
    rw [hb_pair.1, hb_pair.2]
    rfl

  have h_b2_coords : ∀ b : LinkLeeGen,
      C₁.gens.contains b = true → piv₂.isB b = true →
      isValidLeeGen D (b.1, b.2.1) = true ∧
      b.2.2.length = M.numFree ∧
      b.1.length = n + 3 ∧
      b.2.1.length = 4 * (n + 3) ∧
      (b.1.take n).length = n ∧
      b.1 = b.1.take n ++ [true, false, true] ∧
      b.2.1.getD (4 * n + 1) false = true := by
    intro b hb1 hbb
    obtain ⟨hb_val, hb_ff⟩ := (h_c0_iff b).mp (h_c1_to_c0 b hb1)
    obtain ⟨hb_vlen, hb_flen, _⟩ := (h_validLee_iff b.1 b.2.1).mp hb_val
    have hb_pair : b.1.drop n = [true, false, true] ∧ b.2.1.getD (4 * n + 1) false = true := by
      simpa [piv₂, r3Piv2, Bool.and_eq_true, beq_iff_eq] using hbb
    have htake_len : (b.1.take n).length = n := by
      rw [List.length_take, hb_vlen]
      omega
    have hv_eq : b.1 = b.1.take n ++ [true, false, true] := by
      calc b.1 = b.1.take n ++ b.1.drop n := (List.take_append_drop n b.1).symm
        _ = b.1.take n ++ [true, false, true] := by rw [hb_pair.1]
    exact ⟨hb_val, hb_ff, hb_vlen, hb_flen, htake_len, hv_eq, hb_pair.2⟩

  
  
  
  have h_conj1 : ∀ b : LinkLeeGen,
      C₁.gens.contains b = true →
      piv₂.isB b = true →
      gaussF C₀ piv₁ (deltaLeeGen b) = deltaLeeGen b := by
    intro b hb_c1 hb_isB
    obtain ⟨hb_val, _, hb_vlen, _, hv₀_len, hb_v_eq, hb_fp_loop⟩ := h_b2_coords b hb_c1 hb_isB
    have h_a0 : inGenList (remGens C₀ piv₁) (deltaLeeGen b) = deltaLeeGen b := by
      funext g
      unfold inGenList deltaLeeGen
      by_cases hgb : g = b
      · subst hgb
        have hrem : (remGens C₀ piv₁).contains g = true := hb_c1
        rw [hrem]
        simp
      · simp [hgb]
    have h_diff_d1_zero : ∀ d : LinkLeeGen,
        isPivotD C₀ piv₁ d = true → C₀.diff (deltaLeeGen b) d = 0 := by
      intro d hd_piv
      obtain ⟨hd_c0, hd_drop, hd_fp_loop⟩ := (hPivD1_iff d).mp hd_piv
      change linkLeeDiff M (deltaLeeGen b) d = 0
      unfold linkLeeDiff
      have hd_cont : (allValidLinkLeeGens M).contains d = true := hd_c0
      have hb_mem : b ∈ allValidLinkLeeGens M :=
        List.contains_iff_mem.mp (h_c1_to_c0 b hb_c1)
      rw [hd_cont]
      simp only [↓reduceIte]
      rw [h_delta_sum (allValidLinkLeeGens M) b
        (fun g => (linkLeeDiffCoeffInt M g d : ℚ)) hAllNodup hb_mem]
      suffices h_int : linkLeeDiffCoeffInt M b d = 0 by simp [h_int]
      unfold linkLeeDiffCoeffInt
      split_ifs with hff_eq
      · unfold leeDiffCoeffInt
        rw [hb_val, hDLen]
        simp only [↓reduceIte]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr_mem, rfl⟩
        rw [List.mem_range] at hr_mem
        by_cases hr_lt : r < n
        · unfold leeEdgeCoeffInt
          rw [hDLen]
          dsimp only
          by_cases hvr : b.1.getD r false = true
          · rw [hvr]; simp
          · have hvr_f : b.1.getD r false = false := Bool.eq_false_iff.mpr hvr
            rw [hvr_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            set v₀ := b.1.take n
            have hv'_eq : b.1.set r true = (v₀.set r true) ++ [true, false, true] := by
              rw [hb_v_eq, List.set_append_left r true (by omega)]
            have hw₀_len : (v₀.set r true).length = n := by
              rw [List.length_set]
              exact hv₀_len
            rcases hV0 (v₀.set r true) hw₀_len with ⟨hLoop_w, _⟩
            have h_loop_101 : ∀ q : ℕ,
                (circleOfFlat D (b.1.set r true) (4 * n + 1)).contains q =
                  loopList.contains q := by
              intro q
              rw [hv'_eq]
              exact hLoop_w q
            have h_4r_not_loop : loopList.contains (4 * r) = false := by
              apply Bool.eq_false_iff.mpr
              intro hcont
              have hbd := (hLoopBd (4 * r) (List.contains_iff_mem.mp hcont)).1
              omega
            have h_4r1_not_loop : loopList.contains (4 * r + 1) = false := by
              apply Bool.eq_false_iff.mpr
              intro hcont
              have hbd := (hLoopBd (4 * r + 1) (List.contains_iff_mem.mp hcont)).1
              omega
            have h_c1_not : (circleOfFlat D (b.1.set r true) (4 * r)).contains (4 * n + 1) = false := by
              change sameCircleFlat D (b.1.set r true) (4 * r) (4 * n + 1) = false
              rw [h_sc_symm (b.1.set r true) (4 * r) (4 * n + 1) (by omega) (by omega)]
              change (circleOfFlat D (b.1.set r true) (4 * n + 1)).contains (4 * r) = false
              rw [h_loop_101 (4 * r), h_4r_not_loop]
            have h_c2_not : (circleOfFlat D (b.1.set r true) (4 * r + 1)).contains (4 * n + 1) = false := by
              change sameCircleFlat D (b.1.set r true) (4 * r + 1) (4 * n + 1) = false
              rw [h_sc_symm (b.1.set r true) (4 * r + 1) (4 * n + 1) (by omega) (by omega)]
              change (circleOfFlat D (b.1.set r true) (4 * n + 1)).contains (4 * r + 1) = false
              rw [h_loop_101 (4 * r + 1), h_4r1_not_loop]
            have h_ne_of_true : ∀ fout : List Bool,
                fout.getD (4 * n + 1) false = true → ((d.1, d.2.1) == (b.1.set r true, fout)) = false := by
              intro fout hfout
              apply Bool.eq_false_iff.mpr
              intro heq
              rw [beq_iff_eq, Prod.mk.injEq] at heq
              have hval := congrArg (fun l => l.getD (4 * n + 1) false) heq.2
              rw [hd_fp_loop, hfout] at hval
              cases hval
            have hf0 : (setCircleLabelFlat (n + 3) (circleOfFlat M.crossings (b.1.set r true) (4 * r))
                (b.2.1.getD (4 * r) false == b.2.1.getD (4 * r + 2) false) b.2.1).getD (4 * n + 1) false = true := by
              rw [h_setLbl_getD _ _ _ (4 * n + 1) (by omega), h_c1_not]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hb_fp_loop
            have hf1 : ∀ bA bB : Bool,
                (setCircleLabelFlat (n + 3) (circleOfFlat M.crossings (b.1.set r true) (4 * r)) bA
                  (setCircleLabelFlat (n + 3) (circleOfFlat M.crossings (b.1.set r true) (4 * r + 1)) bB b.2.1)).getD
                    (4 * n + 1) false = true := by
              intro bA bB
              rw [h_setLbl_getD _ _ _ (4 * n + 1) (by omega), h_c1_not]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [h_setLbl_getD _ _ _ (4 * n + 1) (by omega), h_c2_not]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hb_fp_loop
            rw [h_ne_of_true _ hf0, h_ne_of_true _ (hf1 true false), h_ne_of_true _ (hf1 false true),
              h_ne_of_true _ (hf1 false false), h_ne_of_true _ (hf1 true true)]
            simp
        · have hr_cases : r = n ∨ r = n + 1 ∨ r = n + 2 := by omega
          rcases hr_cases with hr_eq | hr_eq | hr_eq
          · rw [hr_eq]
            unfold leeEdgeCoeffInt
            dsimp only
            have hvn : b.1.getD n false = true := by
              rw [hb_v_eq, List.getD_append_right _ _ false n (by omega)]
              have hsub : n - (b.1.take n).length = 0 := by omega
              rw [hsub]
              rfl
            rw [hvn]
            simp
          · rw [hr_eq]
            unfold leeEdgeCoeffInt
            dsimp only
            have hv'_ne : d.1 ≠ b.1.set (n + 1) true := by
              intro heq
              have hdrop := congrArg (List.drop n) heq
              have hv'_eq : b.1.set (n + 1) true = b.1.take n ++ [true, true, true] := by
                calc b.1.set (n + 1) true
                  _ = (b.1.take n ++ [true, false, true]).set (n + 1) true :=
                      congrArg (fun l => l.set (n + 1) true) hb_v_eq
                  _ = b.1.take n ++ [true, false, true].set (n + 1 - (b.1.take n).length) true :=
                      List.set_append_right (n + 1) true (by omega)
                  _ = b.1.take n ++ [true, true, true] := by
                      have hsub : n + 1 - (b.1.take n).length = 1 := by omega
                      rw [hsub]
                      rfl
              have hdrop_rhs : (b.1.set (n + 1) true).drop n = [true, true, true] := by
                rw [hv'_eq]
                have hdl := @List.drop_left Bool (b.1.take n) [true, true, true]
                rw [hv₀_len] at hdl
                exact hdl
              rw [hd_drop, hdrop_rhs] at hdrop
              simp at hdrop
            have hbeq_false : ∀ fout : List Bool,
                ((d.1, d.2.1) == (b.1.set (n + 1) true, fout)) = false := by
              intro fout
              apply Bool.eq_false_iff.mpr
              intro heq
              rw [beq_iff_eq, Prod.mk.injEq] at heq
              exact hv'_ne heq.1
            simp only [hbeq_false, Bool.false_eq_true, ↓reduceIte, add_zero, ite_self]
          · rw [hr_eq]
            unfold leeEdgeCoeffInt
            dsimp only
            have hvn2 : b.1.getD (n + 2) false = true := by
              rw [hb_v_eq, List.getD_append_right _ _ false (n + 2) (by omega)]
              have hsub : n + 2 - (b.1.take n).length = 2 := by omega
              rw [hsub]
              rfl
            rw [hvn2]
            simp
      · rfl
    unfold gaussF
    dsimp only
    rw [h_a0]
    have h_gh_zero : gaussH C₀ piv₁ (C₀.diff (deltaLeeGen b)) = 0 := by
      funext g
      change (if C₀.gens.contains g && piv₁.isB g then
        piv₁.sgn g * inGenList C₀.gens (C₀.diff (deltaLeeGen b)) (piv₁.mate g) else 0) = 0
      split_ifs with hcond
      · simp only [Bool.and_eq_true] at hcond
        have hd_piv : isPivotD C₀ piv₁ (piv₁.mate g) = true := by
          unfold isPivotD
          rw [List.any_eq_true]
          exact ⟨g, List.contains_iff_mem.mp hcond.1, by simp [hcond.2]⟩
        unfold inGenList
        rw [h_diff_d1_zero (piv₁.mate g) hd_piv]
        simp
      · rfl
    rw [h_gh_zero, sub_zero]

  have h_c1_diff_on_b2 : ∀ (b g : LinkLeeGen),
      C₁.gens.contains b = true →
      piv₂.isB b = true →
      C₁.gens.contains g = true →
      C₁.diff (deltaLeeGen b) g = C₀.diff (deltaLeeGen b) g := by
    intro b g hb_c1 hb_isB hg_c1
    have h_fdiff := congrFun (hGS1_Fdiff (deltaLeeGen b)) g
    rw [h_conj1 b hb_c1 hb_isB] at h_fdiff
    have hg_rem : (remGens C₀ piv₁).contains g = true := hg_c1
    have hg_not_b1 : piv₁.isB g = false := by
      have hg_mem : g ∈ remGens C₀ piv₁ := List.contains_iff_mem.mp hg_rem
      unfold remGens at hg_mem
      rw [List.mem_filter] at hg_mem
      have hcond := hg_mem.2
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      exact hcond.1
    unfold gaussF gaussH inGenList at h_fdiff
    dsimp only [Pi.sub_apply] at h_fdiff
    rw [hg_rem, hg_not_b1] at h_fdiff
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, sub_zero] at h_fdiff
    exact h_fdiff.symm

  
  
  
  have h_mate_props : ∀ b : LinkLeeGen,
      C₁.gens.contains b = true →
      piv₂.isB b = true →
      C₁.gens.contains (piv₂.mate b) = true ∧
      piv₂.isB (piv₂.mate b) = false ∧
      (piv₂.mate b).1 = b.1.take n ++ [true, true, true] ∧
      (piv₂.mate b).2.2 = b.2.2 ∧
      (piv₂.mate b).2.1 =
        setCircleLabelFlat (n + 3)
          (circleOfFlat D (b.1.take n ++ [true, true, true]) (4 * n + 4))
          (b.2.1.getD p_em false) b.2.1 := by
    intro b hb_c1 hb_isB
    obtain ⟨hb_val, hb_ff, _, _, hv₀_len, hb_v_eq, hb_fp_loop⟩ := h_b2_coords b hb_c1 hb_isB
    let v₀ := b.1.take n
    have hv₀_len' : v₀.length = n := hv₀_len
    let v₁₀₁ := v₀ ++ [true, false, true]
    let v₁₁₁ := v₀ ++ [true, true, true]
    have hv'_eq : b.1.set (n + 1) true = v₁₁₁ := by
      calc b.1.set (n + 1) true
        _ = (v₀ ++ [true, false, true]).set (n + 1) true := by rw [hb_v_eq]
        _ = v₀ ++ [true, false, true].set (n + 1 - v₀.length) true :=
            List.set_append_right (n + 1) true (by omega)
        _ = v₁₁₁ := by
            have hsub : n + 1 - v₀.length = 1 := by omega
            rw [hsub]
            rfl
    rcases hV0 v₀ hv₀_len with ⟨hLoop101, _, _, _, _, hExtSc, _, _, _, _, _, _, hCmIff, _, _, _⟩
    have hbNew_eq : (b.2.1.getD (4 * n + 4) false == b.2.1.getD (4 * n + 6) false) =
        b.2.1.getD p_em false := by
      rcases hEmDisj with ⟨h4_loop, _, rfl, _, _⟩ | ⟨h6_loop, _, rfl, _, _⟩
      · have hsc4 : sameCircleFlat D b.1 (4 * n + 1) (4 * n + 4) = true := by
          rw [hb_v_eq]
          change (circleOfFlat D v₁₀₁ (4 * n + 1)).contains (4 * n + 4) = true
          rw [hLoop101 (4 * n + 4)]
          exact List.contains_iff_mem.mpr h4_loop
        have h4_true : b.2.1.getD (4 * n + 4) false = true := by
          rw [← h_valid_const b.1 b.2.1 hb_val (4 * n + 1) (4 * n + 4) (by omega) (by omega) hsc4]
          exact hb_fp_loop
        rw [h4_true]
        cases b.2.1.getD (4 * n + 6) false <;> rfl
      · have hsc6 : sameCircleFlat D b.1 (4 * n + 1) (4 * n + 6) = true := by
          rw [hb_v_eq]
          change (circleOfFlat D v₁₀₁ (4 * n + 1)).contains (4 * n + 6) = true
          rw [hLoop101 (4 * n + 6)]
          exact List.contains_iff_mem.mpr h6_loop
        have h6_true : b.2.1.getD (4 * n + 6) false = true := by
          rw [← h_valid_const b.1 b.2.1 hb_val (4 * n + 1) (4 * n + 6) (by omega) (by omega) hsc6]
          exact hb_fp_loop
        rw [h6_true]
        cases b.2.1.getD (4 * n + 4) false <;> rfl
    let cm := circleOfFlat D v₁₁₁ (4 * n + 4)
    let fp' := setCircleLabelFlat (n + 3) cm (b.2.1.getD p_em false) b.2.1
    have hmate_eq : piv₂.mate b = (v₁₁₁, fp', b.2.2) := by
      dsimp only [piv₂, r3Piv2]
      rw [hv'_eq, hbNew_eq]
    have h_cm_step : ∀ x y : ℕ, x < 4 * (n + 3) → y < 4 * (n + 3) →
        sameCircleFlat D v₁₁₁ x y = true → fp'.getD y false = fp'.getD x false := by
      intro x y hx hy hsc111
      have hcm_eq : cm.contains y = cm.contains x := by
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro hcy
          have hsc_yx : sameCircleFlat D v₁₁₁ y x = true := by
            rw [h_sc_symm v₁₁₁ y x hy hx]
            exact hsc111
          exact h_sc_trans v₁₁₁ (4 * n + 4) y x (by omega) hy hx hcy hsc_yx
        · intro hcx
          exact h_sc_trans v₁₁₁ (4 * n + 4) x y (by omega) hx hy hcx hsc111
      rw [h_setLbl_getD cm _ _ y hy, h_setLbl_getD cm _ _ x hx, hcm_eq]
      cases hcx : cm.contains x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hx_not_loop : x ∉ loopList := by
          intro hxl
          have htrue : cm.contains x = true := (hCmIff x).mpr (Or.inl hxl)
          rw [hcx] at htrue
          cases htrue
        have hy_not_loop : y ∉ loopList := by
          intro hyl
          have htrue : cm.contains y = true := (hCmIff y).mpr (Or.inl hyl)
          rw [hcm_eq, hcx] at htrue
          cases htrue
        have hx_ext : x ∈ extM := h_not_loop_ext x hx hx_not_loop
        have hy_ext : y ∈ extM := h_not_loop_ext y hy hy_not_loop
        have hsc101 : sameCircleFlat D b.1 x y = true := by
          rw [hb_v_eq, ← (hExtSc x hx_ext y hy_ext).2.1]
          exact hsc111
        exact (h_valid_const b.1 b.2.1 hb_val x y hx hy hsc101).symm
      · rfl
    have h_fp'_val : isValidLeeGen D (v₁₁₁, fp') = true := by
      rw [h_validLee_iff]
      refine ⟨by simp [v₁₁₁, hv₀_len'], h_setLbl_len _ _ _, ?_⟩
      intro p hp
      exact ⟨h_cm_step p (sigmaArcFlat D p) hp (h_arc_lt p hp) (h_sc_arc v₁₁₁ p hp),
             h_cm_step p (sigmaResFlat v₁₁₁ p) hp (h_res_lt v₁₁₁ p hp) (h_sc_res v₁₁₁ p hp)⟩
    have h_drop_111 : v₁₁₁.drop n = [true, true, true] := by
      have hdl := @List.drop_left Bool v₀ [true, true, true]
      rw [hv₀_len'] at hdl
      exact hdl
    have h_mate_c1 : C₁.gens.contains (piv₂.mate b) = true := by
      change (r3Red1Complex M n).gens.contains (piv₂.mate b) = true
      rw [hmate_eq, hC1Gens_eq, List.contains_iff_mem, List.mem_filter, hAllMem]
      refine ⟨⟨h_fp'_val, hb_ff⟩, ?_⟩
      rw [h_drop_111]
      rfl
    have h_mate_not_b2 : piv₂.isB (piv₂.mate b) = false := by
      rw [hmate_eq]
      dsimp only [piv₂, r3Piv2]
      rw [h_drop_111]
      rfl
    rw [hmate_eq] at h_mate_c1 h_mate_not_b2 ⊢
    exact ⟨h_mate_c1, h_mate_not_b2, rfl, rfl, rfl⟩

  have h_mate_inj : ∀ b₁ b₂ : LinkLeeGen,
      C₁.gens.contains b₁ = true →
      C₁.gens.contains b₂ = true →
      piv₂.isB b₁ = true →
      piv₂.isB b₂ = true →
      piv₂.mate b₁ = piv₂.mate b₂ →
      b₁ = b₂ := by
    intro b₁ b₂ hb1_c1 hb2_c1 hb1_isB hb2_isB hmate_eq
    obtain ⟨hb1_val, _, _, hb1_flen, hv01_len, hb1_veq, hb1_loop⟩ := h_b2_coords b₁ hb1_c1 hb1_isB
    obtain ⟨hb2_val, _, _, hb2_flen, hv02_len, hb2_veq, hb2_loop⟩ := h_b2_coords b₂ hb2_c1 hb2_isB
    obtain ⟨_, _, hm1_v, hm1_ff, hm1_fp⟩ := h_mate_props b₁ hb1_c1 hb1_isB
    obtain ⟨_, _, hm2_v, hm2_ff, hm2_fp⟩ := h_mate_props b₂ hb2_c1 hb2_isB
    have hv12_111 : b₁.1.take n ++ [true, true, true] = b₂.1.take n ++ [true, true, true] := by
      rw [← hm1_v, ← hm2_v, hmate_eq]
    have hv0_eq : b₁.1.take n = b₂.1.take n := by
      have htake := congrArg (List.take n) hv12_111
      have ht1 := @List.take_left Bool (b₁.1.take n) [true, true, true]
      rw [hv01_len] at ht1
      have ht2 := @List.take_left Bool (b₂.1.take n) [true, true, true]
      rw [hv02_len] at ht2
      rw [ht1, ht2] at htake
      exact htake
    have hv_eq : b₁.1 = b₂.1 := by
      rw [hb1_veq, hb2_veq, hv0_eq]
    have hff_eq : b₁.2.2 = b₂.2.2 := by
      rw [← hm1_ff, ← hm2_ff, hmate_eq]
    let v₀ := b₁.1.take n
    let v₁₀₁ := v₀ ++ [true, false, true]
    let v₁₁₁ := v₀ ++ [true, true, true]
    let cm := circleOfFlat D v₁₁₁ (4 * n + 4)
    rcases hV0 v₀ hv01_len with ⟨hLoop101, _, _, _, _, _, _, _, _, _, _, _, hCmIff, _, _, _⟩
    have hfp_mate_eq :
        setCircleLabelFlat (n + 3) cm (b₁.2.1.getD p_em false) b₁.2.1 =
          setCircleLabelFlat (n + 3) cm (b₂.2.1.getD p_em false) b₂.2.1 := by
      have hm := congrArg (fun g => g.2.1) hmate_eq
      rw [hm1_fp, hm2_fp, ← hv0_eq] at hm
      exact hm
    have hcm_pem : cm.contains p_em = true :=
      (hCmIff p_em).mpr (Or.inr (h_sc_refl v₁₀₁ p_em h_pem_lt))
    have hpem_val_eq : b₁.2.1.getD p_em false = b₂.2.1.getD p_em false := by
      have hp := congrArg (fun l => l.getD p_em false) hfp_mate_eq
      rw [h_setLbl_getD _ _ _ p_em h_pem_lt, h_setLbl_getD _ _ _ p_em h_pem_lt,
        hcm_pem] at hp
      simpa using hp
    have hfp_eq : b₁.2.1 = b₂.2.1 := by
      apply List.ext_getElem (hb1_flen.trans hb2_flen.symm)
      intro q hq1 hq2
      have hq : q < 4 * (n + 3) := by omega
      rw [← List.getD_eq_getElem b₁.2.1 false hq1, ← List.getD_eq_getElem b₂.2.1 false hq2]
      by_cases hql : q ∈ loopList
      · have hsc : sameCircleFlat D v₁₀₁ (4 * n + 1) q = true := by
          change (circleOfFlat D v₁₀₁ (4 * n + 1)).contains q = true
          rw [hLoop101 q]
          exact List.contains_iff_mem.mpr hql
        have h1 : b₁.2.1.getD q false = true := by
          have hc := h_valid_const b₁.1 b₁.2.1 hb1_val (4 * n + 1) q (by omega) hq
            (by rw [hb1_veq]; exact hsc)
          rw [← hc, hb1_loop]
        have h2 : b₂.2.1.getD q false = true := by
          have hc := h_valid_const b₂.1 b₂.2.1 hb2_val (4 * n + 1) q (by omega) hq
            (by rw [← hv_eq, hb1_veq]; exact hsc)
          rw [← hc, hb2_loop]
        rw [h1, h2]
      · cases hcmq : cm.contains q
        · have hq_eval := congrArg (fun l => l.getD q false) hfp_mate_eq
          rw [h_setLbl_getD _ _ _ q hq, h_setLbl_getD _ _ _ q hq, hcmq] at hq_eval
          simpa using hq_eval
        · have hsc_em : sameCircleFlat D v₁₀₁ p_em q = true :=
            ((hCmIff q).mp hcmq).resolve_left hql
          have h1 : b₁.2.1.getD p_em false = b₁.2.1.getD q false :=
            h_valid_const b₁.1 b₁.2.1 hb1_val p_em q h_pem_lt hq (by rw [hb1_veq]; exact hsc_em)
          have h2 : b₂.2.1.getD p_em false = b₂.2.1.getD q false :=
            h_valid_const b₂.1 b₂.2.1 hb2_val p_em q h_pem_lt hq
              (by rw [← hv_eq, hb1_veq]; exact hsc_em)
          rw [← h1, ← h2, hpem_val_eq]
    rcases b₁ with ⟨v₁, fp₁, ff₁⟩
    rcases b₂ with ⟨v₂, fp₂, ff₂⟩
    dsimp only at hv_eq hfp_eq hff_eq
    rw [hv_eq, hfp_eq, hff_eq]

  have h_pivD2_iff : ∀ d : LinkLeeGen,
      isPivotD C₁ piv₂ d = true ↔
        C₀.gens.contains d = true ∧ d.1.drop n = [true, true, true] := by
    intro d
    constructor
    · intro hd
      unfold isPivotD at hd
      rw [List.any_eq_true] at hd
      rcases hd with ⟨b, hb_mem, hb_cond⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hb_cond
      rcases hb_cond with ⟨hb_isB, rfl⟩
      have hb_c1 : C₁.gens.contains b = true := List.contains_iff_mem.mpr hb_mem
      obtain ⟨_, _, _, _, hv₀_len, _, _⟩ := h_b2_coords b hb_c1 hb_isB
      obtain ⟨hm_c1, _, hm_v, _, _⟩ := h_mate_props b hb_c1 hb_isB
      refine ⟨h_c1_to_c0 (piv₂.mate b) hm_c1, ?_⟩
      rw [hm_v]
      have hdl := @List.drop_left Bool (b.1.take n) [true, true, true]
      rw [hv₀_len] at hdl
      exact hdl
    · rintro ⟨hd_c0, hd_drop⟩
      obtain ⟨hd_val, hd_ff⟩ := (h_c0_iff d).mp hd_c0
      obtain ⟨hd_vlen, hd_flen, _⟩ := (h_validLee_iff d.1 d.2.1).mp hd_val
      let v₀ := d.1.take n
      have hv₀_len : v₀.length = n := by
        dsimp only [v₀]
        rw [List.length_take, hd_vlen]
        omega
      let v₁₀₁ := v₀ ++ [true, false, true]
      let v₁₁₁ := v₀ ++ [true, true, true]
      have hd_veq : d.1 = v₁₁₁ := by
        calc d.1 = d.1.take n ++ d.1.drop n := (List.take_append_drop n d.1).symm
          _ = v₁₁₁ := by rw [hd_drop]
      rcases hV0 v₀ hv₀_len with ⟨_, hRes101Loop, _, _, _, hExtSc, _, _, _, _, _, _, hCmIff, _, _, _⟩
      let fp_b := setCircleLabelFlat (n + 3) loopList true d.2.1
      let b : LinkLeeGen := (v₁₀₁, fp_b, d.2.2)
      have hb_val : isValidLeeGen D (v₁₀₁, fp_b) = true := by
        rw [h_validLee_iff]
        refine ⟨by simp [v₁₀₁, hv₀_len], h_setLbl_len _ _ _, ?_⟩
        intro p hp
        have hp1_lt : sigmaArcFlat D p < 4 * (n + 3) := h_arc_lt p hp
        have hp2_lt : sigmaResFlat v₁₀₁ p < 4 * (n + 3) := h_res_lt v₁₀₁ p hp
        have h_arc_loop_eq : loopList.contains (sigmaArcFlat D p) = loopList.contains p := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          exact (hArcLoopExt p hp).1.symm
        have h_res_loop_eq : loopList.contains (sigmaResFlat v₁₀₁ p) = loopList.contains p := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          exact (hRes101Loop p hp).symm
        rw [h_setLbl_getD _ _ _ (sigmaArcFlat D p) hp1_lt,
          h_setLbl_getD _ _ _ (sigmaResFlat v₁₀₁ p) hp2_lt,
          h_setLbl_getD _ _ _ p hp, h_arc_loop_eq, h_res_loop_eq]
        cases hlp : loopList.contains p
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hp_nl : p ∉ loopList := fun h => by
            rw [List.contains_iff_mem.mpr h] at hlp; cases hlp
          have hp2_nl : sigmaResFlat v₁₀₁ p ∉ loopList := fun h => by
            rw [← h_res_loop_eq, List.contains_iff_mem.mpr h] at hlp; cases hlp
          have hp_ext : p ∈ extM := h_not_loop_ext p hp hp_nl
          have hp2_ext : sigmaResFlat v₁₀₁ p ∈ extM :=
            h_not_loop_ext (sigmaResFlat v₁₀₁ p) hp2_lt hp2_nl
          have heq1 : d.2.1.getD (sigmaArcFlat D p) false = d.2.1.getD p false :=
            (h_valid_const d.1 d.2.1 hd_val p (sigmaArcFlat D p) hp hp1_lt
              (by rw [hd_veq]; exact h_sc_arc v₁₁₁ p hp)).symm
          have hsc111_res : sameCircleFlat D d.1 p (sigmaResFlat v₁₀₁ p) = true := by
            rw [hd_veq, (hExtSc p hp_ext (sigmaResFlat v₁₀₁ p) hp2_ext).2.1]
            exact h_sc_res v₁₀₁ p hp
          have heq2 : d.2.1.getD (sigmaResFlat v₁₀₁ p) false = d.2.1.getD p false :=
            (h_valid_const d.1 d.2.1 hd_val p (sigmaResFlat v₁₀₁ p) hp hp2_lt hsc111_res).symm
          exact ⟨heq1, heq2⟩
        · simp
      have hb_c0 : C₀.gens.contains b = true := (h_c0_iff b).mpr ⟨hb_val, hd_ff⟩
      have hb_isB : piv₂.isB b = true := by
        dsimp only [piv₂, r3Piv2, b]
        have hdrop : v₁₀₁.drop n = [true, false, true] := by
          have hdl := @List.drop_left Bool v₀ [true, false, true]
          rw [hv₀_len] at hdl
          exact hdl
        have hloop4n1 : fp_b.getD (4 * n + 1) false = true := by
          rw [h_setLbl_getD _ _ _ (4 * n + 1) (by omega),
            List.contains_iff_mem.mpr h4n1_loop]
          rfl
        rw [hdrop, hloop4n1]
        rfl
      have hb_c1 : C₁.gens.contains b = true := h_c0_b2_to_c1 b hb_c0 hb_isB
      obtain ⟨_, _, hm_v, hm_ff, hm_fp⟩ := h_mate_props b hb_c1 hb_isB
      have htake_101 : v₁₀₁.take n = v₀ := by
        have htl := @List.take_left Bool v₀ [true, false, true]
        rw [hv₀_len] at htl
        exact htl
      have hmate_d : piv₂.mate b = d := by
        rcases d with ⟨vd, fpd, ffd⟩
        dsimp only at hd_veq hd_flen hm_v hm_ff hm_fp
        have hm1 : (piv₂.mate b).1 = vd := by
          rw [hm_v]
          dsimp only [b]
          rw [htake_101]
          exact hd_veq.symm
        have hm22 : (piv₂.mate b).2.2 = ffd := hm_ff
        have hm21 : (piv₂.mate b).2.1 = fpd := by
          rw [hm_fp]
          dsimp only [b]
          rw [htake_101]
          let cm := circleOfFlat D v₁₁₁ (4 * n + 4)
          have hfp_pem : fp_b.getD p_em false = fpd.getD p_em false := by
            dsimp only [fp_b]
            rw [h_setLbl_getD _ _ _ p_em h_pem_lt]
            have hfalse : loopList.contains p_em = false :=
              Bool.eq_false_iff.mpr (fun hc => h_pem_not_loop (List.contains_iff_mem.mp hc))
            rw [hfalse]
            rfl
          rw [hfp_pem]
          have hlen_eq : (setCircleLabelFlat (n + 3) cm (fpd.getD p_em false) fp_b).length =
              fpd.length := (h_setLbl_len _ _ _).trans hd_flen.symm
          apply List.ext_getElem hlen_eq
          intro q hq1 hq2
          have hq : q < 4 * (n + 3) := by omega
          rw [← List.getD_eq_getElem _ false hq1, ← List.getD_eq_getElem fpd false hq2]
          rw [h_setLbl_getD _ _ _ q hq]
          cases hcmq : cm.contains q
          · simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [fp_b]
            rw [h_setLbl_getD _ _ _ q hq]
            have hq_nl : q ∉ loopList := fun hql => by
              have ht : cm.contains q = true := (hCmIff q).mpr (Or.inl hql)
              rw [hcmq] at ht; cases ht
            have hfalse : loopList.contains q = false :=
              Bool.eq_false_iff.mpr (fun hc => hq_nl (List.contains_iff_mem.mp hc))
            rw [hfalse]
            rfl
          · simp only [↓reduceIte]
            have hcm_pem : cm.contains p_em = true :=
              (hCmIff p_em).mpr (Or.inr (h_sc_refl v₁₀₁ p_em h_pem_lt))
            have hsc_pem_4n4 : sameCircleFlat D v₁₁₁ p_em (4 * n + 4) = true := by
              rw [h_sc_symm v₁₁₁ p_em (4 * n + 4) h_pem_lt (by omega)]
              exact hcm_pem
            have hsc_pem_q : sameCircleFlat D vd p_em q = true := by
              rw [hd_veq]
              exact h_sc_trans v₁₁₁ p_em (4 * n + 4) q h_pem_lt (by omega) hq hsc_pem_4n4 hcmq
            exact h_valid_const vd fpd hd_val p_em q h_pem_lt hq hsc_pem_q
        rcases hmb : piv₂.mate b with ⟨vm, fpm, ffm⟩
        rw [hmb] at hm1 hm21 hm22
        dsimp only at hm1 hm21 hm22
        rw [hm1, hm21, hm22]
      unfold isPivotD
      rw [List.any_eq_true]
      exact ⟨b, List.contains_iff_mem.mp hb_c1, by simp [hb_isB, hmate_d]⟩

  have h_conj4 : C₂.gens =
      (allValidLinkLeeGens M).filter (fun g => isR3SurvTail (g.1.drop n)) := by
    change remGens C₁ piv₂ = _
    unfold remGens
    have hC1_eq : C₁.gens =
        (allValidLinkLeeGens M).filter (fun g =>
          !(g.1.drop n == [false, false, true]) &&
          !((g.1.drop n == [true, false, true]) && !g.2.1.getD (4 * n + 1) false)) := hC1Gens_eq
    rw [hC1_eq, List.filter_filter]
    apply List.filter_congr
    intro g hg_mem
    have hg_c0 : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_mem
    obtain ⟨hg_val, _⟩ := (hAllMem g).mp hg_mem
    obtain ⟨hg_vlen, _, _⟩ := (h_validLee_iff g.1 g.2.1).mp hg_val
    have hdrop_len : (g.1.drop n).length = 3 := by
      rw [List.length_drop, hg_vlen]
      omega
    have h_pivd_eq : isPivotD C₁ piv₂ g = (g.1.drop n == [true, true, true]) := by
      apply Bool.eq_iff_iff.mpr
      rw [h_pivD2_iff g, beq_iff_eq]
      exact ⟨fun h => h.2, fun h => ⟨hg_c0, h⟩⟩
    rw [h_pivd_eq]
    dsimp only [piv₂, r3Piv2, isR3SurvTail]
    rcases ht : g.1.drop n with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
    · simp [ht] at hdrop_len
    · simp [ht] at hdrop_len
    · simp [ht] at hdrop_len
    · cases b₀ <;> cases b₁ <;> cases b₂ <;> cases g.2.1.getD (4 * n + 1) false <;> rfl
    · simp [ht] at hdrop_len

  
  
  
  have h_conj2 : ValidBlockPivot C₁ piv₂ := by
    refine ⟨?_, h_mate_inj, ?_⟩
    · intro b hb_c1 hb_isB
      obtain ⟨hb_val, _, _, _, hv₀_len, hb_veq, hb_loop⟩ := h_b2_coords b hb_c1 hb_isB
      obtain ⟨hm_c1, hm_not_isB, hm_v, hm_ff, hm_fp⟩ := h_mate_props b hb_c1 hb_isB
      let v₀ := b.1.take n
      let v₁₀₁ := v₀ ++ [true, false, true]
      let v₁₁₁ := v₀ ++ [true, true, true]
      have h_homGr : C₁.homGr (piv₂.mate b) = C₁.homGr b + 1 := by
        change leeHomGrading D (piv₂.mate b).1 = leeHomGrading D b.1 + 1
        unfold leeHomGrading
        rw [hm_v]
        conv_rhs => rw [hb_veq]
        rw [List.filter_append, List.filter_append]
        have hf1 : ([true, false, true] : List Bool).filter (fun x => x) = [true, true] := rfl
        have hf2 : ([true, true, true] : List Bool).filter (fun x => x) = [true, true, true] := rfl
        rw [hf1, hf2]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have h_sgn : piv₂.sgn b = 1 ∨ piv₂.sgn b = -1 := by
        dsimp only [piv₂, r3Piv2, koszulSignInt]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h_qGr : C₁.qGr (piv₂.mate b) = C₁.qGr b := by
        have h_pGr : leePGrading D ((piv₂.mate b).1, (piv₂.mate b).2.1) =
            leePGrading D (b.1, b.2.1) - 1 := by
          rcases hV0 v₀ hv₀_len with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCmIff, _, hRepsEx, _⟩
          rcases hRepsEx with ⟨r_em, otherReps, hr_em_ext, hr_em_sc, h_other, hPerm101, hPerm111⟩
          let fp' := (piv₂.mate b).2.1
          let cm := circleOfFlat D v₁₁₁ (4 * n + 4)
          let wt := fun (f : List Bool) (p : ℕ) => if f.getD p false then (1 : ℤ) else -1
          unfold leePGrading
          dsimp only
          rw [hm_v]
          conv_rhs => rw [hb_veq]
          change ((circleRepsFlat D v₁₁₁).map (wt fp')).sum =
            ((circleRepsFlat D v₁₀₁).map (wt b.2.1)).sum - 1
          rw [(hPerm111.map (wt fp')).sum_eq, (hPerm101.map (wt b.2.1)).sum_eq]
          simp only [List.map_cons, List.sum_cons]
          have hr_em_lt : r_em < 4 * (n + 3) := hExtBd r_em hr_em_ext
          have h_min_lt : min (4 * n + 1) r_em < 4 * (n + 3) := by
            rcases min_choice (4 * n + 1) r_em with hmin | hmin <;> omega
          have h_min_cm : cm.contains (min (4 * n + 1) r_em) = true := by
            rcases min_choice (4 * n + 1) r_em with hmin | hmin
            · rw [hmin]
              exact (hCmIff (4 * n + 1)).mpr (Or.inl h4n1_loop)
            · rw [hmin]
              exact (hCmIff r_em).mpr (Or.inr hr_em_sc)
          have h_pem_eq_rem : b.2.1.getD p_em false = b.2.1.getD r_em false :=
            h_valid_const b.1 b.2.1 hb_val p_em r_em h_pem_lt hr_em_lt
              (by rw [hb_veq]; exact hr_em_sc)
          have h_wt_min : wt fp' (min (4 * n + 1) r_em) = wt b.2.1 r_em := by
            dsimp only [wt, fp']
            rw [hm_fp, h_setLbl_getD _ _ _ (min (4 * n + 1) r_em) h_min_lt, h_min_cm]
            simp only [↓reduceIte]
            rw [h_pem_eq_rem]
          have h_wt_loop : wt b.2.1 (4 * n + 1) = 1 := by
            dsimp only [wt]
            rw [hb_loop]
            rfl
          have h_other_eq : otherReps.map (wt fp') = otherReps.map (wt b.2.1) := by
            apply List.map_congr_left
            intro r hr
            obtain ⟨hr_ext, hr_not_cm⟩ := h_other r hr
            have hr_lt : r < 4 * (n + 3) := hExtBd r hr_ext
            dsimp only [wt, fp']
            rw [hm_fp, h_setLbl_getD _ _ _ r hr_lt, hr_not_cm]
            simp
          rw [h_wt_min, h_wt_loop, h_other_eq]
          omega
        change linkLeeQuantumGrading M (piv₂.mate b) = linkLeeQuantumGrading M b
        unfold linkLeeQuantumGrading linkLeePGrading
        have h_hom_m : linkLeeHomGrading M (piv₂.mate b).1 = linkLeeHomGrading M b.1 + 1 := h_homGr
        dsimp only [D] at h_pGr
        rw [hm_ff, h_pGr, h_hom_m]
        omega
      exact ⟨hm_c1, hm_not_isB, h_homGr, h_qGr, h_sgn⟩
    · intro b₁ b₂ hb1_c1 hb2_c1 hb1_isB hb2_isB
      let m₂ := piv₂.mate b₂
      obtain ⟨hb1_val, _, _, _, hv01_len, hb1_veq, _⟩ := h_b2_coords b₁ hb1_c1 hb1_isB
      obtain ⟨_, _, _, _, hv02_len, _, _⟩ := h_b2_coords b₂ hb2_c1 hb2_isB
      obtain ⟨_, _, hm1_v, hm1_ff, hm1_fp⟩ := h_mate_props b₁ hb1_c1 hb1_isB
      obtain ⟨hm2_c1, _, hm2_v, hm2_ff, _⟩ := h_mate_props b₂ hb2_c1 hb2_isB
      rw [h_c1_diff_on_b2 b₁ m₂ hb1_c1 hb1_isB hm2_c1]
      change linkLeeDiff M (deltaLeeGen b₁) m₂ = _
      unfold linkLeeDiff
      have hm2_c0 : (allValidLinkLeeGens M).contains m₂ = true := h_c1_to_c0 m₂ hm2_c1
      have hb1_mem : b₁ ∈ allValidLinkLeeGens M :=
        List.contains_iff_mem.mp (h_c1_to_c0 b₁ hb1_c1)
      rw [hm2_c0]
      simp only [↓reduceIte]
      rw [h_delta_sum (allValidLinkLeeGens M) b₁
        (fun g => (linkLeeDiffCoeffInt M g m₂ : ℚ)) hAllNodup hb1_mem]
      unfold linkLeeDiffCoeffInt
      by_cases hff : b₁.2.2 = m₂.2.2
      · have hff_beq : (b₁.2.2 == m₂.2.2) = true := beq_iff_eq.mpr hff
        rw [hff_beq]
        simp only [↓reduceIte]
        unfold leeDiffCoeffInt
        rw [hb1_val, hDLen]
        simp only [↓reduceIte]
        have h_range_split : List.range (n + 3) = List.range n ++ [n, n + 1, n + 2] := by
          rw [show n + 3 = (n + 2).succ from rfl, List.range_succ,
              show n + 2 = (n + 1).succ from rfl, List.range_succ,
              show n + 1 = n.succ from rfl, List.range_succ]
          simp [List.append_assoc]
        rw [h_range_split, List.map_append, List.sum_append]
        have h_base_zero :
            ((List.range n).map (fun r => leeEdgeCoeffInt D (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) r)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨r, hr_mem, rfl⟩
          rw [List.mem_range] at hr_mem
          unfold leeEdgeCoeffInt
          dsimp only
          have hv'_ne : m₂.1 ≠ b₁.1.set r true := by
            intro heq
            have hget := congrArg (fun l => l.getD (n + 1) false) heq
            have hm2_n1 : m₂.1.getD (n + 1) false = true := by
              rw [hm2_v, List.getD_append_right _ _ false (n + 1) (by omega)]
              have hsub : n + 1 - (b₂.1.take n).length = 1 := by omega
              rw [hsub]
              rfl
            have hrhs_eq : b₁.1.set r true = (b₁.1.take n).set r true ++ [true, false, true] := by
              calc b₁.1.set r true
                _ = (b₁.1.take n ++ [true, false, true]).set r true :=
                    congrArg (fun l => l.set r true) hb1_veq
                _ = (b₁.1.take n).set r true ++ [true, false, true] :=
                    List.set_append_left r true (by omega)
            have hrhs_n1 : (b₁.1.set r true).getD (n + 1) false = false := by
              rw [hrhs_eq, List.getD_append_right _ _ false (n + 1)
                (by rw [List.length_set]; omega)]
              have hsub : n + 1 - ((b₁.1.take n).set r true).length = 1 := by
                rw [List.length_set]; omega
              rw [hsub]
              rfl
            rw [hm2_n1, hrhs_n1] at hget
            cases hget
          have hbeq_false : ∀ fout : List Bool,
              ((m₂.1, m₂.2.1) == (b₁.1.set r true, fout)) = false := by
            intro fout
            apply Bool.eq_false_iff.mpr
            intro heq
            rw [beq_iff_eq, Prod.mk.injEq] at heq
            exact hv'_ne heq.1
          simp only [hbeq_false, Bool.false_eq_true, ↓reduceIte, add_zero, ite_self]
        have h_n_zero : leeEdgeCoeffInt M.crossings (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) n = 0 := by
          unfold leeEdgeCoeffInt
          dsimp only
          have hvn : b₁.1.getD n false = true := by
            rw [hb1_veq, List.getD_append_right _ _ false n (by omega)]
            have hsub : n - (b₁.1.take n).length = 0 := by omega
            rw [hsub]
            rfl
          rw [hvn]
          simp
        have h_n2_zero : leeEdgeCoeffInt M.crossings (b₁.1, b₁.2.1) (m₂.1, m₂.2.1) (n + 2) = 0 := by
          unfold leeEdgeCoeffInt
          dsimp only
          have hvn2 : b₁.1.getD (n + 2) false = true := by
            rw [hb1_veq, List.getD_append_right _ _ false (n + 2) (by omega)]
            have hsub : n + 2 - (b₁.1.take n).length = 2 := by omega
            rw [hsub]
            rfl
          rw [hvn2]
          simp
        dsimp only [D] at h_base_zero
        rw [h_base_zero, zero_add]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          h_n_zero, h_n2_zero, zero_add, add_zero]
        unfold leeEdgeCoeffInt
        rw [hDLen]
        have hvn1 : b₁.1.getD (n + 1) false = false := by
          rw [hb1_veq, List.getD_append_right _ _ false (n + 1) (by omega)]
          have hsub : n + 1 - (b₁.1.take n).length = 1 := by omega
          rw [hsub]
          rfl
        rcases hV0 (b₁.1.take n) hv01_len with ⟨_, _, _, _, _, _, _, _, _, _, _, hSc46False, _⟩
        have hsc_n1_false : sameCircleFlat M.crossings b₁.1 (4 * (n + 1)) (4 * (n + 1) + 2) = false := by
          rw [hb1_veq]
          exact hSc46False
        dsimp only
        rw [hvn1, hsc_n1_false]
        simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        have h_pair_iff :
            (((m₂.1, m₂.2.1) ==
              (b₁.1.set (n + 1) true,
               setCircleLabelFlat (n + 3)
                 (circleOfFlat M.crossings (b₁.1.set (n + 1) true) (4 * (n + 1)))
                 (b₁.2.1.getD (4 * (n + 1)) false == b₁.2.1.getD (4 * (n + 1) + 2) false)
                 b₁.2.1)) = true) ↔ b₁ = b₂ := by
          rw [beq_iff_eq]
          constructor
          · intro hpair
            have hmate12 : piv₂.mate b₁ = m₂ := by
              rcases hm2_eq : m₂ with ⟨vm, fpm, ffm⟩
              rw [hm2_eq] at hpair hff
              dsimp only at hpair hff
              injection hpair with hv_eq hfp_eq
              dsimp only [piv₂, r3Piv2]
              exact Prod.ext hv_eq.symm (Prod.ext hfp_eq.symm hff)
            exact h_mate_inj b₁ b₂ hb1_c1 hb2_c1 hb1_isB hb2_isB hmate12
          · rintro rfl
            rfl
        by_cases hb12 : b₁ = b₂
        · have htrue : ((m₂.1, m₂.2.1) ==
              (b₁.1.set (n + 1) true,
               setCircleLabelFlat (n + 3)
                 (circleOfFlat M.crossings (b₁.1.set (n + 1) true) (4 * (n + 1)))
                 (b₁.2.1.getD (4 * (n + 1)) false == b₁.2.1.getD (4 * (n + 1) + 2) false)
                 b₁.2.1)) = true := h_pair_iff.mpr hb12
          rw [htrue]
          simp [hb12, piv₂, r3Piv2]
        · have hfalse : ((m₂.1, m₂.2.1) ==
              (b₁.1.set (n + 1) true,
               setCircleLabelFlat (n + 3)
                 (circleOfFlat M.crossings (b₁.1.set (n + 1) true) (4 * (n + 1)))
                 (b₁.2.1.getD (4 * (n + 1)) false == b₁.2.1.getD (4 * (n + 1) + 2) false)
                 b₁.2.1)) = false :=
            Bool.eq_false_iff.mpr (fun ht => hb12 (h_pair_iff.mp ht))
          rw [hfalse]
          simp [hb12]
      · have hff_beq : (b₁.2.2 == m₂.2.2) = false :=
          Bool.eq_false_iff.mpr (fun ht => hff (beq_iff_eq.mp ht))
        have hb12_ne : b₁ ≠ b₂ := by
          rintro rfl
          exact hff hm1_ff.symm
        rw [hff_beq]
        simp [hb12_ne]

  
  
  
  have h_conj3 : PivotPreservesExtColor M C₁ extM piv₂ := by
    intro κPort κFree z _hz_supp hz_ext
    constructor
    · 
      intro v cPort cFree hcInv hDis
      have h_rem_eq : remGens C₁ piv₂ =
          (allValidLinkLeeGens M).filter (fun g => isR3SurvTail (g.1.drop n)) := h_conj4
      cases hsurv : isR3SurvTail (v.drop n)
      · unfold innerLinkLee
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨g, hg_mem, rfl⟩
        by_cases hgv : g.1 = v
        · have hcont : (remGens C₁ piv₂).contains g = false := by
            rw [h_rem_eq]
            apply Bool.eq_false_iff.mpr
            intro ht
            rw [List.contains_iff_mem, List.mem_filter] at ht
            rw [hgv, hsurv] at ht
            cases ht.2
          unfold inGenList
          rw [hcont]
          simp
        · have hv_beq : (g.1 == v) = false :=
            Bool.eq_false_iff.mpr (fun ht => hgv (beq_iff_eq.mp ht))
          simp [leeStateVec, hv_beq]
      · have h_eq_inner :
            innerLinkLee M (leeStateVec M v cPort cFree) (inGenList (remGens C₁ piv₂) z) =
              innerLinkLee M (leeStateVec M v cPort cFree) z := by
          unfold innerLinkLee
          apply congrArg List.sum
          apply List.map_congr_left
          intro g hg_mem
          by_cases hgv : g.1 = v
          · have hcont : (remGens C₁ piv₂).contains g = true := by
              rw [h_rem_eq, List.contains_iff_mem, List.mem_filter]
              exact ⟨hg_mem, by rw [hgv, hsurv]⟩
            unfold inGenList
            rw [hcont]
            simp
          · have hv_beq : (g.1 == v) = false :=
              Bool.eq_false_iff.mpr (fun ht => hgv (beq_iff_eq.mp ht))
            simp [leeStateVec, hv_beq]
        rw [h_eq_inner]
        exact hz_ext v cPort cFree hcInv hDis
    · 
      intro v cPort cFree hcInv hDis
      have h_cPort_const : ∀ p q : ℕ, p < 4 * (n + 3) →
          sameCircleFlat D v p q = true → cPort p = cPort q := by
        intro p q hp hsc
        unfold sameCircleFlat at hsc
        have hreach_iff := hCircReach v p (by omega) q
        rw [hDLen] at hreach_iff
        obtain ⟨_, hrel⟩ := hreach_iff.mp hsc
        have h_ind : ∀ {a : ℕ} (hr : Relation.ReflTransGen (PortStepRel D v) a q),
            a < 4 * (n + 3) → cPort a = cPort q := by
          intro a hr
          refine Relation.ReflTransGen.head_induction_on hr ?_ ?_
          · intro _
            rfl
          · intro x y hstep _ ih hx
            have hc_xy := hcInv x (by omega)
            rcases hstep with rfl | rfl
            · rw [← hc_xy.1]
              exact ih (h_arc_lt x hx)
            · rw [← hc_xy.2]
              exact ih (h_res_lt v x hx)
        exact h_ind hrel hp
      by_cases hv_slice : v.length = n + 3 ∧ v.drop n = [true, false, true]
      · rcases hv_slice with ⟨hv_len, hv_drop⟩
        let v₀ := v.take n
        have hv₀_len : v₀.length = n := by
          dsimp only [v₀]
          rw [List.length_take, hv_len]
          omega
        let v₁₀₁ := v₀ ++ [true, false, true]
        let v₁₁₁ := v₀ ++ [true, true, true]
        have hv_eq : v = v₁₀₁ := by
          calc v = v.take n ++ v.drop n := (List.take_append_drop n v).symm
            _ = v₁₀₁ := by rw [hv_drop]
        rcases hV0 v₀ hv₀_len with ⟨_, _, _, _, _, hExtSc, _, _, _, _, _, _, hCmIff, _, hRepsEx, _⟩
        rcases hRepsEx with ⟨r_em, otherReps, hr_em_ext, hr_em_sc, h_other, hPerm101, hPerm111⟩
        let cm := circleOfFlat D v₁₁₁ (4 * n + 4)
        let cPort'' : ℕ → Bool := fun p => if loopList.contains p then cPort p_em else cPort p
        have h_cPort''_const111 : ∀ p q : ℕ, p < 4 * (n + 3) → q < 4 * (n + 3) →
            sameCircleFlat D v₁₁₁ p q = true → cPort'' q = cPort'' p := by
          intro p q hp hq hsc111
          dsimp only [cPort'']
          cases hlp : loopList.contains p <;> cases hlq : loopList.contains q
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hp_nl : p ∉ loopList := fun h => by
              rw [List.contains_iff_mem.mpr h] at hlp; cases hlp
            have hq_nl : q ∉ loopList := fun h => by
              rw [List.contains_iff_mem.mpr h] at hlq; cases hlq
            have hp_ext : p ∈ extM := h_not_loop_ext p hp hp_nl
            have hq_ext : q ∈ extM := h_not_loop_ext q hq hq_nl
            have hsc101 : sameCircleFlat D v p q = true := by
              rw [hv_eq, ← (hExtSc p hp_ext q hq_ext).2.1]
              exact hsc111
            exact (h_cPort_const p q hp hsc101).symm
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hq_l : q ∈ loopList := List.contains_iff_mem.mp hlq
            have hcm_q : cm.contains q = true := (hCmIff q).mpr (Or.inl hq_l)
            have hsc_qp : sameCircleFlat D v₁₁₁ q p = true := by
              rw [h_sc_symm v₁₁₁ q p hq hp]; exact hsc111
            have hcm_p : cm.contains p = true :=
              h_sc_trans v₁₁₁ (4 * n + 4) q p (by omega) hq hp hcm_q hsc_qp
            have hp_nl : p ∉ loopList := fun h => by
              rw [List.contains_iff_mem.mpr h] at hlp; cases hlp
            have hsc_em_p : sameCircleFlat D v p_em p = true := by
              rw [hv_eq]
              exact ((hCmIff p).mp hcm_p).resolve_left hp_nl
            exact h_cPort_const p_em p h_pem_lt hsc_em_p
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hp_l : p ∈ loopList := List.contains_iff_mem.mp hlp
            have hcm_p : cm.contains p = true := (hCmIff p).mpr (Or.inl hp_l)
            have hcm_q : cm.contains q = true :=
              h_sc_trans v₁₁₁ (4 * n + 4) p q (by omega) hp hq hcm_p hsc111
            have hq_nl : q ∉ loopList := fun h => by
              rw [List.contains_iff_mem.mpr h] at hlq; cases hlq
            have hsc_em_q : sameCircleFlat D v p_em q = true := by
              rw [hv_eq]
              exact ((hCmIff q).mp hcm_q).resolve_left hq_nl
            exact (h_cPort_const p_em q h_pem_lt hsc_em_q).symm
          · rfl
        have hcInv'' : ∀ p < 4 * D.length,
            cPort'' (sigmaArcFlat D p) = cPort'' p ∧
            cPort'' (sigmaResFlat v₁₁₁ p) = cPort'' p := by
          intro p hp0
          dsimp only [D] at hp0
          have hp : p < 4 * (n + 3) := by omega
          exact ⟨h_cPort''_const111 p (sigmaArcFlat D p) hp (h_arc_lt p hp) (h_sc_arc v₁₁₁ p hp),
                 h_cPort''_const111 p (sigmaResFlat v₁₁₁ p) hp (h_res_lt v₁₁₁ p hp)
                   (h_sc_res v₁₁₁ p hp)⟩
        have hDis'' : (∃ p ∈ extM, cPort'' p ≠ κPort p) ∨
            (∃ u < M.numFree, cFree u ≠ κFree u) := by
          rcases hDis with ⟨p, hp_ext, hp_ne⟩ | hfree
          · left
            refine ⟨p, hp_ext, ?_⟩
            dsimp only [cPort'']
            have hnl : loopList.contains p = false :=
              Bool.eq_false_iff.mpr (fun hc => h_ext_not_loop p hp_ext (List.contains_iff_mem.mp hc))
            simp only [hnl, Bool.false_eq_true, ↓reduceIte]
            exact hp_ne
          · exact Or.inr hfree
        let vec := leeStateVec M v cPort cFree
        let vec'' := leeStateVec M v₁₁₁ cPort'' cFree
        have h_orth'' : innerLinkLee M vec'' z = 0 := hz_ext v₁₁₁ cPort'' cFree hcInv'' hDis''
        let s_loop : ℚ := if !cPort (4 * n + 1) then -1 else 1
        let sgn₀ : ℚ := (koszulSignInt v (n + 1) : ℚ)
        let p_B : LinkLeeGen → Bool := fun g => piv₂.isB g && (g.1 == v)
        let B₂_v := (allValidLinkLeeGens M).filter p_B
        let D₂_v := (allValidLinkLeeGens M).filter (fun d => d.1 == v₁₁₁)
        have h_cPort_pem_rem : cPort p_em = cPort r_em :=
          h_cPort_const p_em r_em h_pem_lt (by rw [hv_eq]; exact hr_em_sc)
        have h_vec_rel : ∀ b ∈ B₂_v, vec b = s_loop * vec'' (piv₂.mate b) := by
          intro b hb_mem_B
          rw [List.mem_filter] at hb_mem_B
          rcases hb_mem_B with ⟨hb_all, hb_pB⟩
          have hb_pair : piv₂.isB b = true ∧ b.1 = v := by
            simpa [p_B, Bool.and_eq_true, beq_iff_eq] using hb_pB
          rcases hb_pair with ⟨hb_isB, hb_veq_v⟩
          have hb_c0 : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_all
          have hb_c1 : C₁.gens.contains b = true := h_c0_b2_to_c1 b hb_c0 hb_isB
          obtain ⟨hb_val, _, _, _, _, _, hb_loop⟩ := h_b2_coords b hb_c1 hb_isB
          obtain ⟨hm_c1, _, hm_v, hm_ff, hm_fp⟩ := h_mate_props b hb_c1 hb_isB
          have htake_eq : b.1.take n = v₀ := congrArg (List.take n) hb_veq_v
          have hm_v_111 : (piv₂.mate b).1 = v₁₁₁ := by
            rw [hm_v, htake_eq]
          have hm_all_cont : (allValidLinkLeeGens M).contains (piv₂.mate b) = true :=
            h_c1_to_c0 (piv₂.mate b) hm_c1
          have hb_all_cont : (allValidLinkLeeGens M).contains b = true := hb_c0
          dsimp only [vec, vec'', leeStateVec]
          rw [hb_all_cont, hm_all_cont, hb_veq_v, hm_v_111, hm_ff]
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          let fac := fun (cP : ℕ → Bool) (f : List Bool) (p : ℕ) =>
            if (!cP p) && f.getD p false then (-1 : ℚ) else 1
          let fp' := (piv₂.mate b).2.1
          have hpProd_eq :
              ((circleRepsFlat D v).map (fac cPort b.2.1)).prod =
                s_loop * ((circleRepsFlat D v₁₁₁).map (fac cPort'' fp')).prod := by
            rw [hv_eq, (hPerm101.map (fac cPort b.2.1)).prod_eq,
                (hPerm111.map (fac cPort'' fp')).prod_eq]
            simp only [List.map_cons, List.prod_cons]
            have h_fac_loop : fac cPort b.2.1 (4 * n + 1) = s_loop := by
              dsimp only [fac, s_loop]
              rw [hb_loop, Bool.and_true]
            have hr_em_lt : r_em < 4 * (n + 3) := hExtBd r_em hr_em_ext
            have h_min_lt : min (4 * n + 1) r_em < 4 * (n + 3) := by
              rcases min_choice (4 * n + 1) r_em with hmin | hmin <;> omega
            have h_min_cm : cm.contains (min (4 * n + 1) r_em) = true := by
              rcases min_choice (4 * n + 1) r_em with hmin | hmin
              · rw [hmin]; exact (hCmIff (4 * n + 1)).mpr (Or.inl h4n1_loop)
              · rw [hmin]; exact (hCmIff r_em).mpr (Or.inr hr_em_sc)
            have h_pem_eq_rem : b.2.1.getD p_em false = b.2.1.getD r_em false :=
              h_valid_const b.1 b.2.1 hb_val p_em r_em h_pem_lt hr_em_lt
                (by rw [hb_veq_v, hv_eq]; exact hr_em_sc)
            have h_fp'_min : fp'.getD (min (4 * n + 1) r_em) false = b.2.1.getD r_em false := by
              dsimp only [fp']
              rw [hm_fp, htake_eq, h_setLbl_getD _ _ _ (min (4 * n + 1) r_em) h_min_lt, h_min_cm]
              simp only [↓reduceIte]
              exact h_pem_eq_rem
            have h_cP''_min : cPort'' (min (4 * n + 1) r_em) = cPort r_em := by
              dsimp only [cPort'']
              rcases min_choice (4 * n + 1) r_em with hmin | hmin
              · rw [hmin, List.contains_iff_mem.mpr h4n1_loop]
                simp [h_cPort_pem_rem]
              · rw [hmin]
                have hnl : loopList.contains r_em = false :=
                  Bool.eq_false_iff.mpr
                    (fun hc => h_ext_not_loop r_em hr_em_ext (List.contains_iff_mem.mp hc))
                rw [hnl]
                rfl
            have h_fac_min : fac cPort'' fp' (min (4 * n + 1) r_em) = fac cPort b.2.1 r_em := by
              dsimp only [fac]
              rw [h_cP''_min, h_fp'_min]
            have h_other_eq :
                otherReps.map (fac cPort'' fp') = otherReps.map (fac cPort b.2.1) := by
              apply List.map_congr_left
              intro r hr
              obtain ⟨hr_ext, hr_not_cm⟩ := h_other r hr
              have hr_lt : r < 4 * (n + 3) := hExtBd r hr_ext
              have hnl : loopList.contains r = false :=
                Bool.eq_false_iff.mpr
                  (fun hc => h_ext_not_loop r hr_ext (List.contains_iff_mem.mp hc))
              have hcP_r : cPort'' r = cPort r := by
                dsimp only [cPort'']
                rw [hnl]
                rfl
              have hfp_r : fp'.getD r false = b.2.1.getD r false := by
                dsimp only [fp']
                rw [hm_fp, htake_eq, h_setLbl_getD _ _ _ r hr_lt, hr_not_cm]
                rfl
              dsimp only [fac]
              rw [hcP_r, hfp_r]
            rw [h_fac_loop, h_fac_min, h_other_eq]
          change ((circleRepsFlat D v).map (fac cPort b.2.1)).prod * _ =
            s_loop * (((circleRepsFlat D v₁₁₁).map (fac cPort'' fp')).prod * _)
          rw [hpProd_eq, mul_assoc]
        have h_perm_BD : (B₂_v.map piv₂.mate).Perm D₂_v := by
          have hnd_B : B₂_v.Nodup := hAllNodup.filter p_B
          have hnd_map : (B₂_v.map piv₂.mate).Nodup := by
            apply List.Nodup.map_on _ hnd_B
            intro b₁ hb₁ b₂ hb₂ heq
            rw [List.mem_filter] at hb₁ hb₂
            have hb1_pair : piv₂.isB b₁ = true ∧ b₁.1 = v := by
              simpa [p_B, Bool.and_eq_true, beq_iff_eq] using hb₁.2
            have hb2_pair : piv₂.isB b₂ = true ∧ b₂.1 = v := by
              simpa [p_B, Bool.and_eq_true, beq_iff_eq] using hb₂.2
            exact h_mate_inj b₁ b₂
              (h_c0_b2_to_c1 b₁ (List.contains_iff_mem.mpr hb₁.1) hb1_pair.1)
              (h_c0_b2_to_c1 b₂ (List.contains_iff_mem.mpr hb₂.1) hb2_pair.1)
              hb1_pair.1 hb2_pair.1 heq
          have hnd_D : D₂_v.Nodup := hAllNodup.filter _
          rw [List.perm_ext_iff_of_nodup hnd_map hnd_D]
          intro d
          constructor
          · intro hd_mem
            rcases List.mem_map.mp hd_mem with ⟨b, hb_mem, rfl⟩
            rw [List.mem_filter] at hb_mem ⊢
            have hb_pair : piv₂.isB b = true ∧ b.1 = v := by
              simpa [p_B, Bool.and_eq_true, beq_iff_eq] using hb_mem.2
            have hb_c1 : C₁.gens.contains b = true :=
              h_c0_b2_to_c1 b (List.contains_iff_mem.mpr hb_mem.1) hb_pair.1
            obtain ⟨hm_c1, _, hm_v, _, _⟩ := h_mate_props b hb_c1 hb_pair.1
            refine ⟨List.contains_iff_mem.mp (h_c1_to_c0 (piv₂.mate b) hm_c1), ?_⟩
            rw [beq_iff_eq, hm_v, hb_pair.2]
          · intro hd_mem
            rw [List.mem_filter] at hd_mem
            rcases hd_mem with ⟨hd_all, hd_veq⟩
            rw [beq_iff_eq] at hd_veq
            have hd_drop : d.1.drop n = [true, true, true] := by
              rw [hd_veq]
              have hdl := @List.drop_left Bool v₀ [true, true, true]
              rw [hv₀_len] at hdl
              exact hdl
            have hd_piv : isPivotD C₁ piv₂ d = true :=
              (h_pivD2_iff d).mpr ⟨List.contains_iff_mem.mpr hd_all, hd_drop⟩
            unfold isPivotD at hd_piv
            rw [List.any_eq_true] at hd_piv
            rcases hd_piv with ⟨b, hb_c1_mem, hb_cond⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hb_cond
            rcases hb_cond with ⟨hb_isB, hmate_bd⟩
            have hb_c1 : C₁.gens.contains b = true := List.contains_iff_mem.mpr hb_c1_mem
            obtain ⟨_, _, _, _, hb_v0_len, hb_veq0, _⟩ := h_b2_coords b hb_c1 hb_isB
            obtain ⟨_, _, hm_v, _, _⟩ := h_mate_props b hb_c1 hb_isB
            have hb_take_eq : b.1.take n = v₀ := by
              have h111 : b.1.take n ++ [true, true, true] = v₀ ++ [true, true, true] := by
                rw [← hm_v, hmate_bd, hd_veq]
              have ht := congrArg (List.take n) h111
              have ht1 := @List.take_left Bool (b.1.take n) [true, true, true]
              rw [hb_v0_len] at ht1
              have ht2 := @List.take_left Bool v₀ [true, true, true]
              rw [hv₀_len] at ht2
              rw [ht1, ht2] at ht
              exact ht
            have hb_v : b.1 = v := by
              rw [hb_veq0, hb_take_eq]
              exact hv_eq.symm
            apply List.mem_map.mpr
            refine ⟨b, ?_, hmate_bd⟩
            rw [List.mem_filter]
            exact ⟨List.contains_iff_mem.mp (h_c1_to_c0 b hb_c1),
              by simp [p_B, hb_isB, hb_v]⟩
        have h_lhs_collapse :
            innerLinkLee M vec (gaussH C₁ piv₂ z) =
              ((B₂_v.map (fun b => vec b * (sgn₀ * z (piv₂.mate b)))).sum) := by
          unfold innerLinkLee
          rw [← h_sum_filter (allValidLinkLeeGens M) p_B
            (fun b => vec b * (sgn₀ * z (piv₂.mate b)))]
          apply congrArg List.sum
          apply List.map_congr_left
          intro g hg_mem
          have hg_c0 : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_mem
          by_cases hpB : p_B g = true
          · obtain ⟨hg_isB, hg_v⟩ : piv₂.isB g = true ∧ g.1 = v := by
              simpa [p_B, Bool.and_eq_true, beq_iff_eq] using hpB
            have hg_c1 : C₁.gens.contains g = true := h_c0_b2_to_c1 g hg_c0 hg_isB
            obtain ⟨hm_c1, _, _, _, _⟩ := h_mate_props g hg_c1 hg_isB
            have hsgn_eq : piv₂.sgn g = sgn₀ := by
              dsimp only [piv₂, r3Piv2, sgn₀]
              rw [hg_v]
            unfold gaussH inGenList
            rw [hpB, hg_c1, hg_isB, hm_c1, hsgn_eq]
            simp
          · have hpB_false : p_B g = false := Bool.eq_false_iff.mpr hpB
            simp only [hpB_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hgv : g.1 = v
            · have h_not_isB : piv₂.isB g = false := by
                apply Bool.eq_false_iff.mpr
                intro hisB
                apply hpB
                simp [p_B, hisB, hgv]
              unfold gaussH
              simp [h_not_isB]
            · have hv_beq : (g.1 == v) = false :=
                Bool.eq_false_iff.mpr (fun ht => hgv (beq_iff_eq.mp ht))
              have hvec0 : vec g = 0 := by simp [vec, leeStateVec, hv_beq]
              rw [hvec0, zero_mul]
        have h_rhs_collapse :
            innerLinkLee M vec'' z = ((D₂_v.map (fun d => vec'' d * z d)).sum) := by
          unfold innerLinkLee
          rw [← h_sum_filter (allValidLinkLeeGens M) (fun d => d.1 == v₁₁₁)
            (fun d => vec'' d * z d)]
          apply congrArg List.sum
          apply List.map_congr_left
          intro d _
          cases hdv : (d.1 == v₁₁₁)
          · simp [vec'', leeStateVec, hdv]
          · simp
        have h_map_B :
            B₂_v.map (fun b => vec b * (sgn₀ * z (piv₂.mate b))) =
              B₂_v.map (fun b => (s_loop * sgn₀) * (vec'' (piv₂.mate b) * z (piv₂.mate b))) := by
          apply List.map_congr_left
          intro b hb
          rw [h_vec_rel b hb]
          ring
        have h_map_comp :
            B₂_v.map (fun b => vec'' (piv₂.mate b) * z (piv₂.mate b)) =
              (B₂_v.map piv₂.mate).map (fun d => vec'' d * z d) := by
          rw [List.map_map]
          rfl
        rw [h_lhs_collapse, h_map_B,
          h_rat_sum_mul (s_loop * sgn₀) B₂_v
            (fun b => vec'' (piv₂.mate b) * z (piv₂.mate b)),
          h_map_comp,
          (h_perm_BD.map (fun d => vec'' d * z d)).sum_eq,
          ← h_rhs_collapse, h_orth'', mul_zero]
      · 
        unfold innerLinkLee
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨g, hg_mem, rfl⟩
        by_cases hgv : g.1 = v
        · have h_not_isB : piv₂.isB g = false := by
            apply Bool.eq_false_iff.mpr
            intro hisB
            apply hv_slice
            obtain ⟨hg_val, _⟩ := (hAllMem g).mp hg_mem
            obtain ⟨hg_vlen, _, _⟩ := (h_validLee_iff g.1 g.2.1).mp hg_val
            have hpair : g.1.drop n = [true, false, true] ∧ g.2.1.getD (4 * n + 1) false = true := by
              simpa [piv₂, r3Piv2, Bool.and_eq_true, beq_iff_eq] using hisB
            have hdrop := hpair.1
            rw [hgv] at hg_vlen hdrop
            exact ⟨hg_vlen, hdrop⟩
          unfold gaussH
          simp [h_not_isB]
        · have hv_beq : (g.1 == v) = false :=
            Bool.eq_false_iff.mpr (fun ht => hgv (beq_iff_eq.mp ht))
          simp [leeStateVec, hv_beq]

  exact ⟨h_conj1, h_conj2, h_conj3, h_conj4⟩


theorem r3_twice_reduced_diff_char (n : ℕ) (M : CheckerboardLink)
    (extM loopList : List ℕ) (p_em : ℕ)
    (hM : IsValidCheckerboardLink M)
    (hComb : LinkDiagramCombinatorics M)
    (hCirc : R3SingleSideCircleSpec n M extM loopList p_em)
    (hStep1 : R3Step1Char n M)
    (hPiv1 : ValidBlockPivot (linkComplexOf M) (r3Piv1 M n))
    (hB2F1 : ∀ b : LinkLeeGen,
      (r3Red1Complex M n).gens.contains b = true →
      (r3Piv2 M n).isB b = true →
      gaussF (linkComplexOf M) (r3Piv1 M n) (deltaLeeGen b) = deltaLeeGen b)
    (hC2Gens : (r3Red2Complex M n).gens =
      (allValidLinkLeeGens M).filter (fun g => isR3SurvTail (g.1.drop n)))
    (hValC₀ : IsValidFilteredComplex (linkComplexOf M))
    (hGS1 : GaussStepProps M (linkComplexOf M) (r3Piv1 M n))
    (hGS2 : GaussStepProps M (r3Red1Complex M n) (r3Piv2 M n)) :
    R3Red2Char M n :=
by
  let D := M.crossings
  let C₀ := linkComplexOf M
  let piv₁ := r3Piv1 M n
  let C₁ := r3Red1Complex M n
  let piv₂ := r3Piv2 M n
  let C₂ := r3Red2Complex M n

  rcases hComb with
    ⟨_, _, hArc_lt, _, hRes_props, _, _, _, _, _, _, hCircConst, _, _,
     ⟨hC₀_nodup, hC₀_mem_iff⟩, _, _⟩
  rcases hCirc with
    ⟨hD_len, _, hLoop_bounds, _, hPart,
     h4n_ext, h4n3_ext, h4n1_loop, h4n2_loop,
     h4n8_loop, h4n11_loop, h4n9_ext, h4n10_ext,
     _, hArc_pres, hCirc_v₀⟩

  
  have lin_zero : ∀ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ), IsLinearGenMap Φ → Φ 0 = 0 := by
    intro Φ hΦ
    simpa using hΦ 0 0 0 0

  have lin_add : ∀ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ), IsLinearGenMap Φ →
      ∀ u v : LinkLeeGen → ℚ, Φ (u + v) = Φ u + Φ v := by
    intro Φ hΦ u v
    simpa using hΦ u v 1 1

  have lin_sub : ∀ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ), IsLinearGenMap Φ →
      ∀ u v : LinkLeeGen → ℚ, Φ (u - v) = Φ u - Φ v := by
    intro Φ hΦ u v
    have hsub : u - v = (1 : ℚ) • u + (-1 : ℚ) • v := by
      funext g
      simp [sub_eq_add_neg]
    rw [hsub, hΦ u v 1 (-1)]
    funext g
    simp [sub_eq_add_neg]

  have lin_smul : ∀ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ), IsLinearGenMap Φ →
      ∀ (c : ℚ) (u : LinkLeeGen → ℚ), Φ (c • u) = c • Φ u := by
    intro Φ hΦ c u
    simpa using hΦ u 0 c 0

  have lin_list_sum : ∀ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ), IsLinearGenMap Φ →
      ∀ {α : Type} (xs : List α) (f : α → LinkLeeGen → ℚ),
        Φ ((xs.map f).sum) = (xs.map (fun x => Φ (f x))).sum := by
    intro Φ hΦ α xs f
    induction xs with
    | nil => simpa using lin_zero Φ hΦ
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [lin_add Φ hΦ, ih]

  have list_sum_apply : ∀ (fs : List (LinkLeeGen → ℚ)) (g : LinkLeeGen),
      fs.sum g = (fs.map (fun f => f g)).sum := by
    intro fs g
    induction fs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.sum_cons, Pi.add_apply, List.map_cons]
        rw [ih]

  have sum_map_deltaLeeGen : ∀ (L : List LinkLeeGen), L.Nodup →
      ∀ (z : LinkLeeGen → ℚ) (g : LinkLeeGen),
        ((L.map (fun b => z b • deltaLeeGen b)).sum) g = if g ∈ L then z g else 0 := by
    intro L hnd z g
    induction L with
    | nil => simp
    | cons hd tl ih =>
        obtain ⟨hhd, htl⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, List.mem_cons]
        rw [ih htl]
        by_cases h : g = hd
        · subst h; simp [deltaLeeGen, hhd]
        · simp [deltaLeeGen, h]

  have remGens_sub : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec) (g : LinkLeeGen),
      (remGens C piv).contains g = true → C.gens.contains g = true ∧ piv.isB g = false := by
    intro C piv g h
    rw [remGens, List.contains_iff_mem, List.mem_filter] at h
    rcases h with ⟨hmem, hpred⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
    exact ⟨List.contains_iff_mem.mpr hmem, hpred.1⟩

  have inGenList_deltaLeeGen : ∀ (L : List LinkLeeGen) (a : LinkLeeGen),
      L.contains a = true → inGenList L (deltaLeeGen a) = deltaLeeGen a := by
    intro L a ha
    funext g
    unfold inGenList deltaLeeGen
    by_cases h : g = a
    · subst h; rw [if_pos ha, if_pos rfl]
    · rw [if_neg h]; split_ifs <;> rfl

  have inGenList_sub : ∀ (L₁ L₂ : List LinkLeeGen) (x : LinkLeeGen → ℚ),
      (∀ g : LinkLeeGen, L₂.contains g = true → L₁.contains g = true) →
      inGenList L₂ (inGenList L₁ x) = inGenList L₂ x := by
    intro L₁ L₂ x hsub
    funext g
    unfold inGenList
    cases h₂ : L₂.contains g
    · rfl
    · simp only [↓reduceIte, hsub g h₂]

  have c0_len_props : ∀ g : LinkLeeGen, C₀.gens.contains g = true →
      isValidLeeGen D (g.1, g.2.1) = true ∧
      g.1.length = n + 3 ∧
      g.2.1.length = 4 * (n + 3) ∧
      g.2.2.length = M.numFree := by
    intro g hg
    have hmem : g ∈ allValidLinkLeeGens M := List.contains_iff_mem.mp hg
    obtain ⟨hval, hff⟩ := (hC₀_mem_iff g).mp hmem
    have hval' := hval
    unfold isValidLeeGen at hval'
    simp only [Bool.and_eq_true, beq_iff_eq] at hval'
    rcases hval' with ⟨⟨hvlen, hflen⟩, _⟩
    rw [hD_len] at hvlen hflen
    exact ⟨hval, hvlen, hflen, hff⟩

  have hSetLabel_len : ∀ (m : ℕ) (C : List ℕ) (β : Bool) (f : List Bool),
      (setCircleLabelFlat m C β f).length = 4 * m := by
    intro m C β f
    simp [setCircleLabelFlat]

  have hSetLabel_getD : ∀ (m : ℕ) (C : List ℕ) (β : Bool) (f : List Bool) (p : ℕ),
      p < 4 * m →
      (setCircleLabelFlat m C β f).getD p false = if C.contains p then β else f.getD p false := by
    intro m C β f p hp
    unfold setCircleLabelFlat
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    rfl

  have hSetLabel_congr : ∀ (m : ℕ) (C_a C_b : List ℕ) (β : Bool) (f : List Bool),
      (∀ q : ℕ, C_a.contains q = C_b.contains q) →
      setCircleLabelFlat m C_a β f = setCircleLabelFlat m C_b β f := by
    intro m C_a C_b β f hcongr
    unfold setCircleLabelFlat
    apply List.map_congr_left
    intro p _
    rw [hcongr p]

  have hSetLabel_idem : ∀ (m : ℕ) (C : List ℕ) (β₁ β₂ : Bool) (f : List Bool),
      setCircleLabelFlat m C β₁ (setCircleLabelFlat m C β₂ f) =
        setCircleLabelFlat m C β₁ f := by
    intro m C β₁ β₂ f
    apply List.ext_getElem (by simp [setCircleLabelFlat])
    intro p hp1 hp2
    have hp : p < 4 * m := by simpa [setCircleLabelFlat] using hp1
    rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2,
      hSetLabel_getD m C β₁ _ p hp, hSetLabel_getD m C β₂ f p hp,
      hSetLabel_getD m C β₁ f p hp]
    cases C.contains p <;> rfl

  have sigmaResFlat_div4 : ∀ (v : List Bool) (p : ℕ), (sigmaResFlat v p) / 4 = p / 4 := by
    intro v p
    unfold sigmaResFlat
    dsimp only
    have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    cases v.getD (p / 4) false <;> rcases hj with hj_eq | hj_eq | hj_eq | hj_eq <;>
      rw [hj_eq] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

  
  have gaussRed_diff_eq : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec),
      GaussStepProps M C piv →
      ∀ x : LinkLeeGen → ℚ,
        (gaussRedComplex C piv).diff x =
          inGenList (remGens C piv) (C.diff (gaussF C piv x)) := by
    intro C piv hGS x
    funext g
    unfold inGenList
    cases hc : (remGens C piv).contains g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hne
      have hc' : (gaussRedComplex C piv).gens.contains g = true := hGS.1.2.2.1 x g hne
      change (remGens C piv).contains g = true at hc'
      rw [hc] at hc'
      cases hc'
    · simp only [↓reduceIte]
      have hcomm := congrFun (hGS.2.2.2.2.2.2.2.1 x) g
      rw [hcomm]
      unfold gaussF
      simp only [Pi.sub_apply]
      have hg_sub := remGens_sub C piv g hc
      have h1 : inGenList (remGens C piv) ((gaussRedComplex C piv).diff x) g =
          (gaussRedComplex C piv).diff x g := by
        unfold inGenList
        rw [if_pos hc]
      have h2 : gaussH C piv (C.diff (inGenList (remGens C piv) ((gaussRedComplex C piv).diff x))) g = 0 := by
        unfold gaussH
        simp only [hg_sub.2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [h1, h2, sub_zero]

  have sum_deltaLeeGen_mul : ∀ (xs : List LinkLeeGen), xs.Nodup →
      ∀ (g₀ : LinkLeeGen), g₀ ∈ xs → ∀ (f : LinkLeeGen → ℚ),
        (xs.map (fun g => deltaLeeGen g₀ g * f g)).sum = f g₀ := by
    intro xs hnd g₀ hmem f
    induction xs with
    | nil => cases hmem
    | cons hd tl ih =>
        obtain ⟨hhd, htl⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases h : g₀ = hd
        · subst h
          have hhead : deltaLeeGen g₀ g₀ * f g₀ = f g₀ := by
            simp [deltaLeeGen]
          have htail : (tl.map (fun g => deltaLeeGen g₀ g * f g)).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            rcases List.mem_map.mp hy with ⟨g, hg, rfl⟩
            have hne : g ≠ g₀ := fun heq => hhd (heq ▸ hg)
            simp [deltaLeeGen, hne]
          rw [hhead, htail, add_zero]
        · have hmem_tl : g₀ ∈ tl := by
            rcases List.mem_cons.mp hmem with rfl | htl_mem
            · exact absurd rfl h
            · exact htl_mem
          have hhead : deltaLeeGen g₀ hd * f hd = 0 := by
            have hne : hd ≠ g₀ := fun heq => h heq.symm
            simp [deltaLeeGen, hne]
          rw [hhead, zero_add, ih htl hmem_tl]

  have linkLeeDiff_deltaLeeGen : ∀ (g₀ g' : LinkLeeGen),
      C₀.gens.contains g₀ = true → C₀.gens.contains g' = true →
      C₀.diff (deltaLeeGen g₀) g' = (linkLeeDiffCoeffInt M g₀ g' : ℚ) := by
    intro g₀ g' hg₀ hg'
    have hg'_raw : (allValidLinkLeeGens M).contains g' = true := hg'
    change linkLeeDiff M (deltaLeeGen g₀) g' = _
    unfold linkLeeDiff
    rw [if_pos hg'_raw]
    exact sum_deltaLeeGen_mul (allValidLinkLeeGens M) hC₀_nodup g₀
      (List.contains_iff_mem.mp hg₀) (fun g => (linkLeeDiffCoeffInt M g g' : ℚ))

  have leeEdgeCoeffInt_eq_zero_of_ne : ∀ (g g' : LeeGen) (r : ℕ),
      g.1.getD r false = true ∨ g'.1 ≠ g.1.set r true →
      leeEdgeCoeffInt D g g' r = 0 := by
    intro g g' r hcond
    unfold leeEdgeCoeffInt
    dsimp only
    rcases hcond with hr | hne
    · rw [if_pos hr]
    · by_cases hr : g.1.getD r false = true
      · rw [if_pos hr]
      · rw [if_neg hr]
        have hpair_false : ∀ fout : List Bool, (g' == (g.1.set r true, fout)) = false := by
          intro fout
          exact beq_eq_false_iff_ne.mpr (fun heq => hne (congrArg Prod.fst heq))
        cases sameCircleFlat D g.1 (4 * r) (4 * r + 2)
        · simp only [Bool.not_false, ↓reduceIte, hpair_false, Bool.false_eq_true]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases g.2.getD (4 * r) false <;>
            simp only [Bool.false_eq_true, ↓reduceIte, hpair_false, add_zero]

  
  have hC2_sub_C1 : ∀ g : LinkLeeGen, C₂.gens.contains g = true → C₁.gens.contains g = true :=
    fun g hg => (remGens_sub C₁ piv₂ g hg).1
  have hC1_sub_C0 : ∀ g : LinkLeeGen, C₁.gens.contains g = true → C₀.gens.contains g = true :=
    fun g hg => (remGens_sub C₀ piv₁ g hg).1

  have s4_red : ∀ a : LinkLeeGen, C₂.gens.contains a = true →
      C₂.diff (deltaLeeGen a) =
        inGenList C₂.gens (linkLeeDiff M (gaussF C₀ piv₁ (deltaLeeGen a))) := by
    intro a ha
    have ha₁ : C₁.gens.contains a = true := hC2_sub_C1 a ha
    have hd2 : C₂.diff (deltaLeeGen a) =
        inGenList C₂.gens (C₁.diff (gaussF C₁ piv₂ (deltaLeeGen a))) :=
      gaussRed_diff_eq C₁ piv₂ hGS2 (deltaLeeGen a)
    let z_B₂ : LinkLeeGen → ℚ := gaussH C₁ piv₂ (C₁.diff (deltaLeeGen a))
    have hF2_a : gaussF C₁ piv₂ (deltaLeeGen a) = deltaLeeGen a - z_B₂ := by
      unfold gaussF
      change inGenList C₂.gens (deltaLeeGen a) -
        gaussH C₁ piv₂ (C₁.diff (inGenList C₂.gens (deltaLeeGen a))) = _
      rw [inGenList_deltaLeeGen C₂.gens a ha]
    let B₂_list : List LinkLeeGen := C₁.gens.filter piv₂.isB
    have hB₂_nd : B₂_list.Nodup := List.Nodup.filter piv₂.isB hGS1.1.1
    have hz_B₂_sum : z_B₂ = (B₂_list.map (fun b => z_B₂ b • deltaLeeGen b)).sum := by
      funext g
      rw [sum_map_deltaLeeGen B₂_list hB₂_nd z_B₂ g]
      by_cases hgB : g ∈ B₂_list
      · simp [hgB]
      · simp only [hgB, ↓reduceIte]
        have hnot : (C₁.gens.contains g && piv₂.isB g) = false := by
          cases hc1 : C₁.gens.contains g
          · rfl
          · cases hb2 : piv₂.isB g
            · rfl
            · exfalso
              apply hgB
              exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hc1, hb2⟩
        dsimp only [z_B₂, gaussH]
        rw [hnot]
        simp
    have hF1_zB2 : gaussF C₀ piv₁ z_B₂ = z_B₂ := by
      conv_lhs => rw [hz_B₂_sum]
      rw [lin_list_sum (gaussF C₀ piv₁) hGS1.2.1]
      have hmap_eq : B₂_list.map (fun b => gaussF C₀ piv₁ (z_B₂ b • deltaLeeGen b)) =
          B₂_list.map (fun b => z_B₂ b • deltaLeeGen b) := by
        apply List.map_congr_left
        intro b hb
        obtain ⟨hb_mem, hb_isB⟩ := List.mem_filter.mp hb
        rw [lin_smul (gaussF C₀ piv₁) hGS1.2.1,
          hB2F1 b (List.contains_iff_mem.mpr hb_mem) hb_isB]
      rw [hmap_eq, ← hz_B₂_sum]
    have hd1_zB2 : C₁.diff z_B₂ = inGenList C₁.gens (C₀.diff z_B₂) := by
      have h := gaussRed_diff_eq C₀ piv₁ hGS1 z_B₂
      rw [hF1_zB2] at h
      exact h
    have hB2_vanish_single : ∀ b ∈ B₂_list, ∀ g' : LinkLeeGen,
        C₂.gens.contains g' = true → C₀.diff (deltaLeeGen b) g' = 0 := by
      intro b hb g' hg'₂
      obtain ⟨hb_mem₁, hb_isB₂⟩ := List.mem_filter.mp hb
      have hb₁ : C₁.gens.contains b = true := List.contains_iff_mem.mpr hb_mem₁
      have hb₀ : C₀.gens.contains b = true := hC1_sub_C0 b hb₁
      obtain ⟨hb_val, hb_vlen, _, _⟩ := c0_len_props b hb₀
      have hg'₀ : C₀.gens.contains g' = true := hC1_sub_C0 g' (hC2_sub_C1 g' hg'₂)
      have hSurv : isR3SurvTail (g'.1.drop n) = true := by
        have hg'_mem : g' ∈ C₂.gens := List.contains_iff_mem.mp hg'₂
        rw [hC2Gens, List.mem_filter] at hg'_mem
        exact hg'_mem.2
      have hb_drop : b.1.drop n = [true, false, true] := by
        dsimp only [piv₂, r3Piv2] at hb_isB₂
        simp only [Bool.and_eq_true, beq_iff_eq] at hb_isB₂
        exact hb_isB₂.1
      let v₀ := b.1.take n
      have hv₀ : v₀.length = n := by
        dsimp only [v₀]
        rw [List.length_take, hb_vlen]
        omega
      have hb_v : b.1 = v₀ ++ [true, false, true] := by
        have htd := List.take_append_drop n b.1
        rw [hb_drop] at htd
        exact htd.symm
      rw [linkLeeDiff_deltaLeeGen b g' hb₀ hg'₀]
      suffices hcoeff : linkLeeDiffCoeffInt M b g' = 0 by
        rw [hcoeff]; rfl
      unfold linkLeeDiffCoeffInt
      by_cases hff : (b.2.2 == g'.2.2) = true
      · rw [if_pos hff]
        unfold leeDiffCoeffInt
        have hb_val_raw : isValidLeeGen M.crossings (b.1, b.2.1) = true := hb_val
        rw [if_pos hb_val_raw]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr_mem, rfl⟩
        have hr_lt : r < n + 3 := by
          rw [List.mem_range, hD_len] at hr_mem
          exact hr_mem
        apply leeEdgeCoeffInt_eq_zero_of_ne
        by_cases hrn : r < n
        · right
          intro heq
          have hset : (b.1.set r true).drop n = [true, false, true] := by
            rw [hb_v, List.set_append_left r true (by omega),
              List.drop_left' (by rw [List.length_set, hv₀])]
          rw [heq, hset] at hSurv
          cases hSurv
        · have hr_cases : r = n ∨ r = n + 1 ∨ r = n + 2 := by omega
          rcases hr_cases with hr_eq | hr_eq | hr_eq
          · left
            rw [hr_eq, hb_v, List.getD_append_right v₀ [true, false, true] false n (by omega)]
            simp [hv₀]
          · right
            intro heq
            have hset : (b.1.set (n + 1) true).drop n = [true, true, true] := by
              rw [hb_v, List.set_append_right (n + 1) true (by omega),
                List.drop_left' hv₀]
              have hsub : n + 1 - v₀.length = 1 := by omega
              rw [hsub]
              rfl
            rw [hr_eq] at heq
            rw [heq, hset] at hSurv
            cases hSurv
          · left
            rw [hr_eq, hb_v, List.getD_append_right v₀ [true, false, true] false (n + 2) (by omega)]
            have hsub : n + 2 - v₀.length = 2 := by omega
            rw [hsub]
            rfl
      · rw [if_neg hff]
    have hz_B₂_proj_zero : inGenList C₂.gens (C₁.diff z_B₂) = 0 := by
      rw [hd1_zB2, inGenList_sub C₁.gens C₂.gens (C₀.diff z_B₂) hC2_sub_C1]
      funext g'
      unfold inGenList
      simp only [Pi.zero_apply]
      cases hg'₂ : C₂.gens.contains g'
      · rfl
      · simp only [↓reduceIte]
        rw [hz_B₂_sum, lin_list_sum C₀.diff hValC₀.2.1, list_sum_apply, List.map_map]
        apply List.sum_eq_zero
        intro y hy
        rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
        dsimp only [Function.comp]
        rw [lin_smul C₀.diff hValC₀.2.1]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hB2_vanish_single b hb g' hg'₂, mul_zero]
    rw [hd2, hF2_a, lin_sub C₁.diff hGS1.1.2.1]
    have hin_sub : inGenList C₂.gens (C₁.diff (deltaLeeGen a) - C₁.diff z_B₂) =
        inGenList C₂.gens (C₁.diff (deltaLeeGen a)) - inGenList C₂.gens (C₁.diff z_B₂) := by
      funext g
      simp only [Pi.sub_apply]
      unfold inGenList
      cases C₂.gens.contains g <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, sub_zero]
    rw [hin_sub, hz_B₂_proj_zero, sub_zero]
    change inGenList C₂.gens ((gaussRedComplex C₀ piv₁).diff (deltaLeeGen a)) = _
    rw [gaussRed_diff_eq C₀ piv₁ hGS1 (deltaLeeGen a),
      inGenList_sub (remGens C₀ piv₁) C₂.gens _ hC2_sub_C1]
    rfl

  
  have s5_gaussF : ∀ a : LinkLeeGen, C₂.gens.contains a = true →
      a.1.drop n ≠ [true, false, false] →
      gaussF C₀ piv₁ (deltaLeeGen a) = deltaLeeGen a := by
    intro a ha ht_ne
    have ha₁ : C₁.gens.contains a = true := hC2_sub_C1 a ha
    have ha₀ : C₀.gens.contains a = true := hC1_sub_C0 a ha₁
    obtain ⟨ha_val, ha_vlen, _, _⟩ := c0_len_props a ha₀
    have hSurv : isR3SurvTail (a.1.drop n) = true := by
      have ha_mem : a ∈ C₂.gens := List.contains_iff_mem.mp ha
      rw [hC2Gens, List.mem_filter] at ha_mem
      exact ha_mem.2
    let v₀ := a.1.take n
    have hv₀ : v₀.length = n := by
      dsimp only [v₀]; rw [List.length_take, ha_vlen]; omega
    obtain ⟨b₀, b₁, b₂, ht_eq⟩ : ∃ b₀ b₁ b₂ : Bool, a.1.drop n = [b₀, b₁, b₂] := by
      have hlen : (a.1.drop n).length = 3 := by rw [List.length_drop, ha_vlen]; omega
      rcases h : a.1.drop n with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
      · simp [h] at hlen
      · simp [h] at hlen
      · simp [h] at hlen
      · exact ⟨b₀, b₁, b₂, rfl⟩
      · simp [h] at hlen
    rw [ht_eq] at hSurv ht_ne
    have ha_v : a.1 = v₀ ++ [b₀, b₁, b₂] := by
      have htd := List.take_append_drop n a.1
      rw [ht_eq] at htd
      exact htd.symm
    unfold gaussF
    change inGenList C₁.gens (deltaLeeGen a) -
      gaussH C₀ piv₁ (C₀.diff (inGenList C₁.gens (deltaLeeGen a))) = _
    rw [inGenList_deltaLeeGen C₁.gens a ha₁]
    suffices hH : gaussH C₀ piv₁ (C₀.diff (deltaLeeGen a)) = 0 by
      rw [hH, sub_zero]
    funext b
    unfold gaussH
    simp only [Pi.zero_apply]
    cases hc : (C₀.gens.contains b && piv₁.isB b)
    · rfl
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨hb₀, hb_B⟩
      let d := piv₁.mate b
      have hd_D : isPivotD C₀ piv₁ d = true := by
        unfold isPivotD
        rw [List.any_eq_true]
        exact ⟨b, List.contains_iff_mem.mp hb₀, by simp [hb_B, d]⟩
      obtain ⟨hd₀, hd_drop, _⟩ := (hStep1.1 d).mp hd_D
      have hdiff_zero : C₀.diff (deltaLeeGen a) d = 0 := by
        rw [linkLeeDiff_deltaLeeGen a d ha₀ hd₀]
        suffices hcoeff : linkLeeDiffCoeffInt M a d = 0 by
          rw [hcoeff]; rfl
        unfold linkLeeDiffCoeffInt
        by_cases hff : (a.2.2 == d.2.2) = true
        · rw [if_pos hff]
          unfold leeDiffCoeffInt
          have ha_val_raw : isValidLeeGen M.crossings (a.1, a.2.1) = true := ha_val
          rw [if_pos ha_val_raw]
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨r, hr_mem, rfl⟩
          have hr_lt : r < n + 3 := by
            rw [List.mem_range, hD_len] at hr_mem; exact hr_mem
          apply leeEdgeCoeffInt_eq_zero_of_ne
          right
          intro heq
          have hdrop_eq : [true, false, true] = (a.1.set r true).drop n := by
            rw [← heq, hd_drop]
          by_cases hrn : r < n
          · rw [ha_v, List.set_append_left r true (by omega),
              List.drop_left' (by rw [List.length_set, hv₀])] at hdrop_eq
            rw [← hdrop_eq] at hSurv
            cases hSurv
          · rw [ha_v, List.set_append_right r true (by omega),
              List.drop_left' hv₀] at hdrop_eq
            have hk : r - v₀.length = 0 ∨ r - v₀.length = 1 ∨ r - v₀.length = 2 := by omega
            rcases hk with hk0 | hk1 | hk2
            · rw [hk0] at hdrop_eq
              revert hSurv ht_ne hdrop_eq
              cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
            · rw [hk1] at hdrop_eq
              revert hSurv ht_ne hdrop_eq
              cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
            · rw [hk2] at hdrop_eq
              revert hSurv ht_ne hdrop_eq
              cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
        · rw [if_neg hff]
      change piv₁.sgn b * inGenList C₀.gens (C₀.diff (deltaLeeGen a)) d = 0
      unfold inGenList
      have hd₀_raw : C₀.gens.contains d = true := hd₀
      rw [if_pos hd₀_raw, hdiff_zero, mul_zero]

  
  have s67_tail100 : ∀ a : LinkLeeGen, C₂.gens.contains a = true →
      a.1.drop n = [true, false, false] →
      C₀.gens.contains (r3Comp001 M n a) = true ∧
      gaussF C₀ piv₁ (deltaLeeGen a) =
        deltaLeeGen a + deltaLeeGen (r3Comp001 M n a) := by
    intro a ha ht
    have ha₁ : C₁.gens.contains a = true := hC2_sub_C1 a ha
    have ha₀ : C₀.gens.contains a = true := hC1_sub_C0 a ha₁
    obtain ⟨ha_val, ha_vlen, ha_flen, ha_fflen⟩ := c0_len_props a ha₀
    let v₀ := a.1.take n
    have hv₀ : v₀.length = n := by
      dsimp only [v₀]; rw [List.length_take, ha_vlen]; omega
    let v₀₀₁ := v₀ ++ [false, false, true]
    let v₁₀₁ := v₀ ++ [true, false, true]
    let v₁₀₀ := v₀ ++ [true, false, false]
    have ha_v : a.1 = v₁₀₀ := by
      have htd := List.take_append_drop n a.1
      rw [ht] at htd
      exact htd.symm
    have ha_val100 : isValidLeeGen D (v₁₀₀, a.2.1) = true := ha_v ▸ ha_val
    obtain ⟨hLoopC_1, hRes101_loop, _, hSame101_03, hSame101_910, hExtSame,
      _, _, _, _, _, _, _, _, _,
      hSplit100, hLoopC_8, hCircle100_8, _⟩ := hCirc_v₀ v₀ hv₀

    have ha_all : ∀ p < 4 * (n + 3),
        a.2.1.getD (sigmaArcFlat D p) false = a.2.1.getD p false ∧
        a.2.1.getD (sigmaResFlat v₁₀₀ p) false = a.2.1.getD p false := by
      have hval' := ha_val100
      unfold isValidLeeGen at hval'
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hval'
      intro p hp
      rw [← hD_len] at hp
      exact hval'.2 p hp

    have h4n_03 : a.2.1.getD (4 * n) false = a.2.1.getD (4 * n + 3) false := by
      have hsc : sameCircleFlat D v₁₀₀ (4 * n) (4 * n + 3) = true := by
        rw [(hExtSame (4 * n) h4n_ext (4 * n + 3) h4n3_ext).2.2]
        exact hSame101_03
      exact hCircConst v₁₀₀ a.2.1 ha_val100 (4 * n) (4 * n + 3)
        (by rw [hD_len]; omega) (by rw [hD_len]; omega) hsc

    have h4n_910 : a.2.1.getD (4 * n + 9) false = a.2.1.getD (4 * n + 10) false := by
      have hsc : sameCircleFlat D v₁₀₀ (4 * n + 9) (4 * n + 10) = true := by
        rw [(hExtSame (4 * n + 9) h4n9_ext (4 * n + 10) h4n10_ext).2.2]
        exact hSame101_910
      exact hCircConst v₁₀₀ a.2.1 ha_val100 (4 * n + 9) (4 * n + 10)
        (by rw [hD_len]; omega) (by rw [hD_len]; omega) hsc

    have hExt_not_loop : ∀ p < 4 * (n + 3), p ∈ extM → loopList.contains p = false := by
      intro p hp hp_ext
      cases hlp : loopList.contains p
      · rfl
      · exfalso
        have hp_lp : p ∈ loopList := List.contains_iff_mem.mp hlp
        rcases hPart p hp with ⟨_, hnot⟩ | ⟨_, hnot⟩
        · exact hnot hp_lp
        · exact hnot hp_ext

    have hLoop_lt_false : ∀ q < 4 * n, loopList.contains q = false := by
      intro q hq
      cases hlp : loopList.contains q
      · rfl
      · exfalso
        have hgt := (hLoop_bounds q (List.contains_iff_mem.mp hlp)).1
        omega

    let b_a := r3Comp001 M n a
    let b4n := a.2.1.getD (4 * n) false
    let fp_b := setCircleLabelFlat (n + 3) loopList b4n a.2.1
    have hb_a_eq : b_a = (v₀₀₁, fp_b, a.2.2) := by
      dsimp only [b_a, r3Comp001, v₀₀₁, v₀, fp_b, b4n]
      rw [hSetLabel_congr (n + 3) _ loopList _ a.2.1 hLoopC_1]

    have hfp_b_cr_n : ∀ p : ℕ, p / 4 = n → fp_b.getD p false = b4n := by
      intro p hr
      have hp_lt : p < 4 * (n + 3) := by omega
      rw [hSetLabel_getD (n + 3) loopList b4n a.2.1 p hp_lt]
      have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      rcases hj with hj0 | hj1 | hj2 | hj3
      · have hp_eq : p = 4 * n := by omega
        rw [hp_eq, hExt_not_loop (4 * n) (by omega) h4n_ext]
        rfl
      · have hp_eq : p = 4 * n + 1 := by omega
        rw [hp_eq, if_pos (List.contains_iff_mem.mpr h4n1_loop)]
      · have hp_eq : p = 4 * n + 2 := by omega
        rw [hp_eq, if_pos (List.contains_iff_mem.mpr h4n2_loop)]
      · have hp_eq : p = 4 * n + 3 := by omega
        rw [hp_eq, hExt_not_loop (4 * n + 3) (by omega) h4n3_ext]
        simp only [Bool.false_eq_true, ↓reduceIte, b4n, h4n_03]

    have hb_a_val : isValidLeeGen D (v₀₀₁, fp_b) = true := by
      unfold isValidLeeGen
      dsimp only
      rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [beq_iff_eq, hD_len]
        dsimp only [v₀₀₁]; simp [hv₀]
      · rw [beq_iff_eq, hD_len, hSetLabel_len]
      · rw [List.all_eq_true]
        intro p hp_mem
        rw [List.mem_range, hD_len] at hp_mem
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        constructor
        · 
          have harc_lt : sigmaArcFlat D p < 4 * (n + 3) := by
            rw [← hD_len]; exact (hArc_lt p).mp (hD_len ▸ hp_mem)
          rw [hSetLabel_getD (n + 3) loopList b4n a.2.1 _ harc_lt,
            hSetLabel_getD (n + 3) loopList b4n a.2.1 p hp_mem]
          have hlp_eq : loopList.contains (sigmaArcFlat D p) = loopList.contains p := by
            apply Bool.eq_iff_iff.mpr
            rw [List.contains_iff_mem, List.contains_iff_mem]
            exact (hArc_pres p hp_mem).1.symm
          rw [hlp_eq, (ha_all p hp_mem).1]
        · 
          let r := p / 4
          have hr_lt : r < n + 3 := by omega
          by_cases hrn : r < n
          · have hv_eq : v₀₀₁.getD r false = v₁₀₀.getD r false := by
              dsimp only [v₀₀₁, v₁₀₀]
              rw [List.getD_append v₀ _ false r (by omega),
                List.getD_append v₀ _ false r (by omega)]
            have hres_eq : sigmaResFlat v₀₀₁ p = sigmaResFlat v₁₀₀ p := by
              unfold sigmaResFlat
              dsimp only
              rw [show p / 4 = r from rfl, hv_eq]
            have hp_4n : p < 4 * n := by omega
            have hres_4n : sigmaResFlat v₁₀₀ p < 4 * n := by
              have hdiv := sigmaResFlat_div4 v₁₀₀ p
              omega
            rw [hres_eq,
              hSetLabel_getD (n + 3) loopList b4n a.2.1 _ (by omega),
              hSetLabel_getD (n + 3) loopList b4n a.2.1 p hp_mem,
              hLoop_lt_false _ hres_4n, hLoop_lt_false p hp_4n]
            simp only [Bool.false_eq_true, ↓reduceIte, (ha_all p hp_mem).2]
          · have hr_cases : r = n ∨ r = n + 1 ∨ r = n + 2 := by omega
            rcases hr_cases with hr_eq | hr_eq | hr_eq
            · 
              have hres_div : (sigmaResFlat v₀₀₁ p) / 4 = n := by
                rw [sigmaResFlat_div4]; exact hr_eq
              rw [hfp_b_cr_n _ hres_div, hfp_b_cr_n p hr_eq]
            · 
              have hv001_n1 : v₀₀₁.getD (n + 1) false = false := by
                dsimp only [v₀₀₁]
                rw [List.getD_append_right v₀ [false, false, true] false (n + 1) (by omega)]
                have hsub : n + 1 - v₀.length = 1 := by omega
                rw [hsub]; rfl
              have hv101_n1 : v₁₀₁.getD (n + 1) false = false := by
                dsimp only [v₁₀₁]
                rw [List.getD_append_right v₀ [true, false, true] false (n + 1) (by omega)]
                have hsub : n + 1 - v₀.length = 1 := by omega
                rw [hsub]; rfl
              have hv100_n1 : v₁₀₀.getD (n + 1) false = false := by
                dsimp only [v₁₀₀]
                rw [List.getD_append_right v₀ [true, false, false] false (n + 1) (by omega)]
                have hsub : n + 1 - v₀.length = 1 := by omega
                rw [hsub]; rfl
              have hres_101 : sigmaResFlat v₀₀₁ p = sigmaResFlat v₁₀₁ p := by
                unfold sigmaResFlat; dsimp only
                rw [show p / 4 = n + 1 from hr_eq, hv001_n1, hv101_n1]
              have hres_100 : sigmaResFlat v₀₀₁ p = sigmaResFlat v₁₀₀ p := by
                unfold sigmaResFlat; dsimp only
                rw [show p / 4 = n + 1 from hr_eq, hv001_n1, hv100_n1]
              have hres_lt : sigmaResFlat v₀₀₁ p < 4 * (n + 3) := by
                rw [← hD_len]; exact (hRes_props v₀₀₁ p).2.mp (hD_len ▸ hp_mem)
              rw [hSetLabel_getD (n + 3) loopList b4n a.2.1 _ hres_lt,
                hSetLabel_getD (n + 3) loopList b4n a.2.1 p hp_mem]
              have hlp_eq : loopList.contains (sigmaResFlat v₀₀₁ p) = loopList.contains p := by
                rw [hres_101]
                apply Bool.eq_iff_iff.mpr
                rw [List.contains_iff_mem, List.contains_iff_mem]
                exact (hRes101_loop p hp_mem).symm
              rw [hlp_eq, hres_100, (ha_all p hp_mem).2]
            · 
              have hv001_n2 : v₀₀₁.getD (n + 2) false = true := by
                dsimp only [v₀₀₁]
                rw [List.getD_append_right v₀ [false, false, true] false (n + 2) (by omega)]
                have hsub : n + 2 - v₀.length = 2 := by omega
                rw [hsub]; rfl
              have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
              rcases hj with hj0 | hj1 | hj2 | hj3
              · have hp_eq : p = 4 * n + 8 := by omega
                have hres_eq : sigmaResFlat v₀₀₁ (4 * n + 8) = 4 * n + 11 := by
                  unfold sigmaResFlat; dsimp only
                  have hdiv : (4 * n + 8) / 4 = n + 2 := by omega
                  have hmod : (4 * n + 8) % 4 = 0 := by omega
                  rw [hdiv, hmod, hv001_n2]
                  simp only [↓reduceIte]; omega
                rw [hp_eq, hres_eq,
                  hSetLabel_getD (n + 3) loopList b4n a.2.1 (4 * n + 11) (by omega),
                  hSetLabel_getD (n + 3) loopList b4n a.2.1 (4 * n + 8) (by omega),
                  if_pos (List.contains_iff_mem.mpr h4n11_loop),
                  if_pos (List.contains_iff_mem.mpr h4n8_loop)]
              · have hp_eq : p = 4 * n + 9 := by omega
                have hres_eq : sigmaResFlat v₀₀₁ (4 * n + 9) = 4 * n + 10 := by
                  unfold sigmaResFlat; dsimp only
                  have hdiv : (4 * n + 9) / 4 = n + 2 := by omega
                  have hmod : (4 * n + 9) % 4 = 1 := by omega
                  rw [hdiv, hmod, hv001_n2]
                  simp only [↓reduceIte]; omega
                rw [hp_eq, hres_eq,
                  hSetLabel_getD (n + 3) loopList b4n a.2.1 (4 * n + 10) (by omega),
                  hSetLabel_getD (n + 3) loopList b4n a.2.1 (4 * n + 9) (by omega),
                  hExt_not_loop (4 * n + 10) (by omega) h4n10_ext,
                  hExt_not_loop (4 * n + 9) (by omega) h4n9_ext]
                simp only [Bool.false_eq_true, ↓reduceIte, h4n_910]
              · have hp_eq : p = 4 * n + 10 := by omega
                have hres_eq : sigmaResFlat v₀₀₁ (4 * n + 10) = 4 * n + 9 := by
                  unfold sigmaResFlat; dsimp only
                  have hdiv : (4 * n + 10) / 4 = n + 2 := by omega
                  have hmod : (4 * n + 10) % 4 = 2 := by omega
                  rw [hdiv, hmod, hv001_n2]
                  simp only [↓reduceIte]; omega
                rw [hp_eq, hres_eq,
                  hSetLabel_getD (n + 3) loopList b4n a.2.1 (4 * n + 9) (by omega),
                  hSetLabel_getD (n + 3) loopList b4n a.2.1 (4 * n + 10) (by omega),
                  hExt_not_loop (4 * n + 9) (by omega) h4n9_ext,
                  hExt_not_loop (4 * n + 10) (by omega) h4n10_ext]
                simp only [Bool.false_eq_true, ↓reduceIte, h4n_910]
              · have hp_eq : p = 4 * n + 11 := by omega
                have hres_eq : sigmaResFlat v₀₀₁ (4 * n + 11) = 4 * n + 8 := by
                  unfold sigmaResFlat; dsimp only
                  have hdiv : (4 * n + 11) / 4 = n + 2 := by omega
                  have hmod : (4 * n + 11) % 4 = 3 := by omega
                  rw [hdiv, hmod, hv001_n2]
                  simp only [↓reduceIte]; omega
                rw [hp_eq, hres_eq,
                  hSetLabel_getD (n + 3) loopList b4n a.2.1 (4 * n + 8) (by omega),
                  hSetLabel_getD (n + 3) loopList b4n a.2.1 (4 * n + 11) (by omega),
                  if_pos (List.contains_iff_mem.mpr h4n8_loop),
                  if_pos (List.contains_iff_mem.mpr h4n11_loop)]

    have hb_a_mem : C₀.gens.contains b_a = true := by
      change (allValidLinkLeeGens M).contains b_a = true
      rw [List.contains_iff_mem, hC₀_mem_iff, hb_a_eq]
      exact ⟨hb_a_val, ha_fflen⟩

    have hb_a_isB : piv₁.isB b_a = true := by
      dsimp only [piv₁, r3Piv1]
      rw [hb_a_eq]
      dsimp only [v₀₀₁]
      rw [List.drop_left' hv₀]
      rfl

    let fp_m := setCircleLabelFlat (n + 3) loopList false a.2.1
    have hmate_eq : piv₁.mate b_a = (v₁₀₁, fp_m, a.2.2) := by
      dsimp only [piv₁, r3Piv1]
      rw [hb_a_eq]
      dsimp only
      have hv_set : v₀₀₁.set n true = v₁₀₁ := by
        dsimp only [v₀₀₁, v₁₀₁]
        rw [List.set_append_right n true (by omega)]
        have hsub : n - v₀.length = 0 := by omega
        rw [hsub]; rfl
      rw [hv_set, hSetLabel_congr (n + 3) _ loopList false fp_b hLoopC_1]
      dsimp only [fp_b, fp_m]
      rw [hSetLabel_idem]

    have hsgn_prod : piv₁.sgn b_a * (koszulSignInt a.1 (n + 2) : ℚ) = -1 := by
      dsimp only [piv₁, r3Piv1, koszulSignInt]
      have htake_b : b_a.1.take n = v₀ := by
        rw [hb_a_eq]; dsimp only [v₀₀₁]; exact List.take_left' hv₀
      have htake_a : a.1.take (n + 2) = v₀ ++ [true, false] := by
        have ha_assoc : a.1 = (v₀ ++ [true, false]) ++ [false] := by
          simp [ha_v, v₁₀₀, List.append_assoc]
        rw [ha_assoc]
        exact List.take_left' (by simp [hv₀])
      rw [htake_b, htake_a, List.filter_append]
      have hflt_len : (v₀.filter (fun b => b) ++ [true, false].filter (fun b => b)).length =
          (v₀.filter (fun b => b)).length + 1 := by simp
      rw [hflt_len]
      let cnt := (v₀.filter (fun b => b)).length
      have hpar : cnt % 2 = 0 ∨ cnt % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have h0' : (cnt + 1) % 2 = 1 := by omega
        dsimp only [cnt] at h0 h0'
        rw [h0, h0']; norm_num
      · have h1' : (cnt + 1) % 2 = 0 := by omega
        dsimp only [cnt] at h1 h1'
        rw [h1, h1']; norm_num

    have hdiff_on_D1 : ∀ d : LinkLeeGen, isPivotD C₀ piv₁ d = true →
        C₀.diff (deltaLeeGen a) d =
          if d = piv₁.mate b_a then (koszulSignInt a.1 (n + 2) : ℚ) else 0 := by
      intro d hd_D
      obtain ⟨hd₀, hd_drop, hd_4n1⟩ := (hStep1.1 d).mp hd_D
      rw [linkLeeDiff_deltaLeeGen a d ha₀ hd₀]
      by_cases hff_eq : a.2.2 = d.2.2
      · unfold linkLeeDiffCoeffInt
        have hff_beq : (a.2.2 == d.2.2) = true := beq_iff_eq.mpr hff_eq
        rw [if_pos hff_beq]
        unfold leeDiffCoeffInt
        rw [if_pos ha_val, hD_len]
        have hrange : List.range (n + 3) = List.range (n + 2) ++ [n + 2] := List.range_succ
        rw [hrange, List.map_append, List.sum_append]
        have hpre_zero : ((List.range (n + 2)).map
            (fun r => leeEdgeCoeffInt D (a.1, a.2.1) (d.1, d.2.1) r)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨r, hr_mem, rfl⟩
          rw [List.mem_range] at hr_mem
          apply leeEdgeCoeffInt_eq_zero_of_ne
          by_cases hrn : r < n
          · right
            intro heq
            have hdrop_eq : [true, false, true] = (a.1.set r true).drop n := by
              rw [← heq, hd_drop]
            rw [ha_v] at hdrop_eq
            dsimp only [v₁₀₀] at hdrop_eq
            rw [List.set_append_left r true (by omega),
              List.drop_left' (by rw [List.length_set, hv₀])] at hdrop_eq
            simp at hdrop_eq
          · have hr_cases : r = n ∨ r = n + 1 := by omega
            rcases hr_cases with hr_eq | hr_eq
            · left
              rw [hr_eq, ha_v]; dsimp only [v₁₀₀]
              rw [List.getD_append_right v₀ [true, false, false] false n (by omega)]
              simp [hv₀]
            · right
              intro heq
              have hdrop_eq : [true, false, true] = (a.1.set (n + 1) true).drop n := by
                rw [hr_eq] at heq
                rw [← heq, hd_drop]
              rw [ha_v] at hdrop_eq
              dsimp only [v₁₀₀] at hdrop_eq
              rw [List.set_append_right (n + 1) true (by omega), List.drop_left' hv₀] at hdrop_eq
              have hsub : n + 1 - v₀.length = 1 := by omega
              rw [hsub] at hdrop_eq
              simp at hdrop_eq
        rw [hpre_zero, zero_add]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have ha_n2 : a.1.getD (n + 2) false = false := by
          rw [ha_v]; dsimp only [v₁₀₀]
          rw [List.getD_append_right v₀ [true, false, false] false (n + 2) (by omega)]
          have hsub : n + 2 - v₀.length = 2 := by omega
          rw [hsub]; rfl
        have ha_set_n2 : a.1.set (n + 2) true = v₁₀₁ := by
          rw [ha_v]; dsimp only [v₁₀₀, v₁₀₁]
          rw [List.set_append_right (n + 2) true (by omega)]
          have hsub : n + 2 - v₀.length = 2 := by omega
          rw [hsub]; rfl
        have hp0 : 4 * (n + 2) = 4 * n + 8 := by omega
        have hp1 : 4 * (n + 2) + 1 = 4 * n + 9 := by omega
        have hp2 : 4 * (n + 2) + 2 = 4 * n + 10 := by omega
        let c1 := circleOfFlat D v₁₀₁ (4 * n + 8)
        let c2 := circleOfFlat D v₁₀₁ (4 * n + 9)
        have hc1_4n1 : c1.contains (4 * n + 1) = true := by
          dsimp only [c1]; rw [hLoopC_8]; exact List.contains_iff_mem.mpr h4n1_loop
        have hc1_true_ne : ∀ f_in : List Bool,
            ((d.1, d.2.1) == (v₁₀₁, setCircleLabelFlat (n + 3) c1 true f_in)) = false := by
          intro f_in
          apply beq_eq_false_iff_ne.mpr
          intro heq
          have hfd : d.2.1 = setCircleLabelFlat (n + 3) c1 true f_in := congrArg Prod.snd heq
          have hget := congrArg (fun l => l.getD (4 * n + 1) false) hfd
          rw [hd_4n1, hSetLabel_getD (n + 3) c1 true f_in (4 * n + 1) (by omega), hc1_4n1] at hget
          cases hget
        have hc2_noop : setCircleLabelFlat (n + 3) c2 (a.2.1.getD (4 * n + 8) false) a.2.1 =
            a.2.1 := by
          apply List.ext_getElem (by rw [hSetLabel_len, ha_flen])
          intro q hq1 hq2
          have hq : q < 4 * (n + 3) := by rw [hSetLabel_len] at hq1; exact hq1
          rw [← List.getD_eq_getElem _ false hq1, ← List.getD_eq_getElem _ false hq2,
            hSetLabel_getD (n + 3) c2 _ a.2.1 q hq]
          cases hc2q : c2.contains q
          · rfl
          · have hsc9 : sameCircleFlat D v₁₀₁ (4 * n + 9) q = true := hc2q
            have hsc8 : sameCircleFlat D v₁₀₀ (4 * n + 8) q = true :=
              (hCircle100_8 q).mpr (Or.inr hsc9)
            exact hCircConst v₁₀₀ a.2.1 ha_val100 (4 * n + 8) q
              (by rw [hD_len]; omega) (by rw [hD_len]; exact hq) hsc8
        have hc1_fp_m : setCircleLabelFlat (n + 3) c1 false a.2.1 = fp_m :=
          hSetLabel_congr (n + 3) c1 loopList false a.2.1 hLoopC_8
        have hmatch_iff : (((d.1, d.2.1) == (v₁₀₁, fp_m)) = true) ↔ d = piv₁.mate b_a := by
          rw [beq_iff_eq, hmate_eq]
          constructor
          · intro hpair
            rcases d with ⟨dv, dfp, dff⟩
            dsimp only at hpair hff_eq
            injection hpair with hdv hdfp
            subst hdv hdfp
            rw [hff_eq]
          · intro hd_eq
            rw [hd_eq]
        have hedge_eval : leeEdgeCoeffInt D (a.1, a.2.1) (d.1, d.2.1) (n + 2) =
            if d = piv₁.mate b_a then koszulSignInt a.1 (n + 2) else 0 := by
          unfold leeEdgeCoeffInt
          dsimp only
          rw [hD_len, ha_n2, if_neg Bool.false_ne_true, ha_set_n2]
          have hnot_same : (!sameCircleFlat D a.1 (4 * (n + 2)) (4 * (n + 2) + 2)) = false := by
            rw [ha_v, hp2, hp0, hSplit100]; rfl
          rw [hnot_same, if_neg Bool.false_ne_true, hp1, hp0]
          change (if a.2.1.getD (4 * n + 8) false then
              (if (d.1, d.2.1) == (v₁₀₁, setCircleLabelFlat (n + 3) c1 true
                  (setCircleLabelFlat (n + 3) c2 false a.2.1)) then koszulSignInt a.1 (n + 2) else 0) +
              (if (d.1, d.2.1) == (v₁₀₁, setCircleLabelFlat (n + 3) c1 false
                  (setCircleLabelFlat (n + 3) c2 true a.2.1)) then koszulSignInt a.1 (n + 2) else 0)
            else
              (if (d.1, d.2.1) == (v₁₀₁, setCircleLabelFlat (n + 3) c1 false
                  (setCircleLabelFlat (n + 3) c2 false a.2.1)) then koszulSignInt a.1 (n + 2) else 0) +
              (if (d.1, d.2.1) == (v₁₀₁, setCircleLabelFlat (n + 3) c1 true
                  (setCircleLabelFlat (n + 3) c2 true a.2.1)) then koszulSignInt a.1 (n + 2) else 0)) = _
          cases hb8 : a.2.1.getD (4 * n + 8) false
          · rw [if_neg Bool.false_ne_true]
            have hc2_f : setCircleLabelFlat (n + 3) c2 false a.2.1 = a.2.1 := by
              rw [← hb8]; exact hc2_noop
            rw [hc2_f, hc1_fp_m, hc1_true_ne, if_neg Bool.false_ne_true, add_zero]
            by_cases hdm : d = piv₁.mate b_a
            · rw [if_pos (hmatch_iff.mpr hdm), if_pos hdm]
            · have hne_b : ¬ (((d.1, d.2.1) == (v₁₀₁, fp_m)) = true) :=
                fun h => hdm (hmatch_iff.mp h)
              rw [if_neg hne_b, if_neg hdm]
          · rw [if_pos rfl]
            have hc2_t : setCircleLabelFlat (n + 3) c2 true a.2.1 = a.2.1 := by
              rw [← hb8]; exact hc2_noop
            rw [hc1_true_ne, if_neg Bool.false_ne_true, zero_add, hc2_t, hc1_fp_m]
            by_cases hdm : d = piv₁.mate b_a
            · rw [if_pos (hmatch_iff.mpr hdm), if_pos hdm]
            · have hne_b : ¬ (((d.1, d.2.1) == (v₁₀₁, fp_m)) = true) :=
                fun h => hdm (hmatch_iff.mp h)
              rw [if_neg hne_b, if_neg hdm]
        rw [hedge_eval]
        split_ifs <;> simp
      · unfold linkLeeDiffCoeffInt
        have hff_beq : (a.2.2 == d.2.2) = false := beq_eq_false_iff_ne.mpr hff_eq
        rw [hff_beq]
        have hd_ne : d ≠ piv₁.mate b_a := by
          intro heq
          apply hff_eq
          rw [heq, hmate_eq]
        rw [if_neg hd_ne]
        simp

    have hH_eval : gaussH C₀ piv₁ (C₀.diff (deltaLeeGen a)) = -deltaLeeGen b_a := by
      funext b
      unfold gaussH
      simp only [Pi.neg_apply]
      cases hc : (C₀.gens.contains b && piv₁.isB b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hb_ne : b ≠ b_a := by
          intro heq
          subst heq
          rw [hb_a_mem, hb_a_isB] at hc
          cases hc
        simp [deltaLeeGen, hb_ne]
      · simp only [↓reduceIte]
        simp only [Bool.and_eq_true] at hc
        rcases hc with ⟨hb₀, hb_B⟩
        let d := piv₁.mate b
        have hd_D : isPivotD C₀ piv₁ d = true := by
          unfold isPivotD
          rw [List.any_eq_true]
          exact ⟨b, List.contains_iff_mem.mp hb₀, by simp [hb_B, d]⟩
        have hd₀ : C₀.gens.contains d = true := (hPiv1.1 b hb₀ hb_B).1
        change piv₁.sgn b * inGenList C₀.gens (C₀.diff (deltaLeeGen a)) d = _
        unfold inGenList
        rw [if_pos hd₀, hdiff_on_D1 d hd_D]
        by_cases hbb : b = b_a
        · subst hbb
          have hdd : d = piv₁.mate b_a := rfl
          rw [if_pos hdd, hsgn_prod]
          simp [deltaLeeGen]
        · have hdd_ne : d ≠ piv₁.mate b_a := by
            intro heq
            exact hbb (hPiv1.2.1 b b_a hb₀ hb_a_mem hb_B hb_a_isB heq)
          rw [if_neg hdd_ne, mul_zero]
          simp [deltaLeeGen, hbb]

    refine ⟨hb_a_mem, ?_⟩
    unfold gaussF
    change inGenList C₁.gens (deltaLeeGen a) -
      gaussH C₀ piv₁ (C₀.diff (inGenList C₁.gens (deltaLeeGen a))) = _
    rw [inGenList_deltaLeeGen C₁.gens a ha₁, hH_eval]
    funext g
    simp [Pi.sub_apply, Pi.add_apply, b_a]

  
  refine ⟨hC2Gens, ?_⟩
  intro a ha
  by_cases ht_bool : (a.1.drop n == [true, false, false]) = true
  · have ht : a.1.drop n = [true, false, false] := beq_iff_eq.mp ht_bool
    obtain ⟨hb_a_mem, hF1_a⟩ := s67_tail100 a ha ht
    refine ⟨fun _ => hb_a_mem, ?_⟩
    rw [if_pos ht_bool, s4_red a ha, hF1_a]
    change inGenList C₂.gens (C₀.diff (deltaLeeGen a + deltaLeeGen (r3Comp001 M n a))) = _
    rw [lin_add C₀.diff hValC₀.2.1]
    rfl
  · have ht_ne : a.1.drop n ≠ [true, false, false] := fun h => ht_bool (beq_iff_eq.mpr h)
    refine ⟨fun h => absurd h ht_bool, ?_⟩
    rw [if_neg ht_bool, s4_red a ha, s5_gaussF a ha ht_ne]


theorem r3_two_step_pivots_valid (n : ℕ) (L_lhs L_rhs : CheckerboardLink)
    (hLhs : IsValidCheckerboardLink L_lhs)
    (hRhs : IsValidCheckerboardLink L_rhs)
    (hSpec : R3DiagramPairingSpec n L_lhs L_rhs)
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv) :
    (ValidBlockPivot (linkComplexOf L_lhs) (r3Piv1 L_lhs n) ∧
     PivotPreservesExtColor L_lhs (linkComplexOf L_lhs) (r3ExtPortsL n) (r3Piv1 L_lhs n) ∧
     ValidBlockPivot (r3Red1Complex L_lhs n) (r3Piv2 L_lhs n) ∧
     PivotPreservesExtColor L_lhs (r3Red1Complex L_lhs n) (r3ExtPortsL n) (r3Piv2 L_lhs n) ∧
     R3Red2Char L_lhs n) ∧
    (ValidBlockPivot (linkComplexOf L_rhs) (r3Piv1 L_rhs n) ∧
     PivotPreservesExtColor L_rhs (linkComplexOf L_rhs) (r3ExtPortsR n) (r3Piv1 L_rhs n) ∧
     ValidBlockPivot (r3Red1Complex L_rhs n) (r3Piv2 L_rhs n) ∧
     PivotPreservesExtColor L_rhs (r3Red1Complex L_rhs n) (r3ExtPortsR n) (r3Piv2 L_rhs n) ∧
     R3Red2Char L_rhs n) :=
by
  have hCombL : LinkDiagramCombinatorics L_lhs := valid_link_lee_gens_and_circles L_lhs hLhs
  have hCombR : LinkDiagramCombinatorics L_rhs := valid_link_lee_gens_and_circles L_rhs hRhs
  obtain ⟨hCircL, hCircR⟩ :=
    r3_tangle_four_tail_circle_spec n L_lhs L_rhs hLhs hRhs hCombL hCombR hSpec
  have hValL0 : IsValidFilteredComplex (linkComplexOf L_lhs) := (hLeeValid L_lhs hLhs).1
  obtain ⟨hPivL1, hColL1, hStep1L⟩ :=
    r3_step1_pivot_and_ext_color n L_lhs (r3ExtPortsL n) (r3LoopListL n) (4 * n + 6)
      hLhs hCombL hCircL hValL0
  have hGSL1 : GaussStepProps L_lhs (linkComplexOf L_lhs) (r3Piv1 L_lhs n) :=
    hGauss L_lhs (linkComplexOf L_lhs) (r3Piv1 L_lhs n) hValL0 hPivL1
  obtain ⟨hB2FL, hPivL2, hColL2, hC2GensL⟩ :=
    r3_step2_pivot_and_ext_color n L_lhs (r3ExtPortsL n) (r3LoopListL n) (4 * n + 6)
      hLhs hCombL hCircL hStep1L hValL0 hPivL1 hGSL1
  have hGSL2 : GaussStepProps L_lhs (r3Red1Complex L_lhs n) (r3Piv2 L_lhs n) :=
    hGauss L_lhs (r3Red1Complex L_lhs n) (r3Piv2 L_lhs n) hGSL1.1 hPivL2
  have hCharL : R3Red2Char L_lhs n :=
    r3_twice_reduced_diff_char n L_lhs (r3ExtPortsL n) (r3LoopListL n) (4 * n + 6)
      hLhs hCombL hCircL hStep1L hPivL1 hB2FL hC2GensL hValL0 hGSL1 hGSL2
  have hValR0 : IsValidFilteredComplex (linkComplexOf L_rhs) := (hLeeValid L_rhs hRhs).1
  obtain ⟨hPivR1, hColR1, hStep1R⟩ :=
    r3_step1_pivot_and_ext_color n L_rhs (r3ExtPortsR n) (r3LoopListR n) (4 * n + 4)
      hRhs hCombR hCircR hValR0
  have hGSR1 : GaussStepProps L_rhs (linkComplexOf L_rhs) (r3Piv1 L_rhs n) :=
    hGauss L_rhs (linkComplexOf L_rhs) (r3Piv1 L_rhs n) hValR0 hPivR1
  obtain ⟨hB2FR, hPivR2, hColR2, hC2GensR⟩ :=
    r3_step2_pivot_and_ext_color n L_rhs (r3ExtPortsR n) (r3LoopListR n) (4 * n + 4)
      hRhs hCombR hCircR hStep1R hValR0 hPivR1 hGSR1
  have hGSR2 : GaussStepProps L_rhs (r3Red1Complex L_rhs n) (r3Piv2 L_rhs n) :=
    hGauss L_rhs (r3Red1Complex L_rhs n) (r3Piv2 L_rhs n) hGSR1.1 hPivR2
  have hCharR : R3Red2Char L_rhs n :=
    r3_twice_reduced_diff_char n L_rhs (r3ExtPortsR n) (r3LoopListR n) (4 * n + 4)
      hRhs hCombR hCircR hStep1R hPivR1 hB2FR hC2GensR hValR0 hGSR1 hGSR2
  exact ⟨⟨hPivL1, hColL1, hPivL2, hColL2, hCharL⟩, ⟨hPivR1, hColR1, hPivR2, hColR2, hCharR⟩⟩

