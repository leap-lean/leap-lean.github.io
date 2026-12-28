import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part03
import Submission.RasmussenObstruction.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem free_circle_and_surf_comp_perm_movies : ∀ (L : CheckerboardLink) (π_free : Equiv.Perm (Fin L.numFree)) (τ : ℕ → ℕ),
      IsValidCheckerboardLink L →
      τ 0 = 0 →
      Set.BijOn τ (Set.Icc 1 L.numSecondComps) (Set.Icc 1 L.numSecondComps) →
      ValidSymmZeroMovie L (permuteFreeAndSurfLink L π_free τ) :=
by
  intro L π_free τ hL hτ0 hτBij

  have movie_trans : ∀ {M₁ M₂ M₃ : CheckerboardLink} {d₁ d₂ : ℤ},
      CheckerboardMovie M₁ M₂ d₁ → CheckerboardMovie M₂ M₃ d₂ →
      CheckerboardMovie M₁ M₃ (d₁ + d₂) := by
    intro M₁ M₂ M₃ d₁ d₂ h₁ h₂
    induction h₁ with
    | refl M _ => simpa only [zero_add] using h₂
    | step M_a M_b M_c da db hMa hMb hStep _ ih =>
        simpa only [add_assoc] using
          CheckerboardMovie.step M_a M_b M₃ da (db + d₂) hMa hMb hStep (ih h₂)

  have movie_trans_zero : ∀ {M₁ M₂ M₃ : CheckerboardLink},
      CheckerboardMovie M₁ M₂ 0 → CheckerboardMovie M₂ M₃ 0 →
      CheckerboardMovie M₁ M₃ 0 := by
    intro M₁ M₂ M₃ h₁ h₂
    simpa using movie_trans h₁ h₂

  have vszm_refl : ∀ {M : CheckerboardLink}, IsValidCheckerboardLink M → ValidSymmZeroMovie M M :=
    fun hM => ⟨hM, hM, CheckerboardMovie.refl _ hM, CheckerboardMovie.refl _ hM⟩

  have vszm_trans : ∀ {M₁ M₂ M₃ : CheckerboardLink},
      ValidSymmZeroMovie M₁ M₂ → ValidSymmZeroMovie M₂ M₃ → ValidSymmZeroMovie M₁ M₃ :=
    fun h₁ h₂ => ⟨h₁.1, h₂.2.1,
      movie_trans_zero h₁.2.2.1 h₂.2.2.1,
      movie_trans_zero h₂.2.2.2 h₁.2.2.2⟩

  have vszm_step_symm : ∀ {M₁ M₂ : CheckerboardLink},
      IsValidCheckerboardLink M₁ →
      IsValidCheckerboardLink M₂ →
      ElementaryMovieStep M₁ M₂ 0 →
      ElementaryMovieStep M₂ M₁ 0 →
      ValidSymmZeroMovie M₁ M₂ := by
    intro M₁ M₂ h₁ h₂ hFwd hBwd
    refine ⟨h₁, h₂, ?_, ?_⟩
    · simpa using CheckerboardMovie.step M₁ M₂ M₂ 0 0 h₁ h₂ hFwd (CheckerboardMovie.refl M₂ h₂)
    · simpa using CheckerboardMovie.step M₂ M₁ M₁ 0 0 h₂ h₁ hBwd (CheckerboardMovie.refl M₁ h₁)

  have swapListAdj_length : ∀ {α : Type} (xs : List α) (u : ℕ),
      (swapListAdj xs u).length = xs.length := by
    intro α xs u
    unfold swapListAdj
    split_ifs <;> simp [List.length_set]

  have swapListAdj_eq_set : ∀ {α : Type} (xs : List α) (u : ℕ) (hu : u + 1 < xs.length),
      swapListAdj xs u = (xs.set u (xs[u + 1]'hu)).set (u + 1) (xs[u]'(by omega)) := by
    intro α xs u hu
    unfold swapListAdj
    rw [dif_pos hu]

  have swapListAdj_getElem : ∀ {α : Type} (xs : List α) (u : ℕ) (hu : u + 1 < xs.length)
      (k : ℕ) (hk : k < xs.length) (hk_sw : k < (swapListAdj xs u).length),
      (swapListAdj xs u)[k]'hk_sw =
        if k = u then xs[u + 1]'hu
        else if k = u + 1 then xs[u]'(by omega)
        else xs[k]'hk := by
    intro α xs u hu k hk
    rw [swapListAdj_eq_set xs u hu]
    intro hk_sw
    by_cases hku : k = u
    · subst hku
      simp [List.getElem_set]
    · by_cases hku1 : k = u + 1
      · subst hku1
        simp [List.getElem_set]
      · have hne1 : u + 1 ≠ k := fun h => hku1 h.symm
        have hne0 : u ≠ k := fun h => hku h.symm
        simp [List.getElem_set, hku, hku1, hne1, hne0]

  have swapListAdj_invol : ∀ {α : Type} (xs : List α) (u : ℕ),
      u + 1 < xs.length → swapListAdj (swapListAdj xs u) u = xs := by
    intro α xs u hu
    have hu' : u + 1 < (swapListAdj xs u).length := by rw [swapListAdj_length]; exact hu
    apply List.ext_getElem
    · simp [swapListAdj_length]
    · intro k hk₁ hk₂
      have hk_sw : k < (swapListAdj xs u).length := by rw [swapListAdj_length]; exact hk₂
      rw [swapListAdj_getElem (swapListAdj xs u) u hu' k hk_sw hk₁]
      by_cases hku : k = u
      · subst k
        simp only [↓reduceIte]
        rw [swapListAdj_getElem xs u hu (u + 1) hu hu']
        have hne : u + 1 ≠ u := by omega
        simp [hne]
      · by_cases hku1 : k = u + 1
        · subst k
          simp only [hku, ↓reduceIte]
          rw [swapListAdj_getElem xs u hu u (by omega) (by omega)]
          simp
        · simp only [hku, hku1, ↓reduceIte]
          rw [swapListAdj_getElem xs u hu k hk₂ hk_sw]
          simp [hku, hku1]

  have mem_swapListAdj_imp : ∀ {α : Type} (xs : List α) (u : ℕ),
      u + 1 < xs.length → ∀ a : α, a ∈ swapListAdj xs u → a ∈ xs := by
    intro α xs u hu a ha
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨k, hk, rfl⟩
    have hk' : k < xs.length := by rw [swapListAdj_length] at hk; exact hk
    rw [swapListAdj_getElem xs u hu k hk' hk]
    split_ifs <;> exact List.getElem_mem _

  have mem_swapListAdj : ∀ {α : Type} (xs : List α) (u : ℕ),
      u + 1 < xs.length → ∀ a : α, a ∈ swapListAdj xs u ↔ a ∈ xs := by
    intro α xs u hu a
    constructor
    · exact mem_swapListAdj_imp xs u hu a
    · intro ha
      have hu' : u + 1 < (swapListAdj xs u).length := by rw [swapListAdj_length]; exact hu
      have ha' : a ∈ swapListAdj (swapListAdj xs u) u := by rwa [swapListAdj_invol xs u hu]
      exact mem_swapListAdj_imp (swapListAdj xs u) u hu' a ha'

  have swapListAdj_eq_ofFn : ∀ {α : Type} (N : ℕ) (xs : List α) (h_len : xs.length = N)
      (u : ℕ) (hu : u + 1 < N) (d : α),
      swapListAdj xs u =
        List.ofFn (fun k : Fin N =>
          xs.getD (Equiv.swap (⟨u, by omega⟩ : Fin N) ⟨u + 1, hu⟩ k).val d) := by
    intro α N xs h_len u hu d
    have hu_xs : u + 1 < xs.length := by omega
    apply List.ext_getElem
    · simp [swapListAdj_length, h_len]
    · intro k hk₁ hk₂
      have hk_N : k < N := by simpa using hk₂
      have hk_xs : k < xs.length := by omega
      rw [swapListAdj_getElem xs u hu_xs k hk_xs hk₁, List.getElem_ofFn]
      by_cases hku : k = u
      · subst hku
        simp only [↓reduceIte]
        have h_eq : (Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hu⟩ ⟨k, hk_N⟩).val = k + 1 :=
          congrArg Fin.val (Equiv.swap_apply_left _ _)
        rw [h_eq, List.getD_eq_getElem xs d hu_xs]
      · by_cases hku1 : k = u + 1
        · subst hku1
          simp only [hku, ↓reduceIte]
          have h_eq : (Equiv.swap (⟨u, by omega⟩ : Fin N) ⟨u + 1, hu⟩ ⟨u + 1, hk_N⟩).val = u :=
            congrArg Fin.val (Equiv.swap_apply_right _ _)
          rw [h_eq, List.getD_eq_getElem xs d (by omega)]
        · simp only [hku, hku1, ↓reduceIte]
          have hne1 : (⟨k, hk_N⟩ : Fin N) ≠ ⟨u, by omega⟩ := fun h => hku (congrArg Fin.val h)
          have hne2 : (⟨k, hk_N⟩ : Fin N) ≠ ⟨u + 1, hu⟩ := fun h => hku1 (congrArg Fin.val h)
          have h_eq : (Equiv.swap (⟨u, by omega⟩ : Fin N) ⟨u + 1, hu⟩ ⟨k, hk_N⟩).val = k :=
            congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hne1 hne2)
          rw [h_eq, List.getD_eq_getElem xs d hk_xs]

  have vszm_swapFreeCircles : ∀ (M : CheckerboardLink) (u : ℕ),
      IsValidCheckerboardLink M →
      u + 1 < M.numFree →
      ValidSymmZeroMovie M
        { M with
          freeRightColor := swapListAdj M.freeRightColor u
          freeSurfComp := swapListAdj M.freeSurfComp u } := by
    intro M u hM hu
    have ⟨hDiag, hCC_len, hFRC_len, hPSC_len, hFSC_len,
      hCC_alt, hCC_arc, hPSC_arc, hPSC_opp, hUB_p, hUB_f, hSurj⟩ := hM
    let M' : CheckerboardLink :=
      { M with
        freeRightColor := swapListAdj M.freeRightColor u
        freeSurfComp := swapListAdj M.freeSurfComp u }
    have hu_frc : u + 1 < M.freeRightColor.length := by omega
    have hu_fsc : u + 1 < M.freeSurfComp.length := by omega
    have hM' : IsValidCheckerboardLink M' := by
      refine ⟨hDiag, hCC_len, ?_, hPSC_len, ?_,
        hCC_alt, hCC_arc, hPSC_arc, hPSC_opp, hUB_p, ?_, ?_⟩
      · dsimp [M']; rw [swapListAdj_length]; exact hFRC_len
      · dsimp [M']; rw [swapListAdj_length]; exact hFSC_len
      · intro α hα
        dsimp [M'] at hα
        rw [mem_swapListAdj M.freeSurfComp u hu_fsc] at hα
        exact hUB_f α hα
      · intro α hα
        dsimp [M']
        rw [List.mem_append, mem_swapListAdj M.freeSurfComp u hu_fsc, ← List.mem_append]
        exact hSurj α hα
    have hFwd : ElementaryMovieStep M M' 0 :=
      ElementaryMovieStep.swapFreeCircles M u hu
    have hRev_eq :
        { M' with
          freeRightColor := swapListAdj M'.freeRightColor u
          freeSurfComp := swapListAdj M'.freeSurfComp u } = M := by
      dsimp only [M']
      rw [swapListAdj_invol M.freeRightColor u hu_frc,
          swapListAdj_invol M.freeSurfComp u hu_fsc]
    have hBwd : ElementaryMovieStep M' M 0 := by
      rw [← hRev_eq]
      exact ElementaryMovieStep.swapFreeCircles M' u hu
    exact vszm_step_symm hM hM' hFwd hBwd

  let N := L.numFree
  let permFreeN (M : CheckerboardLink) (π : Equiv.Perm (Fin N)) : CheckerboardLink :=
    { M with
      freeRightColor := List.ofFn (fun u : Fin N => M.freeRightColor.getD (π u).val false)
      freeSurfComp := List.ofFn (fun u : Fin N => M.freeSurfComp.getD (π u).val 0) }

  have permFreeN_one : ∀ (M : CheckerboardLink),
      M.numFree = N → IsValidCheckerboardLink M → permFreeN M 1 = M := by
    intro M hNF hM
    obtain ⟨_, _, hFRC_len, _, hFSC_len, _⟩ := hM
    have h1 : List.ofFn (fun u : Fin N => M.freeRightColor.getD ((1 : Equiv.Perm (Fin N)) u).val false) =
        M.freeRightColor := by
      apply List.ext_getElem (by simp [hFRC_len, hNF])
      intro k _ hk₂
      simp only [List.getElem_ofFn, Equiv.Perm.one_apply]
      exact List.getD_eq_getElem M.freeRightColor false hk₂
    have h2 : List.ofFn (fun u : Fin N => M.freeSurfComp.getD ((1 : Equiv.Perm (Fin N)) u).val 0) =
        M.freeSurfComp := by
      apply List.ext_getElem (by simp [hFSC_len, hNF])
      intro k _ hk₂
      simp only [List.getElem_ofFn, Equiv.Perm.one_apply]
      exact List.getD_eq_getElem M.freeSurfComp 0 hk₂
    dsimp only [permFreeN]
    rw [h1, h2]

  have permFreeN_comp : ∀ (M : CheckerboardLink) (g f : Equiv.Perm (Fin N)),
      permFreeN (permFreeN M g) f = permFreeN M (g * f) := by
    intro M g f
    have h_fn : ∀ {α : Type} (xs : List α) (d : α),
        List.ofFn (fun u : Fin N =>
          (List.ofFn (fun k : Fin N => xs.getD (g k).val d)).getD (f u).val d) =
        List.ofFn (fun u : Fin N => xs.getD ((g * f) u).val d) := by
      intro α xs d
      apply List.ext_getElem (by simp)
      intro u hu₁ _
      simp only [List.getElem_ofFn, Equiv.Perm.mul_apply]
      let fu := f ⟨u, by simpa using hu₁⟩
      have hfu : fu.val < (List.ofFn (fun k : Fin N => xs.getD (g k).val d)).length := by
        simp [fu.isLt]
      rw [List.getD_eq_getElem _ d hfu, List.getElem_ofFn]
    dsimp only [permFreeN]
    rw [h_fn M.freeRightColor false, h_fn M.freeSurfComp 0]

  have vszm_permFreeN_adj : ∀ (a : ℕ) (ha : a + 1 < N) (M : CheckerboardLink),
      M.numFree = N → IsValidCheckerboardLink M →
      ValidSymmZeroMovie M (permFreeN M (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩)) := by
    intro a ha M hNF hM
    have ⟨_, _, hFRC_len, _, hFSC_len, _⟩ := hM
    have h_eq : permFreeN M (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) =
        { M with
          freeRightColor := swapListAdj M.freeRightColor a
          freeSurfComp := swapListAdj M.freeSurfComp a } := by
      dsimp only [permFreeN]
      rw [← swapListAdj_eq_ofFn N M.freeRightColor (hFRC_len.trans hNF) a ha false,
          ← swapListAdj_eq_ofFn N M.freeSurfComp (hFSC_len.trans hNF) a ha 0]
    rw [h_eq]
    exact vszm_swapFreeCircles M a hM (by omega)

  have vszm_permFreeN_dist : ∀ (d a : ℕ) (ha : a + d + 1 < N) (M : CheckerboardLink),
      M.numFree = N → IsValidCheckerboardLink M →
      ValidSymmZeroMovie M (permFreeN M (Equiv.swap ⟨a, by omega⟩ ⟨a + d + 1, ha⟩)) := by
    intro d
    induction d with
    | zero =>
        intro a ha M hNF hM
        exact vszm_permFreeN_adj a ha M hNF hM
    | succ d ih =>
        intro a ha M hNF hM
        let x : Fin N := ⟨a, by omega⟩
        let y : Fin N := ⟨a + d + 1, by omega⟩
        let z : Fin N := ⟨a + (d + 1) + 1, ha⟩
        have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; dsimp [x, y] at this; omega
        have hxz : x ≠ z := by intro h; have := congrArg Fin.val h; dsimp [x, z] at this; omega
        have h_conj : Equiv.swap x z = Equiv.swap y z * Equiv.swap x y * Equiv.swap y z := by
          rw [Equiv.swap_mul_swap_mul_swap hxy hxz, Equiv.swap_comm]
        have hyz_adj : ∀ (M₀ : CheckerboardLink), M₀.numFree = N → IsValidCheckerboardLink M₀ →
            ValidSymmZeroMovie M₀ (permFreeN M₀ (Equiv.swap y z)) := by
          intro M₀ hNF₀ hM₀
          have h_z_eq : z = ⟨(a + d + 1) + 1, by omega⟩ := Fin.ext (by dsimp [z]; omega)
          rw [h_z_eq]
          exact vszm_permFreeN_adj (a + d + 1) (by omega) M₀ hNF₀ hM₀
        have h₁ := hyz_adj M hNF hM
        let M₁ := permFreeN M (Equiv.swap y z)
        have h₂ := ih a (by omega) M₁ hNF h₁.2.1
        let M₂ := permFreeN M₁ (Equiv.swap x y)
        have h₃ := hyz_adj M₂ hNF h₂.2.1
        have h_end_eq :
            permFreeN M₂ (Equiv.swap y z) = permFreeN M (Equiv.swap x z) := by
          dsimp only [M₂, M₁]
          simp only [permFreeN_comp, ← mul_assoc, ← h_conj]
        rw [h_end_eq] at h₃
        exact vszm_trans (vszm_trans h₁ h₂) h₃

  have vszm_permFreeN_swap : ∀ (M : CheckerboardLink),
      M.numFree = N → IsValidCheckerboardLink M →
      ∀ (x y : Fin N), x ≠ y → ValidSymmZeroMovie M (permFreeN M (Equiv.swap x y)) := by
    intro M hNF hM x y hxy
    have hne_val : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · let d := y.val - x.val - 1
      have hd : x.val + d + 1 < N := by omega
      have h_eq_x : (⟨x.val, by omega⟩ : Fin N) = x := Fin.ext rfl
      have h_eq_y : (⟨x.val + d + 1, hd⟩ : Fin N) = y := Fin.ext (by dsimp [d]; omega)
      have h_mov := vszm_permFreeN_dist d x.val hd M hNF hM
      rwa [h_eq_x, h_eq_y] at h_mov
    · rw [Equiv.swap_comm]
      let d := x.val - y.val - 1
      have hd : y.val + d + 1 < N := by omega
      have h_eq_y : (⟨y.val, by omega⟩ : Fin N) = y := Fin.ext rfl
      have h_eq_x : (⟨y.val + d + 1, hd⟩ : Fin N) = x := Fin.ext (by dsimp [d]; omega)
      have h_mov := vszm_permFreeN_dist d y.val hd M hNF hM
      rwa [h_eq_y, h_eq_x] at h_mov

  let L_f := permFreeN L π_free
  have hMovF : ValidSymmZeroMovie L L_f := by
    refine Equiv.Perm.swap_induction_on'
      (motive := fun π => ValidSymmZeroMovie L (permFreeN L π)) π_free ?_ ?_
    · rw [permFreeN_one L rfl hL]
      exact vszm_refl hL
    · intro f x y hxy ih
      have h_step := vszm_permFreeN_swap (permFreeN L f) rfl ih.2.1 x y hxy
      rw [permFreeN_comp] at h_step
      exact vszm_trans ih h_step

  let q := L.numSecondComps
  let mapSurf (M : CheckerboardLink) (f : ℕ → ℕ) : CheckerboardLink :=
    { M with
      portSurfComp := M.portSurfComp.map f
      freeSurfComp := M.freeSurfComp.map f }

  have mapSurf_id : ∀ (M : CheckerboardLink), mapSurf M id = M := by
    intro M
    dsimp only [mapSurf]
    rw [List.map_id, List.map_id]

  have mapSurf_comp : ∀ (M : CheckerboardLink) (f₁ f₂ : ℕ → ℕ),
      mapSurf (mapSurf M f₁) f₂ = mapSurf M (f₂ ∘ f₁) := by
    intro M f₁ f₂
    dsimp only [mapSurf]
    rw [List.map_map, List.map_map]

  have sw_invol : ∀ (α : ℕ), 1 ≤ α → ∀ (β : ℕ),
      swapSecondCompIdx α (swapSecondCompIdx α β) = β := by
    intro α _ β
    unfold swapSecondCompIdx
    by_cases h1 : β = α
    · subst h1; simp
    · by_cases h2 : β = α + 1
      · subst h2
        have hne : α + 1 ≠ α := by omega
        simp [hne]
      · simp [h1, h2]

  have sw_zero : ∀ (α : ℕ), 1 ≤ α → swapSecondCompIdx α 0 = 0 := by
    intro α hα1
    unfold swapSecondCompIdx
    have h1 : (0 == α) = false := by simp; omega
    have h2 : (0 == α + 1) = false := by simp
    rw [h1, h2]
    rfl

  have sw_le_iff : ∀ (α m : ℕ), α + 1 ≤ m → ∀ (β : ℕ),
      swapSecondCompIdx α β ≤ m ↔ β ≤ m := by
    intro α m hα2 β
    unfold swapSecondCompIdx
    by_cases h1 : β = α
    · subst h1; simp; omega
    · by_cases h2 : β = α + 1
      · subst h2
        have hne : α + 1 ≠ α := by omega
        simp [hne]; omega
      · simp [h1, h2]

  have getD_map_sw : ∀ (α : ℕ), 1 ≤ α → ∀ (xs : List ℕ) (p : ℕ),
      (xs.map (swapSecondCompIdx α)).getD p 0 = swapSecondCompIdx α (xs.getD p 0) := by
    intro α hα1 xs p
    conv_lhs => rw [← sw_zero α hα1]
    exact List.getD_map xs 0 (swapSecondCompIdx α)

  have map_sw_invol : ∀ (α : ℕ), 1 ≤ α → ∀ (xs : List ℕ),
      (xs.map (swapSecondCompIdx α)).map (swapSecondCompIdx α) = xs := by
    intro α hα1 xs
    rw [List.map_map]
    have h_id : (swapSecondCompIdx α ∘ swapSecondCompIdx α) = id := by
      funext β
      exact sw_invol α hα1 β
    rw [h_id, List.map_id]

  have vszm_swapSecondComps : ∀ (M : CheckerboardLink) (α : ℕ),
      IsValidCheckerboardLink M →
      1 ≤ α →
      α + 1 ≤ M.numSecondComps →
      ValidSymmZeroMovie M (mapSurf M (swapSecondCompIdx α)) := by
    intro M α hM hα1 hα2
    have ⟨hDiag, hCC_len, hFRC_len, hPSC_len, hFSC_len,
      hCC_alt, hCC_arc, hPSC_arc, hPSC_opp, hUB_p, hUB_f, hSurj⟩ := hM
    let M' := mapSurf M (swapSecondCompIdx α)
    have hM' : IsValidCheckerboardLink M' := by
      refine ⟨hDiag, hCC_len, hFRC_len, ?_, ?_,
        hCC_alt, hCC_arc, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [M', mapSurf]; rw [List.length_map]; exact hPSC_len
      · dsimp [M', mapSurf]; rw [List.length_map]; exact hFSC_len
      · intro p hp
        dsimp [M', mapSurf]
        rw [getD_map_sw α hα1, getD_map_sw α hα1]
        exact congrArg (swapSecondCompIdx α) (hPSC_arc p hp)
      · intro r hr j hj
        dsimp [M', mapSurf]
        rw [getD_map_sw α hα1, getD_map_sw α hα1]
        exact congrArg (swapSecondCompIdx α) (hPSC_opp r hr j hj)
      · intro γ hγ
        dsimp [M', mapSurf] at hγ
        rw [List.mem_map] at hγ
        rcases hγ with ⟨β, hβ, rfl⟩
        exact (sw_le_iff α M.numSecondComps hα2 β).mpr (hUB_p β hβ)
      · intro γ hγ
        dsimp [M', mapSurf] at hγ
        rw [List.mem_map] at hγ
        rcases hγ with ⟨β, hβ, rfl⟩
        exact (sw_le_iff α M.numSecondComps hα2 β).mpr (hUB_f β hβ)
      · intro γ hγ
        dsimp [M', mapSurf]
        rw [← List.map_append, List.mem_map]
        have h_sw_le : swapSecondCompIdx α γ ≤ M.numSecondComps :=
          (sw_le_iff α M.numSecondComps hα2 γ).mpr hγ
        exact ⟨swapSecondCompIdx α γ, hSurj _ h_sw_le, sw_invol α hα1 γ⟩
    have hFwd : ElementaryMovieStep M M' 0 :=
      ElementaryMovieStep.swapSecondComps M α hα1 hα2
    have hRev_eq : mapSurf M' (swapSecondCompIdx α) = M := by
      dsimp only [M', mapSurf]
      rw [map_sw_invol α hα1, map_sw_invol α hα1]
    have hBwd : ElementaryMovieStep M' M 0 := by
      rw [← hRev_eq]
      exact ElementaryMovieStep.swapSecondComps M' α hα1 hα2
    exact vszm_step_symm hM hM' hFwd hBwd

  let liftSurfPerm (ρ : Equiv.Perm (Fin q)) : ℕ → ℕ :=
    fun β => if h : 1 ≤ β ∧ β ≤ q then (ρ ⟨β - 1, by omega⟩).val + 1 else β

  have liftSurfPerm_one : liftSurfPerm 1 = id := by
    funext β
    dsimp only [liftSurfPerm, id]
    split_ifs with h
    · simp only [Equiv.Perm.one_apply]
      omega
    · rfl

  have liftSurfPerm_mul : ∀ (g f : Equiv.Perm (Fin q)),
      liftSurfPerm (g * f) = liftSurfPerm g ∘ liftSurfPerm f := by
    intro g f
    funext β
    change liftSurfPerm (g * f) β = liftSurfPerm g (liftSurfPerm f β)
    by_cases h : 1 ≤ β ∧ β ≤ q
    · have hfβ : liftSurfPerm f β = (f ⟨β - 1, by omega⟩).val + 1 := by
        dsimp only [liftSurfPerm]
        rw [dif_pos h]
      have hgfβ : liftSurfPerm (g * f) β = ((g * f) ⟨β - 1, by omega⟩).val + 1 := by
        dsimp only [liftSurfPerm]
        rw [dif_pos h]
      rw [hfβ, hgfβ]
      let fk := f ⟨β - 1, by omega⟩
      have h' : 1 ≤ fk.val + 1 ∧ fk.val + 1 ≤ q := ⟨by omega, by have := fk.isLt; omega⟩
      dsimp only [liftSurfPerm]
      rw [dif_pos h']
      have h_fin : (⟨fk.val + 1 - 1, by omega⟩ : Fin q) = fk := Fin.ext (by dsimp)
      rw [h_fin]
      rfl
    · have hfβ : liftSurfPerm f β = β := by dsimp only [liftSurfPerm]; rw [dif_neg h]
      have hgβ : liftSurfPerm g β = β := by dsimp only [liftSurfPerm]; rw [dif_neg h]
      have hgfβ : liftSurfPerm (g * f) β = β := by dsimp only [liftSurfPerm]; rw [dif_neg h]
      rw [hfβ, hgβ, hgfβ]

  have liftSurfPerm_adj_swap : ∀ (k : ℕ) (hk : k + 1 < q),
      liftSurfPerm (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) = swapSecondCompIdx (k + 1) := by
    intro k hk
    funext β
    by_cases hb1 : β = k + 1
    · subst hb1
      have h_in : 1 ≤ k + 1 ∧ k + 1 ≤ q := ⟨by omega, by omega⟩
      dsimp only [liftSurfPerm]
      rw [dif_pos h_in]
      have h_fin : (⟨(k + 1) - 1, by omega⟩ : Fin q) = ⟨k, by omega⟩ := Fin.ext (by dsimp)
      rw [h_fin, Equiv.swap_apply_left]
      unfold swapSecondCompIdx
      simp
    · by_cases hb2 : β = k + 2
      · subst hb2
        have h_in : 1 ≤ k + 2 ∧ k + 2 ≤ q := ⟨by omega, by omega⟩
        dsimp only [liftSurfPerm]
        rw [dif_pos h_in]
        have h_fin : (⟨(k + 2) - 1, by omega⟩ : Fin q) = ⟨k + 1, hk⟩ := Fin.ext (by dsimp)
        rw [h_fin, Equiv.swap_apply_right]
        unfold swapSecondCompIdx
        have hne : (k + 2 == k + 1) = false := by simp
        have heq : (k + 2 == k + 1 + 1) = true := by simp
        rw [hne, heq]
        simp
      · unfold swapSecondCompIdx
        have hne1 : (β == k + 1) = false := by simp [hb1]
        have hne2 : (β == k + 1 + 1) = false := by simp; omega
        rw [hne1, hne2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [liftSurfPerm]
        by_cases h_in : 1 ≤ β ∧ β ≤ q
        · rw [dif_pos h_in]
          have hf1 : (⟨β - 1, by omega⟩ : Fin q) ≠ ⟨k, by omega⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          have hf2 : (⟨β - 1, by omega⟩ : Fin q) ≠ ⟨k + 1, hk⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hf1 hf2]
          dsimp
          omega
        · rw [dif_neg h_in]

  have vszm_liftSurf_adj : ∀ (a : ℕ) (ha : a + 1 < q) (M : CheckerboardLink),
      M.numSecondComps = q → IsValidCheckerboardLink M →
      ValidSymmZeroMovie M (mapSurf M (liftSurfPerm (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩))) := by
    intro a ha M hQ hM
    rw [liftSurfPerm_adj_swap a ha]
    exact vszm_swapSecondComps M (a + 1) hM (by omega) (by omega)

  have vszm_liftSurf_dist : ∀ (d a : ℕ) (ha : a + d + 1 < q) (M : CheckerboardLink),
      M.numSecondComps = q → IsValidCheckerboardLink M →
      ValidSymmZeroMovie M (mapSurf M (liftSurfPerm (Equiv.swap ⟨a, by omega⟩ ⟨a + d + 1, ha⟩))) := by
    intro d
    induction d with
    | zero =>
        intro a ha M hQ hM
        exact vszm_liftSurf_adj a ha M hQ hM
    | succ d ih =>
        intro a ha M hQ hM
        let x : Fin q := ⟨a, by omega⟩
        let y : Fin q := ⟨a + d + 1, by omega⟩
        let z : Fin q := ⟨a + (d + 1) + 1, ha⟩
        have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; dsimp [x, y] at this; omega
        have hxz : x ≠ z := by intro h; have := congrArg Fin.val h; dsimp [x, z] at this; omega
        have h_conj : Equiv.swap x z = Equiv.swap y z * Equiv.swap x y * Equiv.swap y z := by
          rw [Equiv.swap_mul_swap_mul_swap hxy hxz, Equiv.swap_comm]
        have hyz_adj : ∀ (M₀ : CheckerboardLink), M₀.numSecondComps = q → IsValidCheckerboardLink M₀ →
            ValidSymmZeroMovie M₀ (mapSurf M₀ (liftSurfPerm (Equiv.swap y z))) := by
          intro M₀ hQ₀ hM₀
          have h_z_eq : z = ⟨(a + d + 1) + 1, by omega⟩ := Fin.ext (by dsimp [z]; omega)
          rw [h_z_eq]
          exact vszm_liftSurf_adj (a + d + 1) (by omega) M₀ hQ₀ hM₀
        have h₁ := hyz_adj M hQ hM
        let M₁ := mapSurf M (liftSurfPerm (Equiv.swap y z))
        have h₂ := ih a (by omega) M₁ hQ h₁.2.1
        let M₂ := mapSurf M₁ (liftSurfPerm (Equiv.swap x y))
        have h₃ := hyz_adj M₂ hQ h₂.2.1
        have h_end_eq :
            mapSurf M₂ (liftSurfPerm (Equiv.swap y z)) =
              mapSurf M (liftSurfPerm (Equiv.swap x z)) := by
          dsimp only [M₂, M₁]
          simp only [mapSurf_comp, ← liftSurfPerm_mul, ← mul_assoc, ← h_conj]
        rw [h_end_eq] at h₃
        exact vszm_trans (vszm_trans h₁ h₂) h₃

  have vszm_liftSurf_swap : ∀ (M : CheckerboardLink),
      M.numSecondComps = q → IsValidCheckerboardLink M →
      ∀ (x y : Fin q), x ≠ y → ValidSymmZeroMovie M (mapSurf M (liftSurfPerm (Equiv.swap x y))) := by
    intro M hQ hM x y hxy
    have hne_val : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · let d := y.val - x.val - 1
      have hd : x.val + d + 1 < q := by omega
      have h_eq_x : (⟨x.val, by omega⟩ : Fin q) = x := Fin.ext rfl
      have h_eq_y : (⟨x.val + d + 1, hd⟩ : Fin q) = y := Fin.ext (by dsimp [d]; omega)
      have h_mov := vszm_liftSurf_dist d x.val hd M hQ hM
      rwa [h_eq_x, h_eq_y] at h_mov
    · rw [Equiv.swap_comm]
      let d := x.val - y.val - 1
      have hd : y.val + d + 1 < q := by omega
      have h_eq_y : (⟨y.val, by omega⟩ : Fin q) = y := Fin.ext rfl
      have h_eq_x : (⟨y.val + d + 1, hd⟩ : Fin q) = x := Fin.ext (by dsimp [d]; omega)
      have h_mov := vszm_liftSurf_dist d y.val hd M hQ hM
      rwa [h_eq_y, h_eq_x] at h_mov

  let f_τ : Fin q → Fin q := fun k =>
    ⟨τ (k.val + 1) - 1, by
      have hk_mem : k.val + 1 ∈ Set.Icc 1 q := ⟨by omega, by have := k.isLt; omega⟩
      have h_mem := hτBij.mapsTo hk_mem
      simp only [Set.mem_Icc] at h_mem
      omega⟩

  have hf_τ_inj : Function.Injective f_τ := by
    intro k₁ k₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [f_τ] at hval
    have hk₁ : k₁.val + 1 ∈ Set.Icc 1 q := ⟨by omega, by have := k₁.isLt; omega⟩
    have hk₂ : k₂.val + 1 ∈ Set.Icc 1 q := ⟨by omega, by have := k₂.isLt; omega⟩
    have hm₁ := hτBij.mapsTo hk₁
    have hm₂ := hτBij.mapsTo hk₂
    simp only [Set.mem_Icc] at hm₁ hm₂
    have hτ_eq : τ (k₁.val + 1) = τ (k₂.val + 1) := by omega
    have hk_eq : k₁.val + 1 = k₂.val + 1 := hτBij.injOn hk₁ hk₂ hτ_eq
    exact Fin.ext (by omega)

  let τ_perm : Equiv.Perm (Fin q) :=
    Equiv.ofBijective f_τ (Finite.injective_iff_bijective.mp hf_τ_inj)

  have hLf : IsValidCheckerboardLink L_f := hMovF.2.1

  have hMovS : ValidSymmZeroMovie L_f (mapSurf L_f (liftSurfPerm τ_perm)) := by
    refine Equiv.Perm.swap_induction_on
      (motive := fun ρ => ValidSymmZeroMovie L_f (mapSurf L_f (liftSurfPerm ρ))) τ_perm ?_ ?_
    · rw [liftSurfPerm_one, mapSurf_id]
      exact vszm_refl hLf
    · intro f x y hxy ih
      have h_step := vszm_liftSurf_swap (mapSurf L_f (liftSurfPerm f)) rfl ih.2.1 x y hxy
      rw [mapSurf_comp, ← liftSurfPerm_mul] at h_step
      exact vszm_trans ih h_step

  have liftSurfPerm_tau_eq : ∀ (β : ℕ), β ≤ q → liftSurfPerm τ_perm β = τ β := by
    intro β hβ
    by_cases hb0 : β = 0
    · subst hb0
      have h_out : ¬ (1 ≤ 0 ∧ 0 ≤ q) := by omega
      dsimp only [liftSurfPerm]
      rw [dif_neg h_out, hτ0]
    · have h_in : 1 ≤ β ∧ β ≤ q := ⟨by omega, hβ⟩
      dsimp only [liftSurfPerm]
      rw [dif_pos h_in]
      have h_app : τ_perm ⟨β - 1, by omega⟩ = f_τ ⟨β - 1, by omega⟩ :=
        Equiv.ofBijective_apply f_τ _ ⟨β - 1, by omega⟩
      rw [h_app]
      dsimp only [f_τ]
      have h_sub : β - 1 + 1 = β := by omega
      rw [h_sub]
      have hm := hτBij.mapsTo ⟨h_in.1, h_in.2⟩
      simp only [Set.mem_Icc] at hm
      omega

  obtain ⟨_, _, _, _, _, _, _, _, _, hUB_p_f, hUB_f_f, _⟩ := hLf
  have hp_eq : L_f.portSurfComp.map (liftSurfPerm τ_perm) = L.portSurfComp.map τ := by
    have h_congr : L_f.portSurfComp.map (liftSurfPerm τ_perm) = L_f.portSurfComp.map τ :=
      List.map_congr_left (fun β hβ => liftSurfPerm_tau_eq β (hUB_p_f β hβ))
    rw [h_congr]
  have hf_eq : L_f.freeSurfComp.map (liftSurfPerm τ_perm) =
      List.ofFn (fun u : Fin L.numFree => τ (L.freeSurfComp.getD (π_free u).val 0)) := by
    have h_congr : L_f.freeSurfComp.map (liftSurfPerm τ_perm) = L_f.freeSurfComp.map τ :=
      List.map_congr_left (fun β hβ => liftSurfPerm_tau_eq β (hUB_f_f β hβ))
    rw [h_congr]
    dsimp only [L_f, permFreeN, N]
    rw [List.map_ofFn]
    rfl
  have h_target_eq : mapSurf L_f (liftSurfPerm τ_perm) = permuteFreeAndSurfLink L π_free τ := by
    dsimp only [mapSurf, permuteFreeAndSurfLink]
    rw [hp_eq, hf_eq]
  rw [h_target_eq] at hMovS
  exact vszm_trans hMovF hMovS


theorem permuted_polys_ray_crossings_and_events : ∀ (polys₁ polys₂ : List (List R3)) (σ : Equiv.Perm (Fin polys₁.length)),
      IsRegularPolygonalLink polys₁ →
      IsRegularPolygonalLink polys₂ →
      polys₂ = List.ofFn (fun i : Fin polys₁.length => polys₁[(σ i).val]'(σ i).isLt) →
      PermutedPolysExtractionSync polys₁ polys₂ σ :=
by
  intro polys₁ polys₂ σ hReg₁ _ hPolys₂
  let m := polys₁.length
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  have getD_eq_getElem : ∀ {α : Type _} (L : List α) (k : ℕ) (d : α) (hk : k < L.length),
      L.getD k d = L[k]'hk := by
    intro α L k d hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  
  have hRay : ∀ pt : ℝ × ℝ, rayColor polys₂ pt = rayColor polys₁ pt := by
    intro pt
    let f₀ : Fin m → List R3 := fun j => polys₁[j.val]'j.isLt
    have hOfFn : List.ofFn f₀ = polys₁ := List.ofFn_getElem
    have hPolys₂' : polys₂ = List.ofFn (f₀ ∘ ⇑σ) := hPolys₂
    have hPerm₀ : (List.ofFn (f₀ ∘ ⇑σ)).Perm (List.ofFn f₀) :=
      Equiv.Perm.ofFn_comp_perm σ f₀
    have hPermPolys : polys₂.Perm polys₁ := by
      rw [hOfFn] at hPerm₀
      rw [hPolys₂']
      exact hPerm₀
    have hPermEdges : (linkEdges2D polys₂).Perm (linkEdges2D polys₁) :=
      hPermPolys.flatMap (fun _ _ => List.Perm.refl _)
    have hPermFilt := hPermEdges.filter (fun e => rayEdgeCross e.1 e.2 pt)
    unfold rayColor
    rw [hPermFilt.length_eq]

  
  have hOptIdx : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO := by
    intro polys cU kU cO kO cr hOpt
    unfold edgePairCrossingOpt at hOpt
    dsimp only at hOpt
    split at hOpt
    · cases hOpt
    · split at hOpt
      · injection hOpt with hcr
        rw [← hcr]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · cases hOpt

  have hRawNodup : ∀ (polys : List (List R3)), (rawPolyCrossings polys).Nodup := by
    intro polys
    let L₄ : ℕ → ℕ → ℕ → List RawPolyCrossing := fun cU kU cO =>
      (List.range (polys.getD cO []).length).filterMap (fun kO =>
        edgePairCrossingOpt polys cU kU cO kO)
    have hL₄_idx : ∀ cU kU cO cr, cr ∈ L₄ cU kU cO →
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO := by
      intro cU kU cO cr hmem
      rcases List.mem_filterMap.mp hmem with ⟨kO, _, hOpt⟩
      obtain ⟨h1, h2, h3, _⟩ := hOptIdx polys cU kU cO kO cr hOpt
      exact ⟨h1, h2, h3⟩
    have hL₄_nodup : ∀ cU kU cO, (L₄ cU kU cO).Nodup := by
      intro cU kU cO
      refine List.Nodup.filterMap ?_ (@List.nodup_range _)
      intro kO kO' cr h1 h2
      rw [Option.mem_def] at h1 h2
      have hk1 := (hOptIdx polys cU kU cO kO cr h1).2.2.2
      have hk2 := (hOptIdx polys cU kU cO kO' cr h2).2.2.2
      exact hk1.symm.trans hk2
    let L₃ : ℕ → ℕ → List RawPolyCrossing := fun cU kU =>
      (List.range polys.length).flatMap (L₄ cU kU)
    have hL₃_idx : ∀ cU kU cr, cr ∈ L₃ cU kU → cr.cU = cU ∧ cr.kU = kU := by
      intro cU kU cr hmem
      rcases List.mem_flatMap.mp hmem with ⟨cO, _, h4⟩
      exact ⟨(hL₄_idx cU kU cO cr h4).1, (hL₄_idx cU kU cO cr h4).2.1⟩
    have hL₃_nodup : ∀ cU kU, (L₃ cU kU).Nodup := by
      intro cU kU
      refine List.nodup_flatMap.mpr ⟨fun cO _ => hL₄_nodup cU kU cO, ?_⟩
      refine (@List.nodup_range polys.length).imp ?_
      intro cO cO' hne cr h1 h2
      exact hne ((hL₄_idx cU kU cO cr h1).2.2.symm.trans (hL₄_idx cU kU cO' cr h2).2.2)
    let L₂ : ℕ → List RawPolyCrossing := fun cU =>
      (List.range (polys.getD cU []).length).flatMap (L₃ cU)
    have hL₂_idx : ∀ cU cr, cr ∈ L₂ cU → cr.cU = cU := by
      intro cU cr hmem
      rcases List.mem_flatMap.mp hmem with ⟨kU, _, h3⟩
      exact (hL₃_idx cU kU cr h3).1
    have hL₂_nodup : ∀ cU, (L₂ cU).Nodup := by
      intro cU
      refine List.nodup_flatMap.mpr ⟨fun kU _ => hL₃_nodup cU kU, ?_⟩
      refine (@List.nodup_range (polys.getD cU []).length).imp ?_
      intro kU kU' hne cr h1 h2
      exact hne ((hL₃_idx cU kU cr h1).2.symm.trans (hL₃_idx cU kU' cr h2).2)
    have hUnsorted_nodup : ((List.range polys.length).flatMap L₂).Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun cU _ => hL₂_nodup cU, ?_⟩
      refine (@List.nodup_range polys.length).imp ?_
      intro cU cU' hne cr h1 h2
      exact hne ((hL₂_idx cU cr h1).symm.trans (hL₂_idx cU' cr h2))
    exact (List.mergeSort_perm _ rawCrossingLe).nodup_iff.mpr hUnsorted_nodup

  have hRawMem : ∀ (polys : List (List R3)) (cr : RawPolyCrossing),
      cr ∈ rawPolyCrossings polys ↔
        cr.cU < polys.length ∧
        cr.kU < (polys.getD cr.cU []).length ∧
        cr.cO < polys.length ∧
        cr.kO < (polys.getD cr.cO []).length ∧
        edgePairCrossingOpt polys cr.cU cr.kU cr.cO cr.kO = some cr := by
    intro polys cr
    unfold rawPolyCrossings
    rw [(List.mergeSort_perm _ rawCrossingLe).mem_iff]
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨cU, hcU, kU, hkU, cO, hcO, kO, hkO, hOpt⟩
      obtain ⟨e1, e2, e3, e4⟩ := hOptIdx polys cU kU cO kO cr hOpt
      subst e1; subst e2; subst e3; subst e4
      exact ⟨hcU, hkU, hcO, hkO, hOpt⟩
    · rintro ⟨hcU, hkU, hcO, hkO, hOpt⟩
      exact ⟨cr.cU, hcU, cr.kU, hkU, cr.cO, hcO, cr.kO, hkO, hOpt⟩

  have hBnd₁ : ∀ cr ∈ crs₁, cr.cU < polys₁.length ∧ cr.cO < polys₁.length :=
    fun cr hcr => ⟨((hRawMem polys₁ cr).mp hcr).1, ((hRawMem polys₁ cr).mp hcr).2.2.1⟩
  have hBnd₂ : ∀ cr ∈ crs₂, cr.cU < polys₂.length ∧ cr.cO < polys₂.length :=
    fun cr hcr => ⟨((hRawMem polys₂ cr).mp hcr).1, ((hRawMem polys₂ cr).mp hcr).2.2.1⟩

  
  have h_len₂ : polys₂.length = m := by simp [hPolys₂, m]
  let σ_nat : ℕ → ℕ := fun c => if hc : c < m then (σ ⟨c, hc⟩).val else c
  let σ_inv : ℕ → ℕ := fun c => if hc : c < m then (σ.symm ⟨c, hc⟩).val else c
  have hσ_nat_lt : ∀ c : ℕ, σ_nat c < m ↔ c < m := by
    intro c
    by_cases hc : c < m
    · simp only [σ_nat, hc, ↓reduceDIte, iff_true]
      exact (σ ⟨c, hc⟩).isLt
    · simp [σ_nat, hc]
  have hσ_inv_lt : ∀ c : ℕ, σ_inv c < m ↔ c < m := by
    intro c
    by_cases hc : c < m
    · simp only [σ_inv, hc, ↓reduceDIte, iff_true]
      exact (σ.symm ⟨c, hc⟩).isLt
    · simp [σ_inv, hc]
  have hσ_left : ∀ c : ℕ, σ_inv (σ_nat c) = c := by
    intro c
    by_cases hc : c < m
    · have hc' : (σ ⟨c, hc⟩).val < m := (σ ⟨c, hc⟩).isLt
      simp only [σ_nat, σ_inv, hc, hc', ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · simp [σ_nat, σ_inv, hc]
  have hσ_right : ∀ c : ℕ, σ_nat (σ_inv c) = c := by
    intro c
    by_cases hc : c < m
    · have hc' : (σ.symm ⟨c, hc⟩).val < m := (σ.symm ⟨c, hc⟩).isLt
      simp only [σ_nat, σ_inv, hc, hc', ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    · simp [σ_nat, σ_inv, hc]
  let mapCr : (ℕ → ℕ) → RawPolyCrossing → RawPolyCrossing :=
    fun g cr => { cr with cU := g cr.cU, cO := g cr.cO }
  have hMapCr_left : ∀ cr : RawPolyCrossing, mapCr σ_inv (mapCr σ_nat cr) = cr := by
    intro cr; cases cr; simp [mapCr, hσ_left]
  have hMapCr_right : ∀ cr : RawPolyCrossing, mapCr σ_nat (mapCr σ_inv cr) = cr := by
    intro cr; cases cr; simp [mapCr, hσ_right]
  have hInj_mapCr : Function.Injective (mapCr σ_nat) := by
    intro a b hab
    have h := congrArg (mapCr σ_inv) hab
    simpa [hMapCr_left] using h
  have hGetD_poly : ∀ c : ℕ, c < m → polys₁.getD (σ_nat c) [] = polys₂.getD c [] := by
    intro c hc
    have hc₂ : c < polys₂.length := by omega
    have hc₁ : σ_nat c < polys₁.length := (hσ_nat_lt c).mpr hc
    rw [getD_eq_getElem polys₁ (σ_nat c) [] hc₁, getD_eq_getElem polys₂ c [] hc₂]
    simp only [σ_nat, hc, ↓reduceDIte, hPolys₂, List.getElem_ofFn]
  have hOpt_map : ∀ (cU kU cO kO : ℕ), cU < m → cO < m →
      edgePairCrossingOpt polys₁ (σ_nat cU) kU (σ_nat cO) kO =
        (edgePairCrossingOpt polys₂ cU kU cO kO).map (mapCr σ_nat) := by
    intro cU kU cO kO hcU hcO
    unfold edgePairCrossingOpt
    dsimp only
    rw [hGetD_poly cU hcU, hGetD_poly cO hcO]
    split_ifs <;> rfl

  have hNodup₁ : crs₁.Nodup := hRawNodup polys₁
  have hNodup₂ : crs₂.Nodup := hRawNodup polys₂
  have hPermCr : (crs₂.map (mapCr σ_nat)).Perm crs₁ := by
    refine (List.perm_ext_iff_of_nodup (hNodup₂.map hInj_mapCr) hNodup₁).mpr ?_
    intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy_cU, hy_kU, hy_cO, hy_kO, hy_opt⟩ := (hRawMem polys₂ y).mp hy
      have hcU_m : y.cU < m := by omega
      have hcO_m : y.cO < m := by omega
      refine (hRawMem polys₁ (mapCr σ_nat y)).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (hσ_nat_lt y.cU).mpr hcU_m
      · dsimp only [mapCr]; rw [hGetD_poly y.cU hcU_m]; exact hy_kU
      · exact (hσ_nat_lt y.cO).mpr hcO_m
      · dsimp only [mapCr]; rw [hGetD_poly y.cO hcO_m]; exact hy_kO
      · dsimp only [mapCr]; rw [hOpt_map y.cU y.kU y.cO y.kO hcU_m hcO_m, hy_opt]; rfl
    · intro hx
      refine ⟨mapCr σ_inv x, ?_, hMapCr_right x⟩
      obtain ⟨hx_cU, hx_kU, hx_cO, hx_kO, hx_opt⟩ := (hRawMem polys₁ x).mp hx
      let y := mapCr σ_inv x
      have hy_cU_m : y.cU < m := (hσ_inv_lt x.cU).mpr hx_cU
      have hy_cO_m : y.cO < m := (hσ_inv_lt x.cO).mpr hx_cO
      have h_ycU : σ_nat y.cU = x.cU := hσ_right x.cU
      have h_ycO : σ_nat y.cO = x.cO := hσ_right x.cO
      refine (hRawMem polys₂ y).mpr ⟨by omega, ?_, by omega, ?_, ?_⟩
      · have hP : polys₁.getD x.cU [] = polys₂.getD y.cU [] := by
          rw [← h_ycU]; exact hGetD_poly y.cU hy_cU_m
        dsimp only [y, mapCr]
        rw [← hP]
        exact hx_kU
      · have hP : polys₁.getD x.cO [] = polys₂.getD y.cO [] := by
          rw [← h_ycO]; exact hGetD_poly y.cO hy_cO_m
        dsimp only [y, mapCr]
        rw [← hP]
        exact hx_kO
      · have hEqOpt := hOpt_map y.cU y.kU y.cO y.kO hy_cU_m hy_cO_m
        dsimp only [y, mapCr] at hEqOpt ⊢
        rw [hσ_right x.cU, hσ_right x.cO, hx_opt] at hEqOpt
        cases h2 : edgePairCrossingOpt polys₂ (σ_inv x.cU) x.kU (σ_inv x.cO) x.kO <;>
          rw [h2] at hEqOpt
        · cases hEqOpt
        · rename_i z
          have hz_some : some (mapCr σ_nat z) = some x := hEqOpt.symm
          injection hz_some with hz_map
          have hz' : z = mapCr σ_inv x := by
            rw [← hz_map, hMapCr_left]
          exact congrArg some hz'

  have h_cr : crs₂.length = crs₁.length := by
    simpa using hPermCr.length_eq
  have hImgMem : ∀ r : Fin crs₁.length,
      ∃ k : Fin crs₁.length,
        crs₁[k.val]'k.isLt = mapCr σ_nat (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)) := by
    intro r
    have hmem₂ : crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm) ∈ crs₂ :=
      List.getElem_mem _
    have hmem₁ : mapCr σ_nat (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)) ∈ crs₁ :=
      hPermCr.mem_iff.mp (List.mem_map.mpr ⟨_, hmem₂, rfl⟩)
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem₁
    exact ⟨⟨idx, hidx⟩, heq⟩
  let g_cr : Fin crs₁.length → Fin crs₁.length := fun r => Classical.choose (hImgMem r)
  have hg_cr_spec : ∀ r : Fin crs₁.length,
      crs₁[(g_cr r).val]'(g_cr r).isLt =
        mapCr σ_nat (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)) :=
    fun r => Classical.choose_spec (hImgMem r)
  have hg_cr_inj : Function.Injective g_cr := by
    intro r₁ r₂ hge
    have h1 := hg_cr_spec r₁
    have h2 := hg_cr_spec r₂
    rw [hge] at h1
    have hcr₂_eq := hInj_mapCr (h1.symm.trans h2)
    have hinj₂ := List.nodup_iff_injective_getElem.mp hNodup₂
    have hfin₂ : (⟨r₁.val, Nat.lt_of_lt_of_eq r₁.isLt h_cr.symm⟩ : Fin crs₂.length) =
        ⟨r₂.val, Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm⟩ := hinj₂ hcr₂_eq
    exact Fin.ext (congrArg (Fin.val : Fin crs₂.length → ℕ) hfin₂)
  let π_cr : Equiv.Perm (Fin crs₁.length) :=
    Equiv.ofBijective g_cr (Finite.injective_iff_bijective.mp hg_cr_inj)
  have hπ_cr_spec : ∀ r : Fin crs₁.length,
      crs₁[(π_cr r).val]'(π_cr r).isLt =
        mapCr σ_nat (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)) := by
    intro r
    change crs₁[((Equiv.ofBijective g_cr _) r).val]'_ = _
    simp only [Equiv.ofBijective_apply]
    exact hg_cr_spec r

  have hCrGeom : ∀ r : Fin crs₁.length,
      let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
      let cr₁ := crs₁[(π_cr r).val]'(π_cr r).isLt
      cr₂.pt = cr₁.pt ∧ cr₂.du = cr₁.du ∧ cr₂.doVec = cr₁.doVec ∧ cr₂.isPos = cr₁.isPos := by
    intro r
    dsimp only
    rw [hπ_cr_spec r]
    exact ⟨rfl, rfl, rfl, rfl⟩

  
  have hPlUnit : ∀ (P : List R3) (k : ℕ) (hk : k < P.length) (s : ℝ),
      0 < s → s < 1 →
      let t := (k : ℝ) + s
      let p1 := P.getD k 0
      let p2 := P.getD ((k + 1) % P.length) 0
      t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) ∧
      t ∈ Set.Ico (0 : ℝ) (P.length : ℝ) ∧
      Int.floor t = (k : ℤ) ∧
      projXY (plCurve P t) =
        ((projXY p1).1 + s * ((projXY p2).1 - (projXY p1).1),
         (projXY p1).2 + s * ((projXY p2).2 - (projXY p1).2)) ∧
      projZ (plCurve P t) = projZ p1 + s * (projZ p2 - projZ p1) := by
    intro P k hk s hs0 hs1
    dsimp only
    have hL_pos_nat : 0 < P.length := Nat.zero_lt_of_lt hk
    have hL_ne : P.length ≠ 0 := Nat.ne_of_gt hL_pos_nat
    have hL_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr hL_pos_nat
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_le : (k : ℝ) + 1 ≤ (P.length : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hk)
    have ht_pos : (0 : ℝ) < (k : ℝ) + s := by linarith
    have ht_lt_L : (k : ℝ) + s < (P.length : ℝ) := by linarith
    have hFloorDiv : Int.floor (((k : ℝ) + s) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨div_nonneg (le_of_lt ht_pos) (le_of_lt hL_pos),
        by simpa using (div_lt_one hL_pos).mpr ht_lt_L⟩
    have hFloorT : Int.floor ((k : ℝ) + s) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hCurve : plCurve P ((k : ℝ) + s) =
        (1 - s) • (P.getD k 0) + s • (P.getD ((k + 1) % P.length) 0) := by
      unfold plCurve
      simp only [hL_ne, ↓reduceDIte]
      have hs_eq : (k : ℝ) + s -
          (P.length : ℝ) * (Int.floor (((k : ℝ) + s) / (P.length : ℝ)) : ℝ) =
          (k : ℝ) + s := by
        rw [hFloorDiv]
        ring
      simp only [hs_eq, hFloorT, Int.toNat_natCast, add_sub_cancel_left]
      have hk1_lt : (k + 1) % P.length < P.length := Nat.mod_lt _ hL_pos_nat
      rw [getD_eq_getElem P k 0 hk, getD_eq_getElem P ((k + 1) % P.length) 0 hk1_lt]
      have hget1 : P[k % P.length]'(Nat.mod_lt _ hL_pos_nat) = P[k]'hk := by
        congr 1
        exact Nat.mod_eq_of_lt hk
      rw [hget1]
    refine ⟨⟨by linarith, by linarith⟩, ⟨le_of_lt ht_pos, ht_lt_L⟩, hFloorT, ?_, ?_⟩
    · rw [hCurve]
      unfold projXY
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ext <;> dsimp <;> ring
    · rw [hCurve]
      unfold projZ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  let br : RawPolyCrossing → Bool → ℕ × ℝ :=
    fun cr b => if b then (cr.cO, (cr.kO : ℝ) + cr.sO) else (cr.cU, (cr.kU : ℝ) + cr.sU)
  let evalXY : ℕ × ℝ → ℝ × ℝ := fun p => projXY (plCurve (polys₁.getD p.1 []) p.2)
  let evalZ : ℕ × ℝ → ℝ := fun p => projZ (plCurve (polys₁.getD p.1 []) p.2)

  have hCrSpec : ∀ cr ∈ crs₁,
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
      (∀ b : Bool,
        (br cr b).1 < m ∧
        (br cr b).2 ∈ Set.Ico (0 : ℝ) ((polys₁.getD (br cr b).1 []).length : ℝ) ∧
        evalXY (br cr b) = cr.pt ∧
        br cr (!b) ≠ br cr b) ∧
      evalZ (br cr false) < evalZ (br cr true) ∧
      (∀ (p : ℕ × ℝ), p.1 < m →
        p.2 ∈ Set.Ico (0 : ℝ) ((polys₁.getD p.1 []).length : ℝ) →
        evalXY p = cr.pt →
        p = br cr false ∨ p = br cr true) := by
    intro cr hmem
    obtain ⟨hcU, hkU, hcO, hkO, hOpt⟩ := (hRawMem polys₁ cr).mp hmem
    let PU := polys₁.getD cr.cU []
    let PO := polys₁.getD cr.cO []
    let p1 := PU.getD cr.kU 0
    let p2 := PU.getD ((cr.kU + 1) % PU.length) 0
    let q1 := PO.getD cr.kO 0
    let q2 := PO.getD ((cr.kO + 1) % PO.length) 0
    let a1 := projXY p1
    let a2 := projXY p2
    let b1 := projXY q1
    let b2 := projXY q2
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    let rx := b1.1 - a1.1
    let ry := b1.2 - a1.2
    let s := (rx * dy2 - ry * dx2) / det
    let t := (rx * dy1 - ry * dx1) / det
    let zU := projZ p1 + s * (projZ p2 - projZ p1)
    let zO := projZ q1 + t * (projZ q2 - projZ q1)
    change (if @decide (det = 0) (Classical.propDecidable _) then none
      else if @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) then
        some {
          cU := cr.cU, kU := cr.kU, sU := s,
          cO := cr.cO, kO := cr.kO, sO := t,
          pt := (a1.1 + s * dx1, a1.2 + s * dy1),
          du := (dx1, dy1), doVec := (dx2, dy2),
          isPos := @decide (0 < dx2 * dy1 - dy2 * dx1) (Classical.propDecidable _)
        }
      else none) = some cr at hOpt
    have hdet : det ≠ 0 := by
      intro hd0
      simp only [hd0, decide_true, ↓reduceIte] at hOpt
      cases hOpt
    simp only [hdet, decide_false, Bool.false_eq_true, ↓reduceIte] at hOpt
    have hcond : 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO := by
      by_contra hnc
      simp only [hnc, decide_false, Bool.false_eq_true, ↓reduceIte] at hOpt
      cases hOpt
    have hdcond : @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO)
        (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) hcond
    rw [hdcond] at hOpt
    simp only [↓reduceIte] at hOpt
    injection hOpt with hcr_eq
    have hsU_eq : cr.sU = s := by rw [← hcr_eq]
    have hsO_eq : cr.sO = t := by rw [← hcr_eq]
    have hpt_eq : cr.pt = (a1.1 + s * dx1, a1.2 + s * dy1) := by rw [← hcr_eq]
    have hsU0 : 0 < cr.sU := hsU_eq ▸ hcond.1
    have hsU1 : cr.sU < 1 := hsU_eq ▸ hcond.2.1
    have hsO0 : 0 < cr.sO := hsO_eq ▸ hcond.2.2.1
    have hsO1 : cr.sO < 1 := hsO_eq ▸ hcond.2.2.2.1
    obtain ⟨htU_Ioo, htU_Ico, _, hXY_U, hZ_U⟩ := hPlUnit PU cr.kU hkU cr.sU hsU0 hsU1
    obtain ⟨htO_Ioo, htO_Ico, _, hXY_O, hZ_O⟩ := hPlUnit PO cr.kO hkO cr.sO hsO0 hsO1
    have hevalXY_U : evalXY (br cr false) = cr.pt := by
      change projXY (plCurve PU ((cr.kU : ℝ) + cr.sU)) = cr.pt
      rw [hXY_U, hsU_eq, hpt_eq]
    have hevalZ_U : evalZ (br cr false) = zU := by
      change projZ (plCurve PU ((cr.kU : ℝ) + cr.sU)) = zU
      rw [hZ_U, hsU_eq]
    have hevalXY_O : evalXY (br cr true) = cr.pt := by
      change projXY (plCurve PO ((cr.kO : ℝ) + cr.sO)) = cr.pt
      rw [hXY_O, hsO_eq, hpt_eq]
      dsimp only [s, t, rx, ry, det] at hdet ⊢
      ext <;> dsimp <;> field_simp [hdet] <;> ring
    have hevalZ_O : evalZ (br cr true) = zO := by
      change projZ (plCurve PO ((cr.kO : ℝ) + cr.sO)) = zO
      rw [hZ_O, hsO_eq]
    have hZ_lt : evalZ (br cr false) < evalZ (br cr true) := by
      rw [hevalZ_U, hevalZ_O]
      exact hcond.2.2.2.2
    have hne_UO : br cr false ≠ br cr true := by
      intro heq
      have hz : evalZ (br cr false) = evalZ (br cr true) := congrArg evalZ heq
      linarith
    refine ⟨hsU0, hsU1, hsO0, hsO1, ?_, hZ_lt, ?_⟩
    · intro b
      cases b with
      | false => exact ⟨hcU, htU_Ico, hevalXY_U, hne_UO.symm⟩
      | true => exact ⟨hcO, htO_Ico, hevalXY_O, hne_UO⟩
    · intro p hp1 hp2 hp_xy
      have hPU_elem : polys₁[cr.cU]'hcU = PU := (getD_eq_getElem polys₁ cr.cU [] hcU).symm
      have hPO_elem : polys₁[cr.cO]'hcO = PO := (getD_eq_getElem polys₁ cr.cO [] hcO).symm
      have hPp_elem : polys₁[p.1]'hp1 = polys₁.getD p.1 [] :=
        (getD_eq_getElem polys₁ p.1 [] hp1).symm
      have hkU_elem : cr.kU < (polys₁[cr.cU]'hcU).length := by rw [hPU_elem]; exact hkU
      have hkO_elem : cr.kO < (polys₁[cr.cO]'hcO).length := by rw [hPO_elem]; exact hkO
      have hTrans := hReg₁.2.2.2 ⟨cr.cU, hcU⟩ ⟨cr.cO, hcO⟩ ⟨cr.kU, hkU_elem⟩ ⟨cr.kO, hkO_elem⟩
        ((cr.kU : ℝ) + cr.sU) htU_Ioo ((cr.kO : ℝ) + cr.sO) htO_Ioo hne_UO
        (by
          dsimp only
          rw [hPU_elem, hPO_elem]
          exact hevalXY_U.trans hevalXY_O.symm)
      have hp2' : p.2 ∈ Set.Ico (0 : ℝ) ((polys₁[p.1]'hp1).length : ℝ) := by
        rw [hPp_elem]; exact hp2
      have hp_xy' : projXY (plCurve (polys₁[p.1]'hp1) p.2) =
          projXY (plCurve (polys₁[cr.cU]'hcU) ((cr.kU : ℝ) + cr.sU)) := by
        rw [hPp_elem, hPU_elem]
        exact hp_xy.trans hevalXY_U.symm
      rcases hTrans.2 ⟨p.1, hp1⟩ p.2 hp2' hp_xy' with ⟨hfin, hs_eq⟩ | ⟨hfin, hs_eq⟩
      · left; exact Prod.ext (congrArg Fin.val hfin) hs_eq
      · right; exact Prod.ext (congrArg Fin.val hfin) hs_eq

  have hBranchInj : ∀ (r₁ r₂ : Fin crs₁.length) (b₁ b₂ : Bool),
      br (crs₁[r₁.val]'r₁.isLt) b₁ = br (crs₁[r₂.val]'r₂.isLt) b₂ →
      r₁ = r₂ ∧ b₁ = b₂ := by
    intro r₁ r₂ b₁ b₂ hEq
    let cr₁ := crs₁[r₁.val]'r₁.isLt
    let cr₂ := crs₁[r₂.val]'r₂.isLt
    have hmem₁ : cr₁ ∈ crs₁ := List.getElem_mem r₁.isLt
    have hmem₂ : cr₂ ∈ crs₁ := List.getElem_mem r₂.isLt
    obtain ⟨hsU₁_0, hsU₁_1, hsO₁_0, hsO₁_1, hBr₁, hZ₁, hTwo₁⟩ := hCrSpec cr₁ hmem₁
    obtain ⟨hsU₂_0, hsU₂_1, hsO₂_0, hsO₂_1, hBr₂, hZ₂, _⟩ := hCrSpec cr₂ hmem₂
    have hPt : cr₁.pt = cr₂.pt := by
      rw [← (hBr₁ b₁).2.2.1, ← (hBr₂ b₂).2.2.1, hEq]
    have hOpp_or : br cr₂ (!b₂) = br cr₁ false ∨ br cr₂ (!b₂) = br cr₁ true := by
      apply hTwo₁ (br cr₂ (!b₂)) (hBr₂ (!b₂)).1 (hBr₂ (!b₂)).2.1
      rw [(hBr₂ (!b₂)).2.2.1, hPt]
    have hOpp : br cr₁ (!b₁) = br cr₂ (!b₂) := by
      cases b₁ with
      | false =>
          rcases hOpp_or with h | h
          · exfalso; exact (hBr₂ b₂).2.2.2 (h.trans hEq)
          · exact h.symm
      | true =>
          rcases hOpp_or with h | h
          · exact h.symm
          · exfalso; exact (hBr₂ b₂).2.2.2 (h.trans hEq)
    have hb_eq : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hz1 : evalZ (br cr₁ false) = evalZ (br cr₂ true) := congrArg evalZ hEq
        have hz2 : evalZ (br cr₁ true) = evalZ (br cr₂ false) := congrArg evalZ hOpp
        linarith
      · exfalso
        have hz1 : evalZ (br cr₁ true) = evalZ (br cr₂ false) := congrArg evalZ hEq
        have hz2 : evalZ (br cr₁ false) = evalZ (br cr₂ true) := congrArg evalZ hOpp
        linarith
      · rfl
    subst hb_eq
    have hEqF : br cr₁ false = br cr₂ false := by
      cases b₁
      · exact hEq
      · exact hOpp
    have hEqT : br cr₁ true = br cr₂ true := by
      cases b₁
      · exact hOpp
      · exact hEq
    have hcU_eq : cr₁.cU = cr₂.cU := congrArg Prod.fst hEqF
    have htU_eq : (cr₁.kU : ℝ) + cr₁.sU = (cr₂.kU : ℝ) + cr₂.sU := congrArg Prod.snd hEqF
    have hcO_eq : cr₁.cO = cr₂.cO := congrArg Prod.fst hEqT
    have htO_eq : (cr₁.kO : ℝ) + cr₁.sO = (cr₂.kO : ℝ) + cr₂.sO := congrArg Prod.snd hEqT
    have hkU_eq : cr₁.kU = cr₂.kU := by
      have hf1 : Int.floor ((cr₁.kU : ℝ) + cr₁.sU) = (cr₁.kU : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      have hf2 : Int.floor ((cr₂.kU : ℝ) + cr₂.sU) = (cr₂.kU : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      have hInt : (cr₁.kU : ℤ) = (cr₂.kU : ℤ) := by rw [← hf1, ← hf2, htU_eq]
      exact Int.ofNat.inj hInt
    have hkO_eq : cr₁.kO = cr₂.kO := by
      have hf1 : Int.floor ((cr₁.kO : ℝ) + cr₁.sO) = (cr₁.kO : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      have hf2 : Int.floor ((cr₂.kO : ℝ) + cr₂.sO) = (cr₂.kO : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      have hInt : (cr₁.kO : ℤ) = (cr₂.kO : ℤ) := by rw [← hf1, ← hf2, htO_eq]
      exact Int.ofNat.inj hInt
    have hOpt₁ := ((hRawMem polys₁ cr₁).mp hmem₁).2.2.2.2
    have hOpt₂ := ((hRawMem polys₁ cr₂).mp hmem₂).2.2.2.2
    rw [hcU_eq, hkU_eq, hcO_eq, hkO_eq, hOpt₂] at hOpt₁
    injection hOpt₁ with hcr_eq
    have hinj₁ := List.nodup_iff_injective_getElem.mp hNodup₁
    exact ⟨hinj₁ hcr_eq.symm, rfl⟩

  
  let P_ev : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) → Prop :=
    fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨
      (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 ≤ b.2.2.1)
  have hEventLe_iff : ∀ a b : ℝ × ℕ × ℕ × ℕ, polyEventLe a b = true ↔ P_ev a b := by
    intro a b
    unfold polyEventLe
    by_cases h1 : a.1 = b.1
    · simp only [h1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        P_ev, lt_irrefl, true_and, false_or]
      by_cases h2 : a.2.1 = b.2.1
      · simp [h2]
      · have hbeq : (a.2.1 != b.2.1) = true := bne_iff_ne.mpr h2
        simp only [hbeq, ↓reduceIte, decide_eq_true_eq, h2, false_and, or_false]
        exact ⟨fun hle => lt_of_le_of_ne hle h2, le_of_lt⟩
    · simp only [ne_eq, h1, not_false_eq_true, decide_true, ↓reduceIte, decide_eq_true_eq,
        P_ev, false_and, or_false]
      exact ⟨fun hle => lt_of_le_of_ne hle h1, le_of_lt⟩

  have hEventTrans : ∀ a b c : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true → polyEventLe b c = true → polyEventLe a c = true := by
    intro a b c hab hbc
    rw [hEventLe_iff] at hab hbc ⊢
    rcases hab with hab1 | ⟨hab1, hab2⟩ | ⟨hab1, hab2, hab3⟩ <;>
      rcases hbc with hbc1 | ⟨hbc1, hbc2⟩ | ⟨hbc1, hbc2, hbc3⟩
    · exact Or.inl (lt_trans hab1 hbc1)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨hab1.trans hbc1, lt_trans hab2 hbc2⟩)
    · exact Or.inr (Or.inl ⟨hab1.trans hbc1, by omega⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨hab1.trans hbc1, by omega⟩)
    · exact Or.inr (Or.inr ⟨hab1.trans hbc1, hab2.trans hbc2, le_trans hab3 hbc3⟩)

  have hEventTotal : ∀ a b : ℝ × ℕ × ℕ × ℕ,
      (polyEventLe a b || polyEventLe b a) = true := by
    intro a b
    rw [Bool.or_eq_true, hEventLe_iff, hEventLe_iff]
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
      · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
      · rcases Nat.le_total a.2.2.1 b.2.2.1 with h3 | h3
        · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm, h3⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inl h1)

  have hEventStrict : ∀ a b : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true → a.1 ≠ b.1 → a.1 < b.1 := by
    intro a b hle hne
    rcases (hEventLe_iff a b).mp hle with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact False.elim (hne h)
    · exact False.elim (hne h)

  have pairwise_and : ∀ {α : Type _} {R S T : α → α → Prop}
      (h : ∀ a b, R a b → S a b → T a b) {l : List α},
      List.Pairwise R l → List.Pairwise S l → List.Pairwise T l := by
    intro α R S T h l hR hS
    induction l with
    | nil => exact List.Pairwise.nil
    | cons hd tl ih =>
        rw [List.pairwise_cons] at hR hS ⊢
        exact ⟨fun x hx => h hd x (hR.1 x hx) (hS.1 x hx), ih hR.2 hS.2⟩

  let n := crs₁.length
  let mapEv : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun ev =>
    (ev.1, if hr : ev.2.1 < n then (π_cr ⟨ev.2.1, hr⟩).val else ev.2.1, ev.2.2.1, ev.2.2.2)
  let evBody : List RawPolyCrossing → ℕ → ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun crs c r =>
    match crs[r]? with
    | none => []
    | some cr =>
        (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
        (if cr.cO == c then
          [((cr.kO : ℝ) + cr.sO, r,
            if cr.isPos then 3 else 1,
            if cr.isPos then 1 else 3)]
         else [])

  have hEvSync : ∀ i : Fin m,
      compCrossingEvents crs₁ (σ i).val =
        (compCrossingEvents crs₂ i.val).map mapEv := by
    intro i
    have hBodyAlign : ∀ r : Fin n,
        (evBody crs₂ i.val r.val).map mapEv = evBody crs₁ (σ i).val (π_cr r).val := by
      intro r
      have hr₂ : r.val < crs₂.length := Nat.lt_of_lt_of_eq r.isLt h_cr.symm
      let cr₂ := crs₂[r.val]'hr₂
      let cr₁ := crs₁[(π_cr r).val]'(π_cr r).isLt
      have hcr_eq : cr₁ = mapCr σ_nat cr₂ := hπ_cr_spec r
      have hcU₂ : cr₂.cU < m := by
        have hb := (hBnd₂ cr₂ (List.getElem_mem hr₂)).1
        omega
      have hcO₂ : cr₂.cO < m := by
        have hb := (hBnd₂ cr₂ (List.getElem_mem hr₂)).2
        omega
      have h_beqU : (cr₂.cU == i.val) = (cr₁.cU == (σ i).val) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        have hcU₁ : cr₁.cU = (σ ⟨cr₂.cU, hcU₂⟩).val := by
          rw [hcr_eq]; simp [mapCr, σ_nat, hcU₂]
        rw [hcU₁]
        constructor
        · intro heq
          have hfin : (⟨cr₂.cU, hcU₂⟩ : Fin m) = i := Fin.ext heq
          exact congrArg (fun x => (σ x).val) hfin
        · intro heq
          have hfin : σ ⟨cr₂.cU, hcU₂⟩ = σ i := Fin.ext heq
          exact congrArg Fin.val (σ.injective hfin)
      have h_beqO : (cr₂.cO == i.val) = (cr₁.cO == (σ i).val) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        have hcO₁ : cr₁.cO = (σ ⟨cr₂.cO, hcO₂⟩).val := by
          rw [hcr_eq]; simp [mapCr, σ_nat, hcO₂]
        rw [hcO₁]
        constructor
        · intro heq
          have hfin : (⟨cr₂.cO, hcO₂⟩ : Fin m) = i := Fin.ext heq
          exact congrArg (fun x => (σ x).val) hfin
        · intro heq
          have hfin : σ ⟨cr₂.cO, hcO₂⟩ = σ i := Fin.ext heq
          exact congrArg Fin.val (σ.injective hfin)
      dsimp only [evBody]
      rw [List.getElem?_eq_getElem hr₂, List.getElem?_eq_getElem (π_cr r).isLt]
      change ((if cr₂.cU == i.val then [((cr₂.kU : ℝ) + cr₂.sU, r.val, 0, 2)] else []) ++
          (if cr₂.cO == i.val then
            [((cr₂.kO : ℝ) + cr₂.sO, r.val,
              if cr₂.isPos then 3 else 1, if cr₂.isPos then 1 else 3)]
           else [])).map mapEv =
        (if cr₁.cU == (σ i).val then [((cr₁.kU : ℝ) + cr₁.sU, (π_cr r).val, 0, 2)] else []) ++
        (if cr₁.cO == (σ i).val then
          [((cr₁.kO : ℝ) + cr₁.sO, (π_cr r).val,
            if cr₁.isPos then 3 else 1, if cr₁.isPos then 1 else 3)]
         else [])
      have hkU : cr₂.kU = cr₁.kU := by rw [hcr_eq]
      have hsU : cr₂.sU = cr₁.sU := by rw [hcr_eq]
      have hkO : cr₂.kO = cr₁.kO := by rw [hcr_eq]
      have hsO : cr₂.sO = cr₁.sO := by rw [hcr_eq]
      have hisP : cr₂.isPos = cr₁.isPos := by rw [hcr_eq]
      rw [h_beqU, h_beqO, hkU, hsU, hkO, hsO, hisP]
      cases (cr₁.cU == (σ i).val) <;> cases (cr₁.cO == (σ i).val) <;>
        simp [mapEv, r.isLt]

    let rawEvs₁ := (List.range n).flatMap (evBody crs₁ (σ i).val)
    let rawEvs₂ := (List.range crs₂.length).flatMap (evBody crs₂ i.val)
    have hRangeOfFn : List.range n = List.ofFn (fun r : Fin n => r.val) := by
      apply List.ext_getElem (by simp)
      intro k _ _; simp
    have hPermRaw : (rawEvs₂.map mapEv).Perm rawEvs₁ := by
      have hMapEq : rawEvs₂.map mapEv =
          (List.ofFn (fun r : Fin n => (π_cr r).val)).flatMap (evBody crs₁ (σ i).val) := by
        dsimp only [rawEvs₂]
        rw [h_cr, hRangeOfFn, List.ofFn_eq_map, List.ofFn_eq_map,
          List.flatMap_map, List.map_flatMap, List.flatMap_map]
        congr 1
        funext r
        exact hBodyAlign r
      rw [hMapEq]
      dsimp only [rawEvs₁]
      rw [hRangeOfFn]
      exact (Equiv.Perm.ofFn_comp_perm π_cr (fun r : Fin n => r.val)).flatMap
        (fun _ _ => List.Perm.refl _)

    have hBodyBr : ∀ (r : Fin n) (ev : ℝ × ℕ × ℕ × ℕ),
        ev ∈ evBody crs₁ (σ i).val r.val →
        ∃ b : Bool, br (crs₁[r.val]'r.isLt) b = ((σ i).val, ev.1) := by
      intro r ev hmem
      dsimp only [evBody] at hmem
      rw [List.getElem?_eq_getElem r.isLt] at hmem
      dsimp only at hmem
      rw [List.mem_append] at hmem
      rcases hmem with hU | hO
      · by_cases hcU : ((crs₁[r.val]'r.isLt).cU == (σ i).val) = true
        · simp only [hcU, ↓reduceIte, List.mem_singleton] at hU
          rw [beq_iff_eq] at hcU
          refine ⟨false, ?_⟩
          change ((crs₁[r.val]'r.isLt).cU,
            ((crs₁[r.val]'r.isLt).kU : ℝ) + (crs₁[r.val]'r.isLt).sU) = ((σ i).val, ev.1)
          rw [hU, hcU]
        · simp [hcU] at hU
      · by_cases hcO : ((crs₁[r.val]'r.isLt).cO == (σ i).val) = true
        · simp only [hcO, ↓reduceIte, List.mem_singleton] at hO
          rw [beq_iff_eq] at hcO
          refine ⟨true, ?_⟩
          change ((crs₁[r.val]'r.isLt).cO,
            ((crs₁[r.val]'r.isLt).kO : ℝ) + (crs₁[r.val]'r.isLt).sO) = ((σ i).val, ev.1)
          rw [hO, hcO]
        · simp [hcO] at hO

    have hNeRaw₁ : List.Pairwise (fun a b : ℝ × ℕ × ℕ × ℕ => a.1 ≠ b.1) rawEvs₁ := by
      have hRawFin : rawEvs₁ =
          (List.finRange n).flatMap (fun r : Fin n => evBody crs₁ (σ i).val r.val) := by
        dsimp only [rawEvs₁]
        rw [hRangeOfFn, List.ofFn_eq_map, List.flatMap_map]
      rw [hRawFin, List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro r _
        dsimp only [evBody]
        rw [List.getElem?_eq_getElem r.isLt]
        dsimp only
        rw [List.pairwise_append]
        refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, ?_⟩
        intro a ha b hb heq1
        have hbrA : br (crs₁[r.val]'r.isLt) false = ((σ i).val, a.1) := by
          by_cases hcU : ((crs₁[r.val]'r.isLt).cU == (σ i).val) = true
          · simp only [hcU, ↓reduceIte, List.mem_singleton] at ha
            rw [beq_iff_eq] at hcU
            change ((crs₁[r.val]'r.isLt).cU,
              ((crs₁[r.val]'r.isLt).kU : ℝ) + (crs₁[r.val]'r.isLt).sU) = ((σ i).val, a.1)
            rw [ha, hcU]
          · simp [hcU] at ha
        have hbrB : br (crs₁[r.val]'r.isLt) true = ((σ i).val, b.1) := by
          by_cases hcO : ((crs₁[r.val]'r.isLt).cO == (σ i).val) = true
          · simp only [hcO, ↓reduceIte, List.mem_singleton] at hb
            rw [beq_iff_eq] at hcO
            change ((crs₁[r.val]'r.isLt).cO,
              ((crs₁[r.val]'r.isLt).kO : ℝ) + (crs₁[r.val]'r.isLt).sO) = ((σ i).val, b.1)
            rw [hb, hcO]
          · simp [hcO] at hb
        have hbr : br (crs₁[r.val]'r.isLt) false = br (crs₁[r.val]'r.isLt) true := by
          rw [hbrA, hbrB, heq1]
        exact Bool.false_ne_true (hBranchInj r r false true hbr).2
      · refine (List.nodup_finRange n).imp ?_
        intro r₁ r₂ hne x hx y hy heq1
        obtain ⟨b₁, hb₁⟩ := hBodyBr r₁ x hx
        obtain ⟨b₂, hb₂⟩ := hBodyBr r₂ y hy
        have hbr : br (crs₁[r₁.val]'r₁.isLt) b₁ = br (crs₁[r₂.val]'r₂.isLt) b₂ := by
          rw [hb₁, hb₂, heq1]
        exact hne (hBranchInj r₁ r₂ b₁ b₂ hbr).1

    let evs₁ := compCrossingEvents crs₁ (σ i).val
    let evs₂ := compCrossingEvents crs₂ i.val
    have hPerm₁ : evs₁.Perm rawEvs₁ := List.mergeSort_perm rawEvs₁ polyEventLe
    have hPerm₂_raw : evs₂.Perm rawEvs₂ := List.mergeSort_perm rawEvs₂ polyEventLe
    have hPerm₂ : (evs₂.map mapEv).Perm rawEvs₁ :=
      (hPerm₂_raw.map mapEv).trans hPermRaw
    have hPerm₁₂ : evs₁.Perm (evs₂.map mapEv) := hPerm₁.trans hPerm₂.symm

    have hSymNe : ∀ {x y : ℝ × ℕ × ℕ × ℕ}, x.1 ≠ y.1 → y.1 ≠ x.1 :=
      fun {_ _} h => Ne.symm h
    have hNeEvs₁ : List.Pairwise (fun a b : ℝ × ℕ × ℕ × ℕ => a.1 ≠ b.1) evs₁ :=
      (List.Perm.pairwise_iff hSymNe hPerm₁).mpr hNeRaw₁
    have hNeMap₂ : List.Pairwise (fun a b : ℝ × ℕ × ℕ × ℕ => a.1 ≠ b.1) (evs₂.map mapEv) :=
      (List.Perm.pairwise_iff hSymNe hPerm₂).mpr hNeRaw₁
    have hNeEvs₂ : List.Pairwise (fun a b : ℝ × ℕ × ℕ × ℕ => a.1 ≠ b.1) evs₂ := by
      rw [List.pairwise_map] at hNeMap₂
      exact hNeMap₂

    have hSort₁ : List.Pairwise (fun a b => polyEventLe a b = true) evs₁ :=
      List.pairwise_mergeSort hEventTrans hEventTotal rawEvs₁
    have hSort₂ : List.Pairwise (fun a b => polyEventLe a b = true) evs₂ :=
      List.pairwise_mergeSort hEventTrans hEventTotal rawEvs₂

    have hLt₁ : List.Pairwise (fun a b : ℝ × ℕ × ℕ × ℕ => a.1 < b.1) evs₁ :=
      pairwise_and hEventStrict hSort₁ hNeEvs₁
    have hLt₂ : List.Pairwise (fun a b : ℝ × ℕ × ℕ × ℕ => a.1 < b.1) evs₂ :=
      pairwise_and hEventStrict hSort₂ hNeEvs₂
    have hLtMap₂ : List.Pairwise (fun a b : ℝ × ℕ × ℕ × ℕ => a.1 < b.1) (evs₂.map mapEv) := by
      rw [List.pairwise_map]
      exact hLt₂

    exact List.Perm.eq_of_pairwise
      (fun a b _ _ h1 h2 => (lt_asymm h1 h2).elim)
      hLt₁ hLtMap₂ hPerm₁₂

  exact ⟨hRay, hBnd₁, hBnd₂, h_cr, π_cr, hCrGeom, hEvSync⟩


theorem reindexed_link_of_extraction_sync : ∀ (polys₁ polys₂ : List (List R3)) (scs₁ scs₂ : List ℕ) (q : ℕ)
      (σ : Equiv.Perm (Fin polys₁.length)) (τ : ℕ → ℕ),
      τ 0 = 0 →
      Set.BijOn τ (Set.Icc 1 q) (Set.Icc 1 q) →
      polys₂ = List.ofFn (fun i : Fin polys₁.length => polys₁[(σ i).val]'(σ i).isLt) →
      scs₂ = List.ofFn (fun i : Fin polys₁.length => τ (scs₁.getD (σ i).val 0)) →
      PermutedPolysExtractionSync polys₁ polys₂ σ →
      IsReindexedCheckerboardLink
        (extractCheckerboardLink polys₁ scs₁ q)
        (extractCheckerboardLink polys₂ scs₂ q) :=
by
  intro polys₁ polys₂ scs₁ scs₂ q σ τ hτ0 hτBij hPolys₂ hScs₂ hSync
  rcases hSync with ⟨hRay, hBnd₁, hBnd₂, h_cr, π_cr, hCrMatch, hEvSync⟩

  
  have h_getD_range : ∀ {α : Type} (xs : List α) (d₀ : α),
      (if xs.isEmpty then [] else (List.range xs.length).map (fun idx => xs.getD idx d₀)) = xs := by
    intro α xs d₀
    cases xs with
    | nil => rfl
    | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        apply List.ext_getElem (by simp)
        intro idx h₁ h₂
        simp only [List.getElem_map, List.getElem_range]
        exact List.getD_eq_getElem (hd :: tl) d₀ h₂

  have h_cyc_perm : ∀ {α : Type} (xs : List α) (d₀ : α),
      (if xs.isEmpty then []
       else (List.range xs.length).map (fun idx => xs.getD ((idx + 1) % xs.length) d₀)).Perm xs := by
    intro α xs d₀
    cases xs with
    | nil => simp
    | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have h_eq : (List.range (tl.length + 1)).map
            (fun idx => (hd :: tl).getD ((idx + 1) % (tl.length + 1)) d₀) = tl ++ [hd] := by
          apply List.ext_getElem (by simp)
          intro idx h₁ h₂
          simp only [List.getElem_map, List.getElem_range]
          have h_idx_lt : idx < tl.length + 1 := by simpa using h₁
          by_cases hlt : idx < tl.length
          · have hmod : (idx + 1) % (tl.length + 1) = idx + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod, List.getD_eq_getElem (hd :: tl) d₀ (by simp; omega),
                List.getElem_append_left hlt]
            simp
          · have hidx_eq : idx = tl.length := by omega
            subst hidx_eq
            rw [Nat.mod_self, List.getD_eq_getElem (hd :: tl) d₀ (by simp),
                List.getElem_append_right (le_refl _)]
            simp
        rw [h_eq]
        exact List.perm_append_comm

  have h_perm_flatMap_congr : ∀ {α β : Type} (xs : List α) (f g : α → List β),
      (∀ x ∈ xs, (f x).Perm (g x)) → (xs.flatMap f).Perm (xs.flatMap g) := by
    intro α β xs f g hfg
    induction xs with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.flatMap_cons]
        exact (hfg hd (by simp)).append (ih (fun x hx => hfg x (by simp [hx])))

  have h_perm_flatMap_left : ∀ {α β : Type} {xs ys : List α} (f : α → List β),
      xs.Perm ys → (xs.flatMap f).Perm (ys.flatMap f) := by
    intro α β xs ys f hp
    induction hp with
    | nil => simp
    | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f x)
    | swap x y l =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right (l.flatMap f)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  have h_flatMap_comm_perm : ∀ {α β γ : Type} (l₁ : List α) (l₂ : List β) (H : α → β → List γ),
      (l₁.flatMap (fun a => l₂.flatMap (fun b => H a b))).Perm
      (l₂.flatMap (fun b => l₁.flatMap (fun a => H a b))) := by
    intro α β γ l₁ l₂ H
    induction l₁ with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.flatMap_cons]
        exact (ih.append_left (l₂.flatMap (fun b => H hd b))).trans
          (List.flatMap_append_perm l₂ (fun b => H hd b) (fun b => tl.flatMap (fun a => H a b)))

  have h_range_flatMap_beq : ∀ {γ : Type} (M c₀ : ℕ) (x : γ),
      c₀ < M → (List.range M).flatMap (fun c => if (c₀ == c) then [x] else []) = [x] := by
    intro γ M
    induction M with
    | zero => intro c₀ x hc₀; omega
    | succ M ih =>
        intro c₀ x hc₀
        rw [List.range_succ, List.flatMap_append]
        rcases eq_or_ne c₀ M with rfl | heq
        · have h_left : (List.range c₀).flatMap (fun c => if (c₀ == c) then [x] else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro c hc
            rw [List.mem_range] at hc
            have hne : c₀ ≠ c := by omega
            simp [hne]
          rw [h_left]
          simp
        · have hlt : c₀ < M := by omega
          rw [ih c₀ x hlt]
          simp [heq]

  have h_find_unique : ∀ {α : Type} (xs : List α) (pred : α → Bool) (x₀ : α),
      x₀ ∈ xs → pred x₀ = true → (∀ x ∈ xs, pred x = true → x = x₀) →
      xs.find? pred = some x₀ := by
    intro α xs pred x₀ hx₀ hp₀ huniq
    cases hf : xs.find? pred with
    | none =>
        have hsome : (xs.find? pred).isSome = true := List.find?_isSome.mpr ⟨x₀, hx₀, hp₀⟩
        rw [hf] at hsome
        simp at hsome
    | some y =>
        have hy_mem : y ∈ xs := List.mem_of_find?_eq_some hf
        have hy_pred : pred y = true := List.find?_some hf
        rw [huniq y hy_mem hy_pred]

  have h_perm_nodup_equiv : ∀ {α : Type} (xs ys : List α) (N : ℕ)
      (hxs : xs.length = N) (hys : ys.length = N),
      xs.Nodup → ys.Perm xs →
      ∃ φ : Equiv.Perm (Fin N),
        ∀ k : Fin N, xs[(φ k).val]'(hxs.symm ▸ (φ k).isLt) = ys[k.val]'(hys.symm ▸ k.isLt) := by
    intro α xs ys N hxs hys hnd hp
    have hys_nd : ys.Nodup := hp.nodup_iff.mpr hnd
    have hex : ∀ k : Fin N, ∃ i : Fin N,
        xs[i.val]'(hxs.symm ▸ i.isLt) = ys[k.val]'(hys.symm ▸ k.isLt) := by
      intro k
      have hmem : ys[k.val]'(hys.symm ▸ k.isLt) ∈ xs :=
        hp.mem_iff.mp (List.getElem_mem (hys.symm ▸ k.isLt))
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨i, hxs ▸ hi⟩, heq⟩
    let f : Fin N → Fin N := fun k => Classical.choose (hex k)
    have hf_spec : ∀ k : Fin N,
        xs[(f k).val]'(hxs.symm ▸ (f k).isLt) = ys[k.val]'(hys.symm ▸ k.isLt) :=
      fun k => Classical.choose_spec (hex k)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hfk
      have heq_xs : xs[(f k₁).val]'(hxs.symm ▸ (f k₁).isLt) =
          xs[(f k₂).val]'(hxs.symm ▸ (f k₂).isLt) := by
        congr 1
        exact congrArg Fin.val hfk
      rw [hf_spec k₁, hf_spec k₂] at heq_xs
      have hk_val : k₁.val = k₂.val := (hys_nd.getElem_inj_iff).mp heq_xs
      exact Fin.ext hk_val
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    refine ⟨Equiv.ofBijective f hf_bij, fun k => ?_⟩
    simpa [Equiv.ofBijective_apply] using hf_spec k

  have h_flatMap_four : ∀ {α : Type} (xs : List α) (f : α → List Bool),
      (∀ x, (f x).length = 4) →
      (xs.flatMap f).length = 4 * xs.length ∧
      ∀ (r : ℕ) (hr : r < xs.length) (j : ℕ), j < 4 →
        (xs.flatMap f).getD (4 * r + j) false = (f (xs[r]'hr)).getD j false := by
    intro α xs f hf
    induction xs with
    | nil =>
        refine ⟨by simp, fun r hr _ _ => ?_⟩
        simp at hr
    | cons hd tl ih =>
        obtain ⟨ih_len, ih_get⟩ := ih
        have hlen_cons : ((hd :: tl).flatMap f).length = 4 * (hd :: tl).length := by
          simp only [List.flatMap_cons, List.length_append, hf hd, ih_len, List.length_cons]
          omega
        refine ⟨hlen_cons, fun r hr j hj => ?_⟩
        have hr_tl : r < tl.length + 1 := by simpa using hr
        have hp_lt : 4 * r + j < ((hd :: tl).flatMap f).length := by
          rw [hlen_cons]; simp only [List.length_cons]; omega
        rw [List.getD_eq_getElem _ false hp_lt]
        simp only [List.flatMap_cons]
        cases r with
        | zero =>
            have hj_hd : 4 * 0 + j < (f hd).length := by rw [hf hd]; omega
            rw [List.getElem_append_left hj_hd]
            simp only [List.getElem_cons_zero]
            rw [List.getD_eq_getElem _ false (by rw [hf hd]; omega)]
            congr 1
            omega
        | succ r' =>
            have hr' : r' < tl.length := by omega
            have hge : (f hd).length ≤ 4 * (r' + 1) + j := by rw [hf hd]; omega
            rw [List.getElem_append_right hge]
            simp only [List.getElem_cons_succ]
            have h_sub_lt : 4 * (r' + 1) + j - (f hd).length < (tl.flatMap f).length := by
              rw [ih_len, hf hd]; omega
            have h_idx_tl : 4 * r' + j < (tl.flatMap f).length := by rw [ih_len]; omega
            have h_elem : (tl.flatMap f)[4 * (r' + 1) + j - (f hd).length]'h_sub_lt =
                (tl.flatMap f)[4 * r' + j]'h_idx_tl := by
              congr 1
              rw [hf hd]
              omega
            rw [h_elem, ← List.getD_eq_getElem _ false h_idx_tl]
            exact ih_get r' hr' j hj

  
  let compArcs : List RawPolyCrossing → List ℕ → ℕ → List (ℕ × ℕ × ℕ) :=
    fun crs scs c =>
      let evs := compCrossingEvents crs c
      if evs.isEmpty then []
      else
        (List.range evs.length).map (fun idx =>
          let evOut := evs.getD idx (0, 0, 0, 0)
          let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
          (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0))
  let allDirArcs_of : List (List R3) → List ℕ → List (ℕ × ℕ × ℕ) :=
    fun polys scs =>
      (List.range polys.length).flatMap (compArcs (rawPolyCrossings polys) scs)
  let portArc_of : List (List R3) → List ℕ → ℕ → ℕ :=
    fun polys scs p =>
      let allDirArcs := allDirArcs_of polys scs
      match (List.range allDirArcs.length).find? (fun k =>
        let e := allDirArcs.getD k (0, 0, 0)
        (e.1 == p) || (e.2.1 == p)) with
      | some k => k + 1
      | none => 0
  let d_cr : RawPolyCrossing := ⟨0, 0, 0, 0, 0, 0, (0, 0), (0, 0), (0, 0), true⟩

  
  have h_port_partition : ∀ (polys : List (List R3)) (scs : List ℕ) (q₀ : ℕ),
      (∀ cr ∈ rawPolyCrossings polys, cr.cU < polys.length ∧ cr.cO < polys.length) →
      let crs := rawPolyCrossings polys
      let n := crs.length
      let L := extractCheckerboardLink polys scs q₀
      let arcs := allDirArcs_of polys scs
      L.crossings.length = n ∧
      (∀ (r : Fin n) (hr : r.val < L.crossings.length),
        L.crossings[r.val]'hr =
          (portArc_of polys scs (4 * r.val),
           portArc_of polys scs (4 * r.val + 1),
           portArc_of polys scs (4 * r.val + 2),
           portArc_of polys scs (4 * r.val + 3),
           (crs[r.val]'r.isLt).isPos)) ∧
      arcs.length = 2 * n ∧
      (arcs.map Prod.fst).Nodup ∧
      (∀ p < 4 * n, ∃ k : Fin arcs.length,
        (arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p) ∧
      (∀ (p : ℕ) (k : Fin arcs.length), p < 4 * n →
        ((arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p) →
        portArc_of polys scs p = k.val + 1 ∧
        L.portSurfComp.getD p 0 = (arcs[k.val]'k.isLt).2.2) := by
    intro polys scs q₀ hBnd
    dsimp only
    let crs := rawPolyCrossings polys
    let n := crs.length
    let L := extractCheckerboardLink polys scs q₀
    let arcs := allDirArcs_of polys scs
    have hL_cr : L.crossings.length = n := by
      simp [L, extractCheckerboardLink, crs, n]
    have hL_cr_get : ∀ (r : Fin n) (hr : r.val < L.crossings.length),
        L.crossings[r.val]'hr =
          (portArc_of polys scs (4 * r.val),
           portArc_of polys scs (4 * r.val + 1),
           portArc_of polys scs (4 * r.val + 2),
           portArc_of polys scs (4 * r.val + 3),
           (crs[r.val]'r.isLt).isPos) := by
      intro r hr
      let f_cr := fun r₀ : ℕ =>
        let isPos := match crs[r₀]? with | some cr => cr.isPos | none => true
        (portArc_of polys scs (4 * r₀), portArc_of polys scs (4 * r₀ + 1),
         portArc_of polys scs (4 * r₀ + 2), portArc_of polys scs (4 * r₀ + 3), isPos)
      have hr_map : r.val < ((List.range n).map f_cr).length := by
        simp [r.isLt]
      change ((List.range n).map f_cr)[r.val]'hr_map = _
      rw [List.getElem_map, List.getElem_range]
      dsimp only [f_cr]
      rw [List.getElem?_eq_getElem r.isLt]

    have h_comp_fst : ∀ c : ℕ,
        (compArcs crs scs c).map Prod.fst =
          (compCrossingEvents crs c).map (fun ev => 4 * ev.2.1 + ev.2.2.2) := by
      intro c
      dsimp only [compArcs]
      cases hevs : compCrossingEvents crs c with
      | nil => rfl
      | cons hd tl =>
          conv_rhs => rw [← h_getD_range (hd :: tl) (0, 0, 0, 0)]
          simp [List.map_map]

    have h_comp_snd : ∀ c : ℕ,
        ((compArcs crs scs c).map (fun e => e.2.1)).Perm
           ((compCrossingEvents crs c).map (fun ev => 4 * ev.2.1 + ev.2.2.1)) := by
      intro c
      dsimp only [compArcs]
      cases hevs : compCrossingEvents crs c with
      | nil => simp
      | cons hd tl =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have h_lhs_eq : ((List.range (hd :: tl).length).map (fun idx =>
              let evOut := (hd :: tl).getD idx (0, 0, 0, 0)
              let evIn := (hd :: tl).getD ((idx + 1) % (hd :: tl).length) (0, 0, 0, 0)
              (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0))).map
                (fun e => e.2.1) =
              ((List.range (hd :: tl).length).map (fun idx =>
                (hd :: tl).getD ((idx + 1) % (hd :: tl).length) (0, 0, 0, 0))).map
                  (fun ev => 4 * ev.2.1 + ev.2.2.1) := by
            simp [List.map_map]
          rw [h_lhs_eq]
          have h1 := (h_cyc_perm (hd :: tl) (0, 0, 0, 0)).map
            (fun ev : ℝ × ℕ × ℕ × ℕ => 4 * ev.2.1 + ev.2.2.1)
          simpa using h1

    let rawEvCell : ℕ → ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun c r =>
      match crs[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
          (if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else [])
    let allEvs := (List.range polys.length).flatMap (compCrossingEvents crs)
    let targetEvs := (List.range n).flatMap (fun r =>
      let cr := crs.getD r d_cr
      [((cr.kU : ℝ) + cr.sU, r, 0, 2),
       ((cr.kO : ℝ) + cr.sO, r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)])

    have h_allEvs_perm : allEvs.Perm targetEvs := by
      have hp1 : allEvs.Perm ((List.range polys.length).flatMap
          (fun c => (List.range n).flatMap (rawEvCell c))) :=
        h_perm_flatMap_congr _ _ _ (fun c _ => List.mergeSort_perm _ _)
      have hp2 : ((List.range polys.length).flatMap
          (fun c => (List.range n).flatMap (rawEvCell c))).Perm
          ((List.range n).flatMap
            (fun r => (List.range polys.length).flatMap (fun c => rawEvCell c r))) :=
        h_flatMap_comm_perm (List.range polys.length) (List.range n) rawEvCell
      have hp3 : ((List.range n).flatMap
          (fun r => (List.range polys.length).flatMap (fun c => rawEvCell c r))).Perm targetEvs := by
        apply h_perm_flatMap_congr
        intro r hr
        rw [List.mem_range] at hr
        have h_getD : crs[r]'hr = crs.getD r d_cr := (List.getD_eq_getElem crs d_cr hr).symm
        have h_mem_cr : crs.getD r d_cr ∈ crs := by
          rw [← h_getD]
          exact List.getElem_mem hr
        obtain ⟨hcU, hcO⟩ := hBnd _ h_mem_cr
        dsimp only [rawEvCell]
        simp only [List.getElem?_eq_getElem hr, h_getD]
        let cr := crs.getD r d_cr
        have h_split := (List.flatMap_append_perm (List.range polys.length)
          (fun c => if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else [])
          (fun c => if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)]
           else [])).symm
        rw [h_range_flatMap_beq polys.length cr.cU _ hcU,
            h_range_flatMap_beq polys.length cr.cO _ hcO] at h_split
        exact h_split
      exact hp1.trans (hp2.trans hp3)

    let fOut : ℕ → List ℕ := fun r =>
      [4 * r + 2, 4 * r + (if (crs.getD r d_cr).isPos then 1 else 3)]
    let fIn : ℕ → List ℕ := fun r =>
      [4 * r + 0, 4 * r + (if (crs.getD r d_cr).isPos then 3 else 1)]
    let targetOut := (List.range n).flatMap fOut
    let targetIn := (List.range n).flatMap fIn
    let outPorts := arcs.map Prod.fst
    let inPorts := arcs.map (fun e => e.2.1)

    have h_out_perm : outPorts.Perm targetOut := by
      have h1 : outPorts = allEvs.map (fun ev => 4 * ev.2.1 + ev.2.2.2) := by
        dsimp only [outPorts, arcs, allDirArcs_of, allEvs]
        rw [List.map_flatMap, List.map_flatMap]
        congr 1
        funext c
        exact h_comp_fst c
      have h2 : targetEvs.map (fun ev => 4 * ev.2.1 + ev.2.2.2) = targetOut := by
        dsimp only [targetEvs, targetOut, fOut]
        rw [List.map_flatMap]
        rfl
      rw [h1, ← h2]
      exact h_allEvs_perm.map _

    have h_in_perm : inPorts.Perm targetIn := by
      have h1 : inPorts.Perm (allEvs.map (fun ev => 4 * ev.2.1 + ev.2.2.1)) := by
        dsimp only [inPorts, arcs, allDirArcs_of, allEvs]
        rw [List.map_flatMap, List.map_flatMap]
        exact h_perm_flatMap_congr _ _ _ (fun c _ => h_comp_snd c)
      have h2 : targetEvs.map (fun ev => 4 * ev.2.1 + ev.2.2.1) = targetIn := by
        dsimp only [targetEvs, targetIn, fIn]
        rw [List.map_flatMap]
        rfl
      exact h1.trans (h2 ▸ h_allEvs_perm.map _)

    have h_fOut_ind : ∀ k : ℕ,
        ((List.range k).flatMap fOut).length = 2 * k ∧
        (∀ x ∈ (List.range k).flatMap fOut, x < 4 * k) ∧
        ((List.range k).flatMap fOut).Nodup := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          obtain ⟨ih_len, ih_lt, ih_nd⟩ := ih
          rw [List.range_succ, List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have h_fk_len : (fOut k).length = 2 := by simp [fOut]
          have h_fk_nd : (fOut k).Nodup := by
            dsimp only [fOut]
            cases (crs.getD k d_cr).isPos <;> simp
          refine ⟨by rw [List.length_append, ih_len, h_fk_len]; omega, ?_, ?_⟩
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · have := ih_lt x hx; omega
            · dsimp only [fOut] at hx
              cases hpos : (crs.getD k d_cr).isPos <;> rw [hpos] at hx <;> simp at hx <;> omega
          · rw [List.nodup_append]
            refine ⟨ih_nd, h_fk_nd, fun a ha b hb hab => ?_⟩
            have ha_lt := ih_lt a ha
            have hb_ge : 4 * k ≤ b := by
              dsimp only [fOut] at hb
              cases hpos : (crs.getD k d_cr).isPos <;> rw [hpos] at hb <;> simp at hb <;> omega
            omega

    have h_fIn_ind : ∀ k : ℕ,
        (∀ x ∈ (List.range k).flatMap fIn, x < 4 * k) ∧
        ((List.range k).flatMap fIn).Nodup := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          obtain ⟨ih_lt, ih_nd⟩ := ih
          rw [List.range_succ, List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have h_fk_nd : (fIn k).Nodup := by
            dsimp only [fIn]
            cases (crs.getD k d_cr).isPos <;> simp
          refine ⟨?_, ?_⟩
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · have := ih_lt x hx; omega
            · dsimp only [fIn] at hx
              cases hpos : (crs.getD k d_cr).isPos <;> rw [hpos] at hx <;> simp at hx <;> omega
          · rw [List.nodup_append]
            refine ⟨ih_nd, h_fk_nd, fun a ha b hb hab => ?_⟩
            have ha_lt := ih_lt a ha
            have hb_ge : 4 * k ≤ b := by
              dsimp only [fIn] at hb
              cases hpos : (crs.getD k d_cr).isPos <;> rw [hpos] at hb <;> simp at hb <;> omega
            omega

    have h_target_disj : ∀ x ∈ targetOut, ∀ y ∈ targetIn, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      dsimp only [targetOut, targetIn] at hx hy
      rw [List.mem_flatMap] at hx hy
      rcases hx with ⟨r₁, _, hx₁⟩
      rcases hy with ⟨r₂, _, hy₂⟩
      have hr₁ : x / 4 = r₁ := by
        dsimp only [fOut] at hx₁
        cases hpos₁ : (crs.getD r₁ d_cr).isPos <;> rw [hpos₁] at hx₁ <;> simp at hx₁ <;> omega
      have hr₂ : x / 4 = r₂ := by
        dsimp only [fIn] at hy₂
        cases hpos₂ : (crs.getD r₂ d_cr).isPos <;> rw [hpos₂] at hy₂ <;> simp at hy₂ <;> omega
      have hreq : r₂ = r₁ := hr₂.symm.trans hr₁
      rw [hreq] at hy₂
      dsimp only [fOut, fIn] at hx₁ hy₂
      cases hpos : (crs.getD r₁ d_cr).isPos <;> rw [hpos] at hx₁ hy₂ <;> simp at hx₁ hy₂ <;> omega

    have h_arcs_len : arcs.length = 2 * n := by
      have h1 : outPorts.length = targetOut.length := h_out_perm.length_eq
      simp only [outPorts, List.length_map] at h1
      exact h1.trans (h_fOut_ind n).1

    have h_out_nd : outPorts.Nodup := h_out_perm.nodup_iff.mpr (h_fOut_ind n).2.2
    have h_in_nd : inPorts.Nodup := h_in_perm.nodup_iff.mpr (h_fIn_ind n).2
    have h_out_in_disj : ∀ x ∈ outPorts, ∀ y ∈ inPorts, x ≠ y :=
      fun x hx y hy => h_target_disj x (h_out_perm.mem_iff.mp hx) y (h_in_perm.mem_iff.mp hy)

    have h_ex : ∀ p < 4 * n, ∃ k : Fin arcs.length,
        (arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p := by
      intro p hp
      let r := p / 4
      have hr_lt : r < n := by omega
      have hp_mem_tgt : p ∈ targetOut ∨ p ∈ targetIn := by
        have h_local : p ∈ fOut r ∨ p ∈ fIn r := by
          dsimp only [fOut, fIn, r]
          cases (crs.getD (p / 4) d_cr).isPos <;> simp <;> omega
        rcases h_local with h_o | h_i
        · left; exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr_lt, h_o⟩
        · right; exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr_lt, h_i⟩
      rcases hp_mem_tgt with hp_o | hp_i
      · have hp_out : p ∈ outPorts := h_out_perm.mem_iff.mpr hp_o
        obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hp_out
        simp only [outPorts, List.length_map, List.getElem_map] at hk hk_eq
        exact ⟨⟨k, hk⟩, Or.inl hk_eq⟩
      · have hp_in : p ∈ inPorts := h_in_perm.mem_iff.mpr hp_i
        obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hp_in
        simp only [inPorts, List.length_map, List.getElem_map] at hk hk_eq
        exact ⟨⟨k, hk⟩, Or.inr hk_eq⟩

    have h_uniq : ∀ (p : ℕ) (k₁ k₂ : Fin arcs.length),
        ((arcs[k₁.val]'k₁.isLt).1 = p ∨ (arcs[k₁.val]'k₁.isLt).2.1 = p) →
        ((arcs[k₂.val]'k₂.isLt).1 = p ∨ (arcs[k₂.val]'k₂.isLt).2.1 = p) →
        k₁ = k₂ := by
      intro p k₁ k₂ h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · have heq : outPorts[k₁.val]'(by simp [outPorts]) =
            outPorts[k₂.val]'(by simp [outPorts]) := by
          simp [outPorts, h₁, h₂]
        exact Fin.ext ((h_out_nd.getElem_inj_iff).mp heq)
      · exfalso
        have hm₁ : p ∈ outPorts := by
          rw [← h₁]; exact List.mem_map_of_mem (List.getElem_mem k₁.isLt)
        have hm₂ : p ∈ inPorts := by
          rw [← h₂]; exact List.mem_map_of_mem (List.getElem_mem k₂.isLt)
        exact h_out_in_disj p hm₁ p hm₂ rfl
      · exfalso
        have hm₂ : p ∈ outPorts := by
          rw [← h₂]; exact List.mem_map_of_mem (List.getElem_mem k₂.isLt)
        have hm₁ : p ∈ inPorts := by
          rw [← h₁]; exact List.mem_map_of_mem (List.getElem_mem k₁.isLt)
        exact h_out_in_disj p hm₂ p hm₁ rfl
      · have heq : inPorts[k₁.val]'(by simp [inPorts]) =
            inPorts[k₂.val]'(by simp [inPorts]) := by
          simp [inPorts, h₁, h₂]
        exact Fin.ext ((h_in_nd.getElem_inj_iff).mp heq)

    have h_eval : ∀ (p : ℕ) (k : Fin arcs.length), p < 4 * n →
        ((arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p) →
        portArc_of polys scs p = k.val + 1 ∧
        L.portSurfComp.getD p 0 = (arcs[k.val]'k.isLt).2.2 := by
      intro p k hp hmatch
      have h_pred_true : ∀ e : ℕ × ℕ × ℕ, ((e.1 == p) || (e.2.1 == p)) = true ↔ (e.1 = p ∨ e.2.1 = p) := by
        intro e
        simp [Bool.or_eq_true]
      have h_find_idx : (List.range arcs.length).find? (fun k_nat =>
          let e := arcs.getD k_nat (0, 0, 0)
          (e.1 == p) || (e.2.1 == p)) = some k.val := by
        apply h_find_unique
        · exact List.mem_range.mpr k.isLt
        · dsimp only
          rw [List.getD_eq_getElem arcs (0, 0, 0) k.isLt]
          exact (h_pred_true _).mpr hmatch
        · intro k' hk' hpred'
          rw [List.mem_range] at hk'
          dsimp only at hpred'
          rw [List.getD_eq_getElem arcs (0, 0, 0) hk'] at hpred'
          have hm' := (h_pred_true _).mp hpred'
          exact congrArg Fin.val (h_uniq p ⟨k', hk'⟩ k hm' hmatch)
      have h_portArc : portArc_of polys scs p = k.val + 1 := by
        dsimp only [portArc_of]
        change (match (List.range arcs.length).find? (fun k_nat =>
          let e := arcs.getD k_nat (0, 0, 0)
          (e.1 == p) || (e.2.1 == p)) with
          | some k => k + 1 | none => 0) = k.val + 1
        rw [h_find_idx]
      have h_find_elem : arcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) =
          some (arcs[k.val]'k.isLt) := by
        apply h_find_unique
        · exact List.getElem_mem k.isLt
        · exact (h_pred_true _).mpr hmatch
        · intro e he hpred_e
          obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp he
          have hm' := (h_pred_true _).mp hpred_e
          have hkeq : k' = k.val := congrArg Fin.val (h_uniq p ⟨k', hk'⟩ k hm' hmatch)
          congr 1
      have h_portSurf : L.portSurfComp.getD p 0 = (arcs[k.val]'k.isLt).2.2 := by
        let portSurfFn := fun p₀ : ℕ =>
          match arcs.find? (fun e => (e.1 == p₀) || (e.2.1 == p₀)) with
          | some e => e.2.2
          | none => 0
        have hp_len : p < ((List.range (4 * n)).map portSurfFn).length := by
          simp [hp]
        change ((List.range (4 * n)).map portSurfFn).getD p 0 = _
        rw [List.getD_eq_getElem _ 0 hp_len, List.getElem_map, List.getElem_range]
        dsimp only [portSurfFn]
        rw [h_find_elem]
      exact ⟨h_portArc, h_portSurf⟩

    exact ⟨hL_cr, hL_cr_get, h_arcs_len, h_out_nd, h_ex, h_eval⟩

  
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  let n := crs₁.length
  let m := polys₁.length
  let L₁ := extractCheckerboardLink polys₁ scs₁ q
  let L₂ := extractCheckerboardLink polys₂ scs₂ q
  let arcs₁ := allDirArcs_of polys₁ scs₁
  let arcs₂ := allDirArcs_of polys₂ scs₂

  obtain ⟨hL₁_cr, hCrForm₁, hArcs₁_len, hArcs₁_nd, _, hEval₁⟩ :=
    h_port_partition polys₁ scs₁ q hBnd₁
  obtain ⟨hL₂_cr_raw, hCrForm₂, hArcs₂_len_raw, _, hEx₂_raw, hEval₂_raw⟩ :=
    h_port_partition polys₂ scs₂ q hBnd₂
  have hL₂_cr : L₂.crossings.length = n := hL₂_cr_raw.trans h_cr
  have hArcs₂_len : arcs₂.length = 2 * n := hArcs₂_len_raw.trans (congrArg (2 * ·) h_cr)

  
  have hPolys₂_len : polys₂.length = m := by simp [hPolys₂, m]
  have hScs₂_getD : ∀ i : Fin m, scs₂.getD i.val 0 = τ (scs₁.getD (σ i).val 0) := by
    intro i
    have hi : i.val < scs₂.length := by simp [hScs₂, m, i.isLt]
    rw [List.getD_eq_getElem scs₂ 0 hi]
    simp [hScs₂]

  have h_ev₂_bounds : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
      ev ∈ compCrossingEvents crs₂ c → ev.2.1 < n ∧ ev.2.2.1 < 4 ∧ ev.2.2.2 < 4 := by
    intro c ev hev
    have hev_raw := (List.mergeSort_perm _ polyEventLe).mem_iff.mp hev
    rw [List.mem_flatMap] at hev_raw
    rcases hev_raw with ⟨r, hr_mem, hev_r⟩
    rw [List.mem_range] at hr_mem
    have hr_n : r < n := Nat.lt_of_lt_of_eq hr_mem h_cr
    rw [List.getElem?_eq_getElem hr_mem, List.mem_append] at hev_r
    rcases hev_r with hU | hO
    · by_cases hcU : (crs₂[r]'hr_mem).cU == c
      · simp [hcU] at hU
        subst hU
        exact ⟨hr_n, by simp, by simp⟩
      · simp [hcU] at hU
    · by_cases hcO : (crs₂[r]'hr_mem).cO == c
      · simp [hcO] at hO
        subst hO
        cases (crs₂[r]'hr_mem).isPos <;> exact ⟨hr_n, by simp, by simp⟩
      · simp [hcO] at hO

  let β_cr : ℕ → ℕ := fun p =>
    if h : p / 4 < n then 4 * (π_cr ⟨p / 4, h⟩).val + p % 4 else p

  have hβ_cr_eval : ∀ (r₀ : ℕ) (hr₀ : r₀ < n) (j : ℕ), j < 4 →
      β_cr (4 * r₀ + j) = 4 * (π_cr ⟨r₀, hr₀⟩).val + j := by
    intro r₀ hr₀ j hj
    dsimp only [β_cr]
    have hdiv : (4 * r₀ + j) / 4 = r₀ := by omega
    have hmod : (4 * r₀ + j) % 4 = j := by omega
    have hcond : (4 * r₀ + j) / 4 < n := by omega
    rw [dif_pos hcond, hmod]
    have hfin : (⟨(4 * r₀ + j) / 4, hcond⟩ : Fin n) = ⟨r₀, hr₀⟩ := Fin.ext hdiv
    rw [hfin]

  let mapEv : ℝ × ℕ × ℕ × ℕ → ℝ × ℕ × ℕ × ℕ := fun ev =>
    (ev.1, if hr : ev.2.1 < n then (π_cr ⟨ev.2.1, hr⟩).val else ev.2.1, ev.2.2.1, ev.2.2.2)

  have h_compArcs_sync : ∀ i : Fin m,
      (compArcs crs₂ scs₂ i.val).map (fun e => (β_cr e.1, β_cr e.2.1, e.2.2)) =
      (compArcs crs₁ scs₁ (σ i).val).map (fun e => (e.1, e.2.1, τ e.2.2)) := by
    intro i
    dsimp only [compArcs]
    have h_ev_eq : compCrossingEvents crs₁ (σ i).val =
        (compCrossingEvents crs₂ i.val).map mapEv := hEvSync i
    rw [h_ev_eq]
    cases hevs₂ : compCrossingEvents crs₂ i.val with
    | nil => simp
    | cons hd tl =>
        simp only [List.isEmpty_map, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.length_map, List.length_cons, List.map_map]
        apply List.ext_getElem (by simp)
        intro idx h₁ h₂
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        have h_idx_lt : idx < tl.length + 1 := by simpa using h₁
        let idx' := (idx + 1) % (tl.length + 1)
        have h_idx'_lt : idx' < tl.length + 1 := Nat.mod_lt _ (by omega)
        have h_getD_out₂ : (hd :: tl).getD idx (0, 0, 0, 0) = (hd :: tl)[idx]'(by simp; omega) :=
          List.getD_eq_getElem (hd :: tl) (0, 0, 0, 0) (by simp; omega)
        have h_getD_in₂ : (hd :: tl).getD idx' (0, 0, 0, 0) = (hd :: tl)[idx']'(by simp; omega) :=
          List.getD_eq_getElem (hd :: tl) (0, 0, 0, 0) (by simp; omega)
        have h_getD_out₁ : ((hd :: tl).map mapEv).getD idx (0, 0, 0, 0) =
            mapEv ((hd :: tl)[idx]'(by simp; omega)) := by
          rw [List.getD_eq_getElem _ (0, 0, 0, 0) (by simp; omega), List.getElem_map]
        have h_getD_in₁ : ((hd :: tl).map mapEv).getD idx' (0, 0, 0, 0) =
            mapEv ((hd :: tl)[idx']'(by simp; omega)) := by
          rw [List.getD_eq_getElem _ (0, 0, 0, 0) (by simp; omega), List.getElem_map]
        rw [h_getD_out₂, h_getD_in₂, h_getD_out₁, h_getD_in₁, hScs₂_getD i]
        let evOut := (hd :: tl)[idx]'(by simp; omega)
        let evIn := (hd :: tl)[idx']'(by simp; omega)
        have hm_out : evOut ∈ compCrossingEvents crs₂ i.val := by
          rw [hevs₂]; exact List.getElem_mem _
        have hm_in : evIn ∈ compCrossingEvents crs₂ i.val := by
          rw [hevs₂]; exact List.getElem_mem _
        obtain ⟨hr_out, _, hj_out⟩ := h_ev₂_bounds i.val evOut hm_out
        obtain ⟨hr_in, hj_in, _⟩ := h_ev₂_bounds i.val evIn hm_in
        dsimp only [mapEv]
        rw [dif_pos hr_out, dif_pos hr_in,
            hβ_cr_eval evOut.2.1 hr_out evOut.2.2.2 hj_out,
            hβ_cr_eval evIn.2.1 hr_in evIn.2.2.1 hj_in]

  have h_range_finRange : ∀ k : ℕ, List.range k = (List.finRange k).map Fin.val := by
    intro k
    apply List.ext_getElem (by simp)
    intro idx _ _; simp

  let A₁ := arcs₁.map (fun e => (e.1, e.2.1, τ e.2.2))
  let A₂ := arcs₂.map (fun e => (β_cr e.1, β_cr e.2.1, e.2.2))
  have hA_perm : A₂.Perm A₁ := by
    have hA₂_eq : A₂ = (((List.finRange m).map σ).flatMap (fun j : Fin m =>
        (compArcs crs₁ scs₁ j.val).map (fun e => (e.1, e.2.1, τ e.2.2)))) := by
      dsimp only [A₂, arcs₂, allDirArcs_of]
      rw [hPolys₂_len, h_range_finRange m, List.map_flatMap, List.flatMap_map, List.flatMap_map]
      congr 1
      funext i
      exact h_compArcs_sync i
    have hA₁_eq : A₁ = ((List.finRange m).flatMap (fun j : Fin m =>
        (compArcs crs₁ scs₁ j.val).map (fun e => (e.1, e.2.1, τ e.2.2)))) := by
      dsimp only [A₁, arcs₁, allDirArcs_of]
      rw [h_range_finRange m, List.map_flatMap, List.flatMap_map]
    rw [hA₂_eq, hA₁_eq]
    exact h_perm_flatMap_left _ (Equiv.Perm.map_finRange_perm σ)

  have hA₁_nd : A₁.Nodup := by
    have hfst : A₁.map Prod.fst = arcs₁.map Prod.fst := by
      simp [A₁, List.map_map]
    exact List.Nodup.of_map Prod.fst (hfst ▸ hArcs₁_nd)
  have hA₁_len : A₁.length = 2 * n := (List.length_map _).trans hArcs₁_len
  have hA₂_len : A₂.length = 2 * n := (List.length_map _).trans hArcs₂_len

  obtain ⟨ψ, hψ_spec⟩ := h_perm_nodup_equiv A₁ A₂ (2 * n) hA₁_len hA₂_len hA₁_nd hA_perm

  let π_arc : ℕ → ℕ := fun a =>
    if ha : 1 ≤ a ∧ a ≤ 2 * n then (ψ.symm ⟨a - 1, by omega⟩).val + 1 else a

  have hBij_arc : Set.BijOn π_arc (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rw [Set.mem_Icc] at ha ⊢
      dsimp only [π_arc]
      rw [dif_pos ha]
      have hlt := (ψ.symm ⟨a - 1, by omega⟩).isLt
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Set.mem_Icc] at ha₁ ha₂
      dsimp only [π_arc] at heq
      rw [dif_pos ha₁, dif_pos ha₂] at heq
      have hval : (ψ.symm ⟨a₁ - 1, by omega⟩).val = (ψ.symm ⟨a₂ - 1, by omega⟩).val := by omega
      have hfin := ψ.symm.injective (Fin.ext hval)
      have hsub := congrArg Fin.val hfin
      dsimp only at hsub
      omega
    · intro b hb
      rw [Set.mem_Icc] at hb
      let k : Fin (2 * n) := ⟨b - 1, by omega⟩
      let a := (ψ k).val + 1
      have ha_mem : a ∈ Set.Icc 1 (2 * n) := by
        rw [Set.mem_Icc]
        have := (ψ k).isLt
        omega
      refine ⟨a, ha_mem, ?_⟩
      dsimp only [π_arc]
      rw [dif_pos (Set.mem_Icc.mp ha_mem)]
      have hfin_eq : (⟨a - 1, by omega⟩ : Fin (2 * n)) = ψ k := by
        ext; dsimp [a]
      rw [hfin_eq, ψ.symm_apply_apply]
      dsimp [k]
      omega

  have hπ_arc_apply : ∀ k : Fin (2 * n), π_arc ((ψ k).val + 1) = k.val + 1 := by
    intro k
    have hcond : 1 ≤ (ψ k).val + 1 ∧ (ψ k).val + 1 ≤ 2 * n := by
      have := (ψ k).isLt
      omega
    dsimp only [π_arc]
    rw [dif_pos hcond]
    have hfin_eq : (⟨(ψ k).val + 1 - 1, by omega⟩ : Fin (2 * n)) = ψ k := by
      ext; simp
    rw [hfin_eq, ψ.symm_apply_apply]

  
  have hRayEq : rayColor polys₂ = rayColor polys₁ := funext hRay
  have hGermEq : ∀ (x₀ v : ℝ × ℝ), rayGermColor polys₂ x₀ v = rayGermColor polys₁ x₀ v := by
    intro x₀ v
    unfold rayGermColor
    rw [hRayEq]

  let crColors : List (List R3) → RawPolyCrossing → List Bool := fun polys cr =>
    let r0 := (-cr.du.1, -cr.du.2)
    let r2 := cr.du
    let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
    let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
    let rays := [r0, r1, r2, r3]
    (List.range 4).map (fun j =>
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2))

  obtain ⟨hCC₁_len_raw, hCC₁_get⟩ := h_flatMap_four crs₁ (crColors polys₁) (fun _ => by simp [crColors])
  obtain ⟨hCC₂_len_raw, hCC₂_get⟩ := h_flatMap_four crs₂ (crColors polys₂) (fun _ => by simp [crColors])

  have hL₂_cc_len : L₂.cornerColor.length = 4 * n := by
    change (crs₂.flatMap (crColors polys₂)).length = 4 * n
    rw [hCC₂_len_raw, h_cr]

  have hCC_sync : ∀ r : Fin n, ∀ j < 4,
      L₂.cornerColor.getD (4 * r.val + j) false =
        L₁.cornerColor.getD (4 * (π_cr r).val + j) false := by
    intro r j hj
    have hr₂ : r.val < crs₂.length := Nat.lt_of_lt_of_eq r.isLt h_cr.symm
    change (crs₂.flatMap (crColors polys₂)).getD (4 * r.val + j) false =
      (crs₁.flatMap (crColors polys₁)).getD (4 * (π_cr r).val + j) false
    rw [hCC₂_get r.val hr₂ j hj, hCC₁_get (π_cr r).val (π_cr r).isLt j hj]
    obtain ⟨h_pt, h_du, h_do, h_pos⟩ := hCrMatch r
    have h_col_eq : crColors polys₂ (crs₂[r.val]'hr₂) =
        crColors polys₁ (crs₁[(π_cr r).val]'(π_cr r).isLt) := by
      dsimp only [crColors, crs₁, crs₂]
      rw [h_pt, h_du, h_do, h_pos]
      simp only [hGermEq]
    rw [h_col_eq]

  let freeComps₁ := (List.range m).filter (fun c => (compCrossingEvents crs₁ c).isEmpty)
  let freeComps₂ := (List.range polys₂.length).filter (fun c => (compCrossingEvents crs₂ c).isEmpty)
  let σ_nat : ℕ → ℕ := fun c => if hc : c < m then (σ ⟨c, hc⟩).val else c

  have h_free_perm : (freeComps₂.map σ_nat).Perm freeComps₁ := by
    have hf₂_eq : freeComps₂.map σ_nat =
        (((List.finRange m).map σ).filter
          (fun j : Fin m => (compCrossingEvents crs₁ j.val).isEmpty)).map Fin.val := by
      dsimp only [freeComps₂]
      rw [hPolys₂_len, h_range_finRange m, List.filter_map, List.map_map]
      have h_pred : ((fun c => (compCrossingEvents crs₂ c).isEmpty) ∘ Fin.val) =
          (fun i : Fin m => (compCrossingEvents crs₁ (σ i).val).isEmpty) := by
        funext i
        dsimp only [Function.comp_apply]
        rw [hEvSync i, List.isEmpty_map]
      have h_fn : (σ_nat ∘ Fin.val) = (fun i : Fin m => (σ i).val) := by
        funext i
        simp [σ_nat, i.isLt]
      rw [h_pred, h_fn, List.filter_map, List.map_map]
      rfl
    have hf₁_eq : freeComps₁ =
        ((List.finRange m).filter
          (fun j : Fin m => (compCrossingEvents crs₁ j.val).isEmpty)).map Fin.val := by
      dsimp only [freeComps₁]
      rw [h_range_finRange m, List.filter_map]
      rfl
    rw [hf₂_eq, hf₁_eq]
    exact ((Equiv.Perm.map_finRange_perm σ).filter _).map Fin.val

  have h_fc₂_len : freeComps₂.length = freeComps₁.length := by
    have h1 := h_free_perm.length_eq
    simpa using h1
  have h_nf : L₂.numFree = L₁.numFree := h_fc₂_len

  have hfc₁_nd : freeComps₁.Nodup := List.nodup_range.filter _
  have hfc₁_len : freeComps₁.length = L₁.numFree := rfl
  have hfc₂_map_len : (freeComps₂.map σ_nat).length = L₁.numFree := by
    rw [List.length_map]; exact h_fc₂_len

  obtain ⟨π_free, hπ_free_spec⟩ :=
    h_perm_nodup_equiv freeComps₁ (freeComps₂.map σ_nat) L₁.numFree hfc₁_len hfc₂_map_len hfc₁_nd h_free_perm

  let freeColFn : List (List R3) → ℕ → Bool := fun polys c =>
    let P := polys.getD c []
    let a := projXY (P.getD 0 0)
    let b := projXY (P.getD 1 0)
    rayGermColor polys ((a.1 + b.1) / 2, (a.2 + b.2) / 2) (b.2 - a.2, -(b.1 - a.1))

  have hFRC : L₂.freeRightColor = List.ofFn (fun u : Fin L₁.numFree =>
      L₁.freeRightColor.getD (π_free u).val false) := by
    change freeComps₂.map (freeColFn polys₂) =
      List.ofFn (fun u : Fin L₁.numFree => (freeComps₁.map (freeColFn polys₁)).getD (π_free u).val false)
    apply List.ext_getElem
    · simp [h_fc₂_len, hfc₁_len]
    · intro u_idx hu₁ hu₂
      simp only [List.getElem_ofFn, List.getElem_map]
      have hu_nf : u_idx < L₁.numFree := by simpa using hu₂
      let u : Fin L₁.numFree := ⟨u_idx, hu_nf⟩
      have hu_fc₂ : u_idx < freeComps₂.length := by simpa using hu₁
      let c₂ := freeComps₂[u_idx]'hu_fc₂
      have hc₂_mem : c₂ ∈ freeComps₂ := List.getElem_mem hu_fc₂
      have hc₂_lt : c₂ < m := by
        rw [List.mem_filter, List.mem_range, hPolys₂_len] at hc₂_mem
        exact hc₂_mem.1
      let i_u : Fin m := ⟨c₂, hc₂_lt⟩
      have hlt_fc₁ : (π_free u).val < freeComps₁.length := (π_free u).isLt
      have hc₁_eq : freeComps₁[(π_free u).val]'hlt_fc₁ = (σ i_u).val := by
        have h := hπ_free_spec u
        rw [List.getElem_map] at h
        exact h.trans (by dsimp [σ_nat, c₂, i_u, u]; rw [dif_pos hc₂_lt])
      have hlt_map₁ : (π_free u).val < (freeComps₁.map (freeColFn polys₁)).length := by
        rw [List.length_map]; exact hlt_fc₁
      rw [List.getD_eq_getElem _ false hlt_map₁, List.getElem_map]
      change freeColFn polys₂ c₂ = freeColFn polys₁ (freeComps₁[(π_free u).val]'hlt_fc₁)
      rw [hc₁_eq]
      have hP_eq : polys₂.getD c₂ [] = polys₁.getD (σ i_u).val [] := by
        rw [List.getD_eq_getElem polys₂ [] (hPolys₂_len.symm ▸ hc₂_lt),
            List.getD_eq_getElem polys₁ [] (σ i_u).isLt]
        subst hPolys₂
        simp [i_u, c₂]
      dsimp only [freeColFn]
      rw [hP_eq, hGermEq]

  have hFSC : L₂.freeSurfComp = List.ofFn (fun u : Fin L₁.numFree =>
      τ (L₁.freeSurfComp.getD (π_free u).val 0)) := by
    change freeComps₂.map (fun c => scs₂.getD c 0) =
      List.ofFn (fun u : Fin L₁.numFree =>
        τ ((freeComps₁.map (fun c => scs₁.getD c 0)).getD (π_free u).val 0))
    apply List.ext_getElem
    · simp [h_fc₂_len, hfc₁_len]
    · intro u_idx hu₁ hu₂
      simp only [List.getElem_ofFn, List.getElem_map]
      have hu_nf : u_idx < L₁.numFree := by simpa using hu₂
      let u : Fin L₁.numFree := ⟨u_idx, hu_nf⟩
      have hu_fc₂ : u_idx < freeComps₂.length := by simpa using hu₁
      let c₂ := freeComps₂[u_idx]'hu_fc₂
      have hc₂_mem : c₂ ∈ freeComps₂ := List.getElem_mem hu_fc₂
      have hc₂_lt : c₂ < m := by
        rw [List.mem_filter, List.mem_range, hPolys₂_len] at hc₂_mem
        exact hc₂_mem.1
      let i_u : Fin m := ⟨c₂, hc₂_lt⟩
      have hlt_fc₁ : (π_free u).val < freeComps₁.length := (π_free u).isLt
      have hc₁_eq : freeComps₁[(π_free u).val]'hlt_fc₁ = (σ i_u).val := by
        have h := hπ_free_spec u
        rw [List.getElem_map] at h
        exact h.trans (by dsimp [σ_nat, c₂, i_u, u]; rw [dif_pos hc₂_lt])
      have hlt_map₁ : (π_free u).val < (freeComps₁.map (fun c => scs₁.getD c 0)).length := by
        rw [List.length_map]; exact hlt_fc₁
      rw [List.getD_eq_getElem _ 0 hlt_map₁, List.getElem_map]
      change scs₂.getD c₂ 0 = τ (scs₁.getD (freeComps₁[(π_free u).val]'hlt_fc₁) 0)
      rw [hc₁_eq]
      exact hScs₂_getD i_u

  
  have hPortSync : ∀ (r : Fin n) (j : ℕ), j < 4 →
      π_arc (portArc_of polys₁ scs₁ (4 * (π_cr r).val + j)) =
        portArc_of polys₂ scs₂ (4 * r.val + j) ∧
      L₂.portSurfComp.getD (4 * r.val + j) 0 =
        τ (L₁.portSurfComp.getD (4 * (π_cr r).val + j) 0) := by
    intro r j hj
    let p₂ := 4 * r.val + j
    let p₁ := 4 * (π_cr r).val + j
    have hp₂_n : p₂ < 4 * n := by dsimp only [p₂]; omega
    have hp₂_crs₂ : p₂ < 4 * crs₂.length := by rw [h_cr]; exact hp₂_n
    have h_picr_lt : (π_cr r).val < n := (π_cr r).isLt
    have hp₁_n : p₁ < 4 * n := by dsimp only [p₁]; omega
    have hβ_p₂ : β_cr p₂ = p₁ := hβ_cr_eval r.val r.isLt j hj
    obtain ⟨k₂, hk₂_match⟩ := hEx₂_raw p₂ hp₂_crs₂
    obtain ⟨hPA₂, hPS₂⟩ := hEval₂_raw p₂ k₂ hp₂_crs₂ hk₂_match
    let k₂' : Fin (2 * n) := ⟨k₂.val, hArcs₂_len ▸ k₂.isLt⟩
    have hψ_eq := hψ_spec k₂'
    simp only [A₁, A₂, List.getElem_map, Prod.mk.injEq] at hψ_eq
    obtain ⟨he_fst, he_snd, he_trd⟩ := hψ_eq
    let k₁_fin : Fin arcs₁.length := ⟨(ψ k₂').val, hArcs₁_len.symm ▸ (ψ k₂').isLt⟩
    have hk₁_match : (arcs₁[k₁_fin.val]'k₁_fin.isLt).1 = p₁ ∨
        (arcs₁[k₁_fin.val]'k₁_fin.isLt).2.1 = p₁ := by
      rcases hk₂_match with hm | hm
      · left; exact he_fst.trans (hm.symm ▸ hβ_p₂)
      · right; exact he_snd.trans (hm.symm ▸ hβ_p₂)
    obtain ⟨hPA₁, hPS₁⟩ := hEval₁ p₁ k₁_fin hp₁_n hk₁_match
    refine ⟨?_, ?_⟩
    · rw [hPA₁, hPA₂]
      exact hπ_arc_apply k₂'
    · rw [hPS₂, hPS₁]
      exact he_trd.symm

  let e_n : Fin n ≃ Fin L₁.crossings.length := finCongr hL₁_cr.symm
  let π_cr' : Equiv.Perm (Fin L₁.crossings.length) := e_n.symm.trans (π_cr.trans e_n)

  refine ⟨hL₂_cr.trans hL₁_cr.symm, h_nf, rfl,
    by rw [hL₁_cr]; exact hL₂_cc_len,
    by dsimp only [L₂, L₁, extractCheckerboardLink]; simp [h_cr],
    π_cr', π_arc, π_free, τ,
    by rw [hL₁_cr]; exact hBij_arc,
    hτ0, hτBij, ?_, ?_, ?_, hFRC, hFSC⟩
  · apply List.ext_getElem
    · rw [List.length_ofFn]; exact hL₂_cr.trans hL₁_cr.symm
    · intro r_val hr₁ hr₂
      simp only [List.getElem_ofFn]
      have hr_L₁ : r_val < L₁.crossings.length := by simpa using hr₂
      let r_fin : Fin n := e_n.symm ⟨r_val, hr_L₁⟩
      have hr_fin_val : r_fin.val = r_val := rfl
      let r_crs₂ : Fin crs₂.length := ⟨r_val, Nat.lt_of_lt_of_eq r_fin.isLt h_cr.symm⟩
      have h_pi_val : (π_cr' ⟨r_val, hr_L₁⟩).val = (π_cr r_fin).val := rfl
      have h_lhs := hCrForm₂ r_crs₂ hr₁
      have h_rhs : L₁.crossings[(π_cr' ⟨r_val, hr_L₁⟩).val]'(π_cr' ⟨r_val, hr_L₁⟩).isLt =
          (portArc_of polys₁ scs₁ (4 * (π_cr r_fin).val),
           portArc_of polys₁ scs₁ (4 * (π_cr r_fin).val + 1),
           portArc_of polys₁ scs₁ (4 * (π_cr r_fin).val + 2),
           portArc_of polys₁ scs₁ (4 * (π_cr r_fin).val + 3),
           (crs₁[(π_cr r_fin).val]'(π_cr r_fin).isLt).isPos) := by
        exact hCrForm₁ (π_cr r_fin) (π_cr' ⟨r_val, hr_L₁⟩).isLt
      rw [h_lhs, h_rhs]
      dsimp only
      have hp0 := (hPortSync r_fin 0 (by omega)).1
      have hp1 := (hPortSync r_fin 1 (by omega)).1
      have hp2 := (hPortSync r_fin 2 (by omega)).1
      have hp3 := (hPortSync r_fin 3 (by omega)).1
      simp only [Nat.add_zero] at hp0
      have hpos := (hCrMatch r_fin).2.2.2
      dsimp only [r_crs₂]
      change (portArc_of polys₂ scs₂ (4 * r_fin.val),
              portArc_of polys₂ scs₂ (4 * r_fin.val + 1),
              portArc_of polys₂ scs₂ (4 * r_fin.val + 2),
              portArc_of polys₂ scs₂ (4 * r_fin.val + 3),
              (crs₂[r_fin.val]'(Nat.lt_of_lt_of_eq r_fin.isLt h_cr.symm)).isPos) = _
      rw [hp0, hp1, hp2, hp3, hpos]
  · intro r j hj
    let r_fin : Fin n := e_n.symm r
    exact hCC_sync r_fin j hj
  · intro r j hj
    let r_fin : Fin n := e_n.symm r
    exact (hPortSync r_fin j hj).2


theorem checkerboard_reindexing_movie_and_perm_invariance : (∀ (L₁ L₂ : CheckerboardLink),
      IsValidCheckerboardLink L₁ →
      IsReindexedCheckerboardLink L₁ L₂ →
      IsValidCheckerboardLink L₂ ∧
        CheckerboardMovie L₁ L₂ 0 ∧
        CheckerboardMovie L₂ L₁ 0) ∧
    ((∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
        IsRegularPolygonalLink polys →
        IsValidSurfLabeling polys scs q →
        IsValidCheckerboardLink (extractCheckerboardLink polys scs q)) →
      ∀ (polys₁ polys₂ : List (List R3)) (scs₁ scs₂ : List ℕ) (q : ℕ),
        IsRegularPolygonalLink polys₁ →
        IsRegularPolygonalLink polys₂ →
        IsValidSurfLabeling polys₁ scs₁ q →
        IsValidSurfLabeling polys₂ scs₂ q →
        (∃ (σ : Equiv.Perm (Fin polys₁.length)) (τ : ℕ → ℕ),
          τ 0 = 0 ∧
          Set.BijOn τ (Set.Icc 1 q) (Set.Icc 1 q) ∧
          polys₂ = List.ofFn (fun i : Fin polys₁.length => polys₁[(σ i).val]'(σ i).isLt) ∧
          scs₂ = List.ofFn (fun i : Fin polys₁.length => τ (scs₁.getD (σ i).val 0))) →
        CheckerboardMovie
          (extractCheckerboardLink polys₁ scs₁ q)
          (extractCheckerboardLink polys₂ scs₂ q) 0) :=
by
  have movie_trans : ∀ {M₁ M₂ M₃ : CheckerboardLink} {d₁ d₂ : ℤ},
      CheckerboardMovie M₁ M₂ d₁ → CheckerboardMovie M₂ M₃ d₂ →
      CheckerboardMovie M₁ M₃ (d₁ + d₂) := by
    intro M₁ M₂ M₃ d₁ d₂ h₁ h₂
    induction h₁ with
    | refl M _ => simpa only [zero_add] using h₂
    | step M_a M_b M_c da db hMa hMb hStep _ ih =>
        simpa only [add_assoc] using
          CheckerboardMovie.step M_a M_b M₃ da (db + d₂) hMa hMb hStep (ih h₂)
  have movie_trans_zero : ∀ {M₁ M₂ M₃ : CheckerboardLink},
      CheckerboardMovie M₁ M₂ 0 → CheckerboardMovie M₂ M₃ 0 →
      CheckerboardMovie M₁ M₃ 0 := by
    intro M₁ M₂ M₃ h₁ h₂
    simpa using movie_trans h₁ h₂

  have hPart1 : ∀ (L₁ L₂ : CheckerboardLink),
      IsValidCheckerboardLink L₁ →
      IsReindexedCheckerboardLink L₁ L₂ →
      IsValidCheckerboardLink L₂ ∧
        CheckerboardMovie L₁ L₂ 0 ∧
        CheckerboardMovie L₂ L₁ 0 := by
    intro L₁ L₂ hVal₁ hReidx
    rcases hReidx with ⟨h_len_cr, h_nf, h_nsc, h_len_cc, h_len_psc,
      π_cr, π_arc, π_free, τ, hBij_arc, hτ0, hτBij, hCr, hCC, hPSC, hFRC, hFSC⟩
    let L_a := permuteCrossingsLink L₁ π_cr
    have hMovA : ValidSymmZeroMovie L₁ L_a :=
      crossing_perm_and_arc_relabel_movies.1 L₁ π_cr hVal₁
    have hLa_len : L_a.crossings.length = L₁.crossings.length := by
      simp [L_a, permuteCrossingsLink]
    have hBij_arc_a : Set.BijOn π_arc
        (Set.Icc 1 (2 * L_a.crossings.length))
        (Set.Icc 1 (2 * L_a.crossings.length)) := by
      simpa [hLa_len] using hBij_arc
    let L_b : CheckerboardLink :=
      { L_a with crossings := relabelCrossingArcs π_arc L_a.crossings }
    have hMovB : ValidSymmZeroMovie L_a L_b :=
      crossing_perm_and_arc_relabel_movies.2 L_a π_arc hMovA.2.1 hBij_arc_a
    let L_c := permuteFreeAndSurfLink L_b π_free τ
    have hMovC : ValidSymmZeroMovie L_b L_c :=
      free_circle_and_surf_comp_perm_movies L_b π_free τ hMovB.2.1 hτ0 hτBij

    have hEq_cr : L_c.crossings = L₂.crossings := by
      change relabelCrossingArcs π_arc
          (List.ofFn (fun r : Fin L₁.crossings.length =>
            L₁.crossings[(π_cr r).val]'(π_cr r).isLt)) = L₂.crossings
      unfold relabelCrossingArcs
      rw [List.map_ofFn, hCr]
      rfl
    have hEq_nf : L_c.numFree = L₂.numFree := h_nf.symm
    have hEq_cc : L_c.cornerColor = L₂.cornerColor := by
      apply List.ext_getElem
      · simp [L_c, permuteFreeAndSurfLink, L_b, L_a, permuteCrossingsLink, h_len_cc]
      · intro p hp₁ hp₂
        have hp_4n : p < 4 * L₁.crossings.length := by simpa [h_len_cc] using hp₂
        have hdiv : p / 4 < L₁.crossings.length := by omega
        have hmod : p % 4 < 4 := by omega
        have hsplit : 4 * (p / 4) + p % 4 = p := by omega
        simp only [L_c, permuteFreeAndSurfLink, L_b, L_a, permuteCrossingsLink,
          List.getElem_map, List.getElem_range, dif_pos hdiv]
        rw [← List.getD_eq_getElem L₂.cornerColor false hp₂]
        conv_rhs => rw [← hsplit]
        exact (hCC ⟨p / 4, hdiv⟩ (p % 4) hmod).symm
    have hEq_frc : L_c.freeRightColor = L₂.freeRightColor := hFRC.symm
    have hEq_nsc : L_c.numSecondComps = L₂.numSecondComps := h_nsc.symm
    have hEq_psc : L_c.portSurfComp = L₂.portSurfComp := by
      apply List.ext_getElem
      · simp [L_c, permuteFreeAndSurfLink, L_b, L_a, permuteCrossingsLink, h_len_psc]
      · intro p hp₁ hp₂
        have hp_4n : p < 4 * L₁.crossings.length := by simpa [h_len_psc] using hp₂
        have hdiv : p / 4 < L₁.crossings.length := by omega
        have hmod : p % 4 < 4 := by omega
        have hsplit : 4 * (p / 4) + p % 4 = p := by omega
        simp only [L_c, permuteFreeAndSurfLink, L_b, L_a, permuteCrossingsLink,
          List.getElem_map, List.getElem_range, dif_pos hdiv]
        rw [← List.getD_eq_getElem L₂.portSurfComp 0 hp₂]
        conv_rhs => rw [← hsplit]
        exact (hPSC ⟨p / 4, hdiv⟩ (p % 4) hmod).symm
    have hEq_fsc : L_c.freeSurfComp = L₂.freeSurfComp := hFSC.symm
    have hEq : L_c = L₂ := by
      cases L₂
      dsimp only at hEq_cr hEq_nf hEq_cc hEq_frc hEq_nsc hEq_psc hEq_fsc
      rw [← hEq_cr, ← hEq_nf, ← hEq_cc, ← hEq_frc, ← hEq_nsc, ← hEq_psc, ← hEq_fsc]
    rw [hEq] at hMovC
    exact ⟨hMovC.2.1,
      movie_trans_zero hMovA.2.2.1 (movie_trans_zero hMovB.2.2.1 hMovC.2.2.1),
      movie_trans_zero hMovC.2.2.2 (movie_trans_zero hMovB.2.2.2 hMovA.2.2.2)⟩

  refine ⟨hPart1, ?_⟩
  intro hExtVal polys₁ polys₂ scs₁ scs₂ q hReg₁ hReg₂ hSurf₁ _ hPerm
  rcases hPerm with ⟨σ, τ, hτ0, hτBij, hPolys₂, hScs₂⟩
  have hSync : PermutedPolysExtractionSync polys₁ polys₂ σ :=
    permuted_polys_ray_crossings_and_events polys₁ polys₂ σ hReg₁ hReg₂ hPolys₂
  have hReidx : IsReindexedCheckerboardLink
      (extractCheckerboardLink polys₁ scs₁ q)
      (extractCheckerboardLink polys₂ scs₂ q) :=
    reindexed_link_of_extraction_sync polys₁ polys₂ scs₁ scs₂ q σ τ
      hτ0 hτBij hPolys₂ hScs₂ hSync
  have hVal₁ : IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs₁ q) :=
    hExtVal polys₁ scs₁ q hReg₁ hSurf₁
  exact (hPart1 _ _ hVal₁ hReidx).2.1


theorem polygonal_projection_and_xy_injective_extraction : (∀ (P₀ : List R3) (D : PlanarDiagram),
      ProjectsPolygonalTo P₀ D →
      IsRegularPolygonalLink [P₀] ∧
        let L_ext := extractCheckerboardLink [P₀] [0] 0
        L_ext.numFree = 0 ∧
        L_ext.freeRightColor = [] ∧
        L_ext.freeSurfComp = [] ∧
        L_ext.numSecondComps = 0 ∧
        L_ext.portSurfComp = List.replicate (4 * D.length) 0 ∧
        ∃ (h_len : L_ext.crossings.length = D.length)
          (π_cr : Equiv.Perm (Fin D.length))
          (π_arc : ℕ → ℕ),
          Set.BijOn π_arc (Set.Icc 1 (2 * D.length)) (Set.Icc 1 (2 * D.length)) ∧
          ∀ r : Fin D.length,
            D[r.val]'r.isLt =
              let c := L_ext.crossings[(π_cr r).val]'(Nat.lt_of_lt_of_eq (π_cr r).isLt h_len.symm)
              (π_arc c.1, π_arc c.2.1, π_arc c.2.2.1, π_arc c.2.2.2.1, c.2.2.2.2)) ∧
    (∀ (P_end : List R3),
      3 ≤ P_end.length →
      (∀ s₁ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
        ∀ s₂ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
        projXY (plCurve P_end s₁) = projXY (plCurve P_end s₂) → s₁ = s₂) →
      IsRegularPolygonalLink [P_end] ∧
        (extractCheckerboardLink [P_end] [0] 0).crossings = [] ∧
        (extractCheckerboardLink [P_end] [0] 0).numFree = 1 ∧
        (extractCheckerboardLink [P_end] [0] 0).numSecondComps = 0) :=
by
  have h_projXY_lin : ∀ (u v : R3) (a b : ℝ),
      projXY (a • u + b • v) =
        (a * (projXY u).1 + b * (projXY v).1, a * (projXY u).2 + b * (projXY v).2) := by
    intro u v a b
    simp [projXY]
  have h_projZ_lin : ∀ (u v : R3) (a b : ℝ),
      projZ (a • u + b • v) = a * projZ u + b * projZ v := by
    intro u v a b
    simp [projZ]
  have h_cramer_sound : ∀ (a1x a1y b1x b1y dx1 dy1 dx2 dy2 det rx ry s t : ℝ),
      det = dx1 * dy2 - dy1 * dx2 → det ≠ 0 →
      rx = b1x - a1x → ry = b1y - a1y →
      s = (rx * dy2 - ry * dx2) / det →
      t = (rx * dy1 - ry * dx1) / det →
      a1x + s * dx1 = b1x + t * dx2 ∧ a1y + s * dy1 = b1y + t * dy2 := by
    intro a1x a1y b1x b1y dx1 dy1 dx2 dy2 det rx ry s t hdet hne hrx hry hs ht
    have hs' : s * det = rx * dy2 - ry * dx2 := by rw [hs, div_mul_cancel₀ _ hne]
    have ht' : t * det = rx * dy1 - ry * dx1 := by rw [ht, div_mul_cancel₀ _ hne]
    constructor
    · apply mul_right_cancel₀ hne
      calc (a1x + s * dx1) * det = a1x * det + (s * det) * dx1 := by ring
        _ = b1x * det + (t * det) * dx2 := by rw [hs', ht', hrx, hry, hdet]; ring
        _ = (b1x + t * dx2) * det := by ring
    · apply mul_right_cancel₀ hne
      calc (a1y + s * dy1) * det = a1y * det + (s * det) * dy1 := by ring
        _ = b1y * det + (t * det) * dy2 := by rw [hs', ht', hrx, hry, hdet]; ring
        _ = (b1y + t * dy2) * det := by ring
  have h_cramer_comp : ∀ (a1x a1y b1x b1y dx1 dy1 dx2 dy2 det rx ry sU sO : ℝ),
      det = dx1 * dy2 - dy1 * dx2 → det ≠ 0 →
      rx = b1x - a1x → ry = b1y - a1y →
      a1x + sU * dx1 = b1x + sO * dx2 →
      a1y + sU * dy1 = b1y + sO * dy2 →
      (rx * dy2 - ry * dx2) / det = sU ∧ (rx * dy1 - ry * dx1) / det = sO := by
    intro a1x a1y b1x b1y dx1 dy1 dx2 dy2 det rx ry sU sO hdet hne hrx hry hx hy
    have hrx' : rx = sU * dx1 - sO * dx2 := by linarith
    have hry' : ry = sU * dy1 - sO * dy2 := by linarith
    exact ⟨(div_eq_iff hne).mpr (by rw [hrx', hry', hdet]; ring),
           (div_eq_iff hne).mpr (by rw [hrx', hry', hdet]; ring)⟩
  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
      unfold insertSortedNat
      split_ifs
      · exact List.Perm.refl _
      · exact (ih.cons y).trans (List.Perm.swap x y ys)
  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih => exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)

  have part1_single_diagram : ∀ (D : PlanarDiagram), isSingleKnotDiagramBool D = true →
      1 ≤ D.length ∧
      (∀ r : Fin D.length,
        let c := D[r.val]'r.isLt
        let e := 2 * D.length
        c.2.2.1 = (c.1 % e) + 1 ∧ crossingOverOut c = (crossingOverIn c % e) + 1) ∧
      ∃ entryEquiv : Fin D.length × Bool ≃ Fin (2 * D.length),
        ∀ p : Fin D.length × Bool,
          (entryEquiv p).val + 1 =
            if p.2 then crossingOverIn (D[p.1.val]'p.1.isLt) else (D[p.1.val]'p.1.isLt).1 := by
    intro D hSingle
    unfold isSingleKnotDiagramBool isWellFormedDiagramBool at hSingle
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hSingle
    obtain ⟨⟨⟨hn1, _⟩, hAll⟩, hSort⟩ := hSingle
    have hSucc : ∀ r : Fin D.length,
        let c := D[r.val]'r.isLt
        let e := 2 * D.length
        c.2.2.1 = (c.1 % e) + 1 ∧ crossingOverOut c = (crossingOverIn c % e) + 1 := by
      intro r
      have hc := List.all_eq_true.mp hAll _ (List.getElem_mem r.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc
    let L_in := D.flatMap (fun c => [c.1, crossingOverIn c])
    let L_tgt := (List.range (2 * D.length)).map (fun k => k + 1)
    have hPerm : L_in.Perm L_tgt := by
      have hp := (h_sort_perm L_in).symm
      dsimp only [L_in] at hp ⊢
      rw [hSort] at hp
      exact hp
    let entryArc : Fin D.length × Bool → ℕ :=
      fun p => if p.2 then crossingOverIn (D[p.1.val]'p.1.isLt) else (D[p.1.val]'p.1.isLt).1
    have hBounds : ∀ p : Fin D.length × Bool, 1 ≤ entryArc p ∧ entryArc p ≤ 2 * D.length := by
      intro ⟨r, b⟩
      have hmem_in : entryArc (r, b) ∈ L_in := by
        rw [List.mem_flatMap]
        refine ⟨D[r.val]'r.isLt, List.getElem_mem r.isLt, ?_⟩
        cases b <;> simp [entryArc]
      have hmem_tgt : entryArc (r, b) ∈ L_tgt := hPerm.mem_iff.mp hmem_in
      simp only [L_tgt, List.mem_map, List.mem_range] at hmem_tgt
      rcases hmem_tgt with ⟨k, hk, hkeq⟩
      omega
    let entryFin : Fin D.length × Bool → Fin (2 * D.length) :=
      fun p => ⟨entryArc p - 1, by have := hBounds p; omega⟩
    have hSurj : Function.Surjective entryFin := by
      intro y
      have hy_tgt : y.val + 1 ∈ L_tgt := by
        simp only [L_tgt, List.mem_map, List.mem_range]
        exact ⟨y.val, y.isLt, rfl⟩
      have hy_in : y.val + 1 ∈ L_in := hPerm.mem_iff.mpr hy_tgt
      rw [List.mem_flatMap] at hy_in
      rcases hy_in with ⟨c, hcD, hc_two⟩
      rw [List.mem_iff_getElem] at hcD
      rcases hcD with ⟨i, hi, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_two
      rcases hc_two with h1 | h2
      · refine ⟨(⟨i, hi⟩, false), Fin.ext ?_⟩
        simp only [entryFin, entryArc, Bool.false_eq_true, ↓reduceIte]
        omega
      · refine ⟨(⟨i, hi⟩, true), Fin.ext ?_⟩
        simp only [entryFin, entryArc, ↓reduceIte]
        omega
    have hCard : Fintype.card (Fin D.length × Bool) = Fintype.card (Fin (2 * D.length)) := by
      simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
    have hBij : Function.Bijective entryFin :=
      (Fintype.bijective_iff_surjective_and_card entryFin).mpr ⟨hSurj, hCard⟩
    refine ⟨hn1, hSucc, Equiv.ofBijective entryFin hBij, ?_⟩
    intro p
    simp only [Equiv.ofBijective_apply, entryFin]
    have hb := hBounds p
    dsimp only [entryArc] at hb ⊢
    omega

  have part2_plcurve_cramer : ∀ (P : List R3), 3 ≤ P.length →
      (∀ (t : ℝ) (m : ℤ), plCurve P (t + (m : ℝ) * (P.length : ℝ)) = plCurve P t) ∧
      (∀ (k : Fin P.length) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
        plCurve P ((k.val : ℝ) + α) =
          (1 - α) • P[k.val]'k.isLt +
            α • P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∧
      (∀ (t : ℝ) (m : ℤ),
        deriv (projXY ∘ plCurve P) (t + (m : ℝ) * (P.length : ℝ)) =
          deriv (projXY ∘ plCurve P) t) ∧
      (∀ (k : Fin P.length) (α : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 →
        deriv (projXY ∘ plCurve P) ((k.val : ℝ) + α) =
          projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
            projXY (P[k.val]'k.isLt)) ∧
      (∀ (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
        edgePairCrossingOpt [P] cU kU cO kO = some cr →
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO) ∧
      (∀ (kU kO : ℕ) (cr : RawPolyCrossing),
        kU < P.length → kO < P.length →
        edgePairCrossingOpt [P] 0 kU 0 kO = some cr →
        cr.sU ∈ Set.Ioo (0 : ℝ) 1 ∧ cr.sO ∈ Set.Ioo (0 : ℝ) 1 ∧
        projXY (plCurve P ((kU : ℝ) + cr.sU)) = projXY (plCurve P ((kO : ℝ) + cr.sO)) ∧
        projZ (plCurve P ((kU : ℝ) + cr.sU)) < projZ (plCurve P ((kO : ℝ) + cr.sO))) ∧
      (∀ (kU kO : Fin P.length) (sU sO : ℝ) (b : Bool),
        sU ∈ Set.Ioo (0 : ℝ) 1 → sO ∈ Set.Ioo (0 : ℝ) 1 →
        projXY (plCurve P ((kU.val : ℝ) + sU)) = projXY (plCurve P ((kO.val : ℝ) + sO)) →
        projZ (plCurve P ((kU.val : ℝ) + sU)) < projZ (plCurve P ((kO.val : ℝ) + sO)) →
        (let vu := projXY (P[(kU.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
                   projXY (P[kU.val]'kU.isLt)
         let vo := projXY (P[(kO.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
                   projXY (P[kO.val]'kO.isLt)
         let detOU := vo.1 * vu.2 - vo.2 * vu.1
         if b then 0 < detOU else detOU < 0) →
        ∃ cr : RawPolyCrossing,
          edgePairCrossingOpt [P] 0 kU.val 0 kO.val = some cr ∧
          cr.cU = 0 ∧ cr.kU = kU.val ∧ cr.sU = sU ∧
          cr.cO = 0 ∧ cr.kO = kO.val ∧ cr.sO = sO ∧ cr.isPos = b) := by
    intro P hL3
    have hL0 : P.length ≠ 0 := by omega
    have hLpos : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast (show 0 < P.length by omega)
    let evalAtK : ℕ → ℝ → R3 := fun k₀ α₀ =>
      (1 - α₀) • P[k₀ % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL0)) +
        α₀ • P[(k₀ + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL0))
    let evalAtS : ℝ → R3 := fun s =>
      let k₀ : ℕ := (Int.floor s).toNat
      evalAtK k₀ (s - (k₀ : ℝ))
    have h_pl_eq : ∀ t : ℝ,
        plCurve P t = evalAtS (t - (P.length : ℝ) * (Int.floor (t / (P.length : ℝ)) : ℝ)) := by
      intro t
      unfold plCurve
      simp [hL0, evalAtS, evalAtK]
    have h_per : ∀ (t : ℝ) (m : ℤ), plCurve P (t + (m : ℝ) * (P.length : ℝ)) = plCurve P t := by
      intro t m
      rw [h_pl_eq, h_pl_eq]
      congr 1
      have hdiv : (t + (m : ℝ) * (P.length : ℝ)) / (P.length : ℝ) = t / (P.length : ℝ) + (m : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hLpos)]
      rw [hdiv, Int.floor_add_intCast]
      push_cast
      ring
    have h_seg : ∀ (k : Fin P.length) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
        plCurve P ((k.val : ℝ) + α) =
          (1 - α) • P[k.val]'k.isLt +
            α • P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
      intro k α hα
      rcases hα with ⟨hα0, hα1⟩
      have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hk_lt : (k.val : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast k.isLt
      let x := (k.val : ℝ) + α
      have hx_div0 : 0 ≤ x / (P.length : ℝ) := div_nonneg (by dsimp [x]; linarith) (le_of_lt hLpos)
      have hx_div1 : x / (P.length : ℝ) < 1 := (div_lt_one hLpos).mpr (by dsimp [x]; linarith)
      have hfl_div : Int.floor (x / (P.length : ℝ)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using hx_div0, by simpa using hx_div1⟩
      have hs_eq : x - (P.length : ℝ) * (Int.floor (x / (P.length : ℝ)) : ℝ) = x := by
        rw [hfl_div]; ring
      have hfl_x : Int.floor x = (k.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by dsimp [x]; push_cast; linarith, by dsimp [x]; push_cast; linarith⟩
      have htonat : (Int.floor x).toNat = k.val := by rw [hfl_x]; simp
      rw [h_pl_eq, hs_eq]
      dsimp only [evalAtS]
      rw [htonat, show x - (k.val : ℝ) = α by dsimp [x]; ring]
      dsimp only [evalAtK]
      have hp_mod : P[k.val % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL0)) = P[k.val]'k.isLt := by
        simp [Nat.mod_eq_of_lt k.isLt]
      rw [hp_mod]
    have h_deriv_per : ∀ (t : ℝ) (m : ℤ),
        deriv (projXY ∘ plCurve P) (t + (m : ℝ) * (P.length : ℝ)) =
          deriv (projXY ∘ plCurve P) t := by
      intro t m
      let f := projXY ∘ plCurve P
      have hf_eq : (fun x => f (x + (m : ℝ) * (P.length : ℝ))) = f := by
        funext x; dsimp [f]; rw [h_per]
      have hd := deriv_comp_add_const f ((m : ℝ) * (P.length : ℝ)) t
      rw [hf_eq] at hd
      exact hd.symm
    have h_deriv_seg : ∀ (k : Fin P.length) (α : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 →
        deriv (projXY ∘ plCurve P) ((k.val : ℝ) + α) =
          projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
            projXY (P[k.val]'k.isLt) := by
      intro k α ⟨hα0, hα1⟩
      let p1 := P[k.val]'k.isLt
      let p2 := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let a := projXY p1
      let d := projXY p2 - projXY p1
      let x₀ := (k.val : ℝ) + α
      let g : ℝ → ℝ × ℝ := fun x => (a.1 + (x - (k.val : ℝ)) * d.1, a.2 + (x - (k.val : ℝ)) * d.2)
      have hx₀_mem : Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) ∈ nhds x₀ :=
        Ioo_mem_nhds (by dsimp [x₀]; linarith) (by dsimp [x₀]; linarith)
      have hev : projXY ∘ plCurve P =ᶠ[nhds x₀] g := by
        apply Filter.eventuallyEq_of_mem hx₀_mem
        intro x ⟨hx0, hx1⟩
        have hβ : x - (k.val : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hsplit : x = (k.val : ℝ) + (x - (k.val : ℝ)) := by ring
        dsimp only [Function.comp_apply, g, a, d, p1, p2]
        conv_lhs => rw [hsplit, h_seg k (x - (k.val : ℝ)) hβ]
        rw [h_projXY_lin]
        ext <;> simp <;> ring
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun x : ℝ => a.1 + (x - (k.val : ℝ)) * d.1) d.1 x₀ := by
        simpa using (((hasDerivAt_id x₀).sub_const (k.val : ℝ)).mul_const d.1).const_add a.1
      have hd2 : HasDerivAt (fun x : ℝ => a.2 + (x - (k.val : ℝ)) * d.2) d.2 x₀ := by
        simpa using (((hasDerivAt_id x₀).sub_const (k.val : ℝ)).mul_const d.2).const_add a.2
      exact (hd1.prodMk hd2).deriv
    have h_opt_idx : ∀ (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
        edgePairCrossingOpt [P] cU kU cO kO = some cr →
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO := by
      intro cU kU cO kO cr hopt
      unfold edgePairCrossingOpt at hopt
      dsimp only at hopt
      split_ifs at hopt
      injection hopt with hcr
      subst hcr
      exact ⟨rfl, rfl, rfl, rfl⟩
    have h_opt_sound : ∀ (kU kO : ℕ) (cr : RawPolyCrossing),
        kU < P.length → kO < P.length →
        edgePairCrossingOpt [P] 0 kU 0 kO = some cr →
        cr.sU ∈ Set.Ioo (0 : ℝ) 1 ∧ cr.sO ∈ Set.Ioo (0 : ℝ) 1 ∧
        projXY (plCurve P ((kU : ℝ) + cr.sU)) = projXY (plCurve P ((kO : ℝ) + cr.sO)) ∧
        projZ (plCurve P ((kU : ℝ) + cr.sU)) < projZ (plCurve P ((kO : ℝ) + cr.sO)) := by
      intro kU kO cr hkU hkO hopt
      have hkU1 : (kU + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      have hkO1 : (kO + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      unfold edgePairCrossingOpt at hopt
      dsimp only at hopt
      have hgP : ([P] : List (List R3)).getD 0 [] = P := rfl
      rw [hgP] at hopt
      have hp1 : P.getD kU 0 = P[kU]'hkU := by simp [List.getD, hkU]
      have hp2 : P.getD ((kU + 1) % P.length) 0 = P[(kU + 1) % P.length]'hkU1 := by
        simp [List.getD, hkU1]
      have hq1 : P.getD kO 0 = P[kO]'hkO := by simp [List.getD, hkO]
      have hq2 : P.getD ((kO + 1) % P.length) 0 = P[(kO + 1) % P.length]'hkO1 := by
        simp [List.getD, hkO1]
      rw [hp1, hp2, hq1, hq2] at hopt
      split_ifs at hopt with hdet0 hbounds
      have hdet_ne : ¬ ((projXY (P[(kU + 1) % P.length]'hkU1)).1 - (projXY (P[kU]'hkU)).1) *
          ((projXY (P[(kO + 1) % P.length]'hkO1)).2 - (projXY (P[kO]'hkO)).2) -
        ((projXY (P[(kU + 1) % P.length]'hkU1)).2 - (projXY (P[kU]'hkU)).2) *
          ((projXY (P[(kO + 1) % P.length]'hkO1)).1 - (projXY (P[kO]'hkO)).1) = 0 := by
        intro h; exact hdet0 (@decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr h)
      have hbnd := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hbounds
      rcases hbnd with ⟨hs0, hs1, ht0, ht1, hzlt⟩
      injection hopt with hcr
      subst hcr
      dsimp only
      refine ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩, ?_, ?_⟩
      · rw [h_seg ⟨kU, hkU⟩ _ ⟨le_of_lt hs0, hs1⟩, h_seg ⟨kO, hkO⟩ _ ⟨le_of_lt ht0, ht1⟩,
            h_projXY_lin, h_projXY_lin]
        have ⟨hc1, hc2⟩ := h_cramer_sound
          (projXY (P[kU]'hkU)).1 (projXY (P[kU]'hkU)).2
          (projXY (P[kO]'hkO)).1 (projXY (P[kO]'hkO)).2
          ((projXY (P[(kU + 1) % P.length]'hkU1)).1 - (projXY (P[kU]'hkU)).1)
          ((projXY (P[(kU + 1) % P.length]'hkU1)).2 - (projXY (P[kU]'hkU)).2)
          ((projXY (P[(kO + 1) % P.length]'hkO1)).1 - (projXY (P[kO]'hkO)).1)
          ((projXY (P[(kO + 1) % P.length]'hkO1)).2 - (projXY (P[kO]'hkO)).2)
          _ _ _ _ _ rfl hdet_ne rfl rfl rfl rfl
        ext <;> dsimp only <;> linarith
      · rw [h_seg ⟨kU, hkU⟩ _ ⟨le_of_lt hs0, hs1⟩, h_seg ⟨kO, hkO⟩ _ ⟨le_of_lt ht0, ht1⟩,
            h_projZ_lin, h_projZ_lin]
        dsimp only
        linarith
    have h_opt_comp : ∀ (kU kO : Fin P.length) (sU sO : ℝ) (b : Bool),
        sU ∈ Set.Ioo (0 : ℝ) 1 → sO ∈ Set.Ioo (0 : ℝ) 1 →
        projXY (plCurve P ((kU.val : ℝ) + sU)) = projXY (plCurve P ((kO.val : ℝ) + sO)) →
        projZ (plCurve P ((kU.val : ℝ) + sU)) < projZ (plCurve P ((kO.val : ℝ) + sO)) →
        (let vu := projXY (P[(kU.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
                   projXY (P[kU.val]'kU.isLt)
         let vo := projXY (P[(kO.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
                   projXY (P[kO.val]'kO.isLt)
         let detOU := vo.1 * vu.2 - vo.2 * vu.1
         if b then 0 < detOU else detOU < 0) →
        ∃ cr : RawPolyCrossing,
          edgePairCrossingOpt [P] 0 kU.val 0 kO.val = some cr ∧
          cr.cU = 0 ∧ cr.kU = kU.val ∧ cr.sU = sU ∧
          cr.cO = 0 ∧ cr.kO = kO.val ∧ cr.sO = sO ∧ cr.isPos = b := by
      intro kU kO sU sO b ⟨hsU0, hsU1⟩ ⟨hsO0, hsO1⟩ hxy hz hsign
      have hkU1 : (kU.val + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt)
      have hkO1 : (kO.val + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt)
      let p1 := P[kU.val]'kU.isLt
      let p2 := P[(kU.val + 1) % P.length]'hkU1
      let q1 := P[kO.val]'kO.isLt
      let q2 := P[(kO.val + 1) % P.length]'hkO1
      dsimp only at hsign
      rw [h_seg kU sU ⟨le_of_lt hsU0, hsU1⟩, h_seg kO sO ⟨le_of_lt hsO0, hsO1⟩,
          h_projXY_lin, h_projXY_lin] at hxy
      rw [h_seg kU sU ⟨le_of_lt hsU0, hsU1⟩, h_seg kO sO ⟨le_of_lt hsO0, hsO1⟩,
          h_projZ_lin, h_projZ_lin] at hz
      have hxy1 := congrArg Prod.fst hxy
      have hxy2 := congrArg Prod.snd hxy
      dsimp only at hxy1 hxy2
      let dx1 := (projXY p2).1 - (projXY p1).1
      let dy1 := (projXY p2).2 - (projXY p1).2
      let dx2 := (projXY q2).1 - (projXY q1).1
      let dy2 := (projXY q2).2 - (projXY q1).2
      let det := dx1 * dy2 - dy1 * dx2
      let detOU := dx2 * dy1 - dy2 * dx1
      have hdet_neg : det = -detOU := by dsimp [det, detOU]; ring
      have hsign' : if b then 0 < detOU else detOU < 0 := by
        simpa [detOU, dx1, dy1, dx2, dy2, p1, p2, q1, q2] using hsign
      have hdet_ne : det ≠ 0 := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsign'; linarith
        · simp only [↓reduceIte] at hsign'; linarith
      have ⟨hs_eq, ht_eq⟩ := h_cramer_comp
        (projXY p1).1 (projXY p1).2 (projXY q1).1 (projXY q1).2
        dx1 dy1 dx2 dy2 det ((projXY q1).1 - (projXY p1).1) ((projXY q1).2 - (projXY p1).2)
        sU sO rfl hdet_ne rfl rfl
        (by dsimp [dx1, dx2, p1, p2, q1, q2]; linarith)
        (by dsimp [dy1, dy2, p1, p2, q1, q2]; linarith)
      have hz_lt : projZ p1 + sU * (projZ p2 - projZ p1) < projZ q1 + sO * (projZ q2 - projZ q1) := by
        dsimp [p1, p2, q1, q2]; linarith
      have hdec_det : @decide (det = 0) (Classical.propDecidable _) = false :=
        (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hdet_ne
      have hdec_pos : @decide (0 < detOU) (Classical.propDecidable _) = b := by
        cases b
        · exact (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr (by simp at hsign'; linarith)
        · exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr (by simpa using hsign')
      unfold edgePairCrossingOpt
      dsimp only
      have hgP : ([P] : List (List R3)).getD 0 [] = P := rfl
      have hp1_eq : P.getD kU.val 0 = p1 := by simp [p1, List.getD]
      have hp2_eq : P.getD ((kU.val + 1) % P.length) 0 = p2 := by simp [p2, List.getD, hkU1]
      have hq1_eq : P.getD kO.val 0 = q1 := by simp [q1, List.getD]
      have hq2_eq : P.getD ((kO.val + 1) % P.length) 0 = q2 := by simp [q2, List.getD, hkO1]
      rw [hgP, hp1_eq, hp2_eq, hq1_eq, hq2_eq]
      rw [show (@decide (((projXY p2).1 - (projXY p1).1) * ((projXY q2).2 - (projXY q1).2) -
          ((projXY p2).2 - (projXY p1).2) * ((projXY q2).1 - (projXY q1).1) = 0)
          (Classical.propDecidable _)) = false from hdec_det]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hs_eq, ht_eq]
      have hdec_bnd : @decide (0 < sU ∧ sU < 1 ∧ 0 < sO ∧ sO < 1 ∧
          projZ p1 + sU * (projZ p2 - projZ p1) < projZ q1 + sO * (projZ q2 - projZ q1))
          (Classical.propDecidable _) = true :=
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨hsU0, hsU1, hsO0, hsO1, hz_lt⟩
      rw [hdec_bnd]
      simp only [↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdec_pos⟩
    exact ⟨h_per, h_seg, h_deriv_per, h_deriv_seg, h_opt_idx, h_opt_sound, h_opt_comp⟩

  have h_abs_mul_int : ∀ {d L : ℝ} {m : ℤ}, 0 < L → |d| < L → d = (m : ℝ) * L → d = 0 := by
    intro d L m hL hd hm
    have ⟨hd1, hd2⟩ := abs_lt.mp hd
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        have : d ≤ -L := by nlinarith
        linarith
      · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have : L ≤ d := by nlinarith
        linarith
    rw [hm, hm0]
    ring

  have h_evLe_iff : ∀ a b : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true ↔
        a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨
          (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 ≤ b.2.2.1) := by
    intro a b
    unfold polyEventLe
    by_cases h1 : a.1 ≠ b.1
    · have hd1 : @decide (a.1 ≠ b.1) (Classical.propDecidable _) = true :=
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h1
      rw [hd1]
      simp only [↓reduceIte, @decide_eq_true_iff _ (Classical.propDecidable _)]
      constructor
      · intro hle; exact Or.inl (lt_of_le_of_ne hle h1)
      · rintro (hlt | ⟨heq, _⟩ | ⟨heq, _⟩)
        · exact le_of_lt hlt
        · exact False.elim (h1 heq)
        · exact False.elim (h1 heq)
    · have ha1_eq : a.1 = b.1 := not_ne_iff.mp h1
      have hd1 : @decide (a.1 ≠ b.1) (Classical.propDecidable _) = false :=
        (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h1
      rw [hd1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : a.2.1 ≠ b.2.1
      · have hd2 : (a.2.1 != b.2.1) = true := bne_iff_ne.mpr h2
        rw [hd2]
        simp only [↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hle; exact Or.inr (Or.inl ⟨ha1_eq, lt_of_le_of_ne hle h2⟩)
        · rintro (hlt | ⟨_, hlt2⟩ | ⟨_, heq2, _⟩)
          · linarith
          · exact le_of_lt hlt2
          · exact False.elim (h2 heq2)
      · have ha2_eq : a.2.1 = b.2.1 := not_ne_iff.mp h2
        have hd2 : (a.2.1 != b.2.1) = false := bne_eq_false_iff_eq.mpr ha2_eq
        rw [hd2]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hle; exact Or.inr (Or.inr ⟨ha1_eq, ha2_eq, hle⟩)
        · rintro (hlt | ⟨_, hlt2⟩ | ⟨_, _, hle⟩)
          · linarith
          · omega
          · exact hle
  have h_evLe_trans : ∀ a b c : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true → polyEventLe b c = true → polyEventLe a c = true := by
    intro a b c hab hbc
    rw [h_evLe_iff] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases hbc with g1 | ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
    · exact Or.inl (lt_trans h1 g1)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨by linarith, lt_trans h2 g2⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by omega⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨by linarith, by omega⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by omega, le_trans h3 g3⟩)
  have h_evLe_total : ∀ a b : ℝ × ℕ × ℕ × ℕ, (polyEventLe a b || polyEventLe b a) = true := by
    intro a b
    rw [Bool.or_eq_true, h_evLe_iff, h_evLe_iff]
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
      · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
      · rcases le_total a.2.2.1 b.2.2.1 with h3 | h3
        · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm, h3⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inl h1)
  have h_find_uniq : ∀ (M k₀ : ℕ) (pred : ℕ → Bool),
      k₀ < M → pred k₀ = true → (∀ k < M, pred k = true → k = k₀) →
      (List.range M).find? pred = some k₀ := by
    intro M k₀ pred hk₀ hp₀ huniq
    have hisSome : ((List.range M).find? pred).isSome = true :=
      List.find?_isSome.mpr ⟨k₀, List.mem_range.mpr hk₀, hp₀⟩
    obtain ⟨k, hk_eq⟩ := Option.isSome_iff_exists.mp hisSome
    rw [hk_eq]
    have hk_mem : k < M := List.mem_range.mp (List.mem_of_find?_eq_some hk_eq)
    have hk_p : pred k = true := List.find?_some hk_eq
    rw [huniq k hk_mem hk_p]

  constructor
  · 
    intro P₀ D hProj
    rcases hProj with ⟨hL3, hSingle, hNonVert, hVertAvoid, τ, hτ_mono, hτ_per, hτ_nonint, hOpenInj, hOpenNePt, hCr⟩
    obtain ⟨hn1, hSucc, entryEquiv, hentryEquiv⟩ := part1_single_diagram D hSingle
    obtain ⟨h_per, h_seg, h_deriv_per, h_deriv_seg, h_opt_idx, h_opt_sound, h_opt_comp⟩ :=
      part2_plcurve_cramer P₀ hL3
    let n := D.length
    let L := P₀.length
    have hLpos : (0 : ℝ) < (L : ℝ) := by dsimp [L]; exact_mod_cast (show 0 < P₀.length by omega)
    have hN2_pos : (0 : ℤ) < 2 * (n : ℤ) := by dsimp [n]; omega

    
    have hτ_shift_nat : ∀ (k : ℤ) (p : ℕ),
        τ (k + (2 * (n : ℤ)) * (p : ℤ)) = τ k + (p : ℝ) * (L : ℝ) := by
      intro k p
      induction p with
      | zero => simp
      | succ p ih =>
        have hstep : k + (2 * (n : ℤ)) * ((p + 1 : ℕ) : ℤ) =
            (k + (2 * (n : ℤ)) * (p : ℤ)) + ((2 * D.length : ℕ) : ℤ) := by
          dsimp [n]; push_cast; ring
        rw [hstep, hτ_per, ih]
        dsimp [L]; push_cast; ring
    have hτ_shift : ∀ (k m : ℤ),
        τ (k + (2 * (n : ℤ)) * m) = τ k + (m : ℝ) * (L : ℝ) := by
      intro k m
      rcases Int.eq_nat_or_neg m with ⟨p, rfl | rfl⟩
      · exact hτ_shift_nat k p
      · have hback := hτ_shift_nat (k + (2 * (n : ℤ)) * -(p : ℤ)) p
        have hcancel : k + (2 * (n : ℤ)) * -(p : ℤ) + (2 * (n : ℤ)) * (p : ℤ) = k := by ring
        rw [hcancel] at hback
        push_cast
        linarith
    have hτ_part_aux : ∀ (M : ℕ) (a : ℤ) (x : ℝ),
        τ a ≤ x → x < τ (a + (M : ℤ)) → ∃ j : ℤ, τ j ≤ x ∧ x < τ (j + 1) := by
      intro M
      induction M with
      | zero =>
        intro a x hlo hhi
        simp at hhi
        linarith
      | succ M ih =>
        intro a x hlo hhi
        by_cases hmid : x < τ (a + (M : ℤ))
        · exact ih a x hlo hmid
        · exact ⟨a + (M : ℤ), le_of_not_gt hmid, by simpa [add_assoc] using hhi⟩
    have hτ_part : ∀ x : ℝ, ∃ j : ℤ, τ j ≤ x ∧ x < τ (j + 1) := by
      intro x
      obtain ⟨p₁, hp₁⟩ := exists_nat_gt ((τ 0 - x) / (L : ℝ))
      obtain ⟨p₂, hp₂⟩ := exists_nat_gt ((x - τ 0) / (L : ℝ))
      have hlo : τ (0 + (2 * (n : ℤ)) * -(p₁ : ℤ)) ≤ x := by
        rw [hτ_shift]
        have := (div_lt_iff₀ hLpos).mp hp₁
        push_cast; linarith
      have hhi : x < τ (0 + (2 * (n : ℤ)) * (p₂ : ℤ)) := by
        rw [hτ_shift]
        have := (div_lt_iff₀ hLpos).mp hp₂
        push_cast; linarith
      let a : ℤ := -(2 * (n : ℤ)) * (p₁ : ℤ)
      let M : ℕ := 2 * n * (p₁ + p₂)
      have ha_eq : 0 + (2 * (n : ℤ)) * -(p₁ : ℤ) = a := by dsimp [a]; ring
      have hb_eq : 0 + (2 * (n : ℤ)) * (p₂ : ℤ) = a + (M : ℤ) := by
        dsimp [a, M]; push_cast; ring
      rw [ha_eq] at hlo
      rw [hb_eq] at hhi
      exact hτ_part_aux M a x hlo hhi

    let modL : ℝ → ℝ := fun x => x - (Int.floor (x / (L : ℝ)) : ℝ) * (L : ℝ)
    have hmodL_mem : ∀ x : ℝ, modL x ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
      intro x
      have h1 := (le_div_iff₀ hLpos).mp (Int.floor_le (x / (L : ℝ)))
      have h2 := (div_lt_iff₀ hLpos).mp (Int.lt_floor_add_one (x / (L : ℝ)))
      exact ⟨by dsimp [modL]; linarith, by dsimp [modL]; linarith⟩
    have hmodL_id : ∀ x ∈ Set.Ico (0 : ℝ) (L : ℝ), modL x = x := by
      intro x ⟨hx0, hxL⟩
      have hfl : Int.floor (x / (L : ℝ)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using div_nonneg hx0 (le_of_lt hLpos),
                              by simpa using (div_lt_one hLpos).mpr hxL⟩
      dsimp [modL]; rw [hfl]; ring
    have hmodL_shift : ∀ (x : ℝ) (m : ℤ), modL (x + (m : ℝ) * (L : ℝ)) = modL x := by
      intro x m
      dsimp [modL]
      have hdiv : (x + (m : ℝ) * (L : ℝ)) / (L : ℝ) = x / (L : ℝ) + (m : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hLpos)]
      rw [hdiv, Int.floor_add_intCast]
      push_cast; ring
    have hmodL_curve : ∀ x : ℝ, plCurve P₀ (modL x) = plCurve P₀ x := by
      intro x
      have heq : modL x = x + ((-Int.floor (x / (L : ℝ)) : ℤ) : ℝ) * (P₀.length : ℝ) := by
        dsimp [modL, L]; push_cast; ring
      rw [heq, h_per]
    have hmodL_deriv : ∀ x : ℝ,
        deriv (projXY ∘ plCurve P₀) (modL x) = deriv (projXY ∘ plCurve P₀) x := by
      intro x
      have heq : modL x = x + ((-Int.floor (x / (L : ℝ)) : ℤ) : ℝ) * (P₀.length : ℝ) := by
        dsimp [modL, L]; push_cast; ring
      rw [heq, h_deriv_per]
    have hmodL_nonint : ∀ (x : ℝ), (∀ j : ℤ, x ≠ (j : ℝ)) → ∀ j : ℤ, modL x ≠ (j : ℝ) := by
      intro x hx j heq
      apply hx (j + Int.floor (x / (L : ℝ)) * (L : ℤ))
      dsimp [modL] at heq
      push_cast
      linarith

    let entryArc : Fin n × Bool → ℕ :=
      fun p => if p.2 then crossingOverIn (D[p.1.val]'p.1.isLt) else (D[p.1.val]'p.1.isLt).1
    have hentry_bounds : ∀ p : Fin n × Bool, 1 ≤ entryArc p ∧ entryArc p ≤ 2 * n := by
      intro p
      have h1 := hentryEquiv p
      have h2 := (entryEquiv p).isLt
      dsimp [entryArc, n] at h1 h2 ⊢
      omega
    have hentry_inj : Function.Injective entryArc := by
      intro p₁ p₂ heq
      have h1 := hentryEquiv p₁
      have h2 := hentryEquiv p₂
      dsimp [entryArc] at heq
      have hfin : entryEquiv p₁ = entryEquiv p₂ := Fin.ext (by omega)
      exact entryEquiv.injective hfin

    have hmodL_τ_inj : ∀ {a₁ a₂ : ℕ},
        1 ≤ a₁ → a₁ ≤ 2 * n → 1 ≤ a₂ → a₂ ≤ 2 * n →
        modL (τ (a₁ : ℤ)) = modL (τ (a₂ : ℤ)) → a₁ = a₂ := by
      intro a₁ a₂ ha₁_lo ha₁_hi ha₂_lo ha₂_hi heq
      have hdiff_m : τ (a₁ : ℤ) - τ (a₂ : ℤ) =
          ((Int.floor (τ (a₁ : ℤ) / (L : ℝ)) - Int.floor (τ (a₂ : ℤ) / (L : ℝ)) : ℤ) : ℝ) * (L : ℝ) := by
        dsimp [modL] at heq
        push_cast; linarith
      have hlt_hi : τ (a₁ : ℤ) < τ (a₂ : ℤ) + (L : ℝ) := by
        have h_idx : (a₁ : ℤ) < (a₂ : ℤ) + (2 * (n : ℤ)) * 1 := by omega
        have h_m := hτ_mono h_idx
        rw [hτ_shift] at h_m
        simpa using h_m
      have hlt_lo : τ (a₂ : ℤ) - (L : ℝ) < τ (a₁ : ℤ) := by
        have h_idx : (a₂ : ℤ) + (2 * (n : ℤ)) * (-1) < (a₁ : ℤ) := by omega
        have h_m := hτ_mono h_idx
        rw [hτ_shift] at h_m
        push_cast at h_m
        linarith
      have hzero := h_abs_mul_int hLpos (abs_lt.mpr ⟨by linarith, by linarith⟩) hdiff_m
      have hτ_eq : τ (a₁ : ℤ) = τ (a₂ : ℤ) := by linarith
      exact Int.ofNat.inj (hτ_mono.injective hτ_eq)

    let arcIdx : ℤ → Fin (2 * n) := fun k =>
      ⟨((k - 1) % (2 * (n : ℤ))).toNat, by
        have h0 := Int.emod_nonneg (k - 1) (ne_of_gt hN2_pos)
        have h1 := Int.emod_lt_of_pos (k - 1) hN2_pos
        omega⟩
    let arcVal : ℤ → ℕ := fun k => (arcIdx k).val + 1
    have harcVal_modL : ∀ k : ℤ, modL (τ k) = modL (τ (arcVal k : ℤ)) := by
      intro k
      have h0 := Int.emod_nonneg (k - 1) (ne_of_gt hN2_pos)
      have hdiv := Int.emod_add_mul_ediv (k - 1) (2 * (n : ℤ))
      have hk_decomp : k = (arcVal k : ℤ) + (2 * (n : ℤ)) * ((k - 1) / (2 * (n : ℤ))) := by
        dsimp [arcVal, arcIdx]
        have htn : (((k - 1) % (2 * (n : ℤ))).toNat : ℤ) = (k - 1) % (2 * (n : ℤ)) :=
          Int.toNat_of_nonneg h0
        linarith
      conv_lhs => rw [hk_decomp, hτ_shift, hmodL_shift]

    
    let uPt : Fin n → ℝ := fun r => modL (τ ((D[r.val]'r.isLt).1 : ℤ))
    let oPt : Fin n → ℝ := fun r => modL (τ (crossingOverIn (D[r.val]'r.isLt) : ℤ))
    have h_decomp_nonint : ∀ (x : ℝ), x ∈ Set.Ico (0 : ℝ) (L : ℝ) → (∀ j : ℤ, x ≠ (j : ℝ)) →
        (Int.floor x).toNat < L ∧
        x - (((Int.floor x).toNat : ℕ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      intro x ⟨hx0, hxL⟩ hnonint
      have hfl0 : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
      have hflL : Int.floor x < (L : ℤ) := by
        have := Int.floor_le x
        have hlt : (Int.floor x : ℝ) < (L : ℝ) := lt_of_le_of_lt this hxL
        exact_mod_cast hlt
      have hk_lt : (Int.floor x).toNat < L := by omega
      have htn : (((Int.floor x).toNat : ℕ) : ℝ) = (Int.floor x : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl0
      rw [htn]
      have hle := Int.floor_le x
      have hlt1 := Int.lt_floor_add_one x
      have hne0 : x - (Int.floor x : ℝ) ≠ 0 := by
        intro hz
        exact hnonint (Int.floor x) (by linarith)
      exact ⟨hk_lt, ⟨lt_of_le_of_ne (by linarith) hne0.symm, by linarith⟩⟩

    let kU : Fin n → Fin L := fun r =>
      ⟨(Int.floor (uPt r)).toNat,
        (h_decomp_nonint (uPt r) (hmodL_mem _) (hmodL_nonint _ (hτ_nonint _))).1⟩
    let sU : Fin n → ℝ := fun r => uPt r - ((kU r).val : ℝ)
    let kO : Fin n → Fin L := fun r =>
      ⟨(Int.floor (oPt r)).toNat,
        (h_decomp_nonint (oPt r) (hmodL_mem _) (hmodL_nonint _ (hτ_nonint _))).1⟩
    let sO : Fin n → ℝ := fun r => oPt r - ((kO r).val : ℝ)

    have hkUsU_eq : ∀ r : Fin n, ((kU r).val : ℝ) + sU r = uPt r := fun r => by dsimp [sU]; ring
    have hkOsO_eq : ∀ r : Fin n, ((kO r).val : ℝ) + sO r = oPt r := fun r => by dsimp [sO]; ring
    have hsU_mem : ∀ r : Fin n, sU r ∈ Set.Ioo (0 : ℝ) 1 := fun r =>
      (h_decomp_nonint (uPt r) (hmodL_mem _) (hmodL_nonint _ (hτ_nonint _))).2
    have hsO_mem : ∀ r : Fin n, sO r ∈ Set.Ioo (0 : ℝ) 1 := fun r =>
      (h_decomp_nonint (oPt r) (hmodL_mem _) (hmodL_nonint _ (hτ_nonint _))).2

    have hW1 : ∀ r : Fin n,
        sU r ∈ Set.Ioo (0 : ℝ) 1 ∧ sO r ∈ Set.Ioo (0 : ℝ) 1 ∧
        projXY (plCurve P₀ (((kU r).val : ℝ) + sU r)) =
          projXY (plCurve P₀ (((kO r).val : ℝ) + sO r)) ∧
        projZ (plCurve P₀ (((kU r).val : ℝ) + sU r)) <
          projZ (plCurve P₀ (((kO r).val : ℝ) + sO r)) ∧
        (let vu := projXY (P₀[((kU r).val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (kU r).isLt))) -
                   projXY (P₀[(kU r).val]'(kU r).isLt)
         let vo := projXY (P₀[((kO r).val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (kO r).isLt))) -
                   projXY (P₀[(kO r).val]'(kO r).isLt)
         let detOU := vo.1 * vu.2 - vo.2 * vu.1
         if crossingIsPos (D[r.val]'r.isLt) then 0 < detOU else detOU < 0) := by
      intro r
      obtain ⟨hcr_xy, hcr_z, _, hcr_det⟩ := hCr r
      refine ⟨hsU_mem r, hsO_mem r, ?_, ?_, ?_⟩
      · rw [hkUsU_eq r, hkOsO_eq r]
        dsimp [uPt, oPt]
        rw [hmodL_curve, hmodL_curve]
        exact hcr_xy
      · rw [hkUsU_eq r, hkOsO_eq r]
        dsimp [uPt, oPt]
        rw [hmodL_curve, hmodL_curve]
        exact hcr_z
      · dsimp only
        have hvu : projXY (P₀[((kU r).val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (kU r).isLt))) -
            projXY (P₀[(kU r).val]'(kU r).isLt) =
            deriv (projXY ∘ plCurve P₀) (τ ((D[r.val]'r.isLt).1 : ℤ)) := by
          rw [← h_deriv_seg (kU r) (sU r) (hsU_mem r), hkUsU_eq r]
          exact hmodL_deriv _
        have hvo : projXY (P₀[((kO r).val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (kO r).isLt))) -
            projXY (P₀[(kO r).val]'(kO r).isLt) =
            deriv (projXY ∘ plCurve P₀) (τ (crossingOverIn (D[r.val]'r.isLt) : ℤ)) := by
          rw [← h_deriv_seg (kO r) (sO r) (hsO_mem r), hkOsO_eq r]
          exact hmodL_deriv _
        rw [hvu, hvo]
        exact hcr_det

    
    have h_double_pt : ∀ {s t : ℝ},
        s ∈ Set.Ico (0 : ℝ) (L : ℝ) → t ∈ Set.Ico (0 : ℝ) (L : ℝ) →
        s ≠ t → projXY (plCurve P₀ s) = projXY (plCurve P₀ t) →
        ∃ r : Fin n, (s = uPt r ∧ t = oPt r) ∨ (s = oPt r ∧ t = uPt r) := by
      intro s t hs ht hne hxy
      obtain ⟨j₁, hj₁_lo, hj₁_hi⟩ := hτ_part s
      obtain ⟨j₂, hj₂_lo, hj₂_hi⟩ := hτ_part t
      have hs_eq_τ : s = τ j₁ := by
        rcases eq_or_lt_of_le hj₁_lo with heq | hlt₁
        · exact heq.symm
        · rcases eq_or_lt_of_le hj₂_lo with rfl | hlt₂
          · exact False.elim (hOpenNePt j₁ j₂ s ⟨hlt₁, hj₁_hi⟩ hxy)
          · obtain ⟨m, hm⟩ := hOpenInj j₁ j₂ s ⟨hlt₁, hj₁_hi⟩ t ⟨hlt₂, hj₂_hi⟩ hxy
            have hzero := h_abs_mul_int hLpos
              (abs_lt.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩) hm
            exact False.elim (hne (by linarith))
      have ht_eq_τ : t = τ j₂ := by
        rcases eq_or_lt_of_le hj₂_lo with heq | hlt₂
        · exact heq.symm
        · exact False.elim (hOpenNePt j₂ j₁ t ⟨hlt₂, hj₂_hi⟩ (hs_eq_τ ▸ hxy.symm))
      have hs_mod : s = modL (τ (arcVal j₁ : ℤ)) := by
        rw [← harcVal_modL j₁, ← hs_eq_τ, hmodL_id s hs]
      have ht_mod : t = modL (τ (arcVal j₂ : ℤ)) := by
        rw [← harcVal_modL j₂, ← ht_eq_τ, hmodL_id t ht]
      let p₁ := entryEquiv.symm (arcIdx j₁)
      let p₂ := entryEquiv.symm (arcIdx j₂)
      have ha₁ : arcVal j₁ = entryArc p₁ := by
        have h := hentryEquiv p₁
        simp only [p₁, Equiv.apply_symm_apply] at h
        exact h
      have ha₂ : arcVal j₂ = entryArc p₂ := by
        have h := hentryEquiv p₂
        simp only [p₂, Equiv.apply_symm_apply] at h
        exact h
      have hxy_entry : ∀ p : Fin n × Bool,
          projXY (plCurve P₀ (modL (τ (entryArc p : ℤ)))) =
            projXY (plCurve P₀ (τ ((D[p.1.val]'p.1.isLt).1 : ℤ))) := by
        rintro ⟨r, b⟩
        rw [hmodL_curve]
        cases b
        · rfl
        · exact (hCr r).1.symm
      have hr_eq : p₁.1 = p₂.1 := by
        by_contra hr_ne
        have h1 : projXY (plCurve P₀ s) = projXY (plCurve P₀ (τ ((D[p₁.1.val]'p₁.1.isLt).1 : ℤ))) := by
          rw [hs_mod, ha₁, hxy_entry]
        have h2 : projXY (plCurve P₀ t) = projXY (plCurve P₀ (τ ((D[p₂.1.val]'p₂.1.isLt).1 : ℤ))) := by
          rw [ht_mod, ha₂, hxy_entry]
        exact (hCr p₁.1).2.2.1 p₂.1 (Ne.symm hr_ne) (by rw [← h1, hxy, h2])
      rcases p₁ with ⟨r₁, b₁⟩
      rcases p₂ with ⟨r₂, b₂⟩
      dsimp only at hr_eq
      subst hr_eq
      have hb_ne : b₁ ≠ b₂ := by
        intro hb_eq
        subst hb_eq
        apply hne
        rw [hs_mod, ht_mod, ha₁, ha₂]
      refine ⟨r₁, ?_⟩
      cases b₁ <;> cases b₂
      · exact False.elim (hb_ne rfl)
      · left; exact ⟨by simpa [ha₁, entryArc, uPt] using hs_mod,
                     by simpa [ha₂, entryArc, oPt] using ht_mod⟩
      · right; exact ⟨by simpa [ha₁, entryArc, oPt] using hs_mod,
                      by simpa [ha₂, entryArc, uPt] using ht_mod⟩
      · exact False.elim (hb_ne rfl)

    have hVertVal₀ : ∀ k : Fin L, plCurve P₀ (k.val : ℝ) = P₀[k.val]'k.isLt := by
      intro k
      simpa using h_seg k 0 ⟨le_rfl, zero_lt_one⟩

    have hReg₀ : IsRegularPolygonalLink [P₀] := by
      refine ⟨⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro P hP
        have hP_eq : P = P₀ := List.mem_singleton.mp hP
        rw [hP_eq]
        refine ⟨hL3, ?_⟩
        intro s hs t ht heq
        by_contra hne
        obtain ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h_double_pt hs ht hne (congrArg projXY heq)
        · have hz := (hW1 r).2.2.2.1
          rw [hkUsU_eq r, hkOsO_eq r, heq] at hz
          exact lt_irrefl _ hz
        · have hz := (hW1 r).2.2.2.1
          rw [hkUsU_eq r, hkOsO_eq r, heq] at hz
          exact lt_irrefl _ hz
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact False.elim (hij (Fin.ext (by omega)))
      · intro P hP
        have hP_eq : P = P₀ := List.mem_singleton.mp hP
        rw [hP_eq]
        intro k
        exact hNonVert k
      · intro i k j s hs hxy
        have hi0 : i.val = 0 := by have h : i.val < 1 := i.isLt; omega
        have hj0 : j.val = 0 := by have h : j.val < 1 := j.isLt; omega
        refine ⟨Fin.ext (by omega), ?_⟩
        have hk_lt : k.val < L := by simpa [hi0, L] using k.isLt
        have hs' : s ∈ Set.Ico (0 : ℝ) (L : ℝ) := by simpa [hj0, L] using hs
        have hxy' : projXY (plCurve P₀ ((k.val : ℤ) : ℝ)) = projXY (plCurve P₀ s) := by
          push_cast
          rw [hVertVal₀ ⟨k.val, hk_lt⟩]
          simpa [hi0, hj0] using hxy
        obtain ⟨m, hm⟩ := hVertAvoid (k.val : ℤ) s hxy'
        have hk_mem : ((k.val : ℤ) : ℝ) ∈ Set.Ico (0 : ℝ) (L : ℝ) :=
          ⟨by positivity, by exact_mod_cast hk_lt⟩
        have hzero := h_abs_mul_int hLpos
          (abs_lt.mpr ⟨by linarith [hk_mem.1, hs'.2], by linarith [hk_mem.2, hs'.1]⟩) hm
        push_cast at hzero
        linarith
      · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
        have hi₁ : i₁.val = 0 := by have h : i₁.val < 1 := i₁.isLt; omega
        have hi₂ : i₂.val = 0 := by have h : i₂.val < 1 := i₂.isLt; omega
        have hk₁ : k₁.val < L := by simpa [hi₁, L] using k₁.isLt
        have hk₂ : k₂.val < L := by simpa [hi₂, L] using k₂.isLt
        have hs₁_ne_s₂ : s₁ ≠ s₂ := fun heq => hne (Prod.ext (by omega) heq)
        have hs₁_mem : s₁ ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
          have h0 : (0 : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_nonneg _
          have h1 : (k₁.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hk₁
          exact ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        have hs₂_mem : s₂ ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
          have h0 : (0 : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_nonneg _
          have h1 : (k₂.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hk₂
          exact ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
        have hxy' : projXY (plCurve P₀ s₁) = projXY (plCurve P₀ s₂) := by
          simpa [hi₁, hi₂] using hxy
        obtain ⟨r, ⟨hs₁_eq, hs₂_eq⟩ | ⟨hs₁_eq, hs₂_eq⟩⟩ :=
          h_double_pt hs₁_mem hs₂_mem hs₁_ne_s₂ hxy'
        · refine ⟨?_, ?_⟩
          · have hd₁ : projXY (([P₀][i₁.val]'i₁.isLt)[(k₁.val + 1) % ([P₀][i₁.val]'i₁.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                projXY (([P₀][i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
                deriv (projXY ∘ plCurve P₀) (uPt r) := by
              have hseg₁ := h_deriv_seg ⟨k₁.val, hk₁⟩ (s₁ - (k₁.val : ℝ))
                ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
              rw [show (k₁.val : ℝ) + (s₁ - (k₁.val : ℝ)) = uPt r by linarith [hs₁_eq]] at hseg₁
              simpa [hi₁, L] using hseg₁.symm
            have hd₂ : projXY (([P₀][i₂.val]'i₂.isLt)[(k₂.val + 1) % ([P₀][i₂.val]'i₂.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                projXY (([P₀][i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) =
                deriv (projXY ∘ plCurve P₀) (oPt r) := by
              have hseg₂ := h_deriv_seg ⟨k₂.val, hk₂⟩ (s₂ - (k₂.val : ℝ))
                ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
              rw [show (k₂.val : ℝ) + (s₂ - (k₂.val : ℝ)) = oPt r by linarith [hs₂_eq]] at hseg₂
              simpa [hi₂, L] using hseg₂.symm
            rw [hd₁, hd₂, hmodL_deriv, hmodL_deriv]
            have hsign := (hCr r).2.2.2
            cases hpos : crossingIsPos (D[r.val]'r.isLt) <;> rw [hpos] at hsign
            · simp at hsign; linarith
            · simp at hsign; linarith
          · intro i₃ s₃ hs₃ hxy₃
            have hi₃ : i₃.val = 0 := by have h : i₃.val < 1 := i₃.isLt; omega
            by_cases heq₁ : s₃ = s₁
            · exact Or.inl ⟨Fin.ext (by omega), heq₁⟩
            · have hs₃_mem : s₃ ∈ Set.Ico (0 : ℝ) (L : ℝ) := by simpa [hi₃, L] using hs₃
              have hxy₃' : projXY (plCurve P₀ s₃) = projXY (plCurve P₀ s₁) := by
                simpa [hi₃, hi₁] using hxy₃
              obtain ⟨r', ⟨h3u, h1o⟩ | ⟨h3o, h1u⟩⟩ := h_double_pt hs₃_mem hs₁_mem heq₁ hxy₃'
              · have hu_o : uPt r = oPt r' := hs₁_eq.symm.trans h1o
                have h_arc_eq := hmodL_τ_inj
                  (hentry_bounds (r, false)).1 (hentry_bounds (r, false)).2
                  (hentry_bounds (r', true)).1 (hentry_bounds (r', true)).2 hu_o
                exact False.elim (Bool.false_ne_true (congrArg Prod.snd (hentry_inj h_arc_eq)))
              · have hu_u : uPt r = uPt r' := hs₁_eq.symm.trans h1u
                have h_arc_eq := hmodL_τ_inj
                  (hentry_bounds (r, false)).1 (hentry_bounds (r, false)).2
                  (hentry_bounds (r', false)).1 (hentry_bounds (r', false)).2 hu_u
                have hr_eq' : r = r' := congrArg Prod.fst (hentry_inj h_arc_eq)
                subst hr_eq'
                exact Or.inr ⟨Fin.ext (by omega), h3o.trans hs₂_eq.symm⟩
        · refine ⟨?_, ?_⟩
          · have hd₁ : projXY (([P₀][i₁.val]'i₁.isLt)[(k₁.val + 1) % ([P₀][i₁.val]'i₁.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                projXY (([P₀][i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
                deriv (projXY ∘ plCurve P₀) (oPt r) := by
              have hseg₁ := h_deriv_seg ⟨k₁.val, hk₁⟩ (s₁ - (k₁.val : ℝ))
                ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
              rw [show (k₁.val : ℝ) + (s₁ - (k₁.val : ℝ)) = oPt r by linarith [hs₁_eq]] at hseg₁
              simpa [hi₁, L] using hseg₁.symm
            have hd₂ : projXY (([P₀][i₂.val]'i₂.isLt)[(k₂.val + 1) % ([P₀][i₂.val]'i₂.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                projXY (([P₀][i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) =
                deriv (projXY ∘ plCurve P₀) (uPt r) := by
              have hseg₂ := h_deriv_seg ⟨k₂.val, hk₂⟩ (s₂ - (k₂.val : ℝ))
                ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
              rw [show (k₂.val : ℝ) + (s₂ - (k₂.val : ℝ)) = uPt r by linarith [hs₂_eq]] at hseg₂
              simpa [hi₂, L] using hseg₂.symm
            rw [hd₁, hd₂, hmodL_deriv, hmodL_deriv]
            have hsign := (hCr r).2.2.2
            cases hpos : crossingIsPos (D[r.val]'r.isLt) <;> rw [hpos] at hsign
            · simp at hsign; linarith
            · simp at hsign; linarith
          · intro i₃ s₃ hs₃ hxy₃
            have hi₃ : i₃.val = 0 := by have h : i₃.val < 1 := i₃.isLt; omega
            by_cases heq₁ : s₃ = s₁
            · exact Or.inl ⟨Fin.ext (by omega), heq₁⟩
            · have hs₃_mem : s₃ ∈ Set.Ico (0 : ℝ) (L : ℝ) := by simpa [hi₃, L] using hs₃
              have hxy₃' : projXY (plCurve P₀ s₃) = projXY (plCurve P₀ s₁) := by
                simpa [hi₃, hi₁] using hxy₃
              obtain ⟨r', ⟨h3u, h1o⟩ | ⟨h3o, h1u⟩⟩ := h_double_pt hs₃_mem hs₁_mem heq₁ hxy₃'
              · have ho_o : oPt r = oPt r' := hs₁_eq.symm.trans h1o
                have h_arc_eq := hmodL_τ_inj
                  (hentry_bounds (r, true)).1 (hentry_bounds (r, true)).2
                  (hentry_bounds (r', true)).1 (hentry_bounds (r', true)).2 ho_o
                have hr_eq' : r = r' := congrArg Prod.fst (hentry_inj h_arc_eq)
                subst hr_eq'
                exact Or.inr ⟨Fin.ext (by omega), h3u.trans hs₂_eq.symm⟩
              · have ho_u : oPt r = uPt r' := hs₁_eq.symm.trans h1u
                have h_arc_eq := hmodL_τ_inj
                  (hentry_bounds (r, true)).1 (hentry_bounds (r, true)).2
                  (hentry_bounds (r', false)).1 (hentry_bounds (r', false)).2 ho_u
                exact False.elim (Bool.noConfusion (congrArg Prod.snd (hentry_inj h_arc_eq)))

    
    have hW2 : ∀ (k₁ k₂ : Fin L) (α₁ α₂ : ℝ),
        α₁ ∈ Set.Ioo (0 : ℝ) 1 → α₂ ∈ Set.Ioo (0 : ℝ) 1 →
        projXY (plCurve P₀ ((k₁.val : ℝ) + α₁)) = projXY (plCurve P₀ ((k₂.val : ℝ) + α₂)) →
        projZ (plCurve P₀ ((k₁.val : ℝ) + α₁)) < projZ (plCurve P₀ ((k₂.val : ℝ) + α₂)) →
        ∃ r : Fin n,
          (k₁ = kU r ∧ α₁ = sU r ∧ k₂ = kO r ∧ α₂ = sO r) ∧
          (∀ r' : Fin n, k₁ = kU r' ∧ α₁ = sU r' ∧ k₂ = kO r' ∧ α₂ = sO r' → r' = r) := by
      intro k₁ k₂ α₁ α₂ hα₁ hα₂ hxy hz
      let t₁ := (k₁.val : ℝ) + α₁
      let t₂ := (k₂.val : ℝ) + α₂
      have ht₁_mem : t₁ ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
        have h0 : (0 : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_nonneg _
        have h1 : (k₁.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast k₁.isLt
        exact ⟨by dsimp [t₁]; linarith [hα₁.1], by dsimp [t₁]; linarith [hα₁.2]⟩
      have ht₂_mem : t₂ ∈ Set.Ico (0 : ℝ) (L : ℝ) := by
        have h0 : (0 : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_nonneg _
        have h1 : (k₂.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast k₂.isLt
        exact ⟨by dsimp [t₂]; linarith [hα₂.1], by dsimp [t₂]; linarith [hα₂.2]⟩
      have ht_ne : t₁ ≠ t₂ := by
        intro heq
        dsimp [t₁, t₂] at heq
        rw [heq] at hz
        exact lt_irrefl _ hz
      obtain ⟨r, ⟨ht₁_u, ht₂_o⟩ | ⟨ht₁_o, ht₂_u⟩⟩ := h_double_pt ht₁_mem ht₂_mem ht_ne hxy
      · have hfl₁ : Int.floor (uPt r) = (k₁.val : ℤ) := by
          rw [← ht₁_u]
          exact Int.floor_eq_iff.mpr ⟨by dsimp [t₁]; push_cast; linarith [hα₁.1],
                                      by dsimp [t₁]; push_cast; linarith [hα₁.2]⟩
        have hfl₂ : Int.floor (oPt r) = (k₂.val : ℤ) := by
          rw [← ht₂_o]
          exact Int.floor_eq_iff.mpr ⟨by dsimp [t₂]; push_cast; linarith [hα₂.1],
                                      by dsimp [t₂]; push_cast; linarith [hα₂.2]⟩
        have hk₁_eq : k₁ = kU r := Fin.ext (by dsimp [kU]; rw [hfl₁]; simp)
        have hk₂_eq : k₂ = kO r := Fin.ext (by dsimp [kO]; rw [hfl₂]; simp)
        have hα₁_eq : α₁ = sU r := by
          have hv : (k₁.val : ℝ) = ((kU r).val : ℝ) := by rw [hk₁_eq]
          linarith [ht₁_u, hkUsU_eq r]
        have hα₂_eq : α₂ = sO r := by
          have hv : (k₂.val : ℝ) = ((kO r).val : ℝ) := by rw [hk₂_eq]
          linarith [ht₂_o, hkOsO_eq r]
        refine ⟨r, ⟨hk₁_eq, hα₁_eq, hk₂_eq, hα₂_eq⟩, ?_⟩
        intro r' ⟨hk₁', hα₁', _, _⟩
        have hu_eq : uPt r' = uPt r := by
          rw [← hkUsU_eq r', ← hk₁', ← hα₁']
          exact ht₁_u
        have harc_eq := hmodL_τ_inj
          (hentry_bounds (r', false)).1 (hentry_bounds (r', false)).2
          (hentry_bounds (r, false)).1 (hentry_bounds (r, false)).2 hu_eq
        exact congrArg Prod.fst (hentry_inj harc_eq)
      · have hz_rev := (hW1 r).2.2.2.1
        rw [hkUsU_eq r, hkOsO_eq r, ← ht₂_u, ← ht₁_o] at hz_rev
        exact False.elim (lt_asymm hz hz_rev)

    
    obtain ⟨k₀, hk₀_le, hk₀_gt⟩ := hτ_part 0
    have hk₀_lt : τ k₀ < 0 := lt_of_le_of_ne hk₀_le (by simpa using hτ_nonint k₀ 0)
    let k_min : ℤ := k₀ + 1
    have hk_min_prev : τ (k_min - 1) < 0 := by simpa [k_min] using hk₀_lt
    have hk_min_pos : 0 < τ k_min := hk₀_gt

    let evPair : Fin (2 * n) → Fin n × Bool := fun idx =>
      entryEquiv.symm (arcIdx (k_min + (idx.val : ℤ)))
    let evR : Fin (2 * n) → Fin n := fun idx => (evPair idx).1
    let evOver : Fin (2 * n) → Bool := fun idx => (evPair idx).2
    let evTime : Fin (2 * n) → ℝ := fun idx =>
      if evOver idx then ((kO (evR idx)).val : ℝ) + sO (evR idx)
      else ((kU (evR idx)).val : ℝ) + sU (evR idx)

    have hev_arc : ∀ idx : Fin (2 * n),
        entryArc (evR idx, evOver idx) =
          (((k_min + (idx.val : ℤ) - 1) % (2 * (n : ℤ))).toNat) + 1 := by
      intro idx
      have h := hentryEquiv (evPair idx)
      simp only [evPair, Equiv.apply_symm_apply] at h
      exact h.symm
    have hevTime_eq : ∀ idx : Fin (2 * n), evTime idx = τ (k_min + (idx.val : ℤ)) := by
      intro idx
      have hk_lo : 0 < τ (k_min + (idx.val : ℤ)) :=
        lt_of_lt_of_le hk_min_pos (hτ_mono.monotone (by omega))
      have hk_hi : τ (k_min + (idx.val : ℤ)) < (L : ℝ) := by
        have hle_idx : k_min + (idx.val : ℤ) ≤ (k_min - 1) + ((2 * D.length : ℕ) : ℤ) := by
          have := idx.isLt; dsimp [n] at this; omega
        have hle_τ := hτ_mono.monotone hle_idx
        rw [hτ_per] at hle_τ
        dsimp [L]; linarith
      have hmod_id : modL (τ (k_min + (idx.val : ℤ))) = τ (k_min + (idx.val : ℤ)) :=
        hmodL_id _ ⟨le_of_lt hk_lo, hk_hi⟩
      have harc := harcVal_modL (k_min + (idx.val : ℤ))
      have ha_eq : arcVal (k_min + (idx.val : ℤ)) = entryArc (evR idx, evOver idx) :=
        (hev_arc idx).symm
      rw [← hmod_id, harc, ha_eq]
      dsimp only [evTime]
      cases hb : evOver idx
      · simp only [Bool.false_eq_true, ↓reduceIte, hkUsU_eq]; rfl
      · simp only [↓reduceIte, hkOsO_eq]; rfl
    have hev_mono : StrictMono evTime := by
      intro i j hij
      rw [hevTime_eq i, hevTime_eq j]
      exact hτ_mono (by have : i.val < j.val := hij; omega)
    have hev_bij : Function.Bijective (fun idx : Fin (2 * n) => (evR idx, evOver idx)) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_, by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]⟩
      intro i j heq
      have h1 := Prod.mk.inj heq
      have ht : evTime i = evTime j := by
        dsimp [evTime]; rw [h1.1, h1.2]
      exact hev_mono.injective ht

    clear hτ_shift_nat hτ_shift hτ_part_aux hτ_part hmodL_id hmodL_shift hmodL_curve hmodL_deriv
      harcVal_modL h_double_pt hVertVal₀ hk₀_le hk₀_gt hk₀_lt hk_min_prev hk_min_pos hevTime_eq

    
    have h_opt_some : ∀ r : Fin n,
        ∃ cr : RawPolyCrossing,
          edgePairCrossingOpt [P₀] 0 (kU r).val 0 (kO r).val = some cr ∧
          cr.cU = 0 ∧ cr.kU = (kU r).val ∧ cr.sU = sU r ∧
          cr.cO = 0 ∧ cr.kO = (kO r).val ∧ cr.sO = sO r ∧
          cr.isPos = crossingIsPos (D[r.val]'r.isLt) := by
      intro r
      obtain ⟨h1, h2, h3, h4, h5⟩ := hW1 r
      exact h_opt_comp (kU r) (kO r) (sU r) (sO r) (crossingIsPos (D[r.val]'r.isLt)) h1 h2 h3 h4 h5
    have h_pair_inj : Function.Injective (fun r : Fin n => ((kU r).val, (kO r).val)) := by
      intro r₁ r₂ heq
      obtain ⟨cr₁, hcr₁, _, _, hsU₁, _, _, _, _⟩ := h_opt_some r₁
      obtain ⟨cr₂, hcr₂, _, _, hsU₂, _, _, _, _⟩ := h_opt_some r₂
      have hkU_eq : (kU r₁).val = (kU r₂).val := (Prod.mk.inj heq).1
      have hkO_eq : (kO r₁).val = (kO r₂).val := (Prod.mk.inj heq).2
      rw [hkU_eq, hkO_eq, hcr₂] at hcr₁
      injection hcr₁ with hcr_eq
      subst hcr_eq
      have hu_eq : uPt r₁ = uPt r₂ := by
        rw [← hkUsU_eq r₁, ← hkUsU_eq r₂, hkU_eq, ← hsU₁, ← hsU₂]
      have harc_eq := hmodL_τ_inj
        (hentry_bounds (r₁, false)).1 (hentry_bounds (r₁, false)).2
        (hentry_bounds (r₂, false)).1 (hentry_bounds (r₂, false)).2 hu_eq
      exact congrArg Prod.fst (hentry_inj harc_eq)
    have h_opt_none : ∀ k₁ < L, ∀ k₂ < L,
        (∀ r : Fin n, (k₁, k₂) ≠ ((kU r).val, (kO r).val)) →
        edgePairCrossingOpt [P₀] 0 k₁ 0 k₂ = none := by
      intro k₁ hk₁ k₂ hk₂ hnot
      cases hopt : edgePairCrossingOpt [P₀] 0 k₁ 0 k₂ with
      | none => rfl
      | some cr =>
        obtain ⟨hs1, hs2, hxy, hz⟩ := h_opt_sound k₁ k₂ cr hk₁ hk₂ hopt
        obtain ⟨r, ⟨hk₁_eq, _, hk₂_eq, _⟩, _⟩ := hW2 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ cr.sU cr.sO hs1 hs2 hxy hz
        exact False.elim (hnot r (Prod.ext (congrArg Fin.val hk₁_eq) (congrArg Fin.val hk₂_eq)))

    let cr_fn : Fin n → RawPolyCrossing := fun r => Classical.choose (h_opt_some r)
    have hcr_fn_spec : ∀ r : Fin n,
        edgePairCrossingOpt [P₀] 0 (kU r).val 0 (kO r).val = some (cr_fn r) ∧
        (cr_fn r).cU = 0 ∧ (cr_fn r).kU = (kU r).val ∧ (cr_fn r).sU = sU r ∧
        (cr_fn r).cO = 0 ∧ (cr_fn r).kO = (kO r).val ∧ (cr_fn r).sO = sO r ∧
        (cr_fn r).isPos = crossingIsPos (D[r.val]'r.isLt) :=
      fun r => Classical.choose_spec (h_opt_some r)
    have hcr_fn_inj : Function.Injective cr_fn := by
      intro r₁ r₂ heq
      apply h_pair_inj
      have hk1 : (kU r₁).val = (kU r₂).val := by
        rw [← (hcr_fn_spec r₁).2.2.1, heq, (hcr_fn_spec r₂).2.2.1]
      have hk2 : (kO r₁).val = (kO r₂).val := by
        rw [← (hcr_fn_spec r₁).2.2.2.2.2.1, heq, (hcr_fn_spec r₂).2.2.2.2.2.1]
      exact Prod.ext hk1 hk2

    let unsorted := (List.range L).flatMap (fun k₁ =>
      (List.range L).filterMap (fun k₂ => edgePairCrossingOpt [P₀] 0 k₁ 0 k₂))
    have h_unsorted_nodup : unsorted.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro k₁ _
        apply List.Nodup.filterMap _ List.nodup_range
        intro a a' cr ha ha'
        rw [Option.mem_def] at ha ha'
        rw [← (h_opt_idx 0 k₁ 0 a cr ha).2.2.2, (h_opt_idx 0 k₁ 0 a' cr ha').2.2.2]
      · refine List.nodup_range.imp ?_
        intro k₁ k₁' hne cr h1 h2
        rw [List.mem_filterMap] at h1 h2
        rcases h1 with ⟨k₂, _, hk₂⟩
        rcases h2 with ⟨k₂', _, hk₂'⟩
        exact hne (by rw [← (h_opt_idx 0 k₁ 0 k₂ cr hk₂).2.1, (h_opt_idx 0 k₁' 0 k₂' cr hk₂').2.1])
    have h_unsorted_perm : unsorted.Perm (List.ofFn cr_fn) := by
      rw [List.perm_ext_iff_of_nodup h_unsorted_nodup (List.nodup_ofFn.mpr hcr_fn_inj)]
      intro x
      simp only [unsorted, List.mem_flatMap, List.mem_filterMap, List.mem_range, List.mem_ofFn]
      constructor
      · rintro ⟨k₁, hk₁, k₂, hk₂, hopt⟩
        by_cases hex : ∃ r : Fin n, (k₁, k₂) = ((kU r).val, (kO r).val)
        · rcases hex with ⟨r, hpair⟩
          have hk1_eq := (Prod.mk.inj hpair).1
          have hk2_eq := (Prod.mk.inj hpair).2
          rw [hk1_eq, hk2_eq, (hcr_fn_spec r).1] at hopt
          injection hopt with hx
          exact ⟨r, hx⟩
        · have hex' : ∀ r : Fin n, (k₁, k₂) ≠ ((kU r).val, (kO r).val) :=
            fun r h => hex ⟨r, h⟩
          rw [h_opt_none k₁ hk₁ k₂ hk₂ hex'] at hopt
          cases hopt
      · rintro ⟨r, rfl⟩
        exact ⟨(kU r).val, (kU r).isLt, (kO r).val, (kO r).isLt, (hcr_fn_spec r).1⟩

    let crs := rawPolyCrossings [P₀]
    have h_crs_eq : crs = unsorted.mergeSort rawCrossingLe := by
      unfold crs rawPolyCrossings
      simp only [List.length_singleton, List.range_one, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rfl
    have h_crs_perm : crs.Perm (List.ofFn cr_fn) := by
      rw [h_crs_eq]
      exact (List.mergeSort_perm unsorted rawCrossingLe).trans h_unsorted_perm
    have h_crs_len : crs.length = n := by
      simpa using h_crs_perm.length_eq
    have h_crs_mem : ∀ r : Fin n, ∃ i : ℕ, ∃ hi : i < crs.length, crs[i]'hi = cr_fn r := by
      intro r
      have hmem : cr_fn r ∈ crs := h_crs_perm.mem_iff.mpr (List.mem_ofFn.mpr ⟨r, rfl⟩)
      exact List.mem_iff_getElem.mp hmem
    let π_cr_fn : Fin n → Fin n := fun r =>
      ⟨Classical.choose (h_crs_mem r), Nat.lt_of_lt_of_eq (Classical.choose (Classical.choose_spec (h_crs_mem r))) h_crs_len⟩
    have hπ_cr_fn_get : ∀ r : Fin n,
        crs[(π_cr_fn r).val]'(Nat.lt_of_lt_of_eq (π_cr_fn r).isLt h_crs_len.symm) = cr_fn r :=
      fun r => Classical.choose_spec (Classical.choose_spec (h_crs_mem r))
    have hπ_cr_bij : Function.Bijective π_cr_fn := by
      apply Finite.injective_iff_bijective.mp
      intro r₁ r₂ heq
      apply hcr_fn_inj
      have hv : (π_cr_fn r₁).val = (π_cr_fn r₂).val := congrArg Fin.val heq
      rw [← hπ_cr_fn_get r₁, ← hπ_cr_fn_get r₂]
      congr 1
    let π_cr : Equiv.Perm (Fin n) := Equiv.ofBijective π_cr_fn hπ_cr_bij
    have h_crs_at : ∀ r : Fin n,
        crs[(π_cr r).val]'(Nat.lt_of_lt_of_eq (π_cr r).isLt h_crs_len.symm) = cr_fn r :=
      fun r => hπ_cr_fn_get r

    
    let evU : Fin n → ℝ × ℕ × ℕ × ℕ := fun r =>
      (((kU r).val : ℝ) + sU r, (π_cr r).val, 0, 2)
    let evO : Fin n → ℝ × ℕ × ℕ × ℕ := fun r =>
      (((kO r).val : ℝ) + sO r, (π_cr r).val,
        if crossingIsPos (D[r.val]'r.isLt) then 3 else 1,
        if crossingIsPos (D[r.val]'r.isLt) then 1 else 3)
    let evModel : Fin (2 * n) → ℝ × ℕ × ℕ × ℕ := fun idx =>
      if evOver idx then evO (evR idx) else evU (evR idx)

    have hevModel_fst : ∀ idx : Fin (2 * n), (evModel idx).1 = evTime idx := by
      intro idx
      dsimp [evModel, evTime, evU, evO]
      cases evOver idx <;> rfl
    have hevModel_inj : Function.Injective evModel := by
      intro i j heq
      have h1 : evTime i = evTime j := by rw [← hevModel_fst, ← hevModel_fst, heq]
      exact hev_mono.injective h1

    let rawEvs := (List.range crs.length).flatMap (fun r_ext =>
      match crs[r_ext]? with
      | none => []
      | some cr =>
          (if cr.cU == 0 then [((cr.kU : ℝ) + cr.sU, r_ext, 0, 2)] else []) ++
          (if cr.cO == 0 then
            [((cr.kO : ℝ) + cr.sO, r_ext,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else []))
    have h_rawEvs_block : ∀ r_ext (hr : r_ext < crs.length),
        (match crs[r_ext]? with
         | none => []
         | some cr =>
             (if cr.cU == 0 then [((cr.kU : ℝ) + cr.sU, r_ext, 0, 2)] else []) ++
             (if cr.cO == 0 then
               [((cr.kO : ℝ) + cr.sO, r_ext,
                 if cr.isPos then 3 else 1,
                 if cr.isPos then 1 else 3)]
              else [])) =
        let r := π_cr.symm ⟨r_ext, Nat.lt_of_lt_of_eq hr h_crs_len⟩
        [evU r, evO r] := by
      intro r_ext hr
      let r := π_cr.symm ⟨r_ext, Nat.lt_of_lt_of_eq hr h_crs_len⟩
      have h_pi_r : (π_cr r).val = r_ext := by simp [r]
      have h_get? : crs[r_ext]? = some (cr_fn r) := by
        rw [List.getElem?_eq_getElem hr]
        congr 1
        rw [← h_crs_at r]
        congr 1
        exact h_pi_r.symm
      rw [h_get?]
      obtain ⟨_, hcU, hkU, hsU, hcO, hkO, hsO, hisPos⟩ := hcr_fn_spec r
      simp only [hcU, hkU, hsU, hcO, hkO, hsO, hisPos, beq_self_eq_true, ↓reduceIte,
        List.singleton_append]
      dsimp only [evU, evO]
      rw [h_pi_r]
    have h_rawEvs_nodup : rawEvs.Nodup := by
      dsimp only [rawEvs]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro r_ext hr
        rw [List.mem_range] at hr
        rw [h_rawEvs_block r_ext hr]
        dsimp only [evU, evO]
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_self, and_true]
        intro heq
        have h3 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
        cases hc : crossingIsPos (D[(π_cr.symm ⟨r_ext, Nat.lt_of_lt_of_eq hr h_crs_len⟩).val]'(π_cr.symm _).isLt) <;>
          simp [hc] at h3
      · refine List.nodup_range.imp ?_
        intro r₁ r₂ hne e he₁ he₂
        dsimp only at he₁ he₂
        cases hg₁ : crs[r₁]? with
        | none => simp [hg₁] at he₁
        | some cr₁ =>
          cases hg₂ : crs[r₂]? with
          | none => simp [hg₂] at he₂
          | some cr₂ =>
            obtain ⟨hr₁, _⟩ := List.getElem?_eq_some_iff.mp hg₁
            obtain ⟨hr₂, _⟩ := List.getElem?_eq_some_iff.mp hg₂
            rw [h_rawEvs_block r₁ hr₁] at he₁
            rw [h_rawEvs_block r₂ hr₂] at he₂
            have h_r1 : e.2.1 = r₁ := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁
              rcases he₁ with rfl | rfl <;> simp [evU, evO]
            have h_r2 : e.2.1 = r₂ := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he₂
              rcases he₂ with rfl | rfl <;> simp [evU, evO]
            exact hne (h_r1.symm.trans h_r2)
    have h_rawEvs_perm : rawEvs.Perm (List.ofFn evModel) := by
      rw [List.perm_ext_iff_of_nodup h_rawEvs_nodup (List.nodup_ofFn.mpr hevModel_inj)]
      intro e
      simp only [rawEvs, List.mem_flatMap, List.mem_range, List.mem_ofFn]
      constructor
      · rintro ⟨r_ext, hr, he_mem⟩
        rw [h_rawEvs_block r_ext hr] at he_mem
        let r := π_cr.symm ⟨r_ext, Nat.lt_of_lt_of_eq hr h_crs_len⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
        rcases he_mem with rfl | rfl
        · obtain ⟨idx, hidx⟩ := hev_bij.2 (r, false)
          refine ⟨idx, ?_⟩
          dsimp [evModel]
          rw [(Prod.mk.inj hidx).1, (Prod.mk.inj hidx).2]
          rfl
        · obtain ⟨idx, hidx⟩ := hev_bij.2 (r, true)
          refine ⟨idx, ?_⟩
          dsimp [evModel]
          rw [(Prod.mk.inj hidx).1, (Prod.mk.inj hidx).2]
          rfl
      · rintro ⟨idx, rfl⟩
        let r := evR idx
        let r_ext := (π_cr r).val
        have hr_ext : r_ext < crs.length := Nat.lt_of_lt_of_eq (π_cr r).isLt h_crs_len.symm
        refine ⟨r_ext, hr_ext, ?_⟩
        rw [h_rawEvs_block r_ext hr_ext]
        have hsymm : π_cr.symm ⟨r_ext, (π_cr r).isLt⟩ = r := π_cr.symm_apply_apply r
        dsimp only
        rw [hsymm]
        dsimp only [evModel]
        cases evOver idx <;> simp [r]

    let evs := compCrossingEvents crs 0
    have h_evs_perm : evs.Perm (List.ofFn evModel) := by
      change (rawEvs.mergeSort polyEventLe).Perm (List.ofFn evModel)
      exact (List.mergeSort_perm rawEvs polyEventLe).trans h_rawEvs_perm
    have h_evs_pw : evs.Pairwise (fun a b => a.1 ≤ b.1) := by
      have hpw := List.pairwise_mergeSort h_evLe_trans h_evLe_total rawEvs
      refine hpw.imp ?_
      intro a b hab
      rw [h_evLe_iff] at hab
      rcases hab with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h_model_pw : (List.ofFn evModel).Pairwise (fun a b => a.1 ≤ b.1) := by
      rw [List.pairwise_ofFn]
      intro i j hij
      rw [hevModel_fst, hevModel_fst]
      exact le_of_lt (hev_mono hij)
    have h_evs_eq : evs = List.ofFn evModel := by
      apply List.Perm.eq_of_pairwise _ h_evs_pw h_model_pw h_evs_perm
      intro a b ha hb hab hba
      have ha' : a ∈ List.ofFn evModel := h_evs_perm.mem_iff.mp ha
      rw [List.mem_ofFn] at ha' hb
      rcases ha' with ⟨i, rfl⟩
      rcases hb with ⟨j, rfl⟩
      have ht : evTime i = evTime j := by
        rw [← hevModel_fst, ← hevModel_fst]
        exact le_antisymm hab hba
      rw [hev_mono.injective ht]

    clear h_unsorted_nodup h_unsorted_perm h_crs_eq h_crs_perm hevModel_fst hevModel_inj
      h_rawEvs_block h_rawEvs_nodup h_rawEvs_perm h_evs_perm h_evs_pw h_model_pw

    have h_evs_len : evs.length = 2 * n := by
      rw [h_evs_eq, List.length_ofFn]
    have h_evs_nonempty : evs.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro hnil
      have hl : evs.length = 0 := by rw [hnil]; rfl
      omega

    
    let L_ext := extractCheckerboardLink [P₀] [0] 0
    have h_free_nil : (List.range [P₀].length).filter (fun c => (compCrossingEvents crs c).isEmpty) = [] := by
      simp only [List.length_singleton, List.range_one]
      change List.filter (fun c => (compCrossingEvents crs c).isEmpty) [0] = []
      simp [List.filter, show (compCrossingEvents crs 0).isEmpty = false from h_evs_nonempty]
    have hL_nf : L_ext.numFree = 0 := by
      dsimp [L_ext, extractCheckerboardLink]
      change ((List.range [P₀].length).filter (fun c => (compCrossingEvents crs c).isEmpty)).length = 0
      rw [h_free_nil]; rfl
    have hL_frc : L_ext.freeRightColor = [] := by
      dsimp [L_ext, extractCheckerboardLink]
      change List.map _ ((List.range [P₀].length).filter (fun c => (compCrossingEvents crs c).isEmpty)) = []
      rw [h_free_nil]; rfl
    have hL_fsc : L_ext.freeSurfComp = [] := by
      dsimp [L_ext, extractCheckerboardLink]
      change List.map _ ((List.range [P₀].length).filter (fun c => (compCrossingEvents crs c).isEmpty)) = []
      rw [h_free_nil]; rfl
    have hL_nsc : L_ext.numSecondComps = 0 := rfl

    let pOut : Fin (2 * n) → ℕ := fun idx => 4 * (evModel idx).2.1 + (evModel idx).2.2.2
    let pIn : Fin (2 * n) → ℕ := fun idx => 4 * (evModel idx).2.1 + (evModel idx).2.2.1
    let nextFin : Fin (2 * n) → Fin (2 * n) := fun idx =>
      ⟨(idx.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
    let prevFin : Fin (2 * n) → Fin (2 * n) := fun idx =>
      ⟨(idx.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩

    have hn_ge1 : 1 ≤ n := hn1
    have h_next_prev : ∀ idx : Fin (2 * n), nextFin (prevFin idx) = idx := by
      intro idx
      have hi_lt : idx.val < 2 * n := idx.isLt
      apply Fin.ext
      dsimp only [nextFin, prevFin]
      by_cases h0 : idx.val = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show 2 * n - 1 < 2 * n by omega),
            show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
      · have hsub : idx.val + 2 * n - 1 = (idx.val - 1) + 2 * n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show idx.val - 1 < 2 * n by omega),
            show idx.val - 1 + 1 = idx.val by omega, Nat.mod_eq_of_lt hi_lt]
    have h_prev_next : ∀ idx : Fin (2 * n), prevFin (nextFin idx) = idx := by
      intro idx
      have hi_lt : idx.val < 2 * n := idx.isLt
      apply Fin.ext
      dsimp only [nextFin, prevFin]
      by_cases hlast : idx.val + 1 < 2 * n
      · rw [Nat.mod_eq_of_lt hlast, show idx.val + 1 + 2 * n - 1 = idx.val + 2 * n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
      · have heq : idx.val + 1 = 2 * n := by omega
        rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show 2 * n - 1 < 2 * n by omega)]
        omega

    let rawDirArcs : List (ℕ × ℕ × ℕ) :=
      (List.range [P₀].length).flatMap (fun c =>
        let evs' := compCrossingEvents crs c
        if evs'.isEmpty then []
        else
          (List.range evs'.length).map (fun idx =>
            let evOut := evs'.getD idx (0, 0, 0, 0)
            let evIn := evs'.getD ((idx + 1) % evs'.length) (0, 0, 0, 0)
            (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, ([0] : List ℕ).getD c 0)))
    let dirArcsModel : List (ℕ × ℕ × ℕ) :=
      (List.range (2 * n)).map (fun k =>
        let evOut := evs.getD k (0, 0, 0, 0)
        let evIn := evs.getD ((k + 1) % (2 * n)) (0, 0, 0, 0)
        (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, 0))
    have h_allDirArcs_eq : rawDirArcs = dirArcsModel := by
      dsimp only [rawDirArcs]
      simp only [List.length_singleton, List.range_one, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      change (if evs.isEmpty then [] else
          (List.range evs.length).map (fun idx =>
            let evOut := evs.getD idx (0, 0, 0, 0)
            let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
            (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, ([0] : List ℕ).getD 0 0))) =
        dirArcsModel
      rw [h_evs_nonempty]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h_evs_len]
      rfl

    have hL_psc : L_ext.portSurfComp = List.replicate (4 * D.length) 0 := by
      have h_psc_def : L_ext.portSurfComp =
          (List.range (4 * crs.length)).map (fun p =>
            match rawDirArcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
            | some e => e.2.2
            | none => 0) := rfl
      rw [h_psc_def, h_crs_len, h_allDirArcs_eq]
      have hzero : ∀ p : ℕ,
          (match dirArcsModel.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
           | some e => e.2.2
           | none => 0) = 0 := by
        intro p
        cases hf : dirArcsModel.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
        | none => rfl
        | some e =>
          have hmem := List.mem_of_find?_eq_some hf
          simp only [dirArcsModel, List.mem_map, List.mem_range] at hmem
          rcases hmem with ⟨k, _, rfl⟩
          rfl
      simp only [hzero, List.map_const', List.length_range]
      rfl

    have h_dirArc_getD : ∀ k (hk : k < 2 * n),
        dirArcsModel.getD k (0, 0, 0) = (pOut ⟨k, hk⟩, pIn (nextFin ⟨k, hk⟩), 0) := by
      intro k hk
      have hlen_da : dirArcsModel.length = 2 * n := by simp [dirArcsModel]
      have hk_da : k < dirArcsModel.length := hlen_da ▸ hk
      rw [List.getD_eq_getElem _ _ hk_da]
      simp only [dirArcsModel, List.getElem_map, List.getElem_range]
      have h_evs_k : evs.getD k (0, 0, 0, 0) = evModel ⟨k, hk⟩ := by
        rw [h_evs_eq]
        have hk_fn : k < (List.ofFn evModel).length := by simp [hk]
        rw [List.getD_eq_getElem _ _ hk_fn, List.getElem_ofFn]
      have h_evs_nxt : evs.getD ((k + 1) % (2 * n)) (0, 0, 0, 0) = evModel (nextFin ⟨k, hk⟩) := by
        rw [h_evs_eq]
        have hn_fn : (k + 1) % (2 * n) < (List.ofFn evModel).length := by
          simp [Nat.mod_lt _ (show 0 < 2 * n by omega)]
        rw [List.getD_eq_getElem _ _ hn_fn, List.getElem_ofFn]
      rw [h_evs_k, h_evs_nxt]

    have hp_rem_lt : ∀ idx : Fin (2 * n),
        (evModel idx).2.1 = (π_cr (evR idx)).val ∧
        (evModel idx).2.2.1 < 4 ∧ (evModel idx).2.2.2 < 4 := by
      intro idx
      dsimp only [evModel, evU, evO]
      cases evOver idx
      · simp
      · cases crossingIsPos (D[(evR idx).val]'(evR idx).isLt) <;> simp
    have hpOut_ne_pIn : ∀ i j : Fin (2 * n), pOut i ≠ pIn j := by
      intro i j heq
      obtain ⟨hr_i, _, hout_lt⟩ := hp_rem_lt i
      obtain ⟨hr_j, hin_lt, _⟩ := hp_rem_lt j
      dsimp only [pOut, pIn] at heq
      have h_div : (evModel i).2.1 = (evModel j).2.1 := by omega
      have h_rem : (evModel i).2.2.2 = (evModel j).2.2.1 := by omega
      have hr_eq : evR i = evR j := by
        rw [hr_i, hr_j] at h_div
        exact π_cr.injective (Fin.ext h_div)
      dsimp only [evModel, evU, evO] at h_rem
      rw [hr_eq] at h_rem
      cases hi : evOver i <;> cases hj : evOver j <;>
        cases hc : crossingIsPos (D[(evR j).val]'(evR j).isLt) <;>
        simp [hi, hj, hc] at h_rem
    have hpOut_inj : Function.Injective pOut := by
      intro i j heq
      obtain ⟨hr_i, _, hout_i⟩ := hp_rem_lt i
      obtain ⟨hr_j, _, hout_j⟩ := hp_rem_lt j
      dsimp only [pOut] at heq
      have h_div : (evModel i).2.1 = (evModel j).2.1 := by omega
      have h_rem : (evModel i).2.2.2 = (evModel j).2.2.2 := by omega
      have hr_eq : evR i = evR j := by
        rw [hr_i, hr_j] at h_div
        exact π_cr.injective (Fin.ext h_div)
      have ho_eq : evOver i = evOver j := by
        dsimp only [evModel, evU, evO] at h_rem
        rw [hr_eq] at h_rem
        cases hi : evOver i <;> cases hj : evOver j <;>
          cases hc : crossingIsPos (D[(evR j).val]'(evR j).isLt) <;>
          simp [hi, hj, hc] at h_rem ⊢
      exact hev_bij.1 (Prod.ext hr_eq ho_eq)
    have hpIn_inj : Function.Injective pIn := by
      intro i j heq
      obtain ⟨hr_i, hin_i, _⟩ := hp_rem_lt i
      obtain ⟨hr_j, hin_j, _⟩ := hp_rem_lt j
      dsimp only [pIn] at heq
      have h_div : (evModel i).2.1 = (evModel j).2.1 := by omega
      have h_rem : (evModel i).2.2.1 = (evModel j).2.2.1 := by omega
      have hr_eq : evR i = evR j := by
        rw [hr_i, hr_j] at h_div
        exact π_cr.injective (Fin.ext h_div)
      have ho_eq : evOver i = evOver j := by
        dsimp only [evModel, evU, evO] at h_rem
        rw [hr_eq] at h_rem
        cases hi : evOver i <;> cases hj : evOver j <;>
          cases hc : crossingIsPos (D[(evR j).val]'(evR j).isLt) <;>
          simp [hi, hj, hc] at h_rem ⊢
      exact hev_bij.1 (Prod.ext hr_eq ho_eq)

    let portArcModel : ℕ → ℕ := fun p =>
      match (List.range dirArcsModel.length).find? (fun k =>
        let e := dirArcsModel.getD k (0, 0, 0)
        (e.1 == p) || (e.2.1 == p)) with
      | some k => k + 1
      | none => 0
    have h_portArc_out : ∀ idx : Fin (2 * n), portArcModel (pOut idx) = idx.val + 1 := by
      intro idx
      dsimp only [portArcModel]
      have hlen_da : dirArcsModel.length = 2 * n := by simp [dirArcsModel]
      rw [hlen_da]
      have hf := h_find_uniq (2 * n) idx.val
        (fun k => let e := dirArcsModel.getD k (0, 0, 0); (e.1 == pOut idx) || (e.2.1 == pOut idx))
        idx.isLt
        (by rw [h_dirArc_getD idx.val idx.isLt]; simp)
        (by
          intro k hk hhit
          rw [h_dirArc_getD k hk] at hhit
          simp only [Bool.or_eq_true, beq_iff_eq] at hhit
          rcases hhit with h1 | h2
          · exact congrArg Fin.val (hpOut_inj h1)
          · exact False.elim (hpOut_ne_pIn idx (nextFin ⟨k, hk⟩) h2.symm))
      rw [hf]
    have h_portArc_in : ∀ idx : Fin (2 * n), portArcModel (pIn idx) = (prevFin idx).val + 1 := by
      intro idx
      dsimp only [portArcModel]
      have hlen_da : dirArcsModel.length = 2 * n := by simp [dirArcsModel]
      rw [hlen_da]
      have hf := h_find_uniq (2 * n) (prevFin idx).val
        (fun k => let e := dirArcsModel.getD k (0, 0, 0); (e.1 == pIn idx) || (e.2.1 == pIn idx))
        (prevFin idx).isLt
        (by
          rw [h_dirArc_getD (prevFin idx).val (prevFin idx).isLt]
          have hnp : nextFin ⟨(prevFin idx).val, (prevFin idx).isLt⟩ = idx := h_next_prev idx
          rw [hnp]; simp)
        (by
          intro k hk hhit
          rw [h_dirArc_getD k hk] at hhit
          simp only [Bool.or_eq_true, beq_iff_eq] at hhit
          rcases hhit with h1 | h2
          · exact False.elim (hpOut_ne_pIn ⟨k, hk⟩ idx h1)
          · have hnxt_eq : nextFin ⟨k, hk⟩ = idx := hpIn_inj h2
            have hprev_eq := congrArg prevFin hnxt_eq
            rw [h_prev_next ⟨k, hk⟩] at hprev_eq
            exact congrArg Fin.val hprev_eq)
      rw [hf]

    
    let N2 : ℤ := 2 * (n : ℤ)
    have hN2_eq : N2 = 2 * (n : ℤ) := rfl
    have hN2_gt1 : (1 : ℤ) < N2 := by omega
    let π_arc : ℕ → ℕ := fun m =>
      if 1 ≤ m ∧ m ≤ 2 * n then (((k_min + (m : ℤ) - 1) % N2).toNat) + 1 else m
    let π_inv : ℕ → ℕ := fun y =>
      if 1 ≤ y ∧ y ≤ 2 * n then ((((y : ℤ) - 1 - k_min) % N2).toNat) + 1 else y

    have hπ_arc_val : ∀ m ∈ Set.Icc 1 (2 * n),
        π_arc m = (((k_min + (m : ℤ) - 1) % N2).toNat) + 1 := by
      intro m ⟨hm1, hm2⟩
      dsimp only [π_arc]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨hm1, hm2⟩)
    have hπ_inv_val : ∀ y ∈ Set.Icc 1 (2 * n),
        π_inv y = ((((y : ℤ) - 1 - k_min) % N2).toNat) + 1 := by
      intro y ⟨hy1, hy2⟩
      dsimp only [π_inv]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨hy1, hy2⟩)
    have hπ_arc_maps : Set.MapsTo π_arc (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) := by
      intro m hm
      rw [hπ_arc_val m hm]
      have h0 := Int.emod_nonneg (k_min + (m : ℤ) - 1) (ne_of_gt hN2_pos)
      have h1 := Int.emod_lt_of_pos (k_min + (m : ℤ) - 1) hN2_pos
      dsimp only [N2]
      exact ⟨by omega, by omega⟩
    have hπ_inv_maps : Set.MapsTo π_inv (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) := by
      intro y hy
      rw [hπ_inv_val y hy]
      have h0 := Int.emod_nonneg ((y : ℤ) - 1 - k_min) (ne_of_gt hN2_pos)
      have h1 := Int.emod_lt_of_pos ((y : ℤ) - 1 - k_min) hN2_pos
      dsimp only [N2]
      exact ⟨by omega, by omega⟩
    have hπ_left : ∀ m ∈ Set.Icc 1 (2 * n), π_inv (π_arc m) = m := by
      intro m hm
      have hy := hπ_arc_maps hm
      rw [hπ_inv_val (π_arc m) hy, hπ_arc_val m hm]
      rcases hm with ⟨hm1, hm2⟩
      let r := (k_min + (m : ℤ) - 1) % N2
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hN2_pos)
      have hr_def := Int.emod_add_mul_ediv (k_min + (m : ℤ) - 1) N2
      have htn : ((r.toNat + 1 : ℕ) : ℤ) - 1 - k_min =
          ((m : ℤ) - 1) + (-((k_min + (m : ℤ) - 1) / N2)) * N2 := by
        have h1 : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
        dsimp [r] at h1 ⊢
        push_cast
        linarith
      change (((((r.toNat + 1 : ℕ) : ℤ) - 1 - k_min) % N2).toNat) + 1 = m
      rw [htn, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hπ_right : ∀ y ∈ Set.Icc 1 (2 * n), π_arc (π_inv y) = y := by
      intro y hy
      have hm := hπ_inv_maps hy
      rw [hπ_arc_val (π_inv y) hm, hπ_inv_val y hy]
      rcases hy with ⟨hy1, hy2⟩
      let s := ((y : ℤ) - 1 - k_min) % N2
      have hs0 : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hN2_pos)
      have hs_def := Int.emod_add_mul_ediv ((y : ℤ) - 1 - k_min) N2
      have htn : k_min + ((s.toNat + 1 : ℕ) : ℤ) - 1 =
          ((y : ℤ) - 1) + (-(((y : ℤ) - 1 - k_min) / N2)) * N2 := by
        have h1 : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs0
        dsimp [s] at h1 ⊢
        push_cast
        linarith
      change (((k_min + ((s.toNat + 1 : ℕ) : ℤ) - 1) % N2).toNat) + 1 = y
      rw [htn, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hπ_arc_bij : Set.BijOn π_arc (Set.Icc 1 (2 * D.length)) (Set.Icc 1 (2 * D.length)) := by
      refine ⟨hπ_arc_maps, ?_, ?_⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [← hπ_left m₁ hm₁, ← hπ_left m₂ hm₂, heq]
      · intro y hy
        exact ⟨π_inv y, hπ_inv_maps hy, hπ_right y hy⟩

    let aFn : Fin (2 * n) → ℕ := fun idx => (((k_min + (idx.val : ℤ) - 1) % N2).toNat) + 1
    have hπ_arc_in : ∀ idx : Fin (2 * n), π_arc ((prevFin idx).val + 1) = aFn idx := by
      intro idx
      have hi_lt : idx.val < 2 * n := idx.isLt
      have hp_lt : (prevFin idx).val < 2 * n := (prevFin idx).isLt
      rw [hπ_arc_val ((prevFin idx).val + 1) ⟨by omega, by omega⟩]
      dsimp only [aFn]
      congr 2
      have hcast : k_min + (((prevFin idx).val + 1 : ℕ) : ℤ) - 1 = k_min + ((prevFin idx).val : ℤ) := by
        push_cast; ring
      rw [hcast]
      dsimp only [prevFin]
      by_cases h0 : idx.val = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show 2 * n - 1 < 2 * n by omega)]
        have heq_z : k_min + ((2 * n - 1 : ℕ) : ℤ) = (k_min + 0 - 1) + 1 * N2 := by omega
        rw [heq_z, Int.add_mul_emod_self_right]
        rfl
      · have hsub : idx.val + 2 * n - 1 = (idx.val - 1) + 2 * n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show idx.val - 1 < 2 * n by omega)]
        congr 1
        omega
    have hπ_arc_out : ∀ idx : Fin (2 * n), π_arc (idx.val + 1) = (aFn idx % (2 * n)) + 1 := by
      intro idx
      have hi_lt : idx.val < 2 * n := idx.isLt
      rw [hπ_arc_val (idx.val + 1) ⟨by omega, by omega⟩]
      dsimp only [aFn]
      let z := (k_min + (idx.val : ℤ) - 1) % N2
      have hz0 : 0 ≤ z := Int.emod_nonneg _ (ne_of_gt hN2_pos)
      have hz1 : z < N2 := Int.emod_lt_of_pos _ hN2_pos
      have htn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      have hstep : (k_min + ((idx.val + 1 : ℕ) : ℤ) - 1) % N2 = (z + 1) % N2 := by
        have h1 : k_min + ((idx.val + 1 : ℕ) : ℤ) - 1 = (k_min + (idx.val : ℤ) - 1) + 1 := by
          push_cast; ring
        rw [h1, Int.add_emod, Int.emod_eq_of_lt (by omega) hN2_gt1]
      rw [hstep]
      change (((z + 1) % N2).toNat) + 1 = ((z.toNat + 1) % (2 * n)) + 1
      by_cases hlast : z + 1 < N2
      · rw [Int.emod_eq_of_lt (by omega) hlast]
        have hlt_n : z.toNat + 1 < 2 * n := by omega
        rw [Nat.mod_eq_of_lt hlt_n]
        omega
      · have heq_N2 : z + 1 = N2 := by omega
        rw [heq_N2, Int.emod_self]
        have heq_n : z.toNat + 1 = 2 * n := by omega
        rw [heq_n, Nat.mod_self]
        rfl

    let portArcRaw : ℕ → ℕ := fun p =>
      match (List.range rawDirArcs.length).find? (fun k =>
        let e := rawDirArcs.getD k (0, 0, 0)
        (e.1 == p) || (e.2.1 == p)) with
      | some k => k + 1
      | none => 0
    have h_portArcRaw_eq : ∀ p : ℕ, portArcRaw p = portArcModel p := by
      intro p
      dsimp only [portArcRaw, portArcModel]
      rw [h_allDirArcs_eq]

    have hL_cr_def : L_ext.crossings =
        (List.range crs.length).map (fun r' =>
          let isPos := match crs[r']? with | some cr => cr.isPos | none => true
          (portArcRaw (4 * r'), portArcRaw (4 * r' + 1),
           portArcRaw (4 * r' + 2), portArcRaw (4 * r' + 3), isPos)) := rfl
    have hL_len : L_ext.crossings.length = D.length := by
      rw [hL_cr_def, List.length_map, List.length_range]
      exact h_crs_len

    let e_ev : Fin (2 * n) ≃ Fin n × Bool := Equiv.ofBijective _ hev_bij
    refine ⟨hReg₀, hL_nf, hL_frc, hL_fsc, hL_nsc, hL_psc, hL_len, π_cr, π_arc, hπ_arc_bij, ?_⟩
    intro r
    let r_ext := (π_cr r).val
    have hr_crs : r_ext < crs.length := Nat.lt_of_lt_of_eq (π_cr r).isLt h_crs_len.symm
    have hc_ext : L_ext.crossings[r_ext]'(Nat.lt_of_lt_of_eq (π_cr r).isLt hL_len.symm) =
        (portArcModel (4 * r_ext), portArcModel (4 * r_ext + 1),
         portArcModel (4 * r_ext + 2), portArcModel (4 * r_ext + 3),
         crossingIsPos (D[r.val]'r.isLt)) := by
      have h_get_map : L_ext.crossings[r_ext]'(Nat.lt_of_lt_of_eq (π_cr r).isLt hL_len.symm) =
          (portArcRaw (4 * r_ext), portArcRaw (4 * r_ext + 1),
           portArcRaw (4 * r_ext + 2), portArcRaw (4 * r_ext + 3),
           match crs[r_ext]? with | some cr => cr.isPos | none => true) := by
        simp only [hL_cr_def, List.getElem_map, List.getElem_range]
      rw [h_get_map]
      have h_get? : crs[r_ext]? = some (cr_fn r) := by
        rw [List.getElem?_eq_getElem hr_crs, h_crs_at r]
      rw [h_get?]
      dsimp only
      rw [(hcr_fn_spec r).2.2.2.2.2.2.2,
          h_portArcRaw_eq, h_portArcRaw_eq, h_portArcRaw_eq, h_portArcRaw_eq]

    let idxU := e_ev.symm (r, false)
    let idxO := e_ev.symm (r, true)
    have h_evU_spec : evR idxU = r ∧ evOver idxU = false := by
      have h := e_ev.apply_symm_apply (r, false)
      exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
    have h_evO_spec : evR idxO = r ∧ evOver idxO = true := by
      have h := e_ev.apply_symm_apply (r, true)
      exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
    have haU : aFn idxU = (D[r.val]'r.isLt).1 := by
      have h := hev_arc idxU
      dsimp only [entryArc] at h
      rw [h_evU_spec.1, h_evU_spec.2] at h
      simpa [aFn, N2] using h.symm
    have haO : aFn idxO = crossingOverIn (D[r.val]'r.isLt) := by
      have h := hev_arc idxO
      dsimp only [entryArc] at h
      rw [h_evO_spec.1, h_evO_spec.2] at h
      simpa [aFn, N2] using h.symm

    have hpIn_U : pIn idxU = 4 * r_ext := by
      dsimp [pIn, evModel, evU, r_ext]
      rw [h_evU_spec.1, h_evU_spec.2]; simp
    have hpOut_U : pOut idxU = 4 * r_ext + 2 := by
      dsimp [pOut, evModel, evU, r_ext]
      rw [h_evU_spec.1, h_evU_spec.2]; simp
    have h_port0 : π_arc (portArcModel (4 * r_ext)) = (D[r.val]'r.isLt).1 := by
      rw [← hpIn_U, h_portArc_in idxU, hπ_arc_in idxU, haU]
    have h_port2 : π_arc (portArcModel (4 * r_ext + 2)) = (D[r.val]'r.isLt).2.2.1 := by
      rw [← hpOut_U, h_portArc_out idxU, hπ_arc_out idxU, haU, (hSucc r).1]

    dsimp only
    rw [hc_ext]
    dsimp only
    rw [h_port0, h_port2]
    have hsuccO := (hSucc r).2
    cases hpos : (D[r.val]'r.isLt).2.2.2.2
    · 
      have hpos' : crossingIsPos (D[r.val]'r.isLt) = false := hpos
      have hOverIn_eq : crossingOverIn (D[r.val]'r.isLt) = (D[r.val]'r.isLt).2.1 := by
        simp [crossingOverIn, hpos']
      have hOverOut_eq : crossingOverOut (D[r.val]'r.isLt) = (D[r.val]'r.isLt).2.2.2.1 := by
        simp [crossingOverOut, hpos']
      have hpIn_O : pIn idxO = 4 * r_ext + 1 := by
        dsimp [pIn, evModel, evO, r_ext]
        rw [h_evO_spec.1, h_evO_spec.2, hpos']; simp
      have hpOut_O : pOut idxO = 4 * r_ext + 3 := by
        dsimp [pOut, evModel, evO, r_ext]
        rw [h_evO_spec.1, h_evO_spec.2, hpos']; simp
      have h_port1 : π_arc (portArcModel (4 * r_ext + 1)) = (D[r.val]'r.isLt).2.1 := by
        rw [← hpIn_O, h_portArc_in idxO, hπ_arc_in idxO, haO, hOverIn_eq]
      have h_port3 : π_arc (portArcModel (4 * r_ext + 3)) = (D[r.val]'r.isLt).2.2.2.1 := by
        rw [← hpOut_O, h_portArc_out idxO, hπ_arc_out idxO, haO, ← hsuccO, hOverOut_eq]
      rw [h_port1, h_port3, hpos', ← hpos]
    · 
      have hpos' : crossingIsPos (D[r.val]'r.isLt) = true := hpos
      have hOverIn_eq : crossingOverIn (D[r.val]'r.isLt) = (D[r.val]'r.isLt).2.2.2.1 := by
        simp [crossingOverIn, hpos']
      have hOverOut_eq : crossingOverOut (D[r.val]'r.isLt) = (D[r.val]'r.isLt).2.1 := by
        simp [crossingOverOut, hpos']
      have hpOut_O : pOut idxO = 4 * r_ext + 1 := by
        dsimp [pOut, evModel, evO, r_ext]
        rw [h_evO_spec.1, h_evO_spec.2, hpos']; simp
      have hpIn_O : pIn idxO = 4 * r_ext + 3 := by
        dsimp [pIn, evModel, evO, r_ext]
        rw [h_evO_spec.1, h_evO_spec.2, hpos']; simp
      have h_port1 : π_arc (portArcModel (4 * r_ext + 1)) = (D[r.val]'r.isLt).2.1 := by
        rw [← hpOut_O, h_portArc_out idxO, hπ_arc_out idxO, haO, ← hsuccO, hOverOut_eq]
      have h_port3 : π_arc (portArcModel (4 * r_ext + 3)) = (D[r.val]'r.isLt).2.2.2.1 := by
        rw [← hpIn_O, h_portArc_in idxO, hπ_arc_in idxO, haO, hOverIn_eq]
      rw [h_port1, h_port3, hpos', ← hpos]
  · 
    intro P_end hLen3 hInjXY
    obtain ⟨_, h_seg_end, _, _, _, h_opt_sound_end, _⟩ := part2_plcurve_cramer P_end hLen3
    have hVertVal : ∀ k : Fin P_end.length, plCurve P_end (k.val : ℝ) = P_end[k.val]'k.isLt := by
      intro k
      simpa using h_seg_end k 0 ⟨le_rfl, zero_lt_one⟩
    have hReg_end : IsRegularPolygonalLink [P_end] := by
      refine ⟨⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro P hP
        have hP_eq : P = P_end := List.mem_singleton.mp hP
        rw [hP_eq]
        refine ⟨hLen3, ?_⟩
        intro s hs t ht heq
        exact hInjXY s hs t ht (congrArg projXY heq)
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact False.elim (hij (Fin.ext (by omega)))
      · intro P hP
        have hP_eq : P = P_end := List.mem_singleton.mp hP
        rw [hP_eq]
        intro k hxy
        let k1 : Fin P_end.length := ⟨(k.val + 1) % P_end.length, Nat.mod_lt _ (by omega)⟩
        rw [← hVertVal k1, ← hVertVal k] at hxy
        have heq_r := hInjXY (k1.val : ℝ)
          ⟨Nat.cast_nonneg _, by exact_mod_cast k1.isLt⟩
          (k.val : ℝ)
          ⟨Nat.cast_nonneg _, by exact_mod_cast k.isLt⟩ hxy
        have heq_n : (k.val + 1) % P_end.length = k.val := Nat.cast_injective heq_r
        by_cases hlast : k.val + 1 < P_end.length
        · rw [Nat.mod_eq_of_lt hlast] at heq_n; omega
        · have hk_eq : k.val + 1 = P_end.length := by omega
          rw [hk_eq, Nat.mod_self] at heq_n; omega
      · intro i k j s hs hxy
        have hi0 : i.val = 0 := by have h : i.val < 1 := i.isLt; omega
        have hj0 : j.val = 0 := by have h : j.val < 1 := j.isLt; omega
        refine ⟨Fin.ext (by omega), ?_⟩
        have hk_lt : k.val < P_end.length := by simpa [hi0] using k.isLt
        have hs' : s ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ) := by simpa [hj0] using hs
        have hxy' : projXY (plCurve P_end (k.val : ℝ)) = projXY (plCurve P_end s) := by
          rw [hVertVal ⟨k.val, hk_lt⟩]
          simpa [hi0, hj0] using hxy
        exact (hInjXY (k.val : ℝ) ⟨Nat.cast_nonneg _, by exact_mod_cast hk_lt⟩ s hs' hxy').symm
      · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
        have hi₁ : i₁.val = 0 := by have h : i₁.val < 1 := i₁.isLt; omega
        have hi₂ : i₂.val = 0 := by have h : i₂.val < 1 := i₂.isLt; omega
        have hk₁ : k₁.val < P_end.length := by simpa [hi₁] using k₁.isLt
        have hk₂ : k₂.val < P_end.length := by simpa [hi₂] using k₂.isLt
        have hs₁_mem : s₁ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ) := by
          have h0 : (0 : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_nonneg _
          have h1 : (k₁.val : ℝ) + 1 ≤ (P_end.length : ℝ) := by exact_mod_cast hk₁
          exact ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        have hs₂_mem : s₂ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ) := by
          have h0 : (0 : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_nonneg _
          have h1 : (k₂.val : ℝ) + 1 ≤ (P_end.length : ℝ) := by exact_mod_cast hk₂
          exact ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
        have hs_eq : s₁ = s₂ := hInjXY s₁ hs₁_mem s₂ hs₂_mem (by simpa [hi₁, hi₂] using hxy)
        exact False.elim (hne (Prod.ext (by omega) hs_eq))
    have h_crs_nil : rawPolyCrossings [P_end] = [] := by
      have h_opt_none : ∀ k₁ ∈ List.range P_end.length, ∀ k₂ ∈ List.range P_end.length,
          edgePairCrossingOpt [P_end] 0 k₁ 0 k₂ = none := by
        intro k₁ hk₁ k₂ hk₂
        rw [List.mem_range] at hk₁ hk₂
        cases hopt : edgePairCrossingOpt [P_end] 0 k₁ 0 k₂ with
        | none => rfl
        | some cr =>
          obtain ⟨hsU, hsO, hxy, hz⟩ := h_opt_sound_end k₁ k₂ cr hk₁ hk₂ hopt
          have ht₁ : (k₁ : ℝ) + cr.sU ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ) := by
            have h0 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
            have h1 : (k₁ : ℝ) + 1 ≤ (P_end.length : ℝ) := by exact_mod_cast hk₁
            exact ⟨by linarith [hsU.1], by linarith [hsU.2]⟩
          have ht₂ : (k₂ : ℝ) + cr.sO ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ) := by
            have h0 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg _
            have h1 : (k₂ : ℝ) + 1 ≤ (P_end.length : ℝ) := by exact_mod_cast hk₂
            exact ⟨by linarith [hsO.1], by linarith [hsO.2]⟩
          have heq := hInjXY _ ht₁ _ ht₂ hxy
          rw [heq] at hz
          exact False.elim (lt_irrefl _ hz)
      have h_unsorted : (List.range [P_end].length).flatMap (fun cU =>
          (List.range ([P_end].getD cU []).length).flatMap (fun kU =>
            (List.range [P_end].length).flatMap (fun cO =>
              (List.range ([P_end].getD cO []).length).filterMap (fun kO =>
                edgePairCrossingOpt [P_end] cU kU cO kO)))) = [] := by
        simp only [List.length_singleton, List.range_one, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hg0 : ([P_end] : List (List R3)).getD 0 [] = P_end := rfl
        rw [hg0, List.flatMap_eq_nil_iff]
        intro k₁ hk₁
        rw [List.filterMap_eq_nil_iff]
        intro k₂ hk₂
        exact h_opt_none k₁ hk₁ k₂ hk₂
      unfold rawPolyCrossings
      dsimp only
      rw [h_unsorted]
      simp
    have h_ev_nil : compCrossingEvents [] 0 = [] := by
      unfold compCrossingEvents
      simp
    refine ⟨hReg_end, ?_, ?_, rfl⟩
    · unfold extractCheckerboardLink
      dsimp only
      rw [h_crs_nil]
      rfl
    · unfold extractCheckerboardLink
      dsimp only
      rw [h_crs_nil]
      simp [h_ev_nil]


theorem ray_parity_checkerboard_extraction : (∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      IsRegularPolygonalLink polys →
      IsValidSurfLabeling polys scs q →
      IsValidCheckerboardLink (extractCheckerboardLink polys scs q) ∧
        (extractCheckerboardLink polys scs q).numSecondComps = q) ∧
    (∀ (polys₁ polys₂ : List (List R3)) (scs₁ scs₂ : List ℕ) (q : ℕ),
      IsRegularPolygonalLink polys₁ →
      IsRegularPolygonalLink polys₂ →
      IsValidSurfLabeling polys₁ scs₁ q →
      IsValidSurfLabeling polys₂ scs₂ q →
      (∃ (σ : Equiv.Perm (Fin polys₁.length)) (τ : ℕ → ℕ),
        τ 0 = 0 ∧
        Set.BijOn τ (Set.Icc 1 q) (Set.Icc 1 q) ∧
        polys₂ = List.ofFn (fun i : Fin polys₁.length => polys₁[(σ i).val]'(σ i).isLt) ∧
        scs₂ = List.ofFn (fun i : Fin polys₁.length => τ (scs₁.getD (σ i).val 0))) →
      CheckerboardMovie
        (extractCheckerboardLink polys₁ scs₁ q)
        (extractCheckerboardLink polys₂ scs₂ q) 0) ∧
    (∀ (P₀ : List R3) (D : PlanarDiagram),
      ProjectsPolygonalTo P₀ D →
      IsRegularPolygonalLink [P₀] ∧
        ∃ L₀ : CheckerboardLink,
          L₀.crossings = D ∧
          L₀.numFree = 0 ∧
          L₀.numSecondComps = 0 ∧
          IsValidCheckerboardLink L₀ ∧
          CheckerboardMovie L₀ (extractCheckerboardLink [P₀] [0] 0) 0) ∧
    (∀ (P_end : List R3),
      3 ≤ P_end.length →
      (∀ s₁ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
        ∀ s₂ ∈ Set.Ico (0 : ℝ) (P_end.length : ℝ),
        projXY (plCurve P_end s₁) = projXY (plCurve P_end s₂) → s₁ = s₂) →
      IsRegularPolygonalLink [P_end] ∧
        (extractCheckerboardLink [P_end] [0] 0).crossings = [] ∧
        (extractCheckerboardLink [P_end] [0] 0).numFree = 1 ∧
        (extractCheckerboardLink [P_end] [0] 0).numSecondComps = 0) :=
by
  have hClause1 : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      IsRegularPolygonalLink polys →
      IsValidSurfLabeling polys scs q →
      IsValidCheckerboardLink (extractCheckerboardLink polys scs q) ∧
        (extractCheckerboardLink polys scs q).numSecondComps = q := by
    intro polys scs q hReg hSurf
    have hLen3 : ∀ P ∈ polys, 3 ≤ P.length := fun P hP => (hReg.1.2.1 P hP).1
    obtain ⟨hBall, hPath⟩ := ray_color_local_constancy_and_flip.1 polys hLen3
    have hFlip := ray_color_local_constancy_and_flip.2 polys hReg
    exact extracted_checkerboard_link_valid polys scs q hReg hSurf hBall hPath hFlip
  refine ⟨hClause1, ?_, ?_, polygonal_projection_and_xy_injective_extraction.2⟩
  · exact checkerboard_reindexing_movie_and_perm_invariance.2
      (fun polys scs q hReg hSurf => (hClause1 polys scs q hReg hSurf).1)
  · intro P₀ D hProj
    obtain ⟨hReg₀, h_nf, h_frc, h_fsc, h_nsc, h_psc, h_len, π_cr, π_arc, hBij_arc, hCr_eq⟩ :=
      polygonal_projection_and_xy_injective_extraction.1 P₀ D hProj
    refine ⟨hReg₀, ?_⟩
    let L_ext := extractCheckerboardLink [P₀] [0] 0
    have hSurf₀ : IsValidSurfLabeling [P₀] [0] 0 := by
      refine ⟨rfl, ?_, ?_⟩
      · intro α hα
        simp at hα
        omega
      · intro α hα
        simp [Nat.eq_zero_of_le_zero hα]
    have hVal_ext : IsValidCheckerboardLink L_ext :=
      (hClause1 [P₀] [0] 0 hReg₀ hSurf₀).1
    let L₀ : CheckerboardLink := {
      crossings := D
      numFree := 0
      cornerColor := (List.range (4 * D.length)).map (fun p =>
        if h : p / 4 < D.length then
          L_ext.cornerColor.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) false
        else false)
      freeRightColor := []
      numSecondComps := 0
      portSurfComp := List.replicate (4 * D.length) 0
      freeSurfComp := []
    }
    let e_len : Fin L_ext.crossings.length ≃ Fin D.length := finCongr h_len
    let π_cr' : Equiv.Perm (Fin L_ext.crossings.length) :=
      e_len.trans (π_cr.trans e_len.symm)
    have hReidx : IsReindexedCheckerboardLink L_ext L₀ := by
      refine ⟨h_len.symm, h_nf.symm, h_nsc.symm, ?_, ?_,
        π_cr', π_arc, Equiv.refl (Fin L_ext.numFree), id,
        ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [L₀, L_ext, h_len]
      · simp [L₀, L_ext, h_len]
      · simpa [L_ext, h_len] using hBij_arc
      · exact Set.bijOn_id _
      · apply List.ext_getElem (by simp [L₀, L_ext, h_len])
        intro m hm₁ hm₂
        simp only [L₀, List.getElem_ofFn]
        have hm_D : m < D.length := by simpa [L₀] using hm₁
        have hm_ext : m < L_ext.crossings.length := by simpa using hm₂
        have h_cr := hCr_eq ⟨m, hm_D⟩
        dsimp only at h_cr
        rw [h_cr]
        have h_elem_eq :
            (extractCheckerboardLink [P₀] [0] 0).crossings[(π_cr ⟨m, hm_D⟩).val]'(Nat.lt_of_lt_of_eq (π_cr ⟨m, hm_D⟩).isLt h_len.symm) =
            L_ext.crossings[(π_cr' ⟨m, hm_ext⟩).val]'(π_cr' ⟨m, hm_ext⟩).isLt := by
          dsimp only [L_ext]
          congr 1
        rw [h_elem_eq]
      · intro r j hj
        have hr_D : r.val < D.length := Nat.lt_of_lt_of_eq r.isLt h_len
        have hp_lt : 4 * r.val + j < 4 * D.length := by omega
        have h_div : (4 * r.val + j) / 4 = r.val := by omega
        have h_mod : (4 * r.val + j) % 4 = j := by omega
        have hp_len : 4 * r.val + j < L₀.cornerColor.length := by
          simpa [L₀] using hp_lt
        have h_getD : L₀.cornerColor.getD (4 * r.val + j) false = L₀.cornerColor[4 * r.val + j]'hp_len := by
          simp [List.getD, List.getElem?_eq_getElem hp_len]
        rw [h_getD]
        simp only [L₀, List.getElem_map, List.getElem_range]
        have h_cond : (4 * r.val + j) / 4 < D.length := by omega
        rw [dif_pos h_cond]
        have h_fin_eq : (⟨(4 * r.val + j) / 4, h_cond⟩ : Fin D.length) = e_len r := by
          ext
          simp [e_len, h_div]
        have h_pi_val : (π_cr ⟨(4 * r.val + j) / 4, h_cond⟩).val = (π_cr' r).val := by
          rw [h_fin_eq]
          simp [π_cr', e_len]
        rw [h_pi_val, h_mod]
      · intro r j hj
        dsimp only [L₀, L_ext, id]
        rw [h_psc]
        simp [List.getD, List.getElem?_getD_replicate_default_eq]
      · apply List.ext_getElem
        · simp [L₀, L_ext, h_nf]
        · intro u hu _; simp [L₀] at hu
      · apply List.ext_getElem
        · simp [L₀, L_ext, h_nf]
        · intro u hu _; simp [L₀] at hu
    obtain ⟨hVal₀, _, hMov₀⟩ :=
      checkerboard_reindexing_movie_and_perm_invariance.1 L_ext L₀ hVal_ext hReidx
    exact ⟨L₀, rfl, rfl, rfl, hVal₀, hMov₀⟩


theorem pl_simple_and_edge_union_equiv : (∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V) ∧
    (∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V) :=
by
  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have plCurve_edge_eval : ∀ (V : List R3) (k : Fin V.length) (α : ℝ),
      α ∈ Set.Ico (0 : ℝ) 1 →
      ((k.val : ℝ) + α) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V ((k.val : ℝ) + α) =
        (1 - α) • V.getD k.val 0 + α • V.getD ((k.val + 1) % V.length) 0 := by
    intro V k α hα
    have hn_pos_nat : 0 < V.length := Nat.zero_lt_of_lt k.isLt
    have hn_ne : V.length ≠ 0 := Nat.ne_of_gt hn_pos_nat
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hk_succ_le : (k.val : ℝ) + 1 ≤ (V.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have hs_mem : (k.val : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    refine ⟨hs_mem, ?_⟩
    have hfl_div : Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg hs_mem.1 hn_pos.le, (div_lt_one hn_pos).mpr hs_mem.2⟩
    have hs_red : ((k.val : ℝ) + α) - (V.length : ℝ) *
        (Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) : ℝ) = (k.val : ℝ) + α := by
      rw [hfl_div]
      simp
    have hfl_s : Int.floor ((k.val : ℝ) + α) = (k.val : ℤ) := by
      rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr hα, add_zero]
    have htoNat : (Int.floor ((k.val : ℝ) + α)).toNat = k.val := by
      rw [hfl_s, Int.toNat_natCast]
    unfold plCurve
    simp only [hn_ne, ↓reduceDIte, hs_red, getElem_eq_getD_zero, htoNat,
      Nat.mod_eq_of_lt k.isLt, add_sub_cancel_left]

  have ico_nat_decomp : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
      ∃ (k : Fin n) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 ∧ s = (k.val : ℝ) + α := by
    intro n hn s hs
    have hz_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hz_lt : Int.floor s < (n : ℤ) := by
      rw [Int.floor_lt]
      simpa using hs.2
    let kv : ℕ := (Int.floor s).toNat
    have hkv_z : (kv : ℤ) = Int.floor s := Int.toNat_of_nonneg hz_nonneg
    have hkv_lt : kv < n := by omega
    have hkv_r : (kv : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hkv_z
    have hle : (kv : ℝ) ≤ s := by
      rw [hkv_r]
      exact Int.floor_le s
    have hlt1 : s < (kv : ℝ) + 1 := by
      rw [hkv_r]
      exact Int.lt_floor_add_one s
    exact ⟨⟨kv, hkv_lt⟩, s - (kv : ℝ), ⟨by linarith, by linarith⟩, by ring⟩

  have ico_nat_unique : ∀ {n : ℕ} (k₁ k₂ : Fin n) {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      (k₁.val : ℝ) + α₁ = (k₂.val : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
    intro n k₁ k₂ α₁ α₂ hα₁ hα₂ heq
    have hfl := congrArg Int.floor heq
    rw [Int.floor_natCast_add, Int.floor_natCast_add,
        Int.floor_eq_zero_iff.mpr hα₁, Int.floor_eq_zero_iff.mpr hα₂,
        add_zero, add_zero] at hfl
    have hk_eq : k₁.val = k₂.val := Int.ofNat.inj hfl
    exact ⟨Fin.ext hk_eq, by rw [hk_eq] at heq; linarith⟩

  let edgeParam : ∀ (n : ℕ), Fin n → ℝ → ℝ := fun n k α =>
    if α < 1 then (k.val : ℝ) + α else (((k.val + 1) % n : ℕ) : ℝ)

  have edgeParam_spec : ∀ (V : List R3) (k : Fin V.length) {α : ℝ},
      α ∈ Set.Icc (0 : ℝ) 1 →
      edgeParam V.length k α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V (edgeParam V.length k α) =
        (1 - α) • V.getD k.val 0 + α • V.getD ((k.val + 1) % V.length) 0 := by
    intro V k α hα
    dsimp only [edgeParam]
    split_ifs with hlt
    · exact plCurve_edge_eval V k α ⟨hα.1, hlt⟩
    · have hα1 : α = 1 := by linarith [hα.2]
      subst hα1
      let k' : Fin V.length := ⟨(k.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
      obtain ⟨hmem, heval⟩ := plCurve_edge_eval V k' 0 h0
      dsimp only [k'] at hmem heval
      rw [add_zero] at hmem heval
      refine ⟨hmem, ?_⟩
      rw [heval]
      simp

  have part1 : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V := by
    intro V h3
    have hn_pos : 0 < V.length := by omega
    ext x
    simp only [plPolyImage, plEdgeUnion, Set.mem_image, Set.mem_iUnion, segment_eq_image ℝ,
      getElem_eq_getD_zero]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨k, α, hα, rfl⟩ := ico_nat_decomp hn_pos s hs
      obtain ⟨_, heval⟩ := plCurve_edge_eval V k α hα
      exact ⟨k, α, ⟨hα.1, hα.2.le⟩, heval.symm⟩
    · rintro ⟨i, α, hα, rfl⟩
      obtain ⟨hmem, heval⟩ := edgeParam_spec V i hα
      exact ⟨edgeParam V.length i α, hmem, heval⟩

  have mod_succ_ne_self : ∀ {n : ℕ}, 3 ≤ n → ∀ i : Fin n, (i.val + 1) % n ≠ i.val := by
    intro n h3 i
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self]; omega

  have mod_add_two_ne_self : ∀ {n : ℕ}, 3 ≤ n → ∀ i : Fin n, (i.val + 2) % n ≠ i.val := by
    intro n h3 i
    by_cases hlt2 : i.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt2]; omega
    · by_cases heq2 : i.val + 2 = n
      · rw [heq2, Nat.mod_self]; omega
      · have heq1 : i.val + 1 = n := by omega
        have h2 : i.val + 2 = 1 + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < n)]
        omega

  have mod_succ_succ : ∀ {n : ℕ} (i : Fin n), ((i.val + 1) % n + 1) % n = (i.val + 2) % n := by
    intro n i
    exact Nat.mod_add_mod (i.val + 1) n 1

  have mod_succ_inj : ∀ {n : ℕ}, 3 ≤ n → ∀ i j : Fin n,
      (i.val + 1) % n = (j.val + 1) % n → i = j := by
    intro n h3 i j heq
    by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
      exact Fin.ext (by omega)
    · have hj_eq : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi, hj_eq, Nat.mod_self] at heq
      omega
    · have hi_eq : i.val + 1 = n := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj] at heq
      omega
    · exact Fin.ext (by omega)

  have simple_seg_eq_cases : ∀ {V : List R3}, IsSimplePoly V →
      ∀ (i j : Fin V.length) {α β : ℝ},
        α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Icc (0 : ℝ) 1 →
        (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 =
          (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 →
        (i = j ∧ α = β) ∨
        ((i.val + 1) % V.length = j.val ∧ α = 1 ∧ β = 0) ∨
        (i.val = (j.val + 1) % V.length ∧ α = 0 ∧ β = 1) := by
    intro V ⟨h3, hInj⟩ i j α β hα hβ hpt
    obtain ⟨hmem_i, heval_i⟩ := edgeParam_spec V i hα
    obtain ⟨hmem_j, heval_j⟩ := edgeParam_spec V j hβ
    have hparam : edgeParam V.length i α = edgeParam V.length j β :=
      hInj _ hmem_i _ hmem_j (by rw [heval_i, heval_j, hpt])
    dsimp only [edgeParam] at hparam
    by_cases hα_lt : α < 1 <;> by_cases hβ_lt : β < 1
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hparam
      exact Or.inl (ico_nat_unique i j ⟨hα.1, hα_lt⟩ ⟨hβ.1, hβ_lt⟩ hparam)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hparam
      have hβ1 : β = 1 := by linarith [hβ.2]
      let j' : Fin V.length := ⟨(j.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      have hparam' : (i.val : ℝ) + α = (j'.val : ℝ) + 0 := by simpa [j'] using hparam
      obtain ⟨hij', hα0⟩ := ico_nat_unique i j' ⟨hα.1, hα_lt⟩ ⟨le_rfl, zero_lt_one⟩ hparam'
      exact Or.inr (Or.inr ⟨congrArg Fin.val hij', hα0, hβ1⟩)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hparam
      have hα1 : α = 1 := by linarith [hα.2]
      let i' : Fin V.length := ⟨(i.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      have hparam' : (i'.val : ℝ) + 0 = (j.val : ℝ) + β := by simpa [i'] using hparam
      obtain ⟨hi'j, h0β⟩ := ico_nat_unique i' j ⟨le_rfl, zero_lt_one⟩ ⟨hβ.1, hβ_lt⟩ hparam'
      exact Or.inr (Or.inl ⟨congrArg Fin.val hi'j, hα1, h0β.symm⟩)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hparam
      have hα1 : α = 1 := by linarith [hα.2]
      have hβ1 : β = 1 := by linarith [hβ.2]
      have hmod : (i.val + 1) % V.length = (j.val + 1) % V.length := Nat.cast_injective hparam
      exact Or.inl ⟨mod_succ_inj h3 i j hmod, hα1.trans hβ1.symm⟩

  have fwd : ∀ V : List R3, IsSimplePoly V → SegmentSimple V := by
    intro V hSimp
    have h3 : 3 ≤ V.length := hSimp.1
    refine ⟨h3, ?_, ?_, ?_⟩
    · intro i heq_v
      simp only [getElem_eq_getD_zero] at heq_v
      have hpt : (1 - (0 : ℝ)) • V.getD i.val 0 + (0 : ℝ) • V.getD ((i.val + 1) % V.length) 0 =
          (1 - (1 / 2 : ℝ)) • V.getD i.val 0 + (1 / 2 : ℝ) • V.getD ((i.val + 1) % V.length) 0 := by
        simp only [← heq_v, sub_smul, one_smul, zero_smul]
        abel
      rcases simple_seg_eq_cases hSimp i i ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ hpt with
        ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> linarith
    · intro i x hx
      simp only [getElem_eq_getD_zero, Set.mem_inter_iff, segment_eq_image ℝ, Set.mem_image,
        Set.mem_singleton_iff] at hx ⊢
      rcases hx with ⟨⟨α, hα, rfl⟩, ⟨β, hβ, hβ_eq⟩⟩
      let j : Fin V.length := ⟨(i.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      have hj_next : (j.val + 1) % V.length = (i.val + 2) % V.length := mod_succ_succ i
      have hpt : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 =
          (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 := by
        dsimp only [j]
        rw [hj_next, hβ_eq]
      rcases simple_seg_eq_cases hSimp i j hα hβ hpt with
        ⟨hij, _⟩ | ⟨_, rfl, _⟩ | ⟨hij2, _, _⟩
      · exact False.elim (mod_succ_ne_self h3 i (congrArg Fin.val hij).symm)
      · simp
      · rw [hj_next] at hij2
        exact False.elim (mod_add_two_ne_self h3 i hij2.symm)
    · intro i j hij hij_next hji_next
      rw [Set.disjoint_left]
      intro x hxi hxj
      simp only [getElem_eq_getD_zero, segment_eq_image ℝ, Set.mem_image] at hxi hxj
      rcases hxi with ⟨α, hα, rfl⟩
      rcases hxj with ⟨β, hβ, hβ_eq⟩
      rcases simple_seg_eq_cases hSimp i j hα hβ hβ_eq.symm with
        ⟨heq_ij, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
      · exact hij (congrArg Fin.val heq_ij)
      · exact hij_next h1
      · exact hji_next h2.symm

  have bwd : ∀ V : List R3, SegmentSimple V → IsSimplePoly V := by
    intro V ⟨h3, hNe, hAdj, hNonAdj⟩
    have hn_pos : 0 < V.length := by omega
    have adj_impossible : ∀ (a b : Fin V.length) {γ : ℝ} {x : R3},
        γ ∈ Set.Ico (0 : ℝ) 1 →
        (a.val + 1) % V.length = b.val →
        x = (1 - γ) • V.getD a.val 0 + γ • V.getD ((a.val + 1) % V.length) 0 →
        x ∈ segment ℝ (V[a.val]'a.isLt)
          (V[(a.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))) →
        x ∈ segment ℝ (V[b.val]'b.isLt)
          (V[(b.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt))) →
        False := by
      intro a b γ x hγ hab hx_eq hxa hxb
      have hxb_adj : x ∈ segment ℝ
          (V[(a.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)))
          (V[(a.val + 2) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))) := by
        simp only [getElem_eq_getD_zero] at hxb ⊢
        rwa [← hab, mod_succ_succ a] at hxb
      have hxv : x = V.getD ((a.val + 1) % V.length) 0 := by
        have hmem := hAdj a ⟨hxa, hxb_adj⟩
        simpa only [Set.mem_singleton_iff, getElem_eq_getD_zero] using hmem
      let u := V.getD a.val 0
      let v := V.getD ((a.val + 1) % V.length) 0
      have huv_ne : u ≠ v := by
        have h := hNe a
        simpa only [getElem_eq_getD_zero] using h
      have hsmul : (1 - γ) • (u - v) = 0 := by
        have hid : (1 - γ) • (u - v) = ((1 - γ) • u + γ • v) - v := by
          simp only [smul_sub, sub_smul, one_smul]
          abel
        rw [hid, ← hx_eq, hxv, sub_self]
      rcases smul_eq_zero.mp hsmul with hγ1 | hsub0
      · linarith [hγ.2]
      · exact huv_ne (sub_eq_zero.mp hsub0)
    refine ⟨h3, ?_⟩
    intro s hs t ht heq
    obtain ⟨i, α, hα, rfl⟩ := ico_nat_decomp hn_pos s hs
    obtain ⟨j, β, hβ, rfl⟩ := ico_nat_decomp hn_pos t ht
    obtain ⟨_, heval_i⟩ := plCurve_edge_eval V i α hα
    obtain ⟨_, heval_j⟩ := plCurve_edge_eval V j β hβ
    let x := plCurve V ((i.val : ℝ) + α)
    have hx_i_eq : x = (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 := heval_i
    have hx_j_eq : x = (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 :=
      heq.trans heval_j
    have hx_seg_i : x ∈ segment ℝ (V[i.val]'i.isLt)
        (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero, segment_eq_image ℝ]
      exact ⟨α, ⟨hα.1, hα.2.le⟩, hx_i_eq.symm⟩
    have hx_seg_j : x ∈ segment ℝ (V[j.val]'j.isLt)
        (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero, segment_eq_image ℝ]
      exact ⟨β, ⟨hβ.1, hβ.2.le⟩, hx_j_eq.symm⟩
    by_cases hij : i.val = j.val
    · have hij_fin : i = j := Fin.ext hij
      subst hij_fin
      let u := V.getD i.val 0
      let v := V.getD ((i.val + 1) % V.length) 0
      have huv_ne : u ≠ v := by
        have h := hNe i
        simpa only [getElem_eq_getD_zero] using h
      have hsmul : (α - β) • (v - u) = 0 := by
        have hid : (α - β) • (v - u) = ((1 - α) • u + α • v) - ((1 - β) • u + β • v) := by
          simp only [smul_sub, sub_smul, one_smul]
          abel
        rw [hid, ← hx_i_eq, ← hx_j_eq, sub_self]
      rcases smul_eq_zero.mp hsmul with hαβ | hvu
      · have : α = β := by linarith
        rw [this]
      · exact False.elim (huv_ne (sub_eq_zero.mp hvu).symm)
    · by_cases hij_next : (i.val + 1) % V.length = j.val
      · exact False.elim (adj_impossible i j hα hij_next hx_i_eq hx_seg_i hx_seg_j)
      · by_cases hji_next : (j.val + 1) % V.length = i.val
        · exact False.elim (adj_impossible j i hβ hji_next hx_j_eq hx_seg_j hx_seg_i)
        · exact False.elim (Set.disjoint_left.mp (hNonAdj i j hij hij_next hji_next) hx_seg_i hx_seg_j)

  exact ⟨part1, fun V => ⟨fwd V, bwd V⟩⟩


theorem segment_link_ball_clearance : ∀ F : List (List R3),
      (∀ P ∈ F, SegmentSimple P) →
      (∀ a b : Fin F.length, a ≠ b →
        Disjoint (plEdgeUnion (F[a.val]'a.isLt)) (plEdgeUnion (F[b.val]'b.isLt))) →
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ G : List (List R3), InLinkBall F ρ G →
          (∀ Q ∈ G, SegmentSimple Q) ∧
          (∀ a b : Fin G.length, a ≠ b →
            Disjoint (plEdgeUnion (G[a.val]'a.isLt)) (plEdgeUnion (G[b.val]'b.isLt))) :=
by
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (V : List R3) (k : ℕ) (hk : k < V.length),
      V[k]'hk = V.getD k 0 := by
    intro V k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have exists_pos_radius_forall : ∀ {ι : Type} [Fintype ι] (Pred : ι → ℝ → Prop),
      (∀ i r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → Pred i r₂ → Pred i r₁) →
      (∀ i : ι, ∃ r : ℝ, 0 < r ∧ Pred i r) →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ i : ι, Pred i r := by
    intro ι _ Pred hMono hEx
    classical
    let S : Finset ℝ := insert (1 : ℝ) (Finset.univ.image (fun i : ι => Classical.choose (hEx i)))
    have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
    let r₀ : ℝ := S.min' hS_ne
    have hr₀_pos : 0 < r₀ := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · norm_num
      · rcases Finset.mem_image.mp hy' with ⟨i, _, rfl⟩
        exact (Classical.choose_spec (hEx i)).1
    refine ⟨r₀, hr₀_pos, ?_⟩
    intro r hr_pos hr_le i
    have hmem : Classical.choose (hEx i) ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hle_i : r ≤ Classical.choose (hEx i) := le_trans hr_le (Finset.min'_le S _ hmem)
    exact hMono i r (Classical.choose (hEx i)) hr_pos hle_i (Classical.choose_spec (hEx i)).2

  have isCompact_seg : ∀ U V : R3, IsCompact (segment ℝ U V) := by
    intro U V
    rw [← (convexHull_pair U V : convexHull ℝ {U, V} = segment ℝ U V)]
    exact Set.Finite.isCompact_convexHull ℝ ((Set.finite_singleton V).insert U)

  have isCompact_plEdgeUnion : ∀ P : List R3, IsCompact (plEdgeUnion P) := by
    intro P
    unfold plEdgeUnion
    exact isCompact_iUnion (fun i : Fin P.length => isCompact_seg _ _)

  have segment_subset_thickening : ∀ {U V U' V' : R3} {δ : ℝ},
      ‖U' - U‖ < δ → ‖V' - V‖ < δ →
      segment ℝ U' V' ⊆ Metric.thickening δ (segment ℝ U V) := by
    intro U V U' V' δ hU hV x' hx'
    rw [segment_eq_image ℝ U' V'] at hx'
    rcases hx' with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    dsimp only
    let x : R3 := (1 - θ) • U + θ • V
    have hx_mem : x ∈ segment ℝ U V := by
      rw [segment_eq_image ℝ U V]
      exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨x, hx_mem, ?_⟩
    rw [dist_eq_norm]
    have hdiff : ((1 - θ) • U' + θ • V') - x = (1 - θ) • (U' - U) + θ • (V' - V) := by
      dsimp [x]
      module
    rw [hdiff]
    have htri : ‖(1 - θ) • (U' - U) + θ • (V' - V)‖ ≤
        (1 - θ) * ‖U' - U‖ + θ * ‖V' - V‖ := by
      calc ‖(1 - θ) • (U' - U) + θ • (V' - V)‖
          ≤ ‖(1 - θ) • (U' - U)‖ + ‖θ • (V' - V)‖ := norm_add_le _ _
        _ = |1 - θ| * ‖U' - U‖ + |θ| * ‖V' - V‖ := by simp [norm_smul, Real.norm_eq_abs]
        _ = (1 - θ) * ‖U' - U‖ + θ * ‖V' - V‖ := by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    let m : ℝ := max ‖U' - U‖ ‖V' - V‖
    have hm_lt : m < δ := max_lt hU hV
    have h1 : (1 - θ) * ‖U' - U‖ ≤ (1 - θ) * m :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h2 : θ * ‖V' - V‖ ≤ θ * m :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0
    linarith

  have disjoint_segments_ball_clearance : ∀ {U₁ V₁ U₂ V₂ : R3},
      Disjoint (segment ℝ U₁ V₁) (segment ℝ U₂ V₂) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ {U₁' V₁' U₂' V₂' : R3},
          ‖U₁' - U₁‖ < δ → ‖V₁' - V₁‖ < δ →
          ‖U₂' - U₂‖ < δ → ‖V₂' - V₂‖ < δ →
          Disjoint (segment ℝ U₁' V₁') (segment ℝ U₂' V₂') := by
    intro U₁ V₁ U₂ V₂ hDisj
    obtain ⟨δ, hδ_pos, hDisj_th⟩ :=
      Disjoint.exists_thickenings hDisj (isCompact_seg U₁ V₁) (isCompact_seg U₂ V₂).isClosed
    refine ⟨δ, hδ_pos, ?_⟩
    intro U₁' V₁' U₂' V₂' hU₁ hV₁ hU₂ hV₂
    exact Disjoint.mono
      (segment_subset_thickening hU₁ hV₁)
      (segment_subset_thickening hU₂ hV₂)
      hDisj_th

  have plEdgeUnion_subset_thickening : ∀ {P Q : List R3} {δ : ℝ},
      Q.length = P.length →
      (∀ k < P.length, ‖Q.getD k 0 - P.getD k 0‖ < δ) →
      plEdgeUnion Q ⊆ Metric.thickening δ (plEdgeUnion P) := by
    intro P Q δ hlen hvert
    unfold plEdgeUnion
    apply Set.iUnion_subset
    intro i x' hx'
    have hiP : i.val < P.length := by omega
    have hnextP : (i.val + 1) % P.length < P.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt hiP)
    let iP : Fin P.length := ⟨i.val, hiP⟩
    have hQ0 : Q[i.val]'i.isLt = Q.getD i.val 0 := getElem_eq_getD_zero Q i.val i.isLt
    have hQ1 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        Q.getD ((i.val + 1) % P.length) 0 := by
      rw [getElem_eq_getD_zero]
      exact congrArg (fun m => Q.getD ((i.val + 1) % m) 0) hlen
    have hP0 : P[iP.val]'iP.isLt = P.getD i.val 0 := getElem_eq_getD_zero P i.val hiP
    have hP1 : P[(iP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt)) =
        P.getD ((i.val + 1) % P.length) 0 := getElem_eq_getD_zero P _ hnextP
    rw [hQ0, hQ1] at hx'
    have hx'_th : x' ∈ Metric.thickening δ
        (segment ℝ (P.getD i.val 0) (P.getD ((i.val + 1) % P.length) 0)) :=
      segment_subset_thickening (hvert i.val hiP) (hvert _ hnextP) hx'
    rw [Metric.mem_thickening_iff] at hx'_th ⊢
    rcases hx'_th with ⟨z, hz, hdist⟩
    refine ⟨z, Set.mem_iUnion.mpr ⟨iP, ?_⟩, hdist⟩
    rwa [hP0, hP1]

  have disjoint_plEdgeUnion_ball_clearance : ∀ {P₁ P₂ : List R3},
      Disjoint (plEdgeUnion P₁) (plEdgeUnion P₂) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ {Q₁ Q₂ : List R3},
          Q₁.length = P₁.length → Q₂.length = P₂.length →
          (∀ k < P₁.length, ‖Q₁.getD k 0 - P₁.getD k 0‖ < δ) →
          (∀ k < P₂.length, ‖Q₂.getD k 0 - P₂.getD k 0‖ < δ) →
          Disjoint (plEdgeUnion Q₁) (plEdgeUnion Q₂) := by
    intro P₁ P₂ hDisj
    obtain ⟨δ, hδ_pos, hDisj_th⟩ :=
      Disjoint.exists_thickenings hDisj (isCompact_plEdgeUnion P₁)
        (isCompact_plEdgeUnion P₂).isClosed
    refine ⟨δ, hδ_pos, ?_⟩
    intro Q₁ Q₂ hlen₁ hlen₂ hvert₁ hvert₂
    exact Disjoint.mono
      (plEdgeUnion_subset_thickening hlen₁ hvert₁)
      (plEdgeUnion_subset_thickening hlen₂ hvert₂)
      hDisj_th

  have distinct_endpoints_ball_clearance : ∀ {U V : R3}, U ≠ V →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {U' V' : R3}, ‖U' - U‖ < r₀ → ‖V' - V‖ < r₀ → U' ≠ V' := by
    intro U V hUV
    let d : ℝ := ‖U - V‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hUV)
    refine ⟨d / 3, by positivity, ?_⟩
    intro U' V' hU hV hEq
    have hsub : U - V = (V' - V) - (U' - U) := by rw [hEq]; abel
    have hle : d ≤ ‖V' - V‖ + ‖U' - U‖ := by
      dsimp [d]
      rw [hsub]
      exact norm_sub_le _ _
    linarith

  have adjacent_segments_ball_clearance : ∀ {U V W : R3},
      U ≠ V → W ≠ V →
      segment ℝ U V ∩ segment ℝ V W ⊆ ({V} : Set R3) →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {U' V' W' : R3},
          ‖U' - U‖ < r₀ → ‖V' - V‖ < r₀ → ‖W' - W‖ < r₀ →
          segment ℝ U' V' ∩ segment ℝ V' W' ⊆ ({V'} : Set R3) := by
    intro U V W hUV hWV hInt
    let u : R3 := U - V
    let w : R3 := W - V
    let Φ : R3 → R3 → R3 := fun x y => ‖y‖ • x - ‖x‖ • y
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hUV
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hWV
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hΦ_ne : Φ u w ≠ 0 := by
      intro hΦ0
      have heq : ‖w‖ • u = ‖u‖ • w := sub_eq_zero.mp hΦ0
      let M : ℝ := ‖u‖ + ‖w‖
      have hM_pos : 0 < M := by positivity
      let s : ℝ := ‖w‖ / M
      let t : ℝ := ‖u‖ / M
      have hs_pos : 0 < s := div_pos hw_pos hM_pos
      have ht_pos : 0 < t := div_pos hu_pos hM_pos
      have ht_lt1 : t < 1 := (div_lt_one hM_pos).mpr (by dsimp [M]; linarith)
      have hst : s + t = 1 := by
        dsimp [s, t, M]
        field_simp
        ring
      have hsu : s • u = t • w := by
        have hs_eq : s = M⁻¹ * ‖w‖ := by dsimp [s]; rw [div_eq_mul_inv, mul_comm]
        have ht_eq : t = M⁻¹ * ‖u‖ := by dsimp [t]; rw [div_eq_mul_inv, mul_comm]
        rw [hs_eq, ht_eq, mul_smul, heq, ← mul_smul]
      let p : R3 := V + s • u
      have hp_UV : p ∈ segment ℝ U V := by
        rw [segment_eq_image ℝ U V]
        refine ⟨t, ⟨ht_pos.le, ht_lt1.le⟩, ?_⟩
        dsimp only [p, u]
        have hs_1t : s = 1 - t := by linarith
        rw [hs_1t]
        module
      have hp_VW : p ∈ segment ℝ V W := by
        rw [segment_eq_image ℝ V W]
        refine ⟨t, ⟨ht_pos.le, ht_lt1.le⟩, ?_⟩
        dsimp only
        have h1 : (1 - t) • V + t • W = V + t • w := by
          dsimp [w]
          module
        rw [h1, ← hsu]
      have hp_V : p = V := Set.mem_singleton_iff.mp (hInt ⟨hp_UV, hp_VW⟩)
      have hsu0 : s • u = 0 := by
        have h := congrArg (fun x => x - V) hp_V
        simpa [p] using h
      rcases smul_eq_zero.mp hsu0 with hs0 | hu0
      · linarith
      · exact hu_ne hu0
    let μ : ℝ := ‖Φ u w‖
    have hμ_pos : 0 < μ := norm_pos_iff.mpr hΦ_ne
    let L : ℝ := ‖u‖ + ‖w‖ + 1
    have hL_pos : 0 < L := by positivity
    let r₀ : ℝ := min (1 / 2) (μ / (8 * L))
    have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
    refine ⟨r₀, hr₀_pos, ?_⟩
    intro U' V' W' hU' hV' hW'
    have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_left _ _
    have hr₀_le_μ : r₀ ≤ μ / (8 * L) := min_le_right _ _
    let u' : R3 := U' - V'
    let w' : R3 := W' - V'
    have hdu : ‖u' - u‖ < 2 * r₀ := by
      have hsub : u' - u = (U' - U) - (V' - V) := by dsimp [u', u]; abel
      have hle : ‖u' - u‖ ≤ ‖U' - U‖ + ‖V' - V‖ := by rw [hsub]; exact norm_sub_le _ _
      linarith
    have hdw : ‖w' - w‖ < 2 * r₀ := by
      have hsub : w' - w = (W' - W) - (V' - V) := by dsimp [w', w]; abel
      have hle : ‖w' - w‖ ≤ ‖W' - W‖ + ‖V' - V‖ := by rw [hsub]; exact norm_sub_le _ _
      linarith
    have hnu_diff : |‖u'‖ - ‖u‖| < 2 * r₀ := lt_of_le_of_lt (abs_norm_sub_norm_le u' u) hdu
    have hnw_diff : |‖w'‖ - ‖w‖| < 2 * r₀ := lt_of_le_of_lt (abs_norm_sub_norm_le w' w) hdw
    have hnu'_le : ‖u'‖ ≤ ‖u‖ + 1 := by
      have h1 : ‖u'‖ - ‖u‖ ≤ |‖u'‖ - ‖u‖| := le_abs_self _
      linarith
    have hnw'_le : ‖w'‖ ≤ ‖w‖ + 1 := by
      have h1 : ‖w'‖ - ‖w‖ ≤ |‖w'‖ - ‖w‖| := le_abs_self _
      linarith
    have hΦ'_ne : Φ u' w' ≠ 0 := by
      have hdecomp : Φ u' w' - Φ u w =
          (‖w'‖ • (u' - u) + (‖w'‖ - ‖w‖) • u) -
          (‖u'‖ • (w' - w) + (‖u'‖ - ‖u‖) • w) := by
        dsimp [Φ]
        module
      have htri : ‖Φ u' w' - Φ u w‖ ≤
          ‖w'‖ * ‖u' - u‖ + |‖w'‖ - ‖w‖| * ‖u‖ +
          (‖u'‖ * ‖w' - w‖ + |‖u'‖ - ‖u‖| * ‖w‖) := by
        rw [hdecomp]
        calc ‖(‖w'‖ • (u' - u) + (‖w'‖ - ‖w‖) • u) - (‖u'‖ • (w' - w) + (‖u'‖ - ‖u‖) • w)‖
            ≤ ‖‖w'‖ • (u' - u) + (‖w'‖ - ‖w‖) • u‖ +
              ‖‖u'‖ • (w' - w) + (‖u'‖ - ‖u‖) • w‖ := norm_sub_le _ _
          _ ≤ (‖‖w'‖ • (u' - u)‖ + ‖(‖w'‖ - ‖w‖) • u‖) +
              (‖‖u'‖ • (w' - w)‖ + ‖(‖u'‖ - ‖u‖) • w‖) :=
                add_le_add (norm_add_le _ _) (norm_add_le _ _)
          _ = ‖w'‖ * ‖u' - u‖ + |‖w'‖ - ‖w‖| * ‖u‖ +
              (‖u'‖ * ‖w' - w‖ + |‖u'‖ - ‖u‖| * ‖w‖) := by
                simp [norm_smul, Real.norm_eq_abs]
      have hb1 : ‖w'‖ * ‖u' - u‖ < (‖w‖ + 1) * (2 * r₀) := by
        have h1 : ‖w'‖ * ‖u' - u‖ ≤ (‖w‖ + 1) * ‖u' - u‖ :=
          mul_le_mul_of_nonneg_right hnw'_le (norm_nonneg _)
        have h2 : (‖w‖ + 1) * ‖u' - u‖ < (‖w‖ + 1) * (2 * r₀) :=
          mul_lt_mul_of_pos_left hdu (by positivity)
        linarith
      have hb2 : |‖w'‖ - ‖w‖| * ‖u‖ ≤ (2 * r₀) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hnw_diff.le (norm_nonneg _)
      have hb3 : ‖u'‖ * ‖w' - w‖ < (‖u‖ + 1) * (2 * r₀) := by
        have h1 : ‖u'‖ * ‖w' - w‖ ≤ (‖u‖ + 1) * ‖w' - w‖ :=
          mul_le_mul_of_nonneg_right hnu'_le (norm_nonneg _)
        have h2 : (‖u‖ + 1) * ‖w' - w‖ < (‖u‖ + 1) * (2 * r₀) :=
          mul_lt_mul_of_pos_left hdw (by positivity)
        linarith
      have hb4 : |‖u'‖ - ‖u‖| * ‖w‖ ≤ (2 * r₀) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hnu_diff.le (norm_nonneg _)
      have hsum_lt : ‖Φ u' w' - Φ u w‖ < 4 * r₀ * L := by
        have hlin : (‖w‖ + 1) * (2 * r₀) + (2 * r₀) * ‖u‖ +
            ((‖u‖ + 1) * (2 * r₀) + (2 * r₀) * ‖w‖) = 4 * r₀ * L := by
          dsimp [L]
          ring
        linarith
      have h4rL : 4 * r₀ * L ≤ μ / 2 := by
        have h1 : 4 * r₀ * L ≤ 4 * (μ / (8 * L)) * L :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr₀_le_μ (by norm_num)) hL_pos.le
        have h2 : 4 * (μ / (8 * L)) * L = μ / 2 := by
          field_simp [hL_pos.ne']
          ring
        linarith
      intro hΦ'0
      have hnorm_eq : ‖Φ u' w' - Φ u w‖ = μ := by
        rw [hΦ'0, zero_sub, norm_neg]
      linarith
    intro p' ⟨hp'_UV, hp'_VW⟩
    rw [Set.mem_singleton_iff]
    rw [segment_eq_image ℝ U' V'] at hp'_UV
    rw [segment_eq_image ℝ V' W'] at hp'_VW
    rcases hp'_UV with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
    rcases hp'_VW with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
    dsimp only at hα_eq hβ_eq
    by_cases hα_one : α = 1
    · subst hα_one
      simpa using hα_eq.symm
    · have h1α_pos : 0 < 1 - α := lt_of_le_of_ne (by linarith) (fun h => hα_one (by linarith))
      have h_vec : (1 - α) • u' = β • w' := by
        have hcomb : ((1 - α) • U' + α • V') - V' = ((1 - β) • V' + β • W') - V' := by
          rw [hα_eq, hβ_eq]
        have hl : ((1 - α) • U' + α • V') - V' = (1 - α) • u' := by dsimp [u']; module
        have hr : ((1 - β) • V' + β • W') - V' = β • w' := by dsimp [w']; module
        rwa [hl, hr] at hcomb
      have h_nrm : (1 - α) * ‖u'‖ = β * ‖w'‖ := by
        have hn := congrArg norm h_vec
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos h1α_pos, abs_of_nonneg hβ0] using hn
      have h_kill : (1 - α) • Φ u' w' = 0 := by
        have h1 : (1 - α) • Φ u' w' = ‖w'‖ • ((1 - α) • u') - ((1 - α) * ‖u'‖) • w' := by
          dsimp [Φ]
          module
        rw [h1, h_vec, h_nrm]
        module
      rcases smul_eq_zero.mp h_kill with h0 | hΦ0
      · linarith
      · exact False.elim (hΦ'_ne hΦ0)

  have segmentSimple_ball_clearance : ∀ {P : List R3}, SegmentSimple P →
      ∃ r_P : ℝ, 0 < r_P ∧
        ∀ {Q : List R3}, Q.length = P.length →
          (∀ k < P.length, ‖Q.getD k 0 - P.getD k 0‖ < r_P) →
          SegmentSimple Q := by
    intro P ⟨hn3, hNe, hAdj, hDisj⟩
    have hn_pos : 0 < P.length := by omega
    obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ :=
      exists_pos_radius_forall
        (fun (i : Fin P.length) (r : ℝ) =>
          ∀ {U' V' : R3}, ‖U' - P.getD i.val 0‖ < r →
            ‖V' - P.getD ((i.val + 1) % P.length) 0‖ < r → U' ≠ V')
        (fun i r_a r_b _ hle hrb U' V' hU hV =>
          hrb (lt_of_lt_of_le hU hle) (lt_of_lt_of_le hV hle))
        (fun i => by
          have hne_i := hNe i
          rw [getElem_eq_getD_zero, getElem_eq_getD_zero] at hne_i
          exact distinct_endpoints_ball_clearance hne_i)
    obtain ⟨r₂, hr₂_pos, hr₂_spec⟩ :=
      exists_pos_radius_forall
        (fun (i : Fin P.length) (r : ℝ) =>
          ∀ {U' V' W' : R3},
            ‖U' - P.getD i.val 0‖ < r →
            ‖V' - P.getD ((i.val + 1) % P.length) 0‖ < r →
            ‖W' - P.getD ((i.val + 2) % P.length) 0‖ < r →
            segment ℝ U' V' ∩ segment ℝ V' W' ⊆ ({V'} : Set R3))
        (fun i r_a r_b _ hle hrb U' V' W' hU hV hW =>
          hrb (lt_of_lt_of_le hU hle) (lt_of_lt_of_le hV hle) (lt_of_lt_of_le hW hle))
        (fun i => by
          have hUV : P.getD i.val 0 ≠ P.getD ((i.val + 1) % P.length) 0 := by
            have h := hNe i
            rwa [getElem_eq_getD_zero, getElem_eq_getD_zero] at h
          let i_next : Fin P.length := ⟨(i.val + 1) % P.length, Nat.mod_lt _ hn_pos⟩
          have hVW : P.getD ((i.val + 1) % P.length) 0 ≠ P.getD ((i.val + 2) % P.length) 0 := by
            have h := hNe i_next
            rw [getElem_eq_getD_zero, getElem_eq_getD_zero] at h
            have hmod : ((i.val + 1) % P.length + 1) % P.length = (i.val + 2) % P.length :=
              Nat.mod_add_mod (i.val + 1) P.length 1
            simpa only [i_next, hmod] using h
          have hadj_i : segment ℝ (P.getD i.val 0) (P.getD ((i.val + 1) % P.length) 0) ∩
              segment ℝ (P.getD ((i.val + 1) % P.length) 0) (P.getD ((i.val + 2) % P.length) 0) ⊆
              ({P.getD ((i.val + 1) % P.length) 0} : Set R3) := by
            have h := hAdj i
            simpa only [getElem_eq_getD_zero] using h
          exact adjacent_segments_ball_clearance hUV hVW.symm hadj_i)
    obtain ⟨r₃, hr₃_pos, hr₃_spec⟩ :=
      exists_pos_radius_forall
        (fun (p : Fin P.length × Fin P.length) (r : ℝ) =>
          p.1.val ≠ p.2.val →
          (p.1.val + 1) % P.length ≠ p.2.val →
          (p.2.val + 1) % P.length ≠ p.1.val →
          ∀ {U₁' V₁' U₂' V₂' : R3},
            ‖U₁' - P.getD p.1.val 0‖ < r →
            ‖V₁' - P.getD ((p.1.val + 1) % P.length) 0‖ < r →
            ‖U₂' - P.getD p.2.val 0‖ < r →
            ‖V₂' - P.getD ((p.2.val + 1) % P.length) 0‖ < r →
            Disjoint (segment ℝ U₁' V₁') (segment ℝ U₂' V₂'))
        (fun p r_a r_b _ hle hrb h1 h2 h3 U₁' V₁' U₂' V₂' hU₁ hV₁ hU₂ hV₂ =>
          hrb h1 h2 h3
            (lt_of_lt_of_le hU₁ hle) (lt_of_lt_of_le hV₁ hle)
            (lt_of_lt_of_le hU₂ hle) (lt_of_lt_of_le hV₂ hle))
        (fun p => by
          by_cases hguard :
              p.1.val ≠ p.2.val ∧
              (p.1.val + 1) % P.length ≠ p.2.val ∧
              (p.2.val + 1) % P.length ≠ p.1.val
          · have hdisj_p : Disjoint
                (segment ℝ (P.getD p.1.val 0) (P.getD ((p.1.val + 1) % P.length) 0))
                (segment ℝ (P.getD p.2.val 0) (P.getD ((p.2.val + 1) % P.length) 0)) := by
              have h := hDisj p.1 p.2 hguard.1 hguard.2.1 hguard.2.2
              simpa only [getElem_eq_getD_zero] using h
            obtain ⟨δ, hδ_pos, hδ_spec⟩ := disjoint_segments_ball_clearance hdisj_p
            exact ⟨δ, hδ_pos, fun _ _ _ => hδ_spec⟩
          · refine ⟨1, zero_lt_one, ?_⟩
            intro h1 h2 h3
            exact False.elim (hguard ⟨h1, h2, h3⟩))
    let r_P : ℝ := min r₁ (min r₂ r₃)
    have hr_P_pos : 0 < r_P := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
    have hr_P_le1 : r_P ≤ r₁ := min_le_left _ _
    have hr_P_le2 : r_P ≤ r₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr_P_le3 : r_P ≤ r₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨r_P, hr_P_pos, ?_⟩
    intro Q hlen hvert
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val < P.length := by omega
      have hnext : (i.val + 1) % P.length < P.length := Nat.mod_lt _ hn_pos
      simp only [getElem_eq_getD_zero, hlen]
      exact hr₁_spec r_P hr_P_pos hr_P_le1 ⟨i.val, hi⟩ (hvert _ hi) (hvert _ hnext)
    · intro i
      have hi : i.val < P.length := by omega
      have hnext1 : (i.val + 1) % P.length < P.length := Nat.mod_lt _ hn_pos
      have hnext2 : (i.val + 2) % P.length < P.length := Nat.mod_lt _ hn_pos
      simp only [getElem_eq_getD_zero, hlen]
      exact hr₂_spec r_P hr_P_pos hr_P_le2 ⟨i.val, hi⟩
        (hvert _ hi) (hvert _ hnext1) (hvert _ hnext2)
    · intro i j hij hij1 hji1
      have hi : i.val < P.length := by omega
      have hj : j.val < P.length := by omega
      have hnext_i : (i.val + 1) % P.length < P.length := Nat.mod_lt _ hn_pos
      have hnext_j : (j.val + 1) % P.length < P.length := Nat.mod_lt _ hn_pos
      have hij1' : (i.val + 1) % P.length ≠ j.val := by
        rwa [← congrArg ((i.val + 1) % ·) hlen]
      have hji1' : (j.val + 1) % P.length ≠ i.val := by
        rwa [← congrArg ((j.val + 1) % ·) hlen]
      simp only [getElem_eq_getD_zero, hlen]
      exact hr₃_spec r_P hr_P_pos hr_P_le3 (⟨i.val, hi⟩, ⟨j.val, hj⟩)
        hij hij1' hji1'
        (hvert _ hi) (hvert _ hnext_i) (hvert _ hj) (hvert _ hnext_j)

  intro F hSegF hDisjF
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_spec⟩ :=
    exists_pos_radius_forall
      (fun (c : Fin F.length) (r : ℝ) =>
        ∀ {Q : List R3}, Q.length = (F[c.val]'c.isLt).length →
          (∀ k < (F[c.val]'c.isLt).length, ‖Q.getD k 0 - (F[c.val]'c.isLt).getD k 0‖ < r) →
          SegmentSimple Q)
      (fun c r_a r_b _ hle hrb Q hlen hvert =>
        hrb hlen (fun k hk => lt_of_lt_of_le (hvert k hk) hle))
      (fun c => segmentSimple_ball_clearance (hSegF _ (List.getElem_mem c.isLt)))
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_spec⟩ :=
    exists_pos_radius_forall
      (fun (p : Fin F.length × Fin F.length) (r : ℝ) =>
        p.1 ≠ p.2 →
        ∀ {Q₁ Q₂ : List R3},
          Q₁.length = (F[p.1.val]'p.1.isLt).length →
          Q₂.length = (F[p.2.val]'p.2.isLt).length →
          (∀ k < (F[p.1.val]'p.1.isLt).length,
            ‖Q₁.getD k 0 - (F[p.1.val]'p.1.isLt).getD k 0‖ < r) →
          (∀ k < (F[p.2.val]'p.2.isLt).length,
            ‖Q₂.getD k 0 - (F[p.2.val]'p.2.isLt).getD k 0‖ < r) →
          Disjoint (plEdgeUnion Q₁) (plEdgeUnion Q₂))
      (fun p r_a r_b _ hle hrb hne Q₁ Q₂ hlen₁ hlen₂ hvert₁ hvert₂ =>
        hrb hne hlen₁ hlen₂
          (fun k hk => lt_of_lt_of_le (hvert₁ k hk) hle)
          (fun k hk => lt_of_lt_of_le (hvert₂ k hk) hle))
      (fun p => by
        by_cases hne : p.1 ≠ p.2
        · obtain ⟨δ, hδ_pos, hδ_spec⟩ :=
            disjoint_plEdgeUnion_ball_clearance (hDisjF p.1 p.2 hne)
          exact ⟨δ, hδ_pos, fun _ => hδ_spec⟩
        · exact ⟨1, zero_lt_one, fun h => False.elim (hne h)⟩)
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  have hρ_le1 : ρ ≤ ρ₁ := min_le_left _ _
  have hρ_le2 : ρ ≤ ρ₂ := min_le_right _ _
  refine ⟨ρ, hρ_pos, ?_⟩
  intro G ⟨⟨hGF_len, hGF_clen⟩, hGF_dist⟩
  have comp_len : ∀ (c : ℕ) (hcG : c < G.length) (hcF : c < F.length),
      (G[c]'hcG).length = (F[c]'hcF).length := by
    intro c hcG hcF
    have h := hGF_clen c
    rwa [getD_nil_eq G c hcG, getD_nil_eq F c hcF] at h
  have comp_dist : ∀ (c : ℕ) (hcG : c < G.length) (hcF : c < F.length)
      (k : ℕ) (hk : k < (F[c]'hcF).length),
      ‖(G[c]'hcG).getD k 0 - (F[c]'hcF).getD k 0‖ < ρ := by
    intro c hcG hcF k hk
    have hk' : k < (F.getD c []).length := by rwa [getD_nil_eq F c hcF]
    have h := hGF_dist c hcF k hk'
    rwa [getD_nil_eq G c hcG, getD_nil_eq F c hcF] at h
  refine ⟨?_, ?_⟩
  · intro Q hQ
    obtain ⟨c, hcG, rfl⟩ := List.mem_iff_getElem.mp hQ
    have hcF : c < F.length := by omega
    exact hρ₁_spec ρ hρ_pos hρ_le1 ⟨c, hcF⟩
      (comp_len c hcG hcF) (comp_dist c hcG hcF)
  · intro a b hab
    have haF : a.val < F.length := by omega
    have hbF : b.val < F.length := by omega
    let aF : Fin F.length := ⟨a.val, haF⟩
    let bF : Fin F.length := ⟨b.val, hbF⟩
    have habF : aF ≠ bF := fun heq =>
      hab (Fin.ext (congrArg (fun x : Fin F.length => x.val) heq))
    exact hρ₂_spec ρ hρ_pos hρ_le2 (aF, bF) habF
      (comp_len a.val a.isLt haF) (comp_len b.val b.isLt hbF)
      (comp_dist a.val a.isLt haF) (comp_dist b.val b.isLt hbF)


theorem tri_expand_3d_ball_clearance : ∀ (F₁ : List (List R3)) (i : Fin F₁.length)
      (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      F₁[i.val]'i.isLt = L₁ ++ [A, C] ++ L₂ →
      (∀ P ∈ F₁, SegmentSimple P) →
      SegmentSimple (L₁ ++ [A, B, C] ++ L₂) →
      plEdgeUnion (F₁[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      (∀ j : Fin F₁.length, j ≠ i →
        Disjoint (plEdgeUnion (F₁[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ (F₁' : List (List R3)) (i' : Fin F₁'.length)
          (L₁' L₂' : List R3) (A' B' C' : R3),
          InLinkBall F₁ δ₀ F₁' →
          i'.val = i.val →
          L₁'.length = L₁.length →
          F₁'[i'.val]'i'.isLt = L₁' ++ [A', C'] ++ L₂' →
          ‖B' - B‖ < δ₀ →
          plEdgeUnion (F₁'[i'.val]'i'.isLt) ∩ convexHull ℝ ({A', B', C'} : Set R3) =
            segment ℝ A' C' ∧
          (∀ j' : Fin F₁'.length, j' ≠ i' →
            Disjoint (plEdgeUnion (F₁'[j'.val]'j'.isLt))
              (convexHull ℝ ({A', B', C'} : Set R3))) :=
by
  
  have unit_smul_pos : ∀ {α : ℝ} {v : R3}, 0 < α →
      ‖α • v‖⁻¹ • (α • v) = ‖v‖⁻¹ • v := by
    intro α v hα
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_inv_rev, smul_smul]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hα), mul_one]

  have unit_perturb_bound : ∀ {x x' : R3}, 0 < ‖x‖ → ‖x' - x‖ < ‖x‖ →
      0 < ‖x'‖ ∧ ‖‖x'‖⁻¹ • x' - ‖x‖⁻¹ • x‖ ≤ 2 * ‖x' - x‖ / ‖x‖ := by
    intro x x' hx hdist
    have habs : |‖x‖ - ‖x'‖| ≤ ‖x' - x‖ := by
      simpa [norm_sub_rev] using abs_norm_sub_norm_le x x'
    have hx' : 0 < ‖x'‖ := by
      have h1 : ‖x‖ - ‖x'‖ ≤ |‖x‖ - ‖x'‖| := le_abs_self _
      linarith
    refine ⟨hx', ?_⟩
    have hsc : 1 + (‖x‖ - ‖x'‖) * ‖x'‖⁻¹ = ‖x‖ * ‖x'‖⁻¹ := by
      have h1 := mul_inv_cancel₀ (ne_of_gt hx')
      linarith
    have hvec : ‖x‖ • (‖x'‖⁻¹ • x' - ‖x‖⁻¹ • x) =
        (x' - x) + (‖x‖ - ‖x'‖) • (‖x'‖⁻¹ • x') := by
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hx), one_smul,
          ← hsc, add_smul]
      abel
    have hnorm_unit : ‖‖x'‖⁻¹ • x'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'),
          inv_mul_cancel₀ (ne_of_gt hx')]
    have hnorm_eq := congrArg norm hvec
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx] at hnorm_eq
    have hle1 : ‖(x' - x) + (‖x‖ - ‖x'‖) • (‖x'‖⁻¹ • x')‖ ≤ 2 * ‖x' - x‖ := by
      calc ‖(x' - x) + (‖x‖ - ‖x'‖) • (‖x'‖⁻¹ • x')‖
          ≤ ‖x' - x‖ + ‖(‖x‖ - ‖x'‖) • (‖x'‖⁻¹ • x')‖ := norm_add_le _ _
        _ = ‖x' - x‖ + |‖x‖ - ‖x'‖| := by
            rw [norm_smul, Real.norm_eq_abs, hnorm_unit, mul_one]
        _ ≤ 2 * ‖x' - x‖ := by linarith
    rw [le_div_iff₀ hx, mul_comm]
    linarith

  have seg_perturb_lt : ∀ {U V U' V' : R3} {t δ : ℝ},
      0 ≤ t → t ≤ 1 → ‖U' - U‖ < δ → ‖V' - V‖ < δ →
      ‖((1 - t) • U' + t • V') - ((1 - t) • U + t • V)‖ < δ := by
    intro U V U' V' t δ ht0 ht1 hU hV
    have hsub : ((1 - t) • U' + t • V') - ((1 - t) • U + t • V) =
        (1 - t) • (U' - U) + t • (V' - V) := by
      simp only [smul_sub]
      abel
    rw [hsub]
    have h1 : ‖(1 - t) • (U' - U) + t • (V' - V)‖ ≤
        (1 - t) * ‖U' - U‖ + t * ‖V' - V‖ := by
      calc ‖(1 - t) • (U' - U) + t • (V' - V)‖
          ≤ ‖(1 - t) • (U' - U)‖ + ‖t • (V' - V)‖ := norm_add_le _ _
        _ = (1 - t) * ‖U' - U‖ + t * ‖V' - V‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · have h2 : t * ‖V' - V‖ < t * δ := mul_lt_mul_of_pos_left hV ht_pos
      have h3 : (1 - t) * ‖U' - U‖ ≤ (1 - t) * δ :=
        mul_le_mul_of_nonneg_left (le_of_lt hU) (by linarith)
      linarith

  have isCompact_seg : ∀ (X Y : R3), IsCompact (segment ℝ X Y) := by
    intro X Y
    rw [← convexHull_pair]
    exact Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({X, Y} : Set R3))

  
  have incident_corner_tri_clearance : ∀ (D A B C : R3),
      D ≠ A →
      A ∉ segment ℝ B C →
      segment ℝ D A ∩ segment ℝ A C ⊆ {A} →
      segment ℝ D A ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ segment ℝ A C →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (D' A' B' C' : R3),
          ‖D' - D‖ < δ → ‖A' - A‖ < δ → ‖B' - B‖ < δ → ‖C' - C‖ < δ →
          segment ℝ D' A' ∩ convexHull ℝ ({A', B', C'} : Set R3) ⊆ {A'} := by
    intro D A B C hDA hA_not_BC hDAC hSub
    let S : Set R3 := segment ℝ B C
    have hS_comp : IsCompact S := isCompact_seg B C
    have hS_ne : S.Nonempty := ⟨B, left_mem_segment ℝ B C⟩
    obtain ⟨y_star, hy_star_mem, hy_star_min⟩ :=
      hS_comp.exists_isMinOn hS_ne ((continuous_id.sub continuous_const).norm).continuousOn
    let r_A : ℝ := ‖y_star - A‖
    have hr_A_pos : 0 < r_A := by
      apply norm_pos_iff.mpr
      apply sub_ne_zero.mpr
      intro heq
      exact hA_not_BC (heq ▸ hy_star_mem)
    have hr_A_le : ∀ y ∈ S, r_A ≤ ‖y - A‖ := isMinOn_iff.mp hy_star_min
    have hnD_pos : 0 < ‖D - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hDA)
    let u_D : R3 := ‖D - A‖⁻¹ • (D - A)
    let g : R3 → ℝ := fun y => ‖‖y - A‖⁻¹ • (y - A) - u_D‖
    have hg_cont : ContinuousOn g S := by
      have h_sub : ContinuousOn (fun y : R3 => y - A) S :=
        (continuous_id.sub continuous_const).continuousOn
      have h_inv : ContinuousOn (fun y : R3 => (‖y - A‖)⁻¹) S :=
        h_sub.norm.inv₀ (fun y hy => ne_of_gt (lt_of_lt_of_le hr_A_pos (hr_A_le y hy)))
      exact ((h_inv.smul h_sub).sub continuousOn_const).norm
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont
    let η_A : ℝ := g y₀
    have hη_A_le : ∀ y ∈ S, η_A ≤ g y := isMinOn_iff.mp hy₀_min
    have hη_A_pos : 0 < η_A := by
      refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_)
      intro hη0
      have hu_eq : ‖y₀ - A‖⁻¹ • (y₀ - A) = u_D :=
        sub_eq_zero.mp (norm_eq_zero.mp hη0)
      have hny₀_pos : 0 < ‖y₀ - A‖ := lt_of_lt_of_le hr_A_pos (hr_A_le y₀ hy₀_mem)
      let t : ℝ := min (1 / 2) (‖y₀ - A‖ / (2 * ‖D - A‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hny₀_pos (by linarith))
      have ht_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_bound : t ≤ ‖y₀ - A‖ / (2 * ‖D - A‖) := min_le_right _ _
      have h2t_le : 2 * (t * ‖D - A‖) ≤ ‖y₀ - A‖ := by
        have h := (le_div_iff₀ (show 0 < 2 * ‖D - A‖ by linarith)).mp ht_bound
        linarith
      let s : ℝ := t * ‖D - A‖ / ‖y₀ - A‖
      have hs_pos : 0 < s := div_pos (mul_pos ht_pos hnD_pos) hny₀_pos
      have hs_le1 : s ≤ 1 := by
        rw [div_le_iff₀ hny₀_pos]
        linarith
      let p : R3 := (1 - t) • A + t • D
      have hp_DA : p ∈ segment ℝ D A := by
        rw [segment_symm ℝ D A, segment_eq_image ℝ A D]
        exact ⟨t, ⟨le_of_lt ht_pos, by linarith⟩, rfl⟩
      have hp_ne_A : p ≠ A := by
        intro hpA
        have hdiff : p - A = t • (D - A) := by
          dsimp [p]
          rw [sub_smul, one_smul, smul_sub]
          abel
        have h0 : t • (D - A) = 0 := by rw [← hdiff, hpA, sub_self]
        exact smul_ne_zero (ne_of_gt ht_pos) (sub_ne_zero.mpr hDA) h0
      have hs_smul : s • (y₀ - A) = t • (D - A) := by
        dsimp [s]
        rw [div_eq_mul_inv, mul_smul, hu_eq]
        dsimp [u_D]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hnD_pos), mul_one]
      have hp_Ay₀ : p ∈ segment ℝ A y₀ := by
        rw [segment_eq_image ℝ A y₀]
        refine ⟨s, ⟨le_of_lt hs_pos, hs_le1⟩, ?_⟩
        dsimp only
        have h1 : (1 - s) • A + s • y₀ = A + s • (y₀ - A) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        have h2 : p = A + t • (D - A) := by
          dsimp [p]
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [h1, h2, hs_smul]
      have hp_tri : p ∈ convexHull ℝ ({A, B, C} : Set R3) := by
        rw [← convexJoin_singleton_segment A B C, mem_convexJoin]
        exact ⟨A, rfl, y₀, hy₀_mem, hp_Ay₀⟩
      have hp_AC : p ∈ segment ℝ A C := hSub ⟨hp_DA, hp_tri⟩
      exact hp_ne_A (hDAC ⟨hp_DA, hp_AC⟩)

    let d₀ : ℝ := min r_A ‖D - A‖
    have hd₀_pos : 0 < d₀ := lt_min hr_A_pos hnD_pos
    have hd₀_le_rA : d₀ ≤ r_A := min_le_left _ _
    have hd₀_le_D : d₀ ≤ ‖D - A‖ := min_le_right _ _
    let δ : ℝ := min (d₀ / 3) (η_A * d₀ / 10)
    have hδ_pos : 0 < δ :=
      lt_min (by linarith) (div_pos (mul_pos hη_A_pos hd₀_pos) (by norm_num))
    have hδ_le1 : δ ≤ d₀ / 3 := min_le_left _ _
    have hδ_le2 : δ ≤ η_A * d₀ / 10 := min_le_right _ _
    refine ⟨δ, hδ_pos, ?_⟩
    intro D' A' B' C' hD' hA' hB' hC' p' ⟨hp'_DA, hp'_tri⟩
    change p' = A'
    by_contra hp'_ne
    
    rw [segment_symm ℝ D' A', segment_eq_image ℝ A' D'] at hp'_DA
    rcases hp'_DA with ⟨α, ⟨hα0, _⟩, hp'_eq1⟩
    dsimp only at hp'_eq1
    have hp'_sub1 : p' - A' = α • (D' - A') := by
      rw [← hp'_eq1, sub_smul, one_smul, smul_sub]
      abel
    have hα_pos : 0 < α := by
      refine lt_of_le_of_ne hα0 (Ne.symm ?_)
      intro hαz
      apply hp'_ne
      rw [← hp'_eq1, hαz]
      simp
    have hu_p1 : ‖p' - A'‖⁻¹ • (p' - A') = ‖D' - A'‖⁻¹ • (D' - A') := by
      rw [hp'_sub1, unit_smul_pos hα_pos]
    have hDA_diff : ‖(D' - A') - (D - A)‖ < 2 * δ := by
      have hsub : (D' - A') - (D - A) = (D' - D) - (A' - A) := by abel
      rw [hsub]
      calc ‖(D' - D) - (A' - A)‖ ≤ ‖D' - D‖ + ‖A' - A‖ := norm_sub_le _ _
        _ < 2 * δ := by linarith
    have h_ub1 := (unit_perturb_bound hnD_pos (by linarith : ‖(D' - A') - (D - A)‖ < ‖D - A‖)).2
    have h_err1 : ‖‖p' - A'‖⁻¹ • (p' - A') - u_D‖ < (2 / 5) * η_A := by
      rw [hu_p1]
      have hlt_num : 2 * ‖(D' - A') - (D - A)‖ < (2 / 5) * η_A * ‖D - A‖ := by
        have h1 : 2 * ‖(D' - A') - (D - A)‖ < 4 * δ := by linarith
        have h2 : 4 * δ ≤ (2 / 5) * η_A * d₀ := by linarith
        have h3 : (2 / 5) * η_A * d₀ ≤ (2 / 5) * η_A * ‖D - A‖ := by nlinarith
        linarith
      exact lt_of_le_of_lt h_ub1 ((div_lt_iff₀ hnD_pos).mpr hlt_num)
    
    rw [← convexJoin_singleton_segment A' B' C', mem_convexJoin] at hp'_tri
    rcases hp'_tri with ⟨a_pt, ha_pt, y', hy'_BC, hp'_Ay'⟩
    rw [Set.mem_singleton_iff.mp ha_pt] at hp'_Ay'
    rw [segment_eq_image ℝ B' C'] at hy'_BC
    rcases hy'_BC with ⟨t, ⟨ht0, ht1⟩, hy'_eq⟩
    dsimp only at hy'_eq
    rw [segment_eq_image ℝ A' y'] at hp'_Ay'
    rcases hp'_Ay' with ⟨s, ⟨hs0, _⟩, hp'_eq2⟩
    dsimp only at hp'_eq2
    have hp'_sub2 : p' - A' = s • (y' - A') := by
      rw [← hp'_eq2, sub_smul, one_smul, smul_sub]
      abel
    have hs_pos : 0 < s := by
      refine lt_of_le_of_ne hs0 (Ne.symm ?_)
      intro hsz
      apply hp'_ne
      rw [← hp'_eq2, hsz]
      simp
    have hu_p2 : ‖p' - A'‖⁻¹ • (p' - A') = ‖y' - A'‖⁻¹ • (y' - A') := by
      rw [hp'_sub2, unit_smul_pos hs_pos]
    let y : R3 := (1 - t) • B + t • C
    have hy_mem : y ∈ S := by
      change y ∈ segment ℝ B C
      rw [segment_eq_image ℝ B C]
      exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hny_ge : d₀ ≤ ‖y - A‖ := le_trans hd₀_le_rA (hr_A_le y hy_mem)
    have hny_pos : 0 < ‖y - A‖ := lt_of_lt_of_le hd₀_pos hny_ge
    have hy_diff : ‖y' - y‖ < δ := by
      rw [← hy'_eq]
      exact seg_perturb_lt ht0 ht1 hB' hC'
    have hyA_diff : ‖(y' - A') - (y - A)‖ < 2 * δ := by
      have hsub : (y' - A') - (y - A) = (y' - y) - (A' - A) := by abel
      rw [hsub]
      calc ‖(y' - y) - (A' - A)‖ ≤ ‖y' - y‖ + ‖A' - A‖ := norm_sub_le _ _
        _ < 2 * δ := by linarith
    have h_ub2 := (unit_perturb_bound hny_pos (by linarith : ‖(y' - A') - (y - A)‖ < ‖y - A‖)).2
    have h_err2 : ‖‖p' - A'‖⁻¹ • (p' - A') - ‖y - A‖⁻¹ • (y - A)‖ < (2 / 5) * η_A := by
      rw [hu_p2]
      have hlt_num : 2 * ‖(y' - A') - (y - A)‖ < (2 / 5) * η_A * ‖y - A‖ := by
        have h1 : 2 * ‖(y' - A') - (y - A)‖ < 4 * δ := by linarith
        have h2 : 4 * δ ≤ (2 / 5) * η_A * d₀ := by linarith
        have h3 : (2 / 5) * η_A * d₀ ≤ (2 / 5) * η_A * ‖y - A‖ := by nlinarith
        linarith
      exact lt_of_le_of_lt h_ub2 ((div_lt_iff₀ hny_pos).mpr hlt_num)
    
    have h_min_y : η_A ≤ ‖‖y - A‖⁻¹ • (y - A) - u_D‖ := hη_A_le y hy_mem
    have h_tri : ‖‖y - A‖⁻¹ • (y - A) - u_D‖ ≤
        ‖‖p' - A'‖⁻¹ • (p' - A') - ‖y - A‖⁻¹ • (y - A)‖ +
        ‖‖p' - A'‖⁻¹ • (p' - A') - u_D‖ := by
      have hsplit : ‖y - A‖⁻¹ • (y - A) - u_D =
          (‖y - A‖⁻¹ • (y - A) - ‖p' - A'‖⁻¹ • (p' - A')) +
          (‖p' - A'‖⁻¹ • (p' - A') - u_D) := by abel
      rw [hsplit]
      simpa [norm_sub_rev] using
        norm_add_le (‖y - A‖⁻¹ • (y - A) - ‖p' - A'‖⁻¹ • (p' - A'))
          (‖p' - A'‖⁻¹ • (p' - A') - u_D)
    linarith

  
  have disjoint_seg_tri_clearance : ∀ (U V A B C : R3),
      Disjoint (segment ℝ U V) (convexHull ℝ ({A, B, C} : Set R3)) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (U' V' A' B' C' : R3),
          ‖U' - U‖ < δ → ‖V' - V‖ < δ → ‖A' - A‖ < δ → ‖B' - B‖ < δ → ‖C' - C‖ < δ →
          Disjoint (segment ℝ U' V') (convexHull ℝ ({A', B', C'} : Set R3)) := by
    intro U V A B C hDisj
    let S : Set R3 := segment ℝ U V
    let T : Set R3 := convexHull ℝ ({A, B, C} : Set R3)
    have hT_comp : IsCompact T :=
      Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({A, B, C} : Set R3))
    have hST_comp : IsCompact (S ×ˢ T) := (isCompact_seg U V).prod hT_comp
    have hST_ne : (S ×ˢ T).Nonempty :=
      ⟨(U, A), left_mem_segment ℝ U V, subset_convexHull ℝ _ (by simp)⟩
    obtain ⟨⟨x₀, p₀⟩, ⟨hx₀, hp₀⟩, hmin⟩ :=
      hST_comp.exists_isMinOn hST_ne ((continuous_fst.sub continuous_snd).norm).continuousOn
    let d : ℝ := ‖x₀ - p₀‖
    have hd_pos : 0 < d := by
      apply norm_pos_iff.mpr
      apply sub_ne_zero.mpr
      intro heq
      exact Set.disjoint_left.mp hDisj hx₀ (heq.symm ▸ hp₀)
    have hd_le : ∀ x ∈ S, ∀ p ∈ T, d ≤ ‖x - p‖ :=
      fun x hx p hp => isMinOn_iff.mp hmin (x, p) ⟨hx, hp⟩
    refine ⟨d / 3, by linarith, ?_⟩
    intro U' V' A' B' C' hU' hV' hA' hB' hC'
    rw [Set.disjoint_left]
    intro z hz_seg hz_tri
    rw [segment_eq_image ℝ U' V'] at hz_seg
    rcases hz_seg with ⟨α, ⟨hα0, hα1⟩, hz_eq1⟩
    dsimp only at hz_eq1
    let x : R3 := (1 - α) • U + α • V
    have hx_mem : x ∈ S := by
      change x ∈ segment ℝ U V
      rw [segment_eq_image ℝ U V]
      exact ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have hzx : ‖z - x‖ < d / 3 := by
      rw [← hz_eq1]
      exact seg_perturb_lt hα0 hα1 hU' hV'
    rw [← convexJoin_singleton_segment A' B' C', mem_convexJoin] at hz_tri
    rcases hz_tri with ⟨a_pt, ha_pt, y', hy'_BC, hz_Ay'⟩
    rw [Set.mem_singleton_iff.mp ha_pt] at hz_Ay'
    rw [segment_eq_image ℝ B' C'] at hy'_BC
    rcases hy'_BC with ⟨t, ⟨ht0, ht1⟩, hy'_eq⟩
    dsimp only at hy'_eq
    rw [segment_eq_image ℝ A' y'] at hz_Ay'
    rcases hz_Ay' with ⟨s, ⟨hs0, hs1⟩, hz_eq2⟩
    dsimp only at hz_eq2
    let y : R3 := (1 - t) • B + t • C
    have hy_BC : y ∈ segment ℝ B C := by
      rw [segment_eq_image ℝ B C]
      exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    let p : R3 := (1 - s) • A + s • y
    have hp_Ay : p ∈ segment ℝ A y := by
      rw [segment_eq_image ℝ A y]
      exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hp_mem : p ∈ T := by
      change p ∈ convexHull ℝ ({A, B, C} : Set R3)
      rw [← convexJoin_singleton_segment A B C, mem_convexJoin]
      exact ⟨A, rfl, y, hy_BC, hp_Ay⟩
    have hy_err : ‖y' - y‖ < d / 3 := by
      rw [← hy'_eq]
      exact seg_perturb_lt ht0 ht1 hB' hC'
    have hzp : ‖z - p‖ < d / 3 := by
      rw [← hz_eq2]
      exact seg_perturb_lt hs0 hs1 hA' hy_err
    have hxp_le : d ≤ ‖x - p‖ := hd_le x hx_mem p hp_mem
    have hxp_ub : ‖x - p‖ ≤ ‖z - x‖ + ‖z - p‖ := by
      have hsplit : x - p = (x - z) + (z - p) := by abel
      rw [hsplit]
      simpa [norm_sub_rev] using norm_add_le (x - z) (z - p)
    linarith

  
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have edge_sub_union : ∀ (V : List R3) (k : ℕ) (hk : k < V.length),
      segment ℝ (V.getD k 0) (V.getD ((k + 1) % V.length) 0) ⊆ plEdgeUnion V := by
    intro V k hk
    have hk1 : (k + 1) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
    rw [← getElem_eq_getD_zero V k hk, ← getElem_eq_getD_zero V _ hk1]
    exact Set.subset_iUnion
      (fun j : Fin V.length =>
        segment ℝ (V[j.val]'j.isLt)
          (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ⟨k, hk⟩

  have mem_edgeUnion_iff : ∀ (V : List R3) (x : R3),
      x ∈ plEdgeUnion V ↔
        ∃ kv : ℕ, kv < V.length ∧
          x ∈ segment ℝ (V.getD kv 0) (V.getD ((kv + 1) % V.length) 0) := by
    intro V x
    unfold plEdgeUnion
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hx⟩
      have hk1 : (k.val + 1) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      rw [getElem_eq_getD_zero V k.val k.isLt, getElem_eq_getD_zero V _ hk1] at hx
      exact ⟨k.val, k.isLt, hx⟩
    · rintro ⟨kv, hkv, hx⟩
      have hk1 : (kv + 1) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hkv)
      rw [← getElem_eq_getD_zero V kv hkv, ← getElem_eq_getD_zero V _ hk1] at hx
      exact ⟨⟨kv, hkv⟩, hx⟩

  have segSimple_getD : ∀ {V : List R3}, SegmentSimple V →
      3 ≤ V.length ∧
      (∀ k < V.length, V.getD k 0 ≠ V.getD ((k + 1) % V.length) 0) ∧
      (∀ k < V.length,
        segment ℝ (V.getD k 0) (V.getD ((k + 1) % V.length) 0) ∩
          segment ℝ (V.getD ((k + 1) % V.length) 0) (V.getD ((k + 2) % V.length) 0) ⊆
          {V.getD ((k + 1) % V.length) 0}) ∧
      (∀ k j : ℕ, k < V.length → j < V.length →
        k ≠ j → (k + 1) % V.length ≠ j → (j + 1) % V.length ≠ k →
        Disjoint
          (segment ℝ (V.getD k 0) (V.getD ((k + 1) % V.length) 0))
          (segment ℝ (V.getD j 0) (V.getD ((j + 1) % V.length) 0))) := by
    intro V ⟨h3, hNe, hAdj, hDisjV⟩
    refine ⟨h3, ?_, ?_, ?_⟩
    · intro k hk
      have hk1 : (k + 1) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
      rw [← getElem_eq_getD_zero V k hk, ← getElem_eq_getD_zero V _ hk1]
      exact hNe ⟨k, hk⟩
    · intro k hk
      have hk1 : (k + 1) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
      have hk2 : (k + 2) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
      rw [← getElem_eq_getD_zero V k hk, ← getElem_eq_getD_zero V _ hk1,
          ← getElem_eq_getD_zero V _ hk2]
      exact hAdj ⟨k, hk⟩
    · intro k j hk hj hne h1 h2
      have hk1 : (k + 1) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
      have hj1 : (j + 1) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
      rw [← getElem_eq_getD_zero V k hk, ← getElem_eq_getD_zero V _ hk1,
          ← getElem_eq_getD_zero V j hj, ← getElem_eq_getD_zero V _ hj1]
      exact hDisjV ⟨k, hk⟩ ⟨j, hj⟩ hne h1 h2

  have splice2_get : ∀ (U V : List R3) (X Z : R3),
      (U ++ [X, Z] ++ V).getD U.length 0 = X ∧
      (U ++ [X, Z] ++ V).getD (U.length + 1) 0 = Z := by
    intro U V X Z
    have h0 : U.length < (U ++ [X, Z] ++ V).length := by simp
    have h1 : U.length + 1 < (U ++ [X, Z] ++ V).length := by simp
    rw [← getElem_eq_getD_zero _ _ h0, ← getElem_eq_getD_zero _ _ h1]
    constructor
    · rw [List.getElem_append_left (by simp : U.length < (U ++ [X, Z]).length),
          List.getElem_append_right (le_refl U.length)]
      simp
    · rw [List.getElem_append_left (by simp : U.length + 1 < (U ++ [X, Z]).length),
          List.getElem_append_right (by omega : U.length ≤ U.length + 1)]
      have hsub : U.length + 1 - U.length = 1 := by omega
      simp [hsub]

  
  intro F₁ i L₁ A B C L₂ hP₁_eq hSeg₁ hSegP₂ hInt hDisj
  classical
  set m : ℕ := L₁.length
  set P₁ : List R3 := L₁ ++ [A, C] ++ L₂
  set P₂ : List R3 := L₁ ++ [A, B, C] ++ L₂

  
  obtain ⟨_, hNe₂, hAdj₂, _⟩ := segSimple_getD hSegP₂
  have hn₂_eq : P₂.length = m + 3 + L₂.length := by simp [P₂, m]; omega
  have hm_lt₂ : m < P₂.length := by omega
  have hm1_lt₂ : m + 1 < P₂.length := by omega
  have hm2_lt₂ : m + 2 < P₂.length := by omega
  have hm1_mod₂ : (m + 1) % P₂.length = m + 1 := Nat.mod_eq_of_lt hm1_lt₂
  have hm2_mod₂ : (m + 2) % P₂.length = m + 2 := Nat.mod_eq_of_lt hm2_lt₂
  have hP₂_m : P₂.getD m 0 = A := by
    rw [← getElem_eq_getD_zero P₂ m hm_lt₂]
    dsimp [P₂]
    rw [List.getElem_append_left (by simp [m] : m < (L₁ ++ [A, B, C]).length),
        List.getElem_append_right (le_refl m)]
    simp [m]
  have hP₂_m1 : P₂.getD (m + 1) 0 = B := by
    rw [← getElem_eq_getD_zero P₂ (m + 1) hm1_lt₂]
    dsimp [P₂]
    rw [List.getElem_append_left (by simp [m] : m + 1 < (L₁ ++ [A, B, C]).length),
        List.getElem_append_right (by omega : m ≤ m + 1)]
    have hsub : m + 1 - m = 1 := by omega
    simp [m, hsub]
  have hP₂_m2 : P₂.getD (m + 2) 0 = C := by
    rw [← getElem_eq_getD_zero P₂ (m + 2) hm2_lt₂]
    dsimp [P₂]
    rw [List.getElem_append_left (by simp [m] : m + 2 < (L₁ ++ [A, B, C]).length),
        List.getElem_append_right (by omega : m ≤ m + 2)]
    have hsub : m + 2 - m = 2 := by omega
    simp [m, hsub]
  have hAB : A ≠ B := by
    have h := hNe₂ m hm_lt₂
    rwa [hm1_mod₂, hP₂_m, hP₂_m1] at h
  have hBC : B ≠ C := by
    have h := hNe₂ (m + 1) hm1_lt₂
    have hadd : m + 1 + 1 = m + 2 := by omega
    rwa [hadd, hm2_mod₂, hP₂_m1, hP₂_m2] at h
  have hABC_int : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
    have h := hAdj₂ m hm_lt₂
    rwa [hm1_mod₂, hm2_mod₂, hP₂_m, hP₂_m1, hP₂_m2] at h
  have hA_not_BC : A ∉ segment ℝ B C :=
    fun hA_mem => hAB (hABC_int ⟨left_mem_segment ℝ A B, hA_mem⟩)
  have hC_not_BA : C ∉ segment ℝ B A := by
    intro hC_mem
    rw [segment_symm ℝ B A] at hC_mem
    exact hBC (hABC_int ⟨hC_mem, right_mem_segment ℝ B C⟩).symm

  
  have hSegP₁_raw : SegmentSimple P₁ := by
    rw [← hP₁_eq]
    exact hSeg₁ _ (List.getElem_mem i.isLt)
  have hInt_P₁ : plEdgeUnion P₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
    rw [← hP₁_eq]
    exact hInt
  obtain ⟨hn₁_ge3, hNe₁, hAdj₁, hDisj₁⟩ := segSimple_getD hSegP₁_raw
  set n₁ : ℕ := P₁.length
  have hn₁_eq : n₁ = m + 2 + L₂.length := by simp [n₁, P₁, m]
  have hm_lt : m < n₁ := by omega
  have hm1_lt : m + 1 < n₁ := by omega
  have hm1_mod : (m + 1) % n₁ = m + 1 := Nat.mod_eq_of_lt hm1_lt
  have hm2_lt : (m + 2) % n₁ < n₁ := Nat.mod_lt _ (by omega)
  have hP₁_m : P₁.getD m 0 = A := (splice2_get L₁ L₂ A C).1
  have hP₁_m1 : P₁.getD (m + 1) 0 = C := (splice2_get L₁ L₂ A C).2
  let k_prev : ℕ := if m = 0 then n₁ - 1 else m - 1
  have hk_prev_lt : k_prev < n₁ := by
    dsimp [k_prev]; split_ifs <;> omega
  have hk_prev_mod1 : (k_prev + 1) % n₁ = m := by
    dsimp [k_prev]
    split_ifs with hm0
    · have hsub : n₁ - 1 + 1 = n₁ := by omega
      rw [hsub, Nat.mod_self, hm0]
    · have hsub : m - 1 + 1 = m := by omega
      rw [hsub]
      exact Nat.mod_eq_of_lt hm_lt
  have hk_prev_mod2 : (k_prev + 2) % n₁ = m + 1 := by
    dsimp [k_prev]
    split_ifs with hm0
    · have hsub : n₁ - 1 + 2 = 1 + n₁ := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < n₁), hm0]
    · have hsub : m - 1 + 2 = m + 1 := by omega
      rw [hsub]
      exact Nat.mod_eq_of_lt hm1_lt
  have hk_mod1_ne_m : ∀ k < n₁, k ≠ k_prev → (k + 1) % n₁ ≠ m := by
    intro k hk hne heq
    apply hne
    dsimp [k_prev]
    by_cases hk1 : k + 1 < n₁
    · rw [Nat.mod_eq_of_lt hk1] at heq
      have hm_ne : m ≠ 0 := by omega
      rw [if_neg hm_ne]
      omega
    · have hkeq : k + 1 = n₁ := by omega
      rw [hkeq, Nat.mod_self] at heq
      rw [if_pos heq.symm]
      omega

  
  let D : R3 := P₁.getD k_prev 0
  have hDA : D ≠ A := by
    have h := hNe₁ k_prev hk_prev_lt
    change D ≠ P₁.getD ((k_prev + 1) % n₁) 0 at h
    rwa [hk_prev_mod1, hP₁_m] at h
  have hDAC : segment ℝ D A ∩ segment ℝ A C ⊆ {A} := by
    have h := hAdj₁ k_prev hk_prev_lt
    change segment ℝ D (P₁.getD ((k_prev + 1) % n₁) 0) ∩
      segment ℝ (P₁.getD ((k_prev + 1) % n₁) 0) (P₁.getD ((k_prev + 2) % n₁) 0) ⊆
      {P₁.getD ((k_prev + 1) % n₁) 0} at h
    rwa [hk_prev_mod1, hk_prev_mod2, hP₁_m, hP₁_m1] at h
  have hDA_sub : segment ℝ D A ⊆ plEdgeUnion P₁ := by
    have h := edge_sub_union P₁ k_prev hk_prev_lt
    change segment ℝ D (P₁.getD ((k_prev + 1) % n₁) 0) ⊆ plEdgeUnion P₁ at h
    rwa [hk_prev_mod1, hP₁_m] at h
  have hDA_tri : segment ℝ D A ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ segment ℝ A C := by
    rw [← hInt_P₁]
    exact Set.inter_subset_inter_left _ hDA_sub
  obtain ⟨δ_A, hδ_A_pos, hClearA⟩ :=
    incident_corner_tri_clearance D A B C hDA hA_not_BC hDAC hDA_tri

  
  let W : R3 := P₁.getD ((m + 2) % n₁) 0
  have hWC : W ≠ C := by
    have h := hNe₁ (m + 1) hm1_lt
    have hadd : m + 1 + 1 = m + 2 := by omega
    change P₁.getD (m + 1) 0 ≠ P₁.getD ((m + 1 + 1) % n₁) 0 at h
    rw [hadd, hP₁_m1] at h
    exact h.symm
  have hWCA : segment ℝ W C ∩ segment ℝ C A ⊆ {C} := by
    have h := hAdj₁ m hm_lt
    change segment ℝ (P₁.getD m 0) (P₁.getD ((m + 1) % n₁) 0) ∩
      segment ℝ (P₁.getD ((m + 1) % n₁) 0) W ⊆ {P₁.getD ((m + 1) % n₁) 0} at h
    rw [hm1_mod, hP₁_m, hP₁_m1] at h
    rwa [Set.inter_comm, segment_symm ℝ C W, segment_symm ℝ A C] at h
  have hWC_sub : segment ℝ W C ⊆ plEdgeUnion P₁ := by
    have h := edge_sub_union P₁ (m + 1) hm1_lt
    have hadd : m + 1 + 1 = m + 2 := by omega
    change segment ℝ (P₁.getD (m + 1) 0) (P₁.getD ((m + 1 + 1) % n₁) 0) ⊆ plEdgeUnion P₁ at h
    rw [hadd, hP₁_m1, segment_symm ℝ C W] at h
    exact h
  have hSetCBA : ({C, B, A} : Set R3) = {A, B, C} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hWC_tri : segment ℝ W C ∩ convexHull ℝ ({C, B, A} : Set R3) ⊆ segment ℝ C A := by
    rw [hSetCBA, segment_symm ℝ C A, ← hInt_P₁]
    exact Set.inter_subset_inter_left _ hWC_sub
  obtain ⟨δ_C, hδ_C_pos, hClearC⟩ :=
    incident_corner_tri_clearance W C B A hWC hC_not_BA hWCA hWC_tri

  
  have hIntraEx : ∀ k : Fin n₁,
      (k.val ≠ k_prev ∧ k.val ≠ m ∧ k.val ≠ m + 1) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (U' V' A' B' C' : R3),
          ‖U' - P₁.getD k.val 0‖ < δ →
          ‖V' - P₁.getD ((k.val + 1) % n₁) 0‖ < δ →
          ‖A' - A‖ < δ → ‖B' - B‖ < δ → ‖C' - C‖ < δ →
          Disjoint (segment ℝ U' V') (convexHull ℝ ({A', B', C'} : Set R3)) := by
    intro k ⟨hk_prev, hk_m, hk_m1⟩
    have hdisj_AC : Disjoint
        (segment ℝ (P₁.getD k.val 0) (P₁.getD ((k.val + 1) % n₁) 0))
        (segment ℝ A C) := by
      have h := hDisj₁ k.val m k.isLt hm_lt hk_m
        (hk_mod1_ne_m k.val k.isLt hk_prev)
        (by change (m + 1) % n₁ ≠ k.val; rw [hm1_mod]; exact Ne.symm hk_m1)
      change Disjoint
        (segment ℝ (P₁.getD k.val 0) (P₁.getD ((k.val + 1) % n₁) 0))
        (segment ℝ (P₁.getD m 0) (P₁.getD ((m + 1) % n₁) 0)) at h
      rwa [hm1_mod, hP₁_m, hP₁_m1] at h
    have hsub_u : segment ℝ (P₁.getD k.val 0) (P₁.getD ((k.val + 1) % n₁) 0) ⊆
        plEdgeUnion P₁ := edge_sub_union P₁ k.val k.isLt
    have hdisj_tri : Disjoint
        (segment ℝ (P₁.getD k.val 0) (P₁.getD ((k.val + 1) % n₁) 0))
        (convexHull ℝ ({A, B, C} : Set R3)) := by
      rw [Set.disjoint_left]
      intro z hz_seg hz_tri
      have hz_AC : z ∈ segment ℝ A C := by
        rw [← hInt_P₁]
        exact ⟨hsub_u hz_seg, hz_tri⟩
      exact Set.disjoint_left.mp hdisj_AC hz_seg hz_AC
    exact disjoint_seg_tri_clearance _ _ A B C hdisj_tri

  let δ_intra : Fin n₁ → ℝ := fun k =>
    if hk : k.val ≠ k_prev ∧ k.val ≠ m ∧ k.val ≠ m + 1 then
      Classical.choose (hIntraEx k hk)
    else 1
  have hδ_intra_pos : ∀ k : Fin n₁, 0 < δ_intra k := by
    intro k
    by_cases hk : k.val ≠ k_prev ∧ k.val ≠ m ∧ k.val ≠ m + 1
    · rw [show δ_intra k = Classical.choose (hIntraEx k hk) from dif_pos hk]
      exact (Classical.choose_spec (hIntraEx k hk)).1
    · rw [show δ_intra k = 1 from dif_neg hk]
      norm_num
  have hδ_intra_spec : ∀ (k : Fin n₁) (hk : k.val ≠ k_prev ∧ k.val ≠ m ∧ k.val ≠ m + 1)
      (U' V' A' B' C' : R3),
      ‖U' - P₁.getD k.val 0‖ < δ_intra k →
      ‖V' - P₁.getD ((k.val + 1) % n₁) 0‖ < δ_intra k →
      ‖A' - A‖ < δ_intra k → ‖B' - B‖ < δ_intra k → ‖C' - C‖ < δ_intra k →
      Disjoint (segment ℝ U' V') (convexHull ℝ ({A', B', C'} : Set R3)) := by
    intro k hk U' V' A' B' C' hU hV hA hB hC
    have hspec := (Classical.choose_spec (hIntraEx k hk)).2
    have heq : δ_intra k = Classical.choose (hIntraEx k hk) := dif_pos hk
    rw [heq] at hU hV hA hB hC
    exact hspec U' V' A' B' C' hU hV hA hB hC

  
  let Idx := Σ j : Fin F₁.length, Fin (F₁[j.val]'j.isLt).length
  have hInterEx : ∀ p : Idx, p.1 ≠ i →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (U' V' A' B' C' : R3),
          ‖U' - (F₁[p.1.val]'p.1.isLt).getD p.2.val 0‖ < δ →
          ‖V' - (F₁[p.1.val]'p.1.isLt).getD ((p.2.val + 1) % (F₁[p.1.val]'p.1.isLt).length) 0‖ < δ →
          ‖A' - A‖ < δ → ‖B' - B‖ < δ → ‖C' - C‖ < δ →
          Disjoint (segment ℝ U' V') (convexHull ℝ ({A', B', C'} : Set R3)) := by
    intro p hp_ne
    let Pj := F₁[p.1.val]'p.1.isLt
    have hsub_u : segment ℝ (Pj.getD p.2.val 0) (Pj.getD ((p.2.val + 1) % Pj.length) 0) ⊆
        plEdgeUnion Pj := edge_sub_union Pj p.2.val p.2.isLt
    have hdisj_tri : Disjoint
        (segment ℝ (Pj.getD p.2.val 0) (Pj.getD ((p.2.val + 1) % Pj.length) 0))
        (convexHull ℝ ({A, B, C} : Set R3)) :=
      (hDisj p.1 hp_ne).mono_left hsub_u
    exact disjoint_seg_tri_clearance _ _ A B C hdisj_tri

  let δ_inter : Idx → ℝ := fun p =>
    if hp : p.1 ≠ i then Classical.choose (hInterEx p hp) else 1
  have hδ_inter_pos : ∀ p : Idx, 0 < δ_inter p := by
    intro p
    by_cases hp : p.1 ≠ i
    · rw [show δ_inter p = Classical.choose (hInterEx p hp) from dif_pos hp]
      exact (Classical.choose_spec (hInterEx p hp)).1
    · rw [show δ_inter p = 1 from dif_neg hp]
      norm_num
  have hδ_inter_spec : ∀ (p : Idx) (hp : p.1 ≠ i) (U' V' A' B' C' : R3),
      ‖U' - (F₁[p.1.val]'p.1.isLt).getD p.2.val 0‖ < δ_inter p →
      ‖V' - (F₁[p.1.val]'p.1.isLt).getD ((p.2.val + 1) % (F₁[p.1.val]'p.1.isLt).length) 0‖ < δ_inter p →
      ‖A' - A‖ < δ_inter p → ‖B' - B‖ < δ_inter p → ‖C' - C‖ < δ_inter p →
      Disjoint (segment ℝ U' V') (convexHull ℝ ({A', B', C'} : Set R3)) := by
    intro p hp U' V' A' B' C' hU hV hA hB hC
    have hspec := (Classical.choose_spec (hInterEx p hp)).2
    have heq : δ_inter p = Classical.choose (hInterEx p hp) := dif_pos hp
    rw [heq] at hU hV hA hB hC
    exact hspec U' V' A' B' C' hU hV hA hB hC

  
  let S_all : Finset ℝ :=
    insert δ_A (insert δ_C
      ((Finset.univ.image δ_intra) ∪ (Finset.univ.image δ_inter)))
  have hS_ne : S_all.Nonempty := Finset.insert_nonempty _ _
  let δ₀ : ℝ := S_all.min' hS_ne
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · exact hδ_A_pos
    · rcases Finset.mem_insert.mp hr1 with rfl | hr2
      · exact hδ_C_pos
      · rcases Finset.mem_union.mp hr2 with hr_in | hr_out
        · rcases Finset.mem_image.mp hr_in with ⟨k, _, rfl⟩
          exact hδ_intra_pos k
        · rcases Finset.mem_image.mp hr_out with ⟨p, _, rfl⟩
          exact hδ_inter_pos p
  have hδ₀_le_A : δ₀ ≤ δ_A :=
    Finset.min'_le S_all _ (Finset.mem_insert_self _ _)
  have hδ₀_le_C : δ₀ ≤ δ_C :=
    Finset.min'_le S_all _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hδ₀_le_intra : ∀ k : Fin n₁, δ₀ ≤ δ_intra k := fun k =>
    Finset.min'_le S_all _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))))
  have hδ₀_le_inter : ∀ p : Idx, δ₀ ≤ δ_inter p := fun p =>
    Finset.min'_le S_all _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))

  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro F₁' i' L₁' L₂' A' B' C' hBall hi' hL₁'_len hP₁'_eq hB'
  set P₁' : List R3 := L₁' ++ [A', C'] ++ L₂'
  have hF_len : F₁'.length = F₁.length := hBall.1.1
  have hget_i' : F₁'.getD i.val [] = P₁' := by
    rw [← hi', getD_nil_eq F₁' i'.val i'.isLt, hP₁'_eq]
  have hget_i : F₁.getD i.val [] = P₁ := by
    rw [getD_nil_eq F₁ i.val i.isLt, hP₁_eq]
  have hP₁'_len : P₁'.length = n₁ := by
    have hcl := hBall.1.2 i.val
    rwa [hget_i', hget_i] at hcl
  have hDist_i : ∀ idx < n₁, ‖P₁'.getD idx 0 - P₁.getD idx 0‖ < δ₀ := by
    intro idx hidx
    have hd := hBall.2 i.val i.isLt idx (by rwa [hget_i])
    rwa [hget_i', hget_i] at hd
  obtain ⟨hP₁'_m_raw, hP₁'_m1_raw⟩ := splice2_get L₁' L₂' A' C'
  have hP₁'_m : P₁'.getD m 0 = A' := by
    rw [← hL₁'_len]
    exact hP₁'_m_raw
  have hP₁'_m1 : P₁'.getD (m + 1) 0 = C' := by
    rw [← hL₁'_len]
    exact hP₁'_m1_raw
  have hA' : ‖A' - A‖ < δ₀ := by
    have h := hDist_i m hm_lt
    rwa [hP₁'_m, hP₁_m] at h
  have hC' : ‖C' - C‖ < δ₀ := by
    have h := hDist_i (m + 1) hm1_lt
    rwa [hP₁'_m1, hP₁_m1] at h

  constructor
  · 
    rw [hP₁'_eq]
    apply Set.Subset.antisymm
    · rintro x ⟨hx_edge, hx_tri⟩
      obtain ⟨kv, hkv, hx_seg⟩ := (mem_edgeUnion_iff P₁' x).mp hx_edge
      rw [hP₁'_len] at hkv hx_seg
      by_cases hkm : kv = m
      · rwa [hkm, hm1_mod, hP₁'_m, hP₁'_m1] at hx_seg
      · by_cases hkprev : kv = k_prev
        · have hx_DA' : x ∈ segment ℝ (P₁'.getD k_prev 0) A' := by
            rwa [hkprev, hk_prev_mod1, hP₁'_m] at hx_seg
          have hD' : ‖P₁'.getD k_prev 0 - D‖ < δ_A :=
            lt_of_lt_of_le (hDist_i k_prev hk_prev_lt) hδ₀_le_A
          have hx_eqA' : x = A' :=
            hClearA (P₁'.getD k_prev 0) A' B' C' hD'
              (lt_of_lt_of_le hA' hδ₀_le_A)
              (lt_of_lt_of_le hB' hδ₀_le_A)
              (lt_of_lt_of_le hC' hδ₀_le_A)
              ⟨hx_DA', hx_tri⟩
          rw [hx_eqA']
          exact left_mem_segment ℝ A' C'
        · by_cases hkm1 : kv = m + 1
          · have hadd : m + 1 + 1 = m + 2 := by omega
            have hx_CW' : x ∈ segment ℝ C' (P₁'.getD ((m + 2) % n₁) 0) := by
              rwa [hkm1, hadd, hP₁'_m1] at hx_seg
            rw [segment_symm ℝ C' _] at hx_CW'
            have hW' : ‖P₁'.getD ((m + 2) % n₁) 0 - W‖ < δ_C :=
              lt_of_lt_of_le (hDist_i ((m + 2) % n₁) hm2_lt) hδ₀_le_C
            have hSetCBA' : ({A', B', C'} : Set R3) = {C', B', A'} := by
              ext z
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              tauto
            rw [hSetCBA'] at hx_tri
            have hx_eqC' : x = C' :=
              hClearC (P₁'.getD ((m + 2) % n₁) 0) C' B' A' hW'
                (lt_of_lt_of_le hC' hδ₀_le_C)
                (lt_of_lt_of_le hB' hδ₀_le_C)
                (lt_of_lt_of_le hA' hδ₀_le_C)
                ⟨hx_CW', hx_tri⟩
            rw [hx_eqC']
            exact right_mem_segment ℝ A' C'
          · let k : Fin n₁ := ⟨kv, hkv⟩
            have hk_non : k.val ≠ k_prev ∧ k.val ≠ m ∧ k.val ≠ m + 1 :=
              ⟨hkprev, hkm, hkm1⟩
            have hk1_lt : (k.val + 1) % n₁ < n₁ := Nat.mod_lt _ (by omega)
            have hdisj' := hδ_intra_spec k hk_non
              (P₁'.getD kv 0) (P₁'.getD ((kv + 1) % n₁) 0) A' B' C'
              (lt_of_lt_of_le (hDist_i kv hkv) (hδ₀_le_intra k))
              (lt_of_lt_of_le (hDist_i ((kv + 1) % n₁) hk1_lt) (hδ₀_le_intra k))
              (lt_of_lt_of_le hA' (hδ₀_le_intra k))
              (lt_of_lt_of_le hB' (hδ₀_le_intra k))
              (lt_of_lt_of_le hC' (hδ₀_le_intra k))
            exact (Set.disjoint_left.mp hdisj' hx_seg hx_tri).elim
    · intro x hx
      refine ⟨?_, ?_⟩
      · have hsub := edge_sub_union P₁' m (hP₁'_len.symm ▸ hm_lt)
        rw [hP₁'_len, hm1_mod, hP₁'_m, hP₁'_m1] at hsub
        exact hsub hx
      · rw [← convexHull_pair] at hx
        exact convexHull_mono
          (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto) hx
  · 
    intro j' hj'_ne
    let j : Fin F₁.length := ⟨j'.val, hF_len ▸ j'.isLt⟩
    have hj_ne : j ≠ i := by
      intro heq
      apply hj'_ne
      apply Fin.ext
      have hv : j.val = i.val := congrArg Fin.val heq
      exact hv.trans hi'.symm
    set Pj' : List R3 := F₁'[j'.val]'j'.isLt
    set Pj : List R3 := F₁[j.val]'j.isLt
    have hget_j' : F₁'.getD j.val [] = Pj' := getD_nil_eq F₁' j'.val j'.isLt
    have hget_j : F₁.getD j.val [] = Pj := getD_nil_eq F₁ j.val j.isLt
    have hPj'_len : Pj'.length = Pj.length := by
      have hcl := hBall.1.2 j.val
      rwa [hget_j', hget_j] at hcl
    have hDist_j : ∀ idx < Pj.length, ‖Pj'.getD idx 0 - Pj.getD idx 0‖ < δ₀ := by
      intro idx hidx
      have hd := hBall.2 j.val j.isLt idx (by rwa [hget_j])
      rwa [hget_j', hget_j] at hd
    rw [Set.disjoint_left]
    intro x hx_edge hx_tri
    obtain ⟨kv, hkv, hx_seg⟩ := (mem_edgeUnion_iff Pj' x).mp hx_edge
    rw [hPj'_len] at hkv hx_seg
    let k : Fin Pj.length := ⟨kv, hkv⟩
    let p : Idx := ⟨j, k⟩
    have hk1_lt : (kv + 1) % Pj.length < Pj.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt hkv)
    have hdisj' := hδ_inter_spec p hj_ne
      (Pj'.getD kv 0) (Pj'.getD ((kv + 1) % Pj.length) 0) A' B' C'
      (lt_of_lt_of_le (hDist_j kv hkv) (hδ₀_le_inter p))
      (lt_of_lt_of_le (hDist_j ((kv + 1) % Pj.length) hk1_lt) (hδ₀_le_inter p))
      (lt_of_lt_of_le hA' (hδ₀_le_inter p))
      (lt_of_lt_of_le hB' (hδ₀_le_inter p))
      (lt_of_lt_of_le hC' (hδ₀_le_inter p))
    exact Set.disjoint_left.mp hdisj' hx_seg hx_tri

