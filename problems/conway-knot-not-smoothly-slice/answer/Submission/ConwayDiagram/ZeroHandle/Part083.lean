import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part082

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tps_slit_comb_disk_and_bdry_walk : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
      (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (α β : List (Fin N_sd)),
      IsFC1TPTransverseTorusCut tris_ori N_sd tris_sd ι_sd α β →
      IsFC1TPSLinkAndSlotSpec tris_sd α β →
      IsFC1TPSSlitLinkDecomp tris_sd α β →
      let N_D := N_sd + (2 * α.length + 2 * β.length)
      IsCombDisk2 N_D (fc1tpsTrisD tris_sd α β) ∧
      IsBdryCycleWalk2 N_D (fc1tpsTrisD tris_sd α β) (fc1tpsCycD N_sd α.length β.length) :=
by
  intro N₁ tris_ori N_sd tris_sd ι_sd α β hCut hSlot hLink
  dsimp only
  rcases hCut with ⟨hOri, _, hChi_sd, _, _, _, _, hLa, hNodupA, hLb, hNodupB, _, _, hInterAB, _⟩
  rcases hSlot with ⟨_, hTrisDNodup, hSlitTriSpec, _⟩
  rcases hLink with ⟨hVertsIff, hIntLink, hBdryLink⟩
  let M : ℕ := 2 * α.length + 2 * β.length
  let N_D : ℕ := N_sd + M
  let tris_D : List (Finset (Fin N_D)) := fc1tpsTrisD tris_sd α β
  let cyc_D : List (Fin N_D) := fc1tpsCycD N_sd α.length β.length
  have hM_ge : 12 ≤ M := by dsimp [M]; omega
  have hM_pos : 0 < M := by omega

  
  have hModSucc : ∀ (d k : ℕ), k < d → (k + 1) % d = if k + 1 < d then k + 1 else 0 := by
    intro d k hk
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : k + 1 = d := by omega
      rw [heq, Nat.mod_self]
  have hModPred : ∀ (d k : ℕ), k < d → (k + d - 1) % d = if k = 0 then d - 1 else k - 1 := by
    intro d k hk
    split_ifs with h0
    · subst h0
      simp only [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have heq : k + d - 1 = (k - 1) + d := by omega
      rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hReflTransSymm : ∀ {γ : Type} {R : γ → γ → Prop} {x y : γ},
      Relation.ReflTransGen R x y → (∀ a b, R a b → R b a) →
      Relation.ReflTransGen R y x := by
    intro γ R x y hxy hSymm
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (hSymm _ _ hbc) ih

  
  have hD1 : tris_D ≠ [] := by
    dsimp [tris_D, fc1tpsTrisD]
    cases h : tris_sd with
    | nil => exact absurd h hOri.2.1
    | cons _ _ => simp
  have hD2 : tris_D.Nodup := hTrisDNodup
  have hD3 : ∀ f ∈ tris_D, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
    exact (hSlitTriSpec t ht).1

  
  let lkEdgesOf : Fin N_D → List (Finset (Fin N_D)) :=
    fun v => (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  let lkVertsOf : Fin N_D → Finset (Fin N_D) :=
    fun v => Finset.univ.filter (fun u => ∃ s ∈ lkEdgesOf v, u ∈ s)
  have hMultEq : ∀ (v u : Fin N_D), u ≠ v →
      ((lkEdgesOf v).filter (fun s => decide (u ∈ s))).length =
        (tris_D.filter (fun f => decide ({v, u} ⊆ f))).length := by
    intro v u huv
    have hAux : ∀ L : List (Finset (Fin N_D)),
        (((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length =
        (L.filter (fun f => decide ({v, u} ⊆ f))).length := by
      intro L
      induction L with
      | nil => rfl
      | cons f fs ih =>
        have hiff : (v ∈ f ∧ u ∈ f \ {v}) ↔ ({v, u} : Finset (Fin N_D)) ⊆ f := by
          rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
            Finset.singleton_subset_iff]
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, huv⟩⟩
        by_cases hv : v ∈ f
        · by_cases hu : u ∈ f \ {v}
          · have hsub : ({v, u} : Finset (Fin N_D)) ⊆ f := hiff.mp ⟨hv, hu⟩
            simp [hv, hu, hsub, ih]
          · have hnsub : ¬ (({v, u} : Finset (Fin N_D)) ⊆ f) := fun hs => hu (hiff.mpr hs).2
            simp [hv, hu, hnsub, ih]
        · have hnsub : ¬ (({v, u} : Finset (Fin N_D)) ⊆ f) := fun hs => hv (hiff.mpr hs).1
          simp [hv, hnsub, ih]
    exact hAux tris_D
  have hLkVertIff : ∀ (v u : Fin N_D), u ≠ v →
      (u ∈ lkVertsOf v ↔ ∃ f ∈ tris_D, ({v, u} : Finset (Fin N_D)) ⊆ f) := by
    intro v u huv
    simp only [lkVertsOf, lkEdgesOf, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨f, ⟨hf, hv⟩, rfl⟩, hu⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
      exact ⟨f, hf, Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu.1⟩⟩
    · rintro ⟨f, hf, hsub⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      exact ⟨f \ {v}, ⟨f, ⟨hf, hsub.1⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hsub.2, by simp [huv]⟩⟩

  
  have hCycleLink : ∀ (lk : List (Finset (Fin N_D))) (U : List (Fin N_D)),
      3 ≤ U.length → U.Nodup →
      lk.Perm ((List.finRange U.length).map (fun r =>
        ({U[r.val]'r.isLt,
          U[(r.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
            Finset (Fin N_D)))) →
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lk, u ∈ s)
      (∀ u : Fin N_D, u ∈ lkV ↔ u ∈ U) ∧
      IsSimpleGraphConn lkV lk ∧
      (∀ u ∈ lkV, (lk.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro lk U hU3 hUNodup hPerm lkV
    have hMemIff : ∀ u : Fin N_D, u ∈ lkV ↔ u ∈ U := by
      intro u
      simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hus⟩
        have hs' := hPerm.mem_iff.mp hs
        rcases List.mem_map.mp hs' with ⟨r, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hus
        rcases hus with rfl | rfl <;> exact List.getElem_mem _
      · intro hu
        rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
        let r : Fin U.length := ⟨i, hi⟩
        let s : Finset (Fin N_D) :=
          {U[r.val]'r.isLt, U[(r.val + 1) % U.length]'(Nat.mod_lt _ (by omega))}
        have hs_mem : s ∈ lk :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        exact ⟨s, hs_mem, Finset.mem_insert_self _ _⟩
    have hReach0 : ∀ k : ℕ, ∀ hk : k < U.length,
        Relation.ReflTransGen (fun a b => ∃ c ∈ lk, a ∈ c ∧ b ∈ c)
          (U[0]'(by omega)) (U[k]'hk) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk1
        let r : Fin U.length := ⟨k, by omega⟩
        have hmod : (r.val + 1) % U.length = k + 1 := Nat.mod_eq_of_lt hk1
        let c : Finset (Fin N_D) :=
          {U[r.val]'r.isLt, U[(r.val + 1) % U.length]'(Nat.mod_lt _ (by omega))}
        have hc_mem : c ∈ lk :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        have hUk : U[k]'(by omega) ∈ c := Finset.mem_insert_self _ _
        have hUk1 : U[k + 1]'hk1 ∈ c := by
          have heq : U[(r.val + 1) % U.length]'(Nat.mod_lt _ (by omega)) = U[k + 1]'hk1 := by
            simp only [hmod]
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (ih (by omega)).tail ⟨c, hc_mem, hUk, hUk1⟩
    have hConn : IsSimpleGraphConn lkV lk := by
      refine ⟨⟨U[0]'(by omega), (hMemIff _).mpr (List.getElem_mem _)⟩, ?_⟩
      intro u hu v hv
      rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp ((hMemIff v).mp hv) with ⟨j, hj, rfl⟩
      have h1 := hReflTransSymm (hReach0 i hi) (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩)
      exact h1.trans (hReach0 j hj)
    have hDeg2 : ∀ u ∈ lkV, (lk.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨i, hi, rfl⟩
      let g : Fin U.length → Finset (Fin N_D) := fun r =>
        {U[r.val]'r.isLt, U[(r.val + 1) % U.length]'(Nat.mod_lt _ (by omega))}
      rw [(hPerm.filter (fun s => decide (U[i]'hi ∈ s))).length_eq, List.filter_map, List.length_map]
      let L_f := (List.finRange U.length).filter ((fun s => decide (U[i]'hi ∈ s)) ∘ g)
      have hLfNodup : L_f.Nodup := (List.nodup_finRange U.length).filter _
      change L_f.length = 2
      rw [← List.toFinset_card_of_nodup hLfNodup]
      let r₀ : Fin U.length := ⟨i, hi⟩
      let r_prev : Fin U.length :=
        ⟨if i = 0 then U.length - 1 else i - 1, by split_ifs <;> omega⟩
      have hne_r : r₀ ≠ r_prev := by
        intro hEq
        have hv_eq := congrArg Fin.val hEq
        dsimp [r₀, r_prev] at hv_eq
        split_ifs at hv_eq <;> omega
      have hSetEq : L_f.toFinset = ({r₀, r_prev} : Finset (Fin U.length)) := by
        ext r
        simp only [L_f, g, Function.comp_apply, List.mem_toFinset, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          Finset.mem_singleton, hUNodup.getElem_inj_iff]
        rw [hModSucc U.length r.val r.isLt]
        dsimp [r₀, r_prev]
        rw [Fin.ext_iff, Fin.ext_iff]
        dsimp
        split_ifs <;> omega
      rw [hSetEq, Finset.card_pair hne_r]
    exact ⟨hMemIff, hConn, hDeg2⟩

  
  have hPathLink : ∀ (lk : List (Finset (Fin N_D))) (W : List (Fin N_D)),
      3 ≤ W.length → W.Nodup →
      lk.Perm ((List.finRange (W.length - 1)).map (fun s =>
        ({W[s.val]'(by have := s.isLt; omega),
          W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D)))) →
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lk, u ∈ s)
      (∀ u : Fin N_D, u ∈ lkV ↔ u ∈ W) ∧
      IsSimpleGraphConn lkV lk ∧
      (∀ r : ℕ, ∀ hr : r < W.length,
        (lk.filter (fun s => decide (W[r]'hr ∈ s))).length =
          if r = 0 ∨ r = W.length - 1 then 1 else 2) ∧
      (lkV.filter (fun u => (lk.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      (∀ u ∈ lkV,
        (lk.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lk.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro lk W hW3 hWNodup hPerm lkV
    let p : ℕ := W.length - 1
    have hp2 : 2 ≤ p := by dsimp [p]; omega
    have hMemIff : ∀ u : Fin N_D, u ∈ lkV ↔ u ∈ W := by
      intro u
      simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, huc⟩
        have hc' := hPerm.mem_iff.mp hc
        rcases List.mem_map.mp hc' with ⟨s, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at huc
        rcases huc with rfl | rfl <;> exact List.getElem_mem _
      · intro hu
        rcases List.mem_iff_getElem.mp hu with ⟨r, hr, rfl⟩
        by_cases hrp : r < p
        · let s : Fin p := ⟨r, hrp⟩
          let c : Finset (Fin N_D) := {W[s.val]'(by omega), W[s.val + 1]'(by omega)}
          have hc_mem : c ∈ lk :=
            hPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
          exact ⟨c, hc_mem, Finset.mem_insert_self _ _⟩
        · have hr_eq : r = p := by omega
          let s : Fin p := ⟨p - 1, by omega⟩
          let c : Finset (Fin N_D) := {W[s.val]'(by omega), W[s.val + 1]'(by omega)}
          have hc_mem : c ∈ lk :=
            hPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
          have hWr_in : W[r]'hr ∈ c := by
            have heq : W[s.val + 1]'(by omega) = W[r]'hr := by
              congr 1; dsimp [s]; omega
            rw [← heq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact ⟨c, hc_mem, hWr_in⟩
    have hReach0 : ∀ k : ℕ, ∀ hk : k < W.length,
        Relation.ReflTransGen (fun a b => ∃ c ∈ lk, a ∈ c ∧ b ∈ c)
          (W[0]'(by omega)) (W[k]'hk) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk1
        let s : Fin p := ⟨k, by dsimp [p]; omega⟩
        let c : Finset (Fin N_D) := {W[s.val]'(by omega), W[s.val + 1]'(by omega)}
        have hc_mem : c ∈ lk :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
        exact (ih (by omega)).tail
          ⟨c, hc_mem, Finset.mem_insert_self _ _,
           Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hConn : IsSimpleGraphConn lkV lk := by
      refine ⟨⟨W[0]'(by omega), (hMemIff _).mpr (List.getElem_mem _)⟩, ?_⟩
      intro u hu v hv
      rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp ((hMemIff v).mp hv) with ⟨j, hj, rfl⟩
      have h1 := hReflTransSymm (hReach0 i hi) (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩)
      exact h1.trans (hReach0 j hj)
    have hDegFormula : ∀ r : ℕ, ∀ hr : r < W.length,
        (lk.filter (fun s => decide (W[r]'hr ∈ s))).length =
          if r = 0 ∨ r = W.length - 1 then 1 else 2 := by
      intro r hr
      let g : Fin p → Finset (Fin N_D) := fun s =>
        {W[s.val]'(by have := s.isLt; omega), W[s.val + 1]'(by have := s.isLt; omega)}
      rw [(hPerm.filter (fun c => decide (W[r]'hr ∈ c))).length_eq, List.filter_map, List.length_map]
      let L_f := (List.finRange p).filter ((fun c => decide (W[r]'hr ∈ c)) ∘ g)
      have hLfNodup : L_f.Nodup := (List.nodup_finRange p).filter _
      change L_f.length = if r = 0 ∨ r = W.length - 1 then 1 else 2
      rw [← List.toFinset_card_of_nodup hLfNodup]
      have hMemLf : ∀ s : Fin p, s ∈ L_f.toFinset ↔ (r = s.val ∨ r = s.val + 1) := by
        intro s
        simp only [L_f, g, Function.comp_apply, List.mem_toFinset, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          Finset.mem_singleton, hWNodup.getElem_inj_iff]
      by_cases hr0 : r = 0
      · simp only [hr0, true_or, ↓reduceIte]
        have hSetEq : L_f.toFinset = ({⟨0, by omega⟩} : Finset (Fin p)) := by
          ext s; rw [hMemLf, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
        rw [hSetEq, Finset.card_singleton]
      · by_cases hrL : r = W.length - 1
        · simp only [hrL, or_true, ↓reduceIte]
          have hSetEq : L_f.toFinset = ({⟨p - 1, by omega⟩} : Finset (Fin p)) := by
            ext s; rw [hMemLf, Finset.mem_singleton, Fin.ext_iff]; dsimp [p] at *; omega
          rw [hSetEq, Finset.card_singleton]
        · simp only [hr0, hrL, or_self, ↓reduceIte]
          let s₁ : Fin p := ⟨r, by dsimp [p]; omega⟩
          let s₂ : Fin p := ⟨r - 1, by dsimp [p]; omega⟩
          have hne_s : s₁ ≠ s₂ := by
            intro hEq; have := congrArg Fin.val hEq; dsimp [s₁, s₂] at this; omega
          have hSetEq : L_f.toFinset = ({s₁, s₂} : Finset (Fin p)) := by
            ext s
            rw [hMemLf, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
            dsimp [s₁, s₂]; omega
          rw [hSetEq, Finset.card_pair hne_s]
    have hDeg12 : ∀ u ∈ lkV,
        (lk.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lk.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨r, hr, rfl⟩
      rw [hDegFormula r hr]
      split_ifs <;> simp
    have hCardDeg1 :
        (lkV.filter (fun u => (lk.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
      let e₀ : Fin N_D := W[0]'(by omega)
      let eL : Fin N_D := W[W.length - 1]'(by omega)
      have he_ne : e₀ ≠ eL := by
        dsimp [e₀, eL]
        rw [hWNodup.getElem_inj_iff]
        omega
      have hFilterEq :
          lkV.filter (fun u => (lk.filter (fun s => decide (u ∈ s))).length = 1) =
            ({e₀, eL} : Finset (Fin N_D)) := by
        ext u
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, h1⟩
          rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨r, hr, rfl⟩
          rw [hDegFormula r hr] at h1
          by_cases hEnd : r = 0 ∨ r = W.length - 1
          · rcases hEnd with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp only [hEnd, ↓reduceIte] at h1; omega
        · rintro (rfl | rfl)
          · exact ⟨(hMemIff e₀).mpr (List.getElem_mem _), by
              simpa [e₀] using hDegFormula 0 (by omega)⟩
          · exact ⟨(hMemIff eL).mpr (List.getElem_mem _), by
              have h := hDegFormula (W.length - 1) (by omega)
              simpa [eL] using h⟩
      rw [hFilterEq, Finset.card_pair he_ne]
    exact ⟨hMemIff, hConn, hDegFormula, hCardDeg1, hDeg12⟩

  
  let bdryEdgeAt : Fin M → Finset (Fin N_D) := fun k =>
    {Fin.natAdd N_sd k, Fin.natAdd N_sd ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩}
  have hBdryEdgeMem : ∀ k : Fin M, bdryEdgeAt k ∈ surf2BdryEdges N_D tris_D := by
    intro k
    let b_k : Fin N_D := Fin.natAdd N_sd k
    let k1 : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    let b_k1 : Fin N_D := Fin.natAdd N_sd k1
    have hbk_ne : b_k1 ≠ b_k := by
      intro hEq
      have hk_eq : k1 = k := (Fin.natAdd_inj N_sd).mp hEq
      have hv_eq : (k.val + 1) % M = k.val := congrArg Fin.val hk_eq
      rw [hModSucc M k.val k.isLt] at hv_eq
      split_ifs at hv_eq <;> omega
    obtain ⟨W, hW3, hWNodup, hW0, _, _, hWPerm⟩ := hBdryLink k
    obtain ⟨hMemW, _, hDegF, _, _⟩ := hPathLink (lkEdgesOf b_k) W hW3 hWNodup hWPerm
    have hW0_eq : W[0]'(by omega) = b_k1 := hW0 (by omega)
    have hMult1 : (tris_D.filter (fun f => decide ({b_k, b_k1} ⊆ f))).length = 1 := by
      rw [← hMultEq b_k b_k1 hbk_ne, ← hW0_eq, hDegF 0 (by omega)]
      simp
    have hPos : 0 < (tris_D.filter (fun f => decide ({b_k, b_k1} ⊆ f))).length := by omega
    rcases List.length_pos_iff_exists_mem.mp hPos with ⟨f, hf_filt⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hsub_dec⟩
    have hsub : ({b_k, b_k1} : Finset (Fin N_D)) ⊆ f := of_decide_eq_true hsub_dec
    have hcard2 : ({b_k, b_k1} : Finset (Fin N_D)).card = 2 := Finset.card_pair hbk_ne.symm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2, f, hf_mem, hsub⟩, hMult1⟩

  have hEdgeMultAndBdry : ∀ e ∈ surf2Edges N_D tris_D,
      ((tris_D.filter (fun f => decide (e ⊆ f))).length = 1 ∨
       (tris_D.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      ((tris_D.filter (fun f => decide (e ⊆ f))).length = 1 →
        ∃ k : Fin M, e = bdryEdgeAt k) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, hcard2, f₀, hf₀, he_sub⟩
    rcases Finset.card_eq_two.mp hcard2 with ⟨v, u, hvu, rfl⟩
    have hv_in : v ∈ surf2Verts N_D tris_D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, ?_⟩
      exact he_sub (Finset.mem_insert_self _ _)
    have hu_in : u ∈ surf2Verts N_D tris_D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, ?_⟩
      exact he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hu_lk : u ∈ lkVertsOf v := (hLkVertIff v u hvu.symm).mpr ⟨f₀, hf₀, he_sub⟩
    have hv_lk : v ∈ lkVertsOf u := by
      rw [Finset.pair_comm] at he_sub
      exact (hLkVertIff u v hvu).mpr ⟨f₀, hf₀, he_sub⟩
    rcases (hVertsIff v).mp hv_in with ⟨x, hxα, hxβ, rfl⟩ | ⟨m₁, rfl⟩
    · obtain ⟨U, hU3, hUNodup, hUPerm⟩ := hIntLink x hxα hxβ
      obtain ⟨_, _, hDeg2⟩ := hCycleLink (lkEdgesOf (Fin.castAdd M x)) U hU3 hUNodup hUPerm
      have hLen2 : (tris_D.filter (fun f => decide ({Fin.castAdd M x, u} ⊆ f))).length = 2 := by
        rw [← hMultEq (Fin.castAdd M x) u hvu.symm]
        exact hDeg2 u hu_lk
      exact ⟨Or.inr hLen2, fun h1 => by rw [hLen2] at h1; cases h1⟩
    · rcases (hVertsIff u).mp hu_in with ⟨y, hyα, hyβ, rfl⟩ | ⟨m₂, rfl⟩
      · obtain ⟨U, hU3, hUNodup, hUPerm⟩ := hIntLink y hyα hyβ
        obtain ⟨_, _, hDeg2⟩ := hCycleLink (lkEdgesOf (Fin.castAdd M y)) U hU3 hUNodup hUPerm
        have hLen2 :
            (tris_D.filter (fun f => decide ({Fin.natAdd N_sd m₁, Fin.castAdd M y} ⊆ f))).length = 2 := by
          have hPairEq :
              ({Fin.natAdd N_sd m₁, Fin.castAdd M y} : Finset (Fin N_D)) =
                {Fin.castAdd M y, Fin.natAdd N_sd m₁} := Finset.pair_comm _ _
          simp only [hPairEq]
          rw [← hMultEq (Fin.castAdd M y) (Fin.natAdd N_sd m₁) hvu]
          exact hDeg2 (Fin.natAdd N_sd m₁) hv_lk
        exact ⟨Or.inr hLen2, fun h1 => by rw [hLen2] at h1; cases h1⟩
      · obtain ⟨W, hW3, hWNodup, hW0, hWL, hWInt, hWPerm⟩ := hBdryLink m₁
        obtain ⟨hMemW, _, hDegF, _, _⟩ :=
          hPathLink (lkEdgesOf (Fin.natAdd N_sd m₁)) W hW3 hWNodup hWPerm
        rcases List.mem_iff_getElem.mp ((hMemW _).mp hu_lk) with ⟨r, hr, hWr⟩
        have hr_end : r = 0 ∨ r = W.length - 1 := by
          by_contra hmid
          have hr_gt0 : 0 < r := by omega
          have hr1_lt : r + 1 < W.length := by omega
          have hval_lt : (W[r]'hr).val < N_sd := hWInt r hr1_lt hr_gt0
          rw [hWr, Fin.val_natAdd] at hval_lt
          omega
        have hLen1 :
            (tris_D.filter (fun f =>
              decide ({Fin.natAdd N_sd m₁, Fin.natAdd N_sd m₂} ⊆ f))).length = 1 := by
          rw [← hMultEq (Fin.natAdd N_sd m₁) (Fin.natAdd N_sd m₂) hvu.symm, ← hWr,
            hDegF r hr]
          simp only [hr_end, ↓reduceIte]
        refine ⟨Or.inl hLen1, fun _ => ?_⟩
        rcases hr_end with rfl | rfl
        · have hu_eq : Fin.natAdd N_sd m₂ =
              Fin.natAdd N_sd ⟨(m₁.val + 1) % M, Nat.mod_lt _ hM_pos⟩ := by
            rw [← hWr, hW0 (by omega)]
          exact ⟨m₁, by simp [bdryEdgeAt, hu_eq]⟩
        · have hu_eq : Fin.natAdd N_sd m₂ =
              Fin.natAdd N_sd ⟨(m₁.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩ := by
            rw [← hWr, hWL (by omega)]
          have hm₂_val : m₂.val = (m₁.val + M - 1) % M :=
            congrArg Fin.val ((Fin.natAdd_inj N_sd).mp hu_eq)
          have hm₂_succ : (m₂.val + 1) % M = m₁.val := by
            rw [hm₂_val, hModPred M m₁.val m₁.isLt, hModSucc M _ (by split_ifs <;> omega)]
            split_ifs <;> omega
          have hv_eq : Fin.natAdd N_sd ⟨(m₂.val + 1) % M, Nat.mod_lt _ hM_pos⟩ =
              Fin.natAdd N_sd m₁ := by
            congr 1; exact Fin.ext hm₂_succ
          exact ⟨m₂, by simp only [bdryEdgeAt, hv_eq, Finset.pair_comm]⟩

  have hD4 : ∀ e ∈ surf2Edges N_D tris_D,
      (tris_D.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris_D.filter (fun f => decide (e ⊆ f))).length = 2 :=
    fun e he => (hEdgeMultAndBdry e he).1

  have hBdryEdgesIff : ∀ e : Finset (Fin N_D),
      e ∈ surf2BdryEdges N_D tris_D ↔ ∃ k : Fin M, e = bdryEdgeAt k := by
    intro e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨he_edges, he_len1⟩
      exact (hEdgeMultAndBdry e he_edges).2 he_len1
    · rintro ⟨k, rfl⟩
      exact hBdryEdgeMem k

  have hBdryVertIff : ∀ w : Fin N_D,
      (∃ e ∈ surf2BdryEdges N_D tris_D, w ∈ e) ↔ ∃ m : Fin M, w = Fin.natAdd N_sd m := by
    intro w
    constructor
    · rintro ⟨e, he, hw⟩
      rcases (hBdryEdgesIff e).mp he with ⟨k, rfl⟩
      simp only [bdryEdgeAt, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨k, rfl⟩
      · exact ⟨⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨bdryEdgeAt m, hBdryEdgeMem m, Finset.mem_insert_self _ _⟩

  
  have hD5 : ∀ v ∈ surf2Verts N_D tris_D,
      let lkEdges := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges N_D tris_D, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N_D tris_D, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hv
    rcases (hVertsIff v).mp hv with ⟨u, huα, huβ, rfl⟩ | ⟨m, rfl⟩
    · have hNotBdry : ¬ ∃ e ∈ surf2BdryEdges N_D tris_D, Fin.castAdd M u ∈ e := by
        rw [hBdryVertIff]
        rintro ⟨m, hEq⟩
        have hval := congrArg Fin.val hEq
        rw [Fin.val_castAdd, Fin.val_natAdd] at hval
        have := u.isLt
        omega
      obtain ⟨U, hU3, hUNodup, hUPerm⟩ := hIntLink u huα huβ
      obtain ⟨_, hConn, hDeg2⟩ := hCycleLink (lkEdgesOf (Fin.castAdd M u)) U hU3 hUNodup hUPerm
      exact ⟨hConn, fun hB => absurd hB hNotBdry, fun _ => hDeg2⟩
    · have hIsBdry : ∃ e ∈ surf2BdryEdges N_D tris_D, Fin.natAdd N_sd m ∈ e :=
        (hBdryVertIff _).mpr ⟨m, rfl⟩
      obtain ⟨W, hW3, hWNodup, _, _, _, hWPerm⟩ := hBdryLink m
      obtain ⟨_, hConn, _, hCard1, hDeg12⟩ :=
        hPathLink (lkEdgesOf (Fin.natAdd N_sd m)) W hW3 hWNodup hWPerm
      exact ⟨hConn, fun _ => ⟨hCard1, hDeg12⟩, fun hNB => absurd hIsBdry hNB⟩

  
  have hD7 : (surf2BdryEdges N_D tris_D).Nonempty :=
    ⟨bdryEdgeAt ⟨0, hM_pos⟩, hBdryEdgeMem ⟨0, hM_pos⟩⟩

  have hBdryReach0 : ∀ r : ℕ, ∀ hr : r < M,
      Relation.ReflTransGen
        (fun a b => ∃ e ∈ surf2BdryEdges N_D tris_D, a ∈ e ∧ b ∈ e)
        (Fin.natAdd N_sd ⟨0, hM_pos⟩) (Fin.natAdd N_sd ⟨r, hr⟩) := by
    intro r
    induction r with
    | zero => intro _; exact .refl
    | succ r ih =>
      intro hr1
      let k : Fin M := ⟨r, by omega⟩
      have hmod : (k.val + 1) % M = r + 1 := Nat.mod_eq_of_lt hr1
      have he_mem : bdryEdgeAt k ∈ surf2BdryEdges N_D tris_D := hBdryEdgeMem k
      have ha : Fin.natAdd N_sd k ∈ bdryEdgeAt k := Finset.mem_insert_self _ _
      have hb : Fin.natAdd N_sd ⟨r + 1, hr1⟩ ∈ bdryEdgeAt k := by
        have heq : (⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨r + 1, hr1⟩ :=
          Fin.ext hmod
        dsimp only [bdryEdgeAt]
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (ih (by omega)).tail ⟨bdryEdgeAt k, he_mem, ha, hb⟩

  have hD8 : ∀ u : Fin N_D, (∃ e ∈ surf2BdryEdges N_D tris_D, u ∈ e) →
      ∀ v : Fin N_D, (∃ e ∈ surf2BdryEdges N_D tris_D, v ∈ e) →
        Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N_D tris_D, a ∈ e ∧ b ∈ e) u v := by
    intro u hu v hv
    rcases (hBdryVertIff u).mp hu with ⟨m₁, rfl⟩
    rcases (hBdryVertIff v).mp hv with ⟨m₂, rfl⟩
    have h1 := hReflTransSymm (hBdryReach0 m₁.val m₁.isLt)
      (fun a b ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩)
    exact h1.trans (hBdryReach0 m₂.val m₂.isLt)

  
  have hCycLen : cyc_D.length = M := by
    simp [cyc_D, fc1tpsCycD, M]
  have hWalk : IsBdryCycleWalk2 N_D tris_D cyc_D := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · dsimp [cyc_D, fc1tpsCycD]
      exact (List.nodup_finRange M).map (fun a b h => (Fin.natAdd_inj N_sd).mp h)
    · intro v
      rw [hBdryVertIff]
      simp only [cyc_D, fc1tpsCycD, List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun ⟨m, hm⟩ => ⟨m, hm.symm⟩, fun ⟨m, hm⟩ => ⟨m, hm.symm⟩⟩
    · intro k
      have hkM : k.val < M := hCycLen ▸ k.isLt
      have hget0 : cyc_D[k.val]'k.isLt = Fin.natAdd N_sd ⟨k.val, hkM⟩ := by
        simp [cyc_D, fc1tpsCycD]
      have hget1 : cyc_D[(k.val + 1) % cyc_D.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Fin.natAdd N_sd ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩ := by
        simp [cyc_D, fc1tpsCycD, M]
      rw [hget0, hget1]
      exact hBdryEdgeMem ⟨k.val, hkM⟩

  have hBdryCard : (surf2BdryEdges N_D tris_D).card = M := by
    have hSetEq : surf2BdryEdges N_D tris_D = (Finset.univ : Finset (Fin M)).image bdryEdgeAt := by
      ext e
      rw [hBdryEdgesIff, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
    have hInj : Function.Injective bdryEdgeAt := by
      intro k₁ k₂ hEq
      have hm1 : Fin.natAdd N_sd k₁ ∈ bdryEdgeAt k₂ := by
        rw [← hEq]; exact Finset.mem_insert_self _ _
      have hm2 : Fin.natAdd N_sd ⟨(k₁.val + 1) % M, Nat.mod_lt _ hM_pos⟩ ∈ bdryEdgeAt k₂ := by
        rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [bdryEdgeAt, Finset.mem_insert, Finset.mem_singleton, Fin.natAdd_inj] at hm1 hm2
      rcases hm1 with h1 | h1
      · exact h1
      · rcases hm2 with h2 | h2
        · exfalso
          have hv1 : k₁.val = (k₂.val + 1) % M := congrArg Fin.val h1
          have hv2 : (k₁.val + 1) % M = k₂.val := congrArg Fin.val h2
          rw [hModSucc M k₂.val k₂.isLt] at hv1
          rw [hModSucc M k₁.val k₁.isLt] at hv2
          split_ifs at hv1 hv2 <;> omega
        · have hv2 : (k₁.val + 1) % M = (k₂.val + 1) % M := congrArg Fin.val h2
          rw [hModSucc M k₁.val k₁.isLt, hModSucc M k₂.val k₂.isLt] at hv2
          apply Fin.ext
          have := k₁.isLt; have := k₂.isLt
          split_ifs at hv2 <;> omega
    rw [hSetEq, Finset.card_image_of_injective _ hInj, Finset.card_fin]

  
  let adj_D : Fin N_D → Fin N_D → Prop := fun a b => ∃ f ∈ tris_D, a ∈ f ∧ b ∈ f
  let b₀ : Fin N_D := Fin.natAdd N_sd ⟨0, hM_pos⟩
  have hb₀_mem : b₀ ∈ surf2Verts N_D tris_D :=
    (hVertsIff b₀).mpr (Or.inr ⟨⟨0, hM_pos⟩, rfl⟩)
  have hBdryToB0 : ∀ m : Fin M, Relation.ReflTransGen adj_D (Fin.natAdd N_sd m) b₀ := by
    have hImp : ∀ a b : Fin N_D,
        (∃ e ∈ surf2BdryEdges N_D tris_D, a ∈ e ∧ b ∈ e) → adj_D a b := by
      rintro a b ⟨e, he, ha, hb⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp he).1 with ⟨_, _, f, hf, hsub⟩
      exact ⟨f, hf, hsub ha, hsub hb⟩
    have hMono : ∀ {x y : Fin N_D},
        Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N_D tris_D, a ∈ e ∧ b ∈ e) x y →
        Relation.ReflTransGen adj_D x y := by
      intro x y h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (hImp _ _ hstep)
    intro m
    exact hMono (hReflTransSymm (hBdryReach0 m.val m.isLt)
      (fun a b ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩))

  have hOffCutLift : ∀ (x z : Fin N_sd), x ∉ α → x ∉ β →
      fc1tpsLiftCorner tris_sd α β x z = Fin.castAdd M x := by
    intro x z hxα hxβ
    have hne0 : ¬ (x = α[0]'(by omega)) := fun h => hxα (h ▸ List.getElem_mem _)
    unfold fc1tpsLiftCorner
    simp only [hLa, hLb, and_self, ↓reduceDIte, hne0, hxα, hxβ]
    rfl

  have hOffCutMemSlit : ∀ (x : Fin N_sd) (t : CombTri N_sd),
      x ∉ α → x ∉ β → x ∈ dTriFinset t →
      Fin.castAdd M x ∈ fc1tpsSlitTri tris_sd α β t := by
    intro x t hxα hxβ hxt
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hxt
    simp only [fc1tpsSlitTri, Finset.mem_insert, Finset.mem_singleton]
    rcases hxt with hx | hx | hx <;> subst hx
    · exact Or.inl (hOffCutLift _ t.2.1 hxα hxβ).symm
    · exact Or.inr (Or.inl (hOffCutLift _ t.2.2 hxα hxβ).symm)
    · exact Or.inr (Or.inr (hOffCutLift _ t.1 hxα hxβ).symm)

  have hIntToB0 : ∀ u : Fin N_sd,
      u ∈ α ∨ u ∈ β ∨ Relation.ReflTransGen adj_D (Fin.castAdd M u) b₀ := by
    intro u
    let v_star : Fin N_sd := α[0]'(by omega)
    have hPath := hOri.2.2.2.2.2.2.2 v_star u
    induction hPath with
    | refl => exact Or.inl (List.getElem_mem _)
    | @tail y x _ hyx ih =>
      by_cases hxα : x ∈ α
      · exact Or.inl hxα
      · by_cases hxβ : x ∈ β
        · exact Or.inr (Or.inl hxβ)
        · right; right
          have hTri : ∃ t ∈ tris_sd, y ∈ dTriFinset t ∧ x ∈ dTriFinset t := by
            rcases hyx with hdir | hrev
            · rcases List.mem_flatMap.mp hdir with ⟨t, ht, hmem⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact ⟨t, ht, by simp [dTriFinset], by simp [dTriFinset]⟩
            · rcases List.mem_flatMap.mp hrev with ⟨t, ht, hmem⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact ⟨t, ht, by simp [dTriFinset], by simp [dTriFinset]⟩
          rcases hTri with ⟨t, ht, hyt, hxt⟩
          let f : Finset (Fin N_D) := fc1tpsSlitTri tris_sd α β t
          have hf_mem : f ∈ tris_D := List.mem_map_of_mem ht
          have hx_f : Fin.castAdd M x ∈ f := hOffCutMemSlit x t hxα hxβ hxt
          have hy_img : y ∈ f.image (fc1tpsOrig α β) := by
            rw [(hSlitTriSpec t ht).2]; exact hyt
          rcases Finset.mem_image.mp hy_img with ⟨w_y, hwy_f, hwy_orig⟩
          have hadj_x_wy : adj_D (Fin.castAdd M x) w_y := ⟨f, hf_mem, hx_f, hwy_f⟩
          have hwy_vert : w_y ∈ surf2Verts N_D tris_D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, hwy_f⟩
          rcases (hVertsIff w_y).mp hwy_vert with ⟨u', hu'α, hu'β, rfl⟩ | ⟨m_y, rfl⟩
          · have hy_eq : u' = y := by
              simpa [fc1tpsOrig, Fin.addCases_left] using hwy_orig
            subst hy_eq
            rcases ih with hyα | hyβ | hConn_y
            · exact absurd hyα hu'α
            · exact absurd hyβ hu'β
            · exact .head hadj_x_wy hConn_y
          · exact .head hadj_x_wy (hBdryToB0 m_y)

  have hAllToB0 : ∀ w ∈ surf2Verts N_D tris_D, Relation.ReflTransGen adj_D w b₀ := by
    intro w hw
    rcases (hVertsIff w).mp hw with ⟨u, huα, huβ, rfl⟩ | ⟨m, rfl⟩
    · rcases hIntToB0 u with h1 | h2 | h3
      · exact absurd h1 huα
      · exact absurd h2 huβ
      · exact h3
    · exact hBdryToB0 m

  have hD6 : IsSimpleGraphConn (surf2Verts N_D tris_D) tris_D := by
    refine ⟨⟨b₀, hb₀_mem⟩, ?_⟩
    intro u hu v hv
    have h1 := hAllToB0 u hu
    have h2 := hReflTransSymm (hAllToB0 v hv) (fun a b ⟨f, hf, ha, hb⟩ => ⟨f, hf, hb, ha⟩)
    exact h1.trans h2

  
  
  let S_cut : Finset (Fin N_sd) := α.toFinset ∪ β.toFinset
  let S_off : Finset (Fin N_sd) := Finset.univ \ S_cut
  have hVertCard : (surf2Verts N_D tris_D).card = N_sd + α.length + β.length + 1 := by
    have hUnionEq : surf2Verts N_D tris_D =
        S_off.image (Fin.castAdd M) ∪ (Finset.univ : Finset (Fin M)).image (Fin.natAdd N_sd) := by
      ext w
      rw [hVertsIff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp only [S_off, S_cut, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        List.mem_toFinset, true_and, not_or]
      constructor
      · rintro (⟨u, huα, huβ, rfl⟩ | ⟨m, rfl⟩)
        · exact Or.inl ⟨u, ⟨huα, huβ⟩, rfl⟩
        · exact Or.inr ⟨m, rfl⟩
      · rintro (⟨u, ⟨huα, huβ⟩, rfl⟩ | ⟨m, rfl⟩)
        · exact Or.inl ⟨u, huα, huβ, rfl⟩
        · exact Or.inr ⟨m, rfl⟩
    have hDisj : Disjoint (S_off.image (Fin.castAdd M))
        ((Finset.univ : Finset (Fin M)).image (Fin.natAdd N_sd)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨m, _, hEq⟩
      have hval := congrArg Fin.val hEq
      rw [Fin.val_natAdd, Fin.val_castAdd] at hval
      have := u.isLt
      omega
    have hCardVD : (surf2Verts N_D tris_D).card = S_off.card + M := by
      rw [hUnionEq, Finset.card_union_of_disjoint hDisj,
        Finset.card_image_of_injective _ (fun a b h => Fin.castAdd_inj.mp h),
        Finset.card_image_of_injective _ (fun a b h => (Fin.natAdd_inj N_sd).mp h),
        Finset.card_fin]
    have hCardOffCut : S_off.card + S_cut.card = N_sd := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_cut)
      rwa [Finset.card_fin] at this
    have hInterEq : α.toFinset ∩ β.toFinset = ({α[0]'(by omega)} : Finset (Fin N_sd)) := by
      ext u
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      exact (hInterAB (by omega) (by omega)).2 u
    have hCardCut : S_cut.card + 1 = α.length + β.length := by
      have hIE := Finset.card_union_add_card_inter α.toFinset β.toFinset
      rw [hInterEq, Finset.card_singleton,
        List.toFinset_card_of_nodup hNodupA,
        List.toFinset_card_of_nodup hNodupB] at hIE
      exact hIE
    dsimp [M] at hCardVD
    omega

  
  have hTrisDLen : tris_D.length = tris_sd.length := by
    simp [tris_D, fc1tpsTrisD]
  have hIncidenceD : 3 * tris_sd.length + M = 2 * (surf2Edges N_D tris_D).card := by
    let F_set : Finset (Finset (Fin N_D)) := tris_D.toFinset
    let E_set : Finset (Finset (Fin N_D)) := surf2Edges N_D tris_D
    let B_set : Finset (Finset (Fin N_D)) := surf2BdryEdges N_D tris_D
    have hFCard : F_set.card = tris_sd.length := by
      rw [List.toFinset_card_of_nodup hTrisDNodup, hTrisDLen]
    have hMultCard : ∀ e : Finset (Fin N_D),
        (F_set.filter (fun f => e ⊆ f)).card =
          (tris_D.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hSubNodup : (tris_D.filter (fun f => decide (e ⊆ f))).Nodup := hTrisDNodup.filter _
      rw [← List.toFinset_card_of_nodup hSubNodup]
      congr 1
      ext f
      simp [F_set]
    let I : ℕ := ∑ e ∈ E_set, ∑ f ∈ F_set, if e ⊆ f then 1 else 0
    have hI_edges : I + M = 2 * E_set.card := by
      have hI_rw : I = ∑ e ∈ E_set, (tris_D.filter (fun f => decide (e ⊆ f))).length := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.card_filter, hMultCard]
      let p : Finset (Fin N_D) → Prop :=
        fun e => (tris_D.filter (fun f => decide (e ⊆ f))).length = 1
      have hSplitSum := (Finset.sum_filter_add_sum_filter_not E_set p
        (fun e => (tris_D.filter (fun f => decide (e ⊆ f))).length)).symm
      have hSplitCard := Finset.card_filter_add_card_filter_not (s := E_set) p
      have hFiltEq : E_set.filter p = B_set := rfl
      have hSum1 : (∑ e ∈ E_set.filter p, (tris_D.filter (fun f => decide (e ⊆ f))).length) =
          B_set.card := by
        rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const,
          smul_eq_mul, mul_one, hFiltEq]
      have hSum2 : (∑ e ∈ E_set.filter (fun e => ¬ p e),
          (tris_D.filter (fun f => decide (e ⊆ f))).length) =
          2 * (E_set.filter (fun e => ¬ p e)).card := by
        have hEach2 : ∀ e ∈ E_set.filter (fun e => ¬ p e),
            (tris_D.filter (fun f => decide (e ⊆ f))).length = 2 := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨he_E, hnp⟩
          rcases hD4 e he_E with h1 | h2
          · exact absurd h1 hnp
          · exact h2
        rw [Finset.sum_congr rfl hEach2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hI_rw, hSplitSum, hSum1, hSum2]
      rw [hFiltEq] at hSplitCard
      have hB : B_set.card = M := hBdryCard
      omega
    have hI_faces : I = 3 * tris_sd.length := by
      dsimp [I]
      rw [Finset.sum_comm]
      have hEach3 : ∀ f ∈ F_set, (∑ e ∈ E_set, if e ⊆ f then 1 else 0) = 3 := by
        intro f hf
        have hf_mem : f ∈ tris_D := List.mem_toFinset.mp hf
        rw [← Finset.card_filter]
        have hPowEq : E_set.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
          ext e
          simp only [E_set, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hc2, _⟩, hsub⟩ => ⟨hsub, hc2⟩,
                 fun ⟨hsub, hc2⟩ => ⟨⟨hc2, f, hf_mem, hsub⟩, hsub⟩⟩
        rw [hPowEq, Finset.card_powersetCard, hD3 f hf_mem]
        decide
      rw [Finset.sum_congr rfl hEach3, Finset.sum_const, smul_eq_mul, mul_comm, hFCard]
    dsimp only [E_set] at hI_edges
    rw [← hI_edges, hI_faces]

  
  have hUndirDouble : 2 * (combUndirEdges N_sd tris_sd).card = 3 * tris_sd.length := by
    have hDirLen : ∀ L : List (CombTri N_sd), (combDirEdges L).length = 3 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons t ts ih =>
        unfold combDirEdges at ih ⊢
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    let D_set : Finset (Fin N_sd × Fin N_sd) := (combDirEdges tris_sd).toFinset
    have hDCard : D_set.card = 3 * tris_sd.length := by
      rw [List.toFinset_card_of_nodup hOri.2.2.2.2.1, hDirLen]
    have hSplitD := Finset.card_filter_add_card_filter_not (s := D_set)
      (fun e : Fin N_sd × Fin N_sd => e.1 < e.2)
    have hPosEq : D_set.filter (fun e => e.1 < e.2) = combUndirEdges N_sd tris_sd := rfl
    have hNegEq : D_set.filter (fun e => ¬ (e.1 < e.2)) =
        (combUndirEdges N_sd tris_sd).image Prod.swap := by
      ext ⟨a, b⟩
      simp only [D_set, combUndirEdges, Finset.mem_filter, List.mem_toFinset, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨hab_mem, hnot_lt⟩
        have hne : a ≠ b := by
          rcases List.mem_flatMap.mp hab_mem with ⟨t, ht, hmem⟩
          have ht_ne := hOri.2.2.2.1 t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ht_ne.1
          · exact ht_ne.2.1
          · exact ht_ne.2.2
        have hba_lt : b < a := lt_of_le_of_ne (not_lt.mp hnot_lt) hne.symm
        have hba_mem : (b, a) ∈ combDirEdges tris_sd := hOri.2.2.2.2.2.1 (a, b) hab_mem
        exact ⟨b, a, ⟨hba_mem, hba_lt⟩, rfl, rfl⟩
      · rintro ⟨x, y, ⟨hxy_mem, hxy_lt⟩, rfl, rfl⟩
        exact ⟨hOri.2.2.2.2.2.1 (x, y) hxy_mem, not_lt_of_gt hxy_lt⟩
    rw [hPosEq, hNegEq, Finset.card_image_of_injective _ Prod.swap_injective, hDCard] at hSplitD
    omega

  have hD9 : ((surf2Verts N_D tris_D).card : ℤ) - ((surf2Edges N_D tris_D).card : ℤ) +
      (tris_D.length : ℤ) = 1 := by
    rw [hVertCard, hTrisDLen]
    dsimp [M] at hIncidenceD
    omega

  exact ⟨⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9⟩, hWalk⟩


theorem fc1tps_slit_gluing_map_and_half_bdry_inj : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
      (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (α β : List (Fin N_sd)),
      let L_a := α.length
      let L_b := β.length
      let N_D := N_sd + (2 * L_a + 2 * L_b)
      let tris_D : List (Finset (Fin N_D)) := fc1tpsTrisD tris_sd α β
      let cyc_D : List (Fin N_D) := fc1tpsCycD N_sd L_a L_b
      let π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) := ι_sd.comp (fc1tpsPushOrig α β)
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      IsFC1TPTransverseTorusCut tris_ori N_sd tris_sd ι_sd α β →
      IsFC1TPSLinkAndSlotSpec tris_sd α β →
      IsFC1TPSSlitLinkDecomp tris_sd α β →
      IsCombDisk2 N_D tris_D →
      IsBdryCycleWalk2 N_D tris_D cyc_D →
      π_gl '' (surf2Carrier N_D tris_D) = surf2Carrier N₁ (tris_ori.map dTriFinset) ∧
      (∀ v : Fin N₁, ∃ w : Fin N_D, w ∈ surf2Verts N_D tris_D ∧
        π_gl (Pi.single w 1 : Fin N_D → ℝ) = (Pi.single v 1 : Fin N₁ → ℝ)) ∧
      (∀ f ∈ tris_D, Set.InjOn π_gl (simplexCarrier N_D f) ∧
        ∃ σ ∈ tris_ori, ∀ w ∈ f,
          π_gl (Pi.single w 1 : Fin N_D → ℝ) ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
      Set.InjOn π_gl
        ((surf2Carrier N_D tris_D \ surf2BdryCarrier N_D tris_D) ∪
         fc1tpHalfBdrySet N_D cyc_D L_a L_b) ∧
      (∀ k : ℕ, k < L_a →
        ∀ (hk0 : k < cyc_D.length) (hk1 : k + 1 < cyc_D.length)
          (hn0 : 2 * L_a + L_b - k < cyc_D.length)
          (hn1 : 2 * L_a + L_b - k - 1 < cyc_D.length) (t : ℝ),
          π_gl ((1 - t) • (Pi.single (cyc_D[k]'hk0) 1 : Fin N_D → ℝ) +
                t • (Pi.single (cyc_D[k + 1]'hk1) 1 : Fin N_D → ℝ)) =
            π_gl ((1 - t) • (Pi.single (cyc_D[2 * L_a + L_b - k]'hn0) 1 : Fin N_D → ℝ) +
                  t • (Pi.single (cyc_D[2 * L_a + L_b - k - 1]'hn1) 1 : Fin N_D → ℝ))) ∧
      (∀ j : ℕ, j < L_b →
        ∀ (hj0 : L_a + j < cyc_D.length) (hj1 : L_a + j + 1 < cyc_D.length)
          (hw0 : (2 * L_a + 2 * L_b - j) % cyc_D.length < cyc_D.length)
          (hw1 : 2 * L_a + 2 * L_b - j - 1 < cyc_D.length) (t : ℝ),
          π_gl ((1 - t) • (Pi.single (cyc_D[L_a + j]'hj0) 1 : Fin N_D → ℝ) +
                t • (Pi.single (cyc_D[L_a + j + 1]'hj1) 1 : Fin N_D → ℝ)) =
            π_gl ((1 - t) • (Pi.single (cyc_D[(2 * L_a + 2 * L_b - j) % cyc_D.length]'hw0) 1 : Fin N_D → ℝ) +
                  t • (Pi.single (cyc_D[2 * L_a + 2 * L_b - j - 1]'hw1) 1 : Fin N_D → ℝ))) :=
by
  classical
  intro N₁ tris_ori N_sd tris_sd ι_sd α β
  intro L_a L_b N_D tris_D cyc_D π_gl
  intro _hOri₁ _hNodup₁ hCut hSlot hLink _hDisk hWalk
  rcases hCut with ⟨hOri_sd, hNodup_sd, _hEuler_sd, hInj_ι, hImg_ι, hVert_ι, hTri_ι,
    hLa3, hNodup_α, hLb3, hNodup_β, _hEdges_α, _hEdges_β, hInter_αβ, hOffCut_sd,
    _hChord_sd, _hStar_sd⟩
  rcases hSlot with ⟨hOrigLift, _hNodup_D, hSlitCardImg, hSlotConst, _⟩
  rcases hLink with ⟨hVertsD_iff, _hIntLink, hBdryLink⟩
  rcases hWalk with ⟨_hCyc3, _hCycNodup, _hCycMem, hCycEdges⟩

  let M : ℕ := 2 * L_a + 2 * L_b
  let P : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N_sd → ℝ) := fc1tpsPushOrig α β
  have hLa_pos : 0 < L_a := by omega
  have hLb_pos : 0 < L_b := by omega
  have hM_ge : 12 ≤ M := by dsimp [M]; omega
  have hM_pos : 0 < M := by omega
  obtain ⟨hBaseEq, hInterIff⟩ := hInter_αβ hLa_pos hLb_pos

  
  have hGetCongr : ∀ {T : Type} (l : List T) {i j : ℕ} (h : i = j)
      (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj := by
    rintro _ _ _ _ rfl _ _
    rfl

  have hCycLen : cyc_D.length = M := by
    simp [cyc_D, fc1tpsCycD, M]

  have hCycGet : ∀ (m : ℕ) (hm : m < cyc_D.length),
      cyc_D[m]'hm = Fin.natAdd N_sd ⟨m, by omega⟩ := by
    intro m hm
    ext
    simp [cyc_D, fc1tpsCycD]

  have hOrigCyc : ∀ (m : ℕ) (hm : m < cyc_D.length),
      fc1tpsOrig α β (cyc_D[m]'hm) = fc1tpsBdryOrig α β ⟨m, by omega⟩ := by
    intro m hm
    rw [hCycGet m hm]
    exact Fin.addCases_right ⟨m, by omega⟩

  have hPushSingle : ∀ w : Fin N_D,
      P (Pi.single w 1 : Fin N_D → ℝ) =
        (Pi.single (fc1tpsOrig α β w) 1 : Fin N_sd → ℝ) := by
    intro w
    change (∑ w' : Fin N_D,
      ((Pi.single w (1 : ℝ) : Fin N_D → ℝ) w') •
        (Pi.single (fc1tpsOrig α β w') (1 : ℝ) : Fin N_sd → ℝ)) = _
    rw [Finset.sum_eq_single w]
    · simp [Pi.single_eq_same]
    · intro w' _ hw'
      simp [Pi.single_eq_of_ne hw']
    · intro hw
      exact absurd (Finset.mem_univ w) hw

  have hGlSingle : ∀ w : Fin N_D,
      π_gl (Pi.single w 1 : Fin N_D → ℝ) =
        ι_sd (Pi.single (fc1tpsOrig α β w) 1 : Fin N_sd → ℝ) := by
    intro w
    change ι_sd (P (Pi.single w 1)) = _
    rw [hPushSingle]

  have hPushApply : ∀ (z : Fin N_D → ℝ) (u : Fin N_sd),
      P z u = ∑ w : Fin N_D, if u = fc1tpsOrig α β w then z w else 0 := by
    intro z u
    change (∑ w : Fin N_D, z w • Pi.single (fc1tpsOrig α β w) (1 : ℝ)) u = _
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]

  
  have hSimpCoord : ∀ (s : Finset (Fin N_D)),
      Set.InjOn (fc1tpsOrig α β) (s : Set (Fin N_D)) →
      ∀ z ∈ simplexCarrier N_D s, ∀ w ∈ s,
        P z (fc1tpsOrig α β w) = z w := by
    intro s hInj_s z hz w hw
    rcases hz with ⟨_, _, hz_out⟩
    rw [hPushApply, Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'
      by_cases hw'_in : w' ∈ s
      · have hne : fc1tpsOrig α β w ≠ fc1tpsOrig α β w' := fun hEq =>
          hw' (hInj_s hw'_in hw hEq.symm)
        exact if_neg hne
      · rw [hz_out w' hw'_in, ite_self]
    · intro h_abs
      exact absurd (Finset.mem_univ w) h_abs

  have hSimpOut : ∀ (s : Finset (Fin N_D)),
      ∀ z ∈ simplexCarrier N_D s,
      ∀ u ∉ s.image (fc1tpsOrig α β), P z u = 0 := by
    intro s z hz u hu_not
    rcases hz with ⟨_, _, hz_out⟩
    rw [hPushApply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hEq : u = fc1tpsOrig α β w
    · have hw_not : w ∉ s := fun hw_in =>
        hu_not (hEq ▸ Finset.mem_image_of_mem _ hw_in)
      rw [if_pos hEq, hz_out w hw_not]
    · exact if_neg hEq

  have hSimpMaps : ∀ (s : Finset (Fin N_D)),
      ∀ z ∈ simplexCarrier N_D s,
        P z ∈ simplexCarrier N_sd (s.image (fc1tpsOrig α β)) := by
    intro s z hz
    rcases hz with ⟨hz_nn, hz_sum, hz_out⟩
    refine ⟨?_, ?_, fun u hu => hSimpOut s z ⟨hz_nn, hz_sum, hz_out⟩ u hu⟩
    · intro u
      rw [hPushApply]
      refine Finset.sum_nonneg fun w _ => ?_
      split_ifs
      · exact hz_nn w
      · exact le_rfl
    · simp only [hPushApply]
      rw [Finset.sum_comm]
      have hInner : ∀ w : Fin N_D,
          (∑ u : Fin N_sd, if u = fc1tpsOrig α β w then z w else 0) = z w := by
        intro w
        rw [Finset.sum_eq_single (fc1tpsOrig α β w)]
        · simp
        · intro u _ hu; exact if_neg hu
        · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
      simp only [hInner]
      exact hz_sum

  have hSimpInj : ∀ (s : Finset (Fin N_D)),
      Set.InjOn (fc1tpsOrig α β) (s : Set (Fin N_D)) →
      Set.InjOn P (simplexCarrier N_D s) := by
    intro s hInj_s z₁ hz₁ z₂ hz₂ hEq
    funext w
    by_cases hw : w ∈ s
    · calc z₁ w = P z₁ (fc1tpsOrig α β w) := (hSimpCoord s hInj_s z₁ hz₁ w hw).symm
        _ = P z₂ (fc1tpsOrig α β w) := by rw [hEq]
        _ = z₂ w := hSimpCoord s hInj_s z₂ hz₂ w hw
    · rw [hz₁.2.2 w hw, hz₂.2.2 w hw]

  have hSimpSurj : ∀ (s : Finset (Fin N_D)),
      Set.InjOn (fc1tpsOrig α β) (s : Set (Fin N_D)) →
      ∀ y ∈ simplexCarrier N_sd (s.image (fc1tpsOrig α β)),
        ∃ z ∈ simplexCarrier N_D s, P z = y := by
    intro s hInj_s y hy
    rcases hy with ⟨hy_nn, hy_sum, hy_out⟩
    let z : Fin N_D → ℝ := fun w => if w ∈ s then y (fc1tpsOrig α β w) else 0
    have hz_mem : z ∈ simplexCarrier N_D s := by
      refine ⟨?_, ?_, ?_⟩
      · intro w; dsimp [z]; split_ifs; exact hy_nn _; exact le_rfl
      · have h1 : (∑ w : Fin N_D, z w) = ∑ w ∈ s, y (fc1tpsOrig α β w) := by
          rw [← Finset.sum_subset (Finset.subset_univ s) (fun w _ hw => if_neg hw)]
          exact Finset.sum_congr rfl fun w hw => if_pos hw
        have h2 : (∑ u ∈ s.image (fc1tpsOrig α β), y u) =
            ∑ w ∈ s, y (fc1tpsOrig α β w) :=
          Finset.sum_image hInj_s
        have h3 : (∑ u ∈ s.image (fc1tpsOrig α β), y u) = ∑ u : Fin N_sd, y u :=
          Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hy_out u hu)
        rw [h1, ← h2, h3, hy_sum]
      · intro w hw; exact if_neg hw
    refine ⟨z, hz_mem, ?_⟩
    funext u
    by_cases hu : u ∈ s.image (fc1tpsOrig α β)
    · rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rw [hSimpCoord s hInj_s z hz_mem w hw]
      exact if_pos hw
    · rw [hSimpOut s z hz_mem u hu, hy_out u hu]

  
  have hSlitInj : ∀ t ∈ tris_sd,
      Set.InjOn (fc1tpsOrig α β) (fc1tpsSlitTri tris_sd α β t : Set (Fin N_D)) := by
    intro t ht
    obtain ⟨hCard3, hImgEq⟩ := hSlitCardImg t ht
    rcases hOri_sd.2.2.2.1 t ht with ⟨h12, h23, h31⟩
    have ht1_not : t.1 ∉ ({t.2.1, t.2.2} : Finset (Fin N_sd)) := by
      simp [h12, h31.symm]
    have ht2_not : t.2.1 ∉ ({t.2.2} : Finset (Fin N_sd)) := by
      simp [h23]
    have hdCard : (dTriFinset t).card = 3 := by
      dsimp [dTriFinset]
      rw [Finset.card_insert_of_notMem ht1_not, Finset.card_insert_of_notMem ht2_not,
        Finset.card_singleton]
    refine Finset.injOn_of_card_image_eq ?_
    rw [hImgEq, hdCard, hCard3]

  have hPushCarrier :
      P '' (surf2Carrier N_D tris_D) = surf2Carrier N_sd (tris_sd.map dTriFinset) := by
    ext y
    constructor
    · rintro ⟨z, ⟨f, hf_D, hz_f⟩, rfl⟩
      rcases List.mem_map.mp hf_D with ⟨t, ht, rfl⟩
      have hPz := hSimpMaps (fc1tpsSlitTri tris_sd α β t) z hz_f
      rw [(hSlitCardImg t ht).2] at hPz
      exact ⟨dTriFinset t, List.mem_map_of_mem ht, hPz⟩
    · rintro ⟨g, hg_sd, hy_g⟩
      rcases List.mem_map.mp hg_sd with ⟨t, ht, rfl⟩
      have hy_img : y ∈ simplexCarrier N_sd
          ((fc1tpsSlitTri tris_sd α β t).image (fc1tpsOrig α β)) := by
        rwa [(hSlitCardImg t ht).2]
      obtain ⟨z, hz_f, rfl⟩ :=
        hSimpSurj (fc1tpsSlitTri tris_sd α β t) (hSlitInj t ht) y hy_img
      exact ⟨z, ⟨fc1tpsSlitTri tris_sd α β t, List.mem_map_of_mem ht, hz_f⟩, rfl⟩

  have hConj1 : π_gl '' (surf2Carrier N_D tris_D) =
      surf2Carrier N₁ (tris_ori.map dTriFinset) := by
    have hComp : (π_gl : (Fin N_D → ℝ) → (Fin N₁ → ℝ)) = ⇑ι_sd ∘ ⇑P := rfl
    rw [hComp, Set.image_comp, hPushCarrier, hImg_ι]

  have hConj2 : ∀ v : Fin N₁, ∃ w : Fin N_D, w ∈ surf2Verts N_D tris_D ∧
      π_gl (Pi.single w 1 : Fin N_D → ℝ) = (Pi.single v 1 : Fin N₁ → ℝ) := by
    intro v
    obtain ⟨u, hu_eq⟩ := hVert_ι v
    let w : Fin N_D := fc1tpsLiftCorner tris_sd α β u u
    have hw_verts : w ∈ surf2Verts N_D tris_D := by
      rw [hVertsD_iff]
      dsimp [w]
      unfold fc1tpsLiftCorner
      have hLen : 3 ≤ α.length ∧ 3 ≤ β.length := ⟨hLa3, hLb3⟩
      rw [dif_pos hLen]
      by_cases hv0 : u = α[0]'(by omega)
      · rw [dif_pos hv0]; exact Or.inr ⟨_, rfl⟩
      · rw [dif_neg hv0]
        by_cases hvα : u ∈ α
        · rw [dif_pos hvα]; exact Or.inr ⟨_, rfl⟩
        · rw [dif_neg hvα]
          by_cases hvβ : u ∈ β
          · rw [dif_pos hvβ]; exact Or.inr ⟨_, rfl⟩
          · rw [dif_neg hvβ]; exact Or.inl ⟨u, hvα, hvβ, rfl⟩
    refine ⟨w, hw_verts, ?_⟩
    rw [hGlSingle, hOrigLift u u, hu_eq]

  have hConj3 : ∀ f ∈ tris_D, Set.InjOn π_gl (simplexCarrier N_D f) ∧
      ∃ σ ∈ tris_ori, ∀ w ∈ f,
        π_gl (Pi.single w 1 : Fin N_D → ℝ) ∈ simplexCarrier N₁ (dTriFinset σ) := by
    intro f hf_D
    rcases List.mem_map.mp hf_D with ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · have hMaps_f : Set.MapsTo P (simplexCarrier N_D (fc1tpsSlitTri tris_sd α β t))
          (surf2Carrier N_sd (tris_sd.map dTriFinset)) := by
        intro z hz
        have hPz := hSimpMaps _ z hz
        rw [(hSlitCardImg t ht).2] at hPz
        exact ⟨dTriFinset t, List.mem_map_of_mem ht, hPz⟩
      exact hInj_ι.comp (hSimpInj _ (hSlitInj t ht)) hMaps_f
    · obtain ⟨σ, hσ_mem, hσ_sub, _⟩ := hTri_ι t ht
      refine ⟨σ, hσ_mem, fun w hw => ?_⟩
      rw [hGlSingle]
      apply hσ_sub
      rw [← (hSlitCardImg t ht).2]
      exact Finset.mem_image_of_mem _ hw

  
  let S_int : Set (Fin N_D → ℝ) := surf2Carrier N_D tris_D \ surf2BdryCarrier N_D tris_D
  let suppD : (Fin N_D → ℝ) → Finset (Fin N_D) :=
    fun z => Finset.univ.filter (fun w => 0 < z w)
  let suppSd : (Fin N_sd → ℝ) → Finset (Fin N_sd) :=
    fun y => Finset.univ.filter (fun u => 0 < y u)

  have hBdryOrigCut : ∀ m : Fin M,
      fc1tpsBdryOrig α β m ∈ α ∨ fc1tpsBdryOrig α β m ∈ β := by
    intro m
    unfold fc1tpsBdryOrig
    split_ifs <;> first | exact Or.inl (List.getElem_mem _) | exact Or.inr (List.getElem_mem _)

  have hSuppProps : ∀ t ∈ tris_sd, ∀ z ∈ simplexCarrier N_D (fc1tpsSlitTri tris_sd α β t),
      let f := fc1tpsSlitTri tris_sd α β t
      suppD z ⊆ f ∧
      z ∈ simplexCarrier N_D (suppD z) ∧
      1 ≤ (suppD z).card ∧ (suppD z).card ≤ 3 ∧
      suppSd (P z) = (suppD z).image (fc1tpsOrig α β) ∧
      (suppSd (P z)).card = (suppD z).card := by
    intro t ht z hz
    let f := fc1tpsSlitTri tris_sd α β t
    have hInj_f : Set.InjOn (fc1tpsOrig α β) (f : Set (Fin N_D)) := hSlitInj t ht
    have hSub : suppD z ⊆ f := by
      intro w hw
      have hpos : 0 < z w := (Finset.mem_filter.mp hw).2
      by_contra hw_not
      have hzero : z w = 0 := hz.2.2 w hw_not
      linarith
    have hz_supp : z ∈ simplexCarrier N_D (suppD z) := by
      refine ⟨hz.1, hz.2.1, fun w hw_not => ?_⟩
      have hle : ¬ 0 < z w := fun hp =>
        hw_not (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hp⟩)
      linarith [hz.1 w]
    have hCardLe : (suppD z).card ≤ 3 := by
      calc (suppD z).card ≤ f.card := Finset.card_le_card hSub
        _ = 3 := (hSlitCardImg t ht).1
    have hCardGe : 1 ≤ (suppD z).card := by
      by_contra hlt
      have hc0 : (suppD z).card = 0 := by omega
      have hEmpty : suppD z = ∅ := Finset.card_eq_zero.mp hc0
      have hAllZero : ∀ w : Fin N_D, z w = 0 := by
        intro w
        refine hz_supp.2.2 w ?_
        simp [hEmpty]
      have hSumZero : (∑ w : Fin N_D, z w) = 0 :=
        Finset.sum_eq_zero fun w _ => hAllZero w
      linarith [hz.2.1]
    have hImgSupp : suppSd (P z) = (suppD z).image (fc1tpsOrig α β) := by
      ext u
      simp only [suppSd, suppD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hpos
        have hu_in : u ∈ f.image (fc1tpsOrig α β) := by
          by_contra hu_not
          have h0 := hSimpOut f z hz u hu_not
          linarith
        rcases Finset.mem_image.mp hu_in with ⟨w, hw_f, rfl⟩
        rw [hSimpCoord f hInj_f z hz w hw_f] at hpos
        exact ⟨w, hpos, rfl⟩
      · rintro ⟨w, hzw_pos, rfl⟩
        have hw_f : w ∈ f := hSub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzw_pos⟩)
        rwa [hSimpCoord f hInj_f z hz w hw_f]
    have hCardImg : (suppSd (P z)).card = (suppD z).card := by
      rw [hImgSupp]
      exact Finset.card_image_of_injOn (hInj_f.mono (Finset.coe_subset.mpr hSub))
    exact ⟨hSub, hz_supp, hCardGe, hCardLe, hImgSupp, hCardImg⟩

  have hIntSupp : ∀ z ∈ S_int, ∃ u : Fin N_sd, u ∉ α ∧ u ∉ β ∧ 0 < P z u := by
    rintro z ⟨⟨f, hf_D, hz_f⟩, hz_not_bdry⟩
    rcases List.mem_map.mp hf_D with ⟨t, ht, rfl⟩
    let f := fc1tpsSlitTri tris_sd α β t
    obtain ⟨hSub, hz_supp, hCardGe, hCardLe, hImgSupp, _⟩ := hSuppProps t ht z hz_f
    have hExistsOff : ∃ w ∈ suppD z, ∃ u : Fin N_sd,
        u ∉ α ∧ u ∉ β ∧ w = Fin.castAdd M u := by
      by_contra hNoOff
      have hAllBdry : ∀ w ∈ suppD z, ∃ m : Fin M, w = Fin.natAdd N_sd m := by
        intro w hw
        have hw_verts : w ∈ surf2Verts N_D tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, f, hf_D, hSub hw⟩
        rcases (hVertsD_iff w).mp hw_verts with ⟨u, huα, huβ, hEq⟩ | hm
        · exfalso; exact hNoOff ⟨w, hw, u, huα, huβ, hEq⟩
        · exact hm
      have hNotBdryEdge : ∀ e ∈ surf2BdryEdges N_D tris_D, ¬ suppD z ⊆ e := by
        intro e he hSub_e
        refine hz_not_bdry ⟨e, he, hz_supp.1, hz_supp.2.1, fun w hw_not => ?_⟩
        exact hz_supp.2.2 w (fun hw_in => hw_not (hSub_e hw_in))
      have hCases : (suppD z).card = 1 ∨ (suppD z).card = 2 ∨ (suppD z).card = 3 := by omega
      rcases hCases with hc1 | hc2 | hc3
      · obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨m₀, rfl⟩ := hAllBdry w₀ (by simp [hw₀_eq])
        let k₀ : Fin cyc_D.length := ⟨m₀.val, by rw [hCycLen]; exact m₀.isLt⟩
        have he₀ := hCycEdges k₀
        refine hNotBdryEdge _ he₀ ?_
        rw [hw₀_eq, Finset.singleton_subset_iff]
        have hEq0 : cyc_D[k₀.val]'k₀.isLt = Fin.natAdd N_sd m₀ := by
          simpa using hCycGet m₀.val k₀.isLt
        rw [← hEq0]
        exact Finset.mem_insert_self _ _
      · obtain ⟨w₁, w₂, hw12, hw_eq⟩ := Finset.card_eq_two.mp hc2
        obtain ⟨m₁, rfl⟩ := hAllBdry w₁ (by simp [hw_eq])
        obtain ⟨m₂, rfl⟩ := hAllBdry w₂ (by simp [hw_eq])
        have hw₁_f : Fin.natAdd N_sd m₁ ∈ f := hSub (by simp [hw_eq])
        have hw₂_f : Fin.natAdd N_sd m₂ ∈ f := hSub (by simp [hw_eq])
        let b := Fin.natAdd N_sd m₁
        let lkEdges := (tris_D.filter (fun g => decide (b ∈ g))).map (fun g => g \ {b})
        obtain ⟨W, hW3, _hWNodup, hW0, hWL, hWInt, hWPerm⟩ := hBdryLink m₁
        have hf_lk : f \ {b} ∈ lkEdges := by
          refine List.mem_map.mpr ⟨f, ?_, rfl⟩
          exact List.mem_filter.mpr ⟨hf_D, decide_eq_true hw₁_f⟩
        have hf_map := hWPerm.mem_iff.mp hf_lk
        rcases List.mem_map.mp hf_map with ⟨s, _, hs_eq⟩
        have hw₂_sdiff : Fin.natAdd N_sd m₂ ∈ f \ {b} :=
          Finset.mem_sdiff.mpr ⟨hw₂_f, by simp [b, hw12.symm]⟩
        rw [← hs_eq] at hw₂_sdiff
        have hExR : ∃ (r : ℕ) (hr : r < W.length), Fin.natAdd N_sd m₂ = W[r]'hr := by
          rcases Finset.mem_insert.mp hw₂_sdiff with h_s | h_s1
          · exact ⟨s.val, by have := s.isLt; omega, h_s⟩
          · exact ⟨s.val + 1, by have := s.isLt; omega, Finset.mem_singleton.mp h_s1⟩
        rcases hExR with ⟨r, hr, hr_eq⟩
        have hValGe : N_sd ≤ (W[r]'hr).val := by
          rw [← hr_eq, Fin.val_natAdd]; omega
        have hr_end : r = 0 ∨ r = W.length - 1 := by
          by_contra h_mid
          have hr_pos : 0 < r := by omega
          have hr_succ : r + 1 < W.length := by omega
          have hValLt := hWInt r hr_succ hr_pos
          omega
        rcases hr_end with rfl | rfl
        · have hW0_eq := hW0 (by omega)
          have hw₂_cyc : Fin.natAdd N_sd m₂ =
              Fin.natAdd N_sd ⟨(m₁.val + 1) % M, Nat.mod_lt _ hM_pos⟩ :=
            hr_eq.trans hW0_eq
          let k₁ : Fin cyc_D.length := ⟨m₁.val, by rw [hCycLen]; exact m₁.isLt⟩
          have he₁ := hCycEdges k₁
          have h0_eq : cyc_D[k₁.val]'k₁.isLt = Fin.natAdd N_sd m₁ := by
            simpa using hCycGet m₁.val k₁.isLt
          have h1_lt : (m₁.val + 1) % cyc_D.length < cyc_D.length :=
            Nat.mod_lt _ (by omega)
          have h1_eq : cyc_D[(k₁.val + 1) % cyc_D.length]'h1_lt =
              Fin.natAdd N_sd m₂ := by
            rw [hCycGet _ h1_lt, hw₂_cyc]
            congr 1
            ext
            simp [hCycLen]
          refine hNotBdryEdge _ he₁ ?_
          rw [hw_eq, h0_eq, h1_eq]
        · have hWL_eq := hWL (by omega)
          let m' : ℕ := (m₁.val + M - 1) % M
          have hm'_lt : m' < M := Nat.mod_lt _ hM_pos
          have hw₂_cyc : Fin.natAdd N_sd m₂ = Fin.natAdd N_sd ⟨m', hm'_lt⟩ :=
            hr_eq.trans hWL_eq
          have hm'_next : (m' + 1) % M = m₁.val := by
            dsimp [m']
            rw [Nat.mod_add_mod]
            have hadd : m₁.val + M - 1 + 1 = m₁.val + M := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt m₁.isLt]
          let k' : Fin cyc_D.length := ⟨m', by rw [hCycLen]; exact hm'_lt⟩
          have he' := hCycEdges k'
          have h0_eq : cyc_D[k'.val]'k'.isLt = Fin.natAdd N_sd m₂ := by
            rw [hCycGet _ k'.isLt, hw₂_cyc]
          have h1_lt : (k'.val + 1) % cyc_D.length < cyc_D.length :=
            Nat.mod_lt _ (by omega)
          have h1_eq : cyc_D[(k'.val + 1) % cyc_D.length]'h1_lt =
              Fin.natAdd N_sd m₁ := by
            rw [hCycGet _ h1_lt]
            congr 1
            ext
            dsimp [k']
            rw [hCycLen, hm'_next]
          refine hNotBdryEdge _ he' ?_
          rw [hw_eq, h0_eq, h1_eq, Finset.pair_comm]
      · have hSuppEqF : suppD z = f :=
          Finset.eq_of_subset_of_card_le hSub (by rw [(hSlitCardImg t ht).1, hc3])
        obtain ⟨u₀, hu₀_mem, hu₀_α, hu₀_β⟩ := hOffCut_sd t ht
        rw [← (hSlitCardImg t ht).2] at hu₀_mem
        rcases Finset.mem_image.mp hu₀_mem with ⟨w₀, hw₀_f, hw₀_orig⟩
        obtain ⟨m₀, rfl⟩ := hAllBdry w₀ (by rwa [hSuppEqF])
        have hOrigEq : fc1tpsBdryOrig α β m₀ = u₀ := by
          simpa [fc1tpsOrig, Fin.addCases_right] using hw₀_orig
        rcases hBdryOrigCut m₀ with h_in_a | h_in_b
        · exact hu₀_α (hOrigEq ▸ h_in_a)
        · exact hu₀_β (hOrigEq ▸ h_in_b)
    rcases hExistsOff with ⟨w₀, hw₀_supp, u, huα, huβ, rfl⟩
    refine ⟨u, huα, huβ, ?_⟩
    have hu_orig : fc1tpsOrig α β (Fin.castAdd M u) = u := Fin.addCases_left u
    have hw₀_f : Fin.castAdd M u ∈ f := hSub hw₀_supp
    rw [← hu_orig, hSimpCoord f (hSlitInj t ht) z hz_f (Fin.castAdd M u) hw₀_f]
    exact (Finset.mem_filter.mp hw₀_supp).2

  have hLiftOff : ∀ (u q : Fin N_sd), u ∉ α → u ∉ β →
      fc1tpsLiftCorner tris_sd α β u q = Fin.castAdd M u := by
    intro u q huα huβ
    unfold fc1tpsLiftCorner
    have hLen : 3 ≤ α.length ∧ 3 ≤ β.length := ⟨hLa3, hLb3⟩
    have hv0 : u ≠ α[0]'(by omega) := fun h => huα (h ▸ List.getElem_mem _)
    rw [dif_pos hLen, dif_neg hv0, dif_neg huα, dif_neg huβ]

  have hCornerUnique : ∀ t ∈ tris_sd, ∀ u ∈ dTriFinset t, u ∉ α → u ∉ β →
      (∀ w ∈ fc1tpsSlitTri tris_sd α β t,
        fc1tpsOrig α β w = u → w = Fin.castAdd M u) ∧
      (∀ x ∈ dTriFinset t, x ≠ u → ∀ w ∈ fc1tpsSlitTri tris_sd α β t,
        fc1tpsOrig α β w = x → w = fc1tpsLiftCorner tris_sd α β x u) := by
    rintro ⟨a, b, c⟩ ht u hu_in huα huβ
    rcases hOri_sd.2.2.2.1 (a, b, c) ht with ⟨hab, hbc, hca⟩
    refine ⟨?_, ?_⟩
    · intro w hw hOrig
      dsimp [fc1tpsSlitTri] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [hOrigLift] at hOrig; subst hOrig; exact hLiftOff a b huα huβ
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [hOrigLift] at hOrig; subst hOrig; exact hLiftOff b c huα huβ
        · rw [Finset.mem_singleton.mp hw] at hOrig ⊢
          rw [hOrigLift] at hOrig; subst hOrig; exact hLiftOff c a huα huβ
    · intro x _hx_in hxu w hw hOrig
      have hu_abc : u = a ∨ u = b ∨ u = c := by
        simpa [dTriFinset] using hu_in
      dsimp [fc1tpsSlitTri] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [hOrigLift] at hOrig; subst hOrig
        rcases hu_abc with rfl | rfl | rfl
        · exact absurd rfl hxu
        · rfl
        · refine hSlotConst a b u ?_ huα huβ
          refine List.mem_filterMap.mpr ⟨(a, b, u), ht, ?_⟩
          simp
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [hOrigLift] at hOrig; subst hOrig
          rcases hu_abc with rfl | rfl | rfl
          · refine hSlotConst b c u ?_ huα huβ
            refine List.mem_filterMap.mpr ⟨(u, b, c), ht, ?_⟩
            simp [hab.symm]
          · exact absurd rfl hxu
          · rfl
        · rw [Finset.mem_singleton.mp hw] at hOrig ⊢
          rw [hOrigLift] at hOrig; subst hOrig
          rcases hu_abc with rfl | rfl | rfl
          · rfl
          · refine hSlotConst c a u ?_ huα huβ
            refine List.mem_filterMap.mpr ⟨(a, u, c), ht, ?_⟩
            simp [hca, hbc.symm]
          · exact absurd rfl hxu

  have hIntInj : Set.InjOn P S_int := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rcases hz₁.1 with ⟨f₁, hf₁_D, hz₁_f⟩
    rcases hz₂.1 with ⟨f₂, hf₂_D, hz₂_f⟩
    rcases List.mem_map.mp hf₁_D with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hf₂_D with ⟨t₂, ht₂, rfl⟩
    obtain ⟨hSub₁, hz₁_supp, hCardGe₁, hCardLe₁, hImg₁, hCardImg₁⟩ :=
      hSuppProps t₁ ht₁ z₁ hz₁_f
    obtain ⟨hSub₂, hz₂_supp, _, _, hImg₂, hCardImg₂⟩ :=
      hSuppProps t₂ ht₂ z₂ hz₂_f
    let y : Fin N_sd → ℝ := P z₁
    have hy₂ : P z₂ = y := hEq.symm
    have hc_z₁ : (suppD z₁).card = (suppSd y).card := hCardImg₁.symm
    have hc_z₂ : (suppD z₂).card = (suppSd y).card := by
      rw [← hCardImg₂, hy₂]
    obtain ⟨u, huα, huβ, hu_pos⟩ := hIntSupp z₁ hz₁
    have hu_supp : u ∈ suppSd y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_pos⟩
    have hy_sub₁ : suppSd y ⊆ dTriFinset t₁ := by
      rw [← (hSlitCardImg t₁ ht₁).2, show y = P z₁ from rfl, hImg₁]
      exact Finset.image_subset_image hSub₁
    have hy_sub₂ : suppSd y ⊆ dTriFinset t₂ := by
      rw [← (hSlitCardImg t₂ ht₂).2, ← hy₂, hImg₂]
      exact Finset.image_subset_image hSub₂
    have hu_t₁ : u ∈ dTriFinset t₁ := hy_sub₁ hu_supp
    have hu_t₂ : u ∈ dTriFinset t₂ := hy_sub₂ hu_supp
    have hSuppEq : suppD z₁ = suppD z₂ := by
      have hCardY : (suppSd y).card = 1 ∨ (suppSd y).card = 2 ∨ (suppSd y).card = 3 := by
        have hc : (suppSd y).card = (suppD z₁).card := hCardImg₁
        omega
      rcases hCardY with hc1 | hc2 | hc3
      · have hy_eq : suppSd y = {u} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu_supp)
            (by simp [hc1])).symm
        have hSub1_u : suppD z₁ ⊆ {Fin.castAdd M u} := by
          intro w hw
          have horig : fc1tpsOrig α β w ∈ suppSd y := by
            rw [show y = P z₁ from rfl, hImg₁]
            exact Finset.mem_image_of_mem _ hw
          rw [hy_eq, Finset.mem_singleton] at horig
          rw [Finset.mem_singleton]
          exact (hCornerUnique t₁ ht₁ u hu_t₁ huα huβ).1 w (hSub₁ hw) horig
        have hSub2_u : suppD z₂ ⊆ {Fin.castAdd M u} := by
          intro w hw
          have horig : fc1tpsOrig α β w ∈ suppSd y := by
            rw [← hy₂, hImg₂]
            exact Finset.mem_image_of_mem _ hw
          rw [hy_eq, Finset.mem_singleton] at horig
          rw [Finset.mem_singleton]
          exact (hCornerUnique t₂ ht₂ u hu_t₂ huα huβ).1 w (hSub₂ hw) horig
        have h1_eq : suppD z₁ = {Fin.castAdd M u} :=
          Finset.eq_of_subset_of_card_le hSub1_u (by rw [Finset.card_singleton, hc_z₁, hc1])
        have h2_eq : suppD z₂ = {Fin.castAdd M u} :=
          Finset.eq_of_subset_of_card_le hSub2_u (by rw [Finset.card_singleton, hc_z₂, hc1])
        exact h1_eq.trans h2_eq.symm
      · have hEraseCard : ((suppSd y).erase u).card = 1 := by
          rw [Finset.card_erase_of_mem hu_supp, hc2]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hEraseCard
        have hx_mem_er : x ∈ (suppSd y).erase u := by simp [hx_eq]
        have hxu : x ≠ u := (Finset.mem_erase.mp hx_mem_er).1
        have hy_eq : suppSd y = {u, x} := by
          have hIns := Finset.insert_erase hu_supp
          rw [hx_eq] at hIns
          exact hIns.symm
        have hx_t₁ : x ∈ dTriFinset t₁ := hy_sub₁ (by simp [hy_eq])
        have hx_t₂ : x ∈ dTriFinset t₂ := hy_sub₂ (by simp [hy_eq])
        let s_can : Finset (Fin N_D) :=
          {fc1tpsLiftCorner tris_sd α β x u, Fin.castAdd M u}
        have hs_card : s_can.card ≤ 2 := by
          dsimp [s_can]
          exact le_trans (Finset.card_insert_le _ _) (by simp)
        have hSub1_can : suppD z₁ ⊆ s_can := by
          intro w hw
          have horig : fc1tpsOrig α β w ∈ suppSd y := by
            rw [show y = P z₁ from rfl, hImg₁]
            exact Finset.mem_image_of_mem _ hw
          rw [hy_eq] at horig
          rcases Finset.mem_insert.mp horig with h_u | h_x
          · have hw_eq := (hCornerUnique t₁ ht₁ u hu_t₁ huα huβ).1 w (hSub₁ hw) h_u
            simp [s_can, hw_eq]
          · have h_x' := Finset.mem_singleton.mp h_x
            have hw_eq :=
              (hCornerUnique t₁ ht₁ u hu_t₁ huα huβ).2 x hx_t₁ hxu w (hSub₁ hw) h_x'
            simp [s_can, hw_eq]
        have hSub2_can : suppD z₂ ⊆ s_can := by
          intro w hw
          have horig : fc1tpsOrig α β w ∈ suppSd y := by
            rw [← hy₂, hImg₂]
            exact Finset.mem_image_of_mem _ hw
          rw [hy_eq] at horig
          rcases Finset.mem_insert.mp horig with h_u | h_x
          · have hw_eq := (hCornerUnique t₂ ht₂ u hu_t₂ huα huβ).1 w (hSub₂ hw) h_u
            simp [s_can, hw_eq]
          · have h_x' := Finset.mem_singleton.mp h_x
            have hw_eq :=
              (hCornerUnique t₂ ht₂ u hu_t₂ huα huβ).2 x hx_t₂ hxu w (hSub₂ hw) h_x'
            simp [s_can, hw_eq]
        have h1_eq : suppD z₁ = s_can :=
          Finset.eq_of_subset_of_card_le hSub1_can (by rw [hc_z₁, hc2]; exact hs_card)
        have h2_eq : suppD z₂ = s_can :=
          Finset.eq_of_subset_of_card_le hSub2_can (by rw [hc_z₂, hc2]; exact hs_card)
        exact h1_eq.trans h2_eq.symm
      · have h1_eq : suppD z₁ = fc1tpsSlitTri tris_sd α β t₁ :=
          Finset.eq_of_subset_of_card_le hSub₁ (by rw [(hSlitCardImg t₁ ht₁).1, hc_z₁, hc3])
        have h2_eq : suppD z₂ = fc1tpsSlitTri tris_sd α β t₂ :=
          Finset.eq_of_subset_of_card_le hSub₂ (by rw [(hSlitCardImg t₂ ht₂).1, hc_z₂, hc3])
        have hdEq : dTriFinset t₁ = dTriFinset t₂ := by
          calc dTriFinset t₁
              = (fc1tpsSlitTri tris_sd α β t₁).image (fc1tpsOrig α β) :=
                (hSlitCardImg t₁ ht₁).2.symm
            _ = (suppD z₁).image (fc1tpsOrig α β) := by rw [h1_eq]
            _ = suppSd y := hImg₁.symm
            _ = (suppD z₂).image (fc1tpsOrig α β) := by rw [← hy₂, hImg₂]
            _ = (fc1tpsSlitTri tris_sd α β t₂).image (fc1tpsOrig α β) := by rw [h2_eq]
            _ = dTriFinset t₂ := (hSlitCardImg t₂ ht₂).2
        rcases List.mem_iff_getElem.mp ht₁ with ⟨i₁, hi₁, rfl⟩
        rcases List.mem_iff_getElem.mp ht₂ with ⟨i₂, hi₂, rfl⟩
        have hMapEq : (tris_sd.map dTriFinset)[i₁]'(by simpa using hi₁) =
            (tris_sd.map dTriFinset)[i₂]'(by simpa using hi₂) := by
          simpa using hdEq
        have hiEq : i₁ = i₂ := (List.Nodup.getElem_inj_iff hNodup_sd).mp hMapEq
        subst hiEq
        exact h1_eq.trans h2_eq.symm
    funext w
    by_cases hw : w ∈ suppD z₁
    · have hw₁ : w ∈ fc1tpsSlitTri tris_sd α β t₁ := hSub₁ hw
      have hw₂ : w ∈ fc1tpsSlitTri tris_sd α β t₂ := hSub₂ (hSuppEq ▸ hw)
      calc z₁ w = P z₁ (fc1tpsOrig α β w) :=
            (hSimpCoord _ (hSlitInj t₁ ht₁) z₁ hz₁_f w hw₁).symm
        _ = P z₂ (fc1tpsOrig α β w) := by rw [hEq]
        _ = z₂ w := hSimpCoord _ (hSlitInj t₂ ht₂) z₂ hz₂_f w hw₂
    · have hw₂ : w ∉ suppD z₂ := by rwa [← hSuppEq]
      rw [hz₁_supp.2.2 w hw, hz₂_supp.2.2 w hw₂]

  
  let S_half : Set (Fin N_D → ℝ) := fc1tpHalfBdrySet N_D cyc_D L_a L_b

  have hSegCarrier : ∀ (m : ℕ) (hm : m < cyc_D.length) (lam : ℝ),
      lam ∈ Set.Icc (0 : ℝ) 1 →
      let a := cyc_D[m]'hm
      let b := cyc_D[(m + 1) % cyc_D.length]'(Nat.mod_lt _ (by omega))
      (1 - lam) • (Pi.single a 1 : Fin N_D → ℝ) +
        lam • (Pi.single b 1 : Fin N_D → ℝ) ∈ surf2Carrier N_D tris_D := by
    intro m hm lam ⟨hlam0, hlam1⟩ a b
    have he_bdry : ({a, b} : Finset (Fin N_D)) ∈ surf2BdryEdges N_D tris_D :=
      hCycEdges ⟨m, hm⟩
    have he_edges : ({a, b} : Finset (Fin N_D)) ∈ surf2Edges N_D tris_D :=
      (Finset.mem_filter.mp he_bdry).1
    obtain ⟨_, f, hf_D, hab_f⟩ := (Finset.mem_filter.mp he_edges).2
    have ha_f : a ∈ f := hab_f (by simp)
    have hb_f : b ∈ f := hab_f (by simp)
    refine ⟨f, hf_D, ?_, ?_, ?_⟩
    · intro w
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have h0 : 0 ≤ (if w = a then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h1 : 0 ≤ (if w = b then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hSa : (∑ w : Fin N_D, Pi.single a (1 : ℝ) w) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp [Pi.single_eq_same]
        · intro w _ hw; simp [Pi.single_eq_of_ne hw]
        · intro h_abs; exact absurd (Finset.mem_univ a) h_abs
      have hSb : (∑ w : Fin N_D, Pi.single b (1 : ℝ) w) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp [Pi.single_eq_same]
        · intro w _ hw; simp [Pi.single_eq_of_ne hw]
        · intro h_abs; exact absurd (Finset.mem_univ b) h_abs
      rw [hSa, hSb]
      ring
    · intro w hw_not
      have hwa : w ≠ a := fun h => hw_not (h ▸ ha_f)
      have hwb : w ≠ b := fun h => hw_not (h ▸ hb_f)
      simp [Pi.single_eq_of_ne hwa, Pi.single_eq_of_ne hwb]

  have hHalfSub : S_half ⊆ surf2Carrier N_D tris_D := by
    rintro z (⟨h_ne, rfl⟩ | ⟨j, h0, h1, lam, _hj, hlam, _h00, _h11, rfl⟩ |
      ⟨k, h0, h1, lam, _hk, hlam, _h00, _h11, rfl⟩)
    · have hMem := hSegCarrier (L_a + L_b) h_ne 0 ⟨le_rfl, zero_le_one⟩
      simpa using hMem
    · have hMem := hSegCarrier (L_a + j) h0 lam hlam
      have hMod : (L_a + j + 1) % cyc_D.length = L_a + j + 1 := Nat.mod_eq_of_lt h1
      simpa [hMod] using hMem
    · have hMem := hSegCarrier (L_a + L_b + k) h0 lam hlam
      have hMod : (L_a + L_b + k + 1) % cyc_D.length = L_a + L_b + k + 1 :=
        Nat.mod_eq_of_lt h1
      simpa [hMod] using hMem

  have hBdry0 : ∀ (m : Fin M), m.val = 0 →
      fc1tpsBdryOrig α β m = α[0]'hLa_pos := by
    intro m hm
    unfold fc1tpsBdryOrig
    have hα : 0 < α.length := hLa_pos
    rw [dif_pos hm, dif_pos hα]

  have hBdry1 : ∀ (m : Fin M) (_hm_pos : 0 < m.val) (hm_lt : m.val < L_a),
      fc1tpsBdryOrig α β m = α[m.val]'hm_lt := by
    intro m hm_pos hm_lt
    unfold fc1tpsBdryOrig
    have h0 : m.val ≠ 0 := by omega
    have h1 : m.val < α.length := hm_lt
    rw [dif_neg h0, dif_pos h1]

  have hBdry2 : ∀ (m : Fin M), m.val = L_a →
      fc1tpsBdryOrig α β m = α[0]'hLa_pos := by
    intro m hm
    unfold fc1tpsBdryOrig
    have h0 : m.val ≠ 0 := by dsimp [L_a] at hm; omega
    have h1 : ¬ m.val < α.length := by dsimp [L_a] at hm; omega
    have h2 : m.val = α.length := hm
    have hα : 0 < α.length := hLa_pos
    rw [dif_neg h0, dif_neg h1, dif_pos h2, dif_pos hα]

  have hBdry3 : ∀ (m : Fin M) (hm_gt : L_a < m.val) (hm_lt : m.val < L_a + L_b),
      fc1tpsBdryOrig α β m =
        β[L_a + L_b - m.val]'(by dsimp [L_a, L_b] at hm_gt hm_lt ⊢; omega) := by
    intro m hm_gt hm_lt
    unfold fc1tpsBdryOrig
    have h0 : m.val ≠ 0 := by dsimp [L_a] at hm_gt; omega
    have h1 : ¬ m.val < α.length := by dsimp [L_a] at hm_gt; omega
    have h2 : m.val ≠ α.length := by dsimp [L_a] at hm_gt; omega
    have h3 : m.val < α.length + β.length := hm_lt
    rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]

  have hBdry4 : ∀ (m : Fin M), m.val = L_a + L_b →
      fc1tpsBdryOrig α β m = α[0]'hLa_pos := by
    intro m hm
    unfold fc1tpsBdryOrig
    have h0 : m.val ≠ 0 := by dsimp [L_a, L_b] at hm; omega
    have h1 : ¬ m.val < α.length := by dsimp [L_a, L_b] at hm; omega
    have h2 : m.val ≠ α.length := by dsimp [L_a, L_b] at hm; omega
    have h3 : ¬ m.val < α.length + β.length := by dsimp [L_a, L_b] at hm; omega
    have h4 : m.val = α.length + β.length := hm
    have hα : 0 < α.length := hLa_pos
    rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4, dif_pos hα]

  have hBdry5 : ∀ (m : Fin M) (hm_gt : L_a + L_b < m.val) (hm_lt : m.val < 2 * L_a + L_b),
      fc1tpsBdryOrig α β m =
        α[2 * L_a + L_b - m.val]'(by dsimp [L_a, L_b] at hm_gt hm_lt ⊢; omega) := by
    intro m hm_gt hm_lt
    unfold fc1tpsBdryOrig
    have h0 : m.val ≠ 0 := by dsimp [L_a, L_b] at hm_gt; omega
    have h1 : ¬ m.val < α.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h2 : m.val ≠ α.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h3 : ¬ m.val < α.length + β.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h4 : m.val ≠ α.length + β.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h5 : m.val < 2 * α.length + β.length := hm_lt
    rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]

  have hBdry6 : ∀ (m : Fin M), m.val = 2 * L_a + L_b →
      fc1tpsBdryOrig α β m = α[0]'hLa_pos := by
    intro m hm
    unfold fc1tpsBdryOrig
    have h0 : m.val ≠ 0 := by dsimp [L_a, L_b] at hm; omega
    have h1 : ¬ m.val < α.length := by dsimp [L_a, L_b] at hm; omega
    have h2 : m.val ≠ α.length := by dsimp [L_a, L_b] at hm; omega
    have h3 : ¬ m.val < α.length + β.length := by dsimp [L_a, L_b] at hm; omega
    have h4 : m.val ≠ α.length + β.length := by dsimp [L_a, L_b] at hm; omega
    have h5 : ¬ m.val < 2 * α.length + β.length := by dsimp [L_a, L_b] at hm; omega
    have h6 : m.val = 2 * α.length + β.length := hm
    have hα : 0 < α.length := hLa_pos
    rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5,
      dif_pos h6, dif_pos hα]

  have hBdry7 : ∀ (m : Fin M) (hm_gt : 2 * L_a + L_b < m.val),
      fc1tpsBdryOrig α β m =
        β[m.val - (2 * L_a + L_b)]'(by
          have hm_lt := m.isLt
          dsimp [M, L_a, L_b] at hm_lt hm_gt ⊢
          omega) := by
    intro m hm_gt
    unfold fc1tpsBdryOrig
    have h0 : m.val ≠ 0 := by dsimp [L_a, L_b] at hm_gt; omega
    have h1 : ¬ m.val < α.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h2 : m.val ≠ α.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h3 : ¬ m.val < α.length + β.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h4 : m.val ≠ α.length + β.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h5 : ¬ m.val < 2 * α.length + β.length := by dsimp [L_a, L_b] at hm_gt; omega
    have h6 : m.val ≠ 2 * α.length + β.length := by dsimp [L_a, L_b] at hm_gt; omega
    rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6]

  have hEastOrig : ∀ (r : ℕ) (hr_le : r ≤ L_b) (hr_lt : L_a + r < cyc_D.length),
      fc1tpsOrig α β (cyc_D[L_a + r]'hr_lt) =
        β[(L_b - r) % L_b]'(Nat.mod_lt _ hLb_pos) := by
    intro r hr_le hr_lt
    rw [hOrigCyc (L_a + r) hr_lt]
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
    · rw [hBdry2 _ (by simp), hBaseEq]
      exact hGetCongr β (by rw [Nat.sub_zero, Nat.mod_self]) hLb_pos _
    · rcases lt_or_eq_of_le hr_le with hr_lt_b | rfl
      · rw [hBdry3 _ (by dsimp only; omega) (by dsimp only; omega)]
        refine hGetCongr β ?_ _ _
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [hBdry4 _ rfl, hBaseEq]
        exact hGetCongr β (by simp) hLb_pos _

  have hNorthOrig : ∀ (r : ℕ) (hr_le : r ≤ L_a) (hr_lt : L_a + L_b + r < cyc_D.length),
      fc1tpsOrig α β (cyc_D[L_a + L_b + r]'hr_lt) =
        α[(L_a - r) % L_a]'(Nat.mod_lt _ hLa_pos) := by
    intro r hr_le hr_lt
    rw [hOrigCyc (L_a + L_b + r) hr_lt]
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
    · rw [hBdry4 _ (by simp)]
      exact hGetCongr α (by rw [Nat.sub_zero, Nat.mod_self]) hLa_pos _
    · rcases lt_or_eq_of_le hr_le with hr_lt_a | rfl
      · rw [hBdry5 _ (by dsimp only; omega) (by dsimp only; omega)]
        refine hGetCongr α ?_ _ _
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [hBdry6 _ (by dsimp only; omega)]
        exact hGetCongr α (by simp) hLa_pos _

  
  let IsOpenArcVec : List (Fin N_sd) → ℕ → (Fin N_D → ℝ) → Prop :=
    fun γ off z =>
      ∃ (r : ℕ) (h0 : off + r < cyc_D.length) (h1 : off + r + 1 < cyc_D.length) (lam : ℝ),
        r < γ.length ∧ lam ∈ Set.Icc (0 : ℝ) 1 ∧
        ¬ (r = 0 ∧ lam = 0) ∧ ¬ (r + 1 = γ.length ∧ lam = 1) ∧
        z = (1 - lam) • (Pi.single (cyc_D[off + r]'h0) 1 : Fin N_D → ℝ) +
            lam • (Pi.single (cyc_D[off + r + 1]'h1) 1 : Fin N_D → ℝ)

  have hOpenArc : ∀ (γ : List (Fin N_sd)) (off : ℕ)
      (hγ3 : 3 ≤ γ.length),
      γ.Nodup →
      (∀ (r : ℕ) (_hr_le : r ≤ γ.length) (hr_lt : off + r < cyc_D.length),
        fc1tpsOrig α β (cyc_D[off + r]'hr_lt) =
          γ[(γ.length - r) % γ.length]'(Nat.mod_lt _ (by omega))) →
      (∀ z, IsOpenArcVec γ off z →
        (∀ u : Fin N_sd, 0 < P z u → u ∈ γ) ∧
        (∃ u_star ∈ γ, u_star ≠ γ[0]'(by omega) ∧ 0 < P z u_star)) ∧
      Set.InjOn P {z | IsOpenArcVec γ off z} := by
    intro γ off hγ3 hγNodup hOffOrig
    let L := γ.length
    have hL3 : 3 ≤ L := hγ3
    have hL_pos : 0 < L := by omega
    have hIdxNe : ∀ r < L, (L - r) % L ≠ L - 1 - r := by
      intro r hr_lt
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · rw [Nat.sub_zero, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hPushArc : ∀ (r : ℕ) (h0 : off + r < cyc_D.length)
        (h1 : off + r + 1 < cyc_D.length) (lam : ℝ) (hr_lt : r < L),
        P ((1 - lam) • (Pi.single (cyc_D[off + r]'h0) 1 : Fin N_D → ℝ) +
            lam • (Pi.single (cyc_D[off + r + 1]'h1) 1 : Fin N_D → ℝ)) =
          (1 - lam) • (Pi.single (γ[(L - r) % L]'(Nat.mod_lt _ hL_pos)) 1 : Fin N_sd → ℝ) +
            lam • (Pi.single (γ[L - 1 - r]'(by omega)) 1 : Fin N_sd → ℝ) := by
      intro r h0 h1 lam hr_lt
      have h1' : off + (r + 1) < cyc_D.length := by omega
      have hGetEq : cyc_D[off + r + 1]'h1 = cyc_D[off + (r + 1)]'h1' :=
        hGetCongr cyc_D (by omega) h1 h1'
      rw [map_add, map_smul, map_smul, hPushSingle, hPushSingle, hGetEq,
        hOffOrig r (by omega) h0, hOffOrig (r + 1) (by omega) h1']
      have hMod1 : (L - (r + 1)) % L = L - 1 - r := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hElemEq : γ[(L - (r + 1)) % L]'(Nat.mod_lt _ (by omega)) =
          γ[L - 1 - r]'(by omega) :=
        hGetCongr γ hMod1 (Nat.mod_lt _ (by omega)) (by omega)
      rw [hElemEq]
    refine ⟨?_, ?_⟩
    · rintro z ⟨r, h0, h1, lam, hr_lt, ⟨hlam0, hlam1⟩, hnot0, hnot1, hz_eq⟩
      let i₀ : ℕ := (L - r) % L
      let i₁ : ℕ := L - 1 - r
      have hi₀ : i₀ < L := Nat.mod_lt _ hL_pos
      have hi₁ : i₁ < L := by omega
      have hi_ne : i₀ ≠ i₁ := hIdxNe r hr_lt
      let v₀ : Fin N_sd := γ[i₀]'hi₀
      let v₁ : Fin N_sd := γ[i₁]'hi₁
      have hv_ne : v₀ ≠ v₁ := fun hEq =>
        hi_ne ((List.Nodup.getElem_inj_iff hγNodup).mp hEq)
      have hPz : P z = (1 - lam) • (Pi.single v₀ 1 : Fin N_sd → ℝ) +
          lam • (Pi.single v₁ 1 : Fin N_sd → ℝ) := by
        rw [hz_eq]
        exact hPushArc r h0 h1 lam hr_lt
      have hVal0 : P z v₀ = 1 - lam := by
        rw [hPz]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hv_ne]
      have hVal1 : P z v₁ = lam := by
        rw [hPz]
        simp [Pi.single_eq_of_ne hv_ne.symm, Pi.single_eq_same]
      refine ⟨?_, ?_⟩
      · intro u hu_pos
        by_cases hu0 : u = v₀
        · rw [hu0]; exact List.getElem_mem hi₀
        · by_cases hu1 : u = v₁
          · rw [hu1]; exact List.getElem_mem hi₁
          · exfalso
            rw [hPz] at hu_pos
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne hu0, Pi.single_eq_of_ne hu1, mul_zero, add_zero] at hu_pos
            exact lt_irrefl 0 hu_pos
      · rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hr_pos
        · have hlam_pos : 0 < lam := by
            rcases eq_or_lt_of_le hlam0 with h0_eq | hp
            · exact absurd ⟨hr0.symm, h0_eq.symm⟩ hnot0
            · exact hp
          refine ⟨v₁, List.getElem_mem hi₁, ?_, ?_⟩
          · intro hEq
            have hIdx0 : i₁ = 0 := (List.Nodup.getElem_inj_iff hγNodup).mp hEq
            dsimp [i₁] at hIdx0
            omega
          · rw [hVal1]; exact hlam_pos
        · rcases lt_or_eq_of_le hlam1 with hlam_lt | hlam_eq1
          · refine ⟨v₀, List.getElem_mem hi₀, ?_, ?_⟩
            · intro hEq
              have hIdx0 : i₀ = 0 := (List.Nodup.getElem_inj_iff hγNodup).mp hEq
              have hMod : i₀ = L - r := Nat.mod_eq_of_lt (by omega)
              omega
            · rw [hVal0]; linarith
          · have hr1_ne : r + 1 ≠ L := fun h => hnot1 ⟨h, hlam_eq1⟩
            refine ⟨v₁, List.getElem_mem hi₁, ?_, ?_⟩
            · intro hEq
              have hIdx0 : i₁ = 0 := (List.Nodup.getElem_inj_iff hγNodup).mp hEq
              dsimp [i₁] at hIdx0
              omega
            · rw [hVal1]; linarith
    · have hCanon : ∀ z, IsOpenArcVec γ off z →
          (∃ (s : ℕ) (_hs_pos : 0 < s) (hs_lt : s < L) (hs_cyc : off + s < cyc_D.length),
            z = Pi.single (cyc_D[off + s]'hs_cyc) 1 ∧
            P z = Pi.single (γ[L - s]'(by omega)) 1) ∨
          (∃ (r : ℕ) (h0 : off + r < cyc_D.length) (h1 : off + r + 1 < cyc_D.length) (lam : ℝ),
            r < L ∧ 0 < lam ∧ lam < 1 ∧
            z = (1 - lam) • Pi.single (cyc_D[off + r]'h0) 1 +
                lam • Pi.single (cyc_D[off + r + 1]'h1) 1 ∧
            P z = (1 - lam) • Pi.single (γ[(L - r) % L]'(Nat.mod_lt _ hL_pos)) 1 +
                  lam • Pi.single (γ[L - 1 - r]'(by omega)) 1) := by
        rintro z ⟨r, h0, h1, lam, hr_lt, ⟨hlam0, hlam1⟩, hnot0, hnot1, hz_eq⟩
        have hPz := hPushArc r h0 h1 lam hr_lt
        rw [← hz_eq] at hPz
        rcases eq_or_lt_of_le hlam0 with hlam_eq0 | hlam_pos
        · left
          have hr_pos : 0 < r := by
            by_contra hr0; exact hnot0 ⟨by omega, hlam_eq0.symm⟩
          refine ⟨r, hr_pos, hr_lt, h0, ?_, ?_⟩
          · rw [hz_eq, ← hlam_eq0]; simp
          · rw [hPz, ← hlam_eq0]
            simp only [sub_zero, one_smul, zero_smul, add_zero]
            have hMod : (L - r) % L = L - r := Nat.mod_eq_of_lt (by omega)
            rw [hGetCongr γ hMod (Nat.mod_lt _ hL_pos) (by omega)]
        · rcases lt_or_eq_of_le hlam1 with hlam_lt1 | rfl
          · exact Or.inr ⟨r, h0, h1, lam, hr_lt, hlam_pos, hlam_lt1, hz_eq, hPz⟩
          · left
            have hr1_lt : r + 1 < L := by
              by_contra hge; exact hnot1 ⟨by omega, rfl⟩
            have hs_cyc : off + (r + 1) < cyc_D.length := by omega
            refine ⟨r + 1, by omega, hr1_lt, hs_cyc, ?_, ?_⟩
            · rw [hz_eq]
              simp only [sub_self, zero_smul, one_smul, zero_add]
              rw [hGetCongr cyc_D (by omega) h1 hs_cyc]
            · rw [hPz]
              simp only [sub_self, zero_smul, one_smul, zero_add]
              have hIdx1 : L - 1 - r = L - (r + 1) := by omega
              rw [hGetCongr γ hIdx1 (by omega) (by omega)]
      have hNoVE : ∀ (s : ℕ) (_hs_pos : 0 < s) (hs_lt : s < L)
          (r' : ℕ) (lam' : ℝ) (hr' : r' < L) (hlam0' : 0 < lam') (hlam1' : lam' < 1),
          (Pi.single (γ[L - s]'(by omega)) 1 : Fin N_sd → ℝ) ≠
            (1 - lam') • Pi.single (γ[(L - r') % L]'(Nat.mod_lt _ hL_pos)) 1 +
              lam' • Pi.single (γ[L - 1 - r']'(by omega)) 1 := by
        intro s _hs_pos hs_lt r' lam' hr' hlam0' hlam1' hEq
        let u : Fin N_sd := γ[L - s]'(by omega)
        let v₀' : Fin N_sd := γ[(L - r') % L]'(Nat.mod_lt _ hL_pos)
        let v₁' : Fin N_sd := γ[L - 1 - r']'(by omega)
        change Pi.single u 1 =
          (1 - lam') • Pi.single v₀' 1 + lam' • Pi.single v₁' 1 at hEq
        have hv_ne' : v₀' ≠ v₁' := fun h =>
          hIdxNe r' hr' ((List.Nodup.getElem_inj_iff hγNodup).mp h)
        have hEval := congrFun hEq u
        simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEval
        by_cases hu0 : u = v₀'
        · rw [hu0, Pi.single_eq_same, Pi.single_eq_of_ne hv_ne', mul_one, mul_zero, add_zero] at hEval
          linarith
        · rw [Pi.single_eq_of_ne hu0, mul_zero, zero_add] at hEval
          by_cases hu1 : u = v₁'
          · rw [hu1, Pi.single_eq_same, mul_one] at hEval; linarith
          · rw [Pi.single_eq_of_ne hu1, mul_zero] at hEval; linarith
      intro z₁ hz₁ z₂ hz₂ hEq
      rcases hCanon z₁ hz₁ with
        ⟨s₁, hs₁_pos, hs₁_lt, hs₁_cyc, hz₁_eq, hPz₁⟩ |
        ⟨r₁, h0₁, h1₁, lam₁, hr₁, hlam₁0, hlam₁1, hz₁_eq, hPz₁⟩ <;>
      rcases hCanon z₂ hz₂ with
        ⟨s₂, hs₂_pos, hs₂_lt, hs₂_cyc, hz₂_eq, hPz₂⟩ |
        ⟨r₂, h0₂, h1₂, lam₂, hr₂, hlam₂0, hlam₂1, hz₂_eq, hPz₂⟩
      · rw [hPz₁, hPz₂] at hEq
        have hEval := congrFun hEq (γ[L - s₁]'(by omega))
        rw [Pi.single_eq_same] at hEval
        have hvEq : γ[L - s₁]'(by omega) = γ[L - s₂]'(by omega) := by
          by_contra hne
          rw [Pi.single_eq_of_ne hne] at hEval
          norm_num at hEval
        have hSubEq := (List.Nodup.getElem_inj_iff hγNodup).mp hvEq
        have hsEq : s₁ = s₂ := by omega
        subst hsEq
        exact hz₁_eq.trans hz₂_eq.symm
      · exfalso
        rw [hPz₁, hPz₂] at hEq
        exact hNoVE s₁ hs₁_pos hs₁_lt r₂ lam₂ hr₂ hlam₂0 hlam₂1 hEq
      · exfalso
        rw [hPz₁, hPz₂] at hEq
        exact hNoVE s₂ hs₂_pos hs₂_lt r₁ lam₁ hr₁ hlam₁0 hlam₁1 hEq.symm
      · rw [hPz₁, hPz₂] at hEq
        have hrEq : r₁ = r₂ := by
          let i₀ : ℕ := (L - r₁) % L
          let i₁ : ℕ := L - 1 - r₁
          let j₀ : ℕ := (L - r₂) % L
          let j₁ : ℕ := L - 1 - r₂
          have hi_ne : i₀ ≠ i₁ := hIdxNe r₁ hr₁
          let v₀ : Fin N_sd := γ[i₀]'(Nat.mod_lt _ hL_pos)
          let v₁ : Fin N_sd := γ[i₁]'(by omega)
          let w₀ : Fin N_sd := γ[j₀]'(Nat.mod_lt _ hL_pos)
          let w₁ : Fin N_sd := γ[j₁]'(by omega)
          have hEq' : (1 - lam₁) • (Pi.single v₀ 1 : Fin N_sd → ℝ) +
              lam₁ • (Pi.single v₁ 1 : Fin N_sd → ℝ) =
            (1 - lam₂) • (Pi.single w₀ 1 : Fin N_sd → ℝ) +
              lam₂ • (Pi.single w₁ 1 : Fin N_sd → ℝ) := hEq
          have hv_ne : v₀ ≠ v₁ := fun h =>
            hi_ne ((List.Nodup.getElem_inj_iff hγNodup).mp h)
          have hi₀_in : i₀ = j₀ ∨ i₀ = j₁ := by
            have hEval := congrFun hEq' v₀
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne hv_ne, mul_one, mul_zero, add_zero] at hEval
            by_cases h0 : v₀ = w₀
            · exact Or.inl ((List.Nodup.getElem_inj_iff hγNodup).mp h0)
            · by_cases h1 : v₀ = w₁
              · exact Or.inr ((List.Nodup.getElem_inj_iff hγNodup).mp h1)
              · rw [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1] at hEval
                linarith
          have hi₁_in : i₁ = j₀ ∨ i₁ = j₁ := by
            have hEval := congrFun hEq' v₁
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne hv_ne.symm, Pi.single_eq_same, mul_zero, mul_one, zero_add] at hEval
            by_cases h0 : v₁ = w₀
            · exact Or.inl ((List.Nodup.getElem_inj_iff hγNodup).mp h0)
            · by_cases h1 : v₁ = w₁
              · exact Or.inr ((List.Nodup.getElem_inj_iff hγNodup).mp h1)
              · rw [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1] at hEval
                linarith
          rcases hi₁_in with hi₁_j0 | hi₁_j1
          · rcases hi₀_in with hi₀_j0 | hi₀_j1
            · exact absurd (hi₀_j0.trans hi₁_j0.symm) hi_ne
            · exfalso
              dsimp [i₀, i₁, j₀, j₁] at hi₀_j1 hi₁_j0
              rcases eq_or_lt_of_le (Nat.zero_le r₁) with rfl | hr₁_pos <;>
              rcases eq_or_lt_of_le (Nat.zero_le r₂) with rfl | hr₂_pos
              · simp [Nat.mod_self] at hi₀_j1; omega
              · rw [Nat.sub_zero, Nat.mod_self] at hi₀_j1
                rw [Nat.mod_eq_of_lt (by omega)] at hi₁_j0
                omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hi₀_j1
                rw [Nat.sub_zero, Nat.mod_self] at hi₁_j0
                omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hi₀_j1
                rw [Nat.mod_eq_of_lt (by omega)] at hi₁_j0
                omega
          · dsimp [i₁, j₁] at hi₁_j1
            omega
        subst hrEq
        have hv_ne0 : γ[L - 1 - r₁]'(by omega) ≠ γ[(L - r₁) % L]'(Nat.mod_lt _ hL_pos) :=
          fun h => hIdxNe r₁ hr₁ ((List.Nodup.getElem_inj_iff hγNodup).mp h.symm)
        have hEval1 := congrFun hEq (γ[L - 1 - r₁]'(by omega))
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hv_ne0, Pi.single_eq_same, mul_zero, mul_one, zero_add] at hEval1
        subst hEval1
        rw [hz₁_eq, hz₂_eq]

  obtain ⟨hEastSupp, hEastInj⟩ := hOpenArc β L_a hLb3 hNodup_β hEastOrig
  obtain ⟨hNorthSupp, hNorthInj⟩ := hOpenArc α (L_a + L_b) hLa3 hNodup_α hNorthOrig

  have hB1Push : ∀ h_ne : L_a + L_b < cyc_D.length,
      P (Pi.single (cyc_D[L_a + L_b]'h_ne) 1) = Pi.single (α[0]'hLa_pos) 1 := by
    intro h_ne
    rw [hPushSingle, hOrigCyc (L_a + L_b) h_ne, hBdry4 _ rfl]

  have hHalfSupp : ∀ z ∈ S_half, ∀ u : Fin N_sd, 0 < P z u → u ∈ α ∨ u ∈ β := by
    rintro z (⟨h_ne, rfl⟩ | hB2 | hB3) u hu_pos
    · rw [hB1Push h_ne] at hu_pos
      have hu_eq : u = α[0]'hLa_pos := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hu_pos
        exact lt_irrefl 0 hu_pos
      rw [hu_eq]
      exact Or.inl (List.getElem_mem _)
    · exact Or.inr ((hEastSupp z hB2).1 u hu_pos)
    · exact Or.inl ((hNorthSupp z hB3).1 u hu_pos)

  have hHalfInj : Set.InjOn P S_half := by
    have hNotB1B2 : ∀ (h_ne : L_a + L_b < cyc_D.length) (z₂ : Fin N_D → ℝ),
        IsOpenArcVec β L_a z₂ →
        P (Pi.single (cyc_D[L_a + L_b]'h_ne) 1) ≠ P z₂ := by
      intro h_ne z₂ hz₂ hEq
      obtain ⟨u₂, _, hu₂_ne, hu₂_pos⟩ := (hEastSupp z₂ hz₂).2
      rw [← hEq, hB1Push h_ne] at hu₂_pos
      have hu₂_eq : u₂ = α[0]'hLa_pos := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hu₂_pos
        exact lt_irrefl 0 hu₂_pos
      exact hu₂_ne (hu₂_eq.trans hBaseEq)
    have hNotB1B3 : ∀ (h_ne : L_a + L_b < cyc_D.length) (z₃ : Fin N_D → ℝ),
        IsOpenArcVec α (L_a + L_b) z₃ →
        P (Pi.single (cyc_D[L_a + L_b]'h_ne) 1) ≠ P z₃ := by
      intro h_ne z₃ hz₃ hEq
      obtain ⟨u₃, _, hu₃_ne, hu₃_pos⟩ := (hNorthSupp z₃ hz₃).2
      rw [← hEq, hB1Push h_ne] at hu₃_pos
      have hu₃_eq : u₃ = α[0]'hLa_pos := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hu₃_pos
        exact lt_irrefl 0 hu₃_pos
      exact hu₃_ne hu₃_eq
    have hNotB2B3 : ∀ (z₂ z₃ : Fin N_D → ℝ),
        IsOpenArcVec β L_a z₂ →
        IsOpenArcVec α (L_a + L_b) z₃ →
        P z₂ ≠ P z₃ := by
      intro z₂ z₃ hz₂ hz₃ hEq
      obtain ⟨u₂, hu₂_β, hu₂_ne, hu₂_pos⟩ := (hEastSupp z₂ hz₂).2
      rw [hEq] at hu₂_pos
      have hu₂_α : u₂ ∈ α := (hNorthSupp z₃ hz₃).1 u₂ hu₂_pos
      have hu₂_0 : u₂ = α[0]'hLa_pos := (hInterIff u₂).mp ⟨hu₂_α, hu₂_β⟩
      exact hu₂_ne (hu₂_0.trans hBaseEq)
    rintro z₁ (⟨h_ne₁, rfl⟩ | hB2₁ | hB3₁) z₂ (⟨h_ne₂, rfl⟩ | hB2₂ | hB3₂) hEq
    · rfl
    · exact absurd hEq (hNotB1B2 h_ne₁ z₂ hB2₂)
    · exact absurd hEq (hNotB1B3 h_ne₁ z₂ hB3₂)
    · exact absurd hEq.symm (hNotB1B2 h_ne₂ z₁ hB2₁)
    · exact hEastInj hB2₁ hB2₂ hEq
    · exact absurd hEq (hNotB2B3 z₁ z₂ hB2₁ hB3₂)
    · exact absurd hEq.symm (hNotB1B3 h_ne₂ z₁ hB3₁)
    · exact absurd hEq.symm (hNotB2B3 z₂ z₁ hB2₂ hB3₁)
    · exact hNorthInj hB3₁ hB3₂ hEq

  have hPushDomInj : Set.InjOn P (S_int ∪ S_half) := by
    rintro z₁ (hz₁ | hz₁) z₂ (hz₂ | hz₂) hEq
    · exact hIntInj hz₁ hz₂ hEq
    · exfalso
      obtain ⟨u, huα, huβ, hu_pos⟩ := hIntSupp z₁ hz₁
      rw [hEq] at hu_pos
      rcases hHalfSupp z₂ hz₂ u hu_pos with h_a | h_b
      · exact huα h_a
      · exact huβ h_b
    · exfalso
      obtain ⟨u, huα, huβ, hu_pos⟩ := hIntSupp z₂ hz₂
      rw [← hEq] at hu_pos
      rcases hHalfSupp z₁ hz₁ u hu_pos with h_a | h_b
      · exact huα h_a
      · exact huβ h_b
    · exact hHalfInj hz₁ hz₂ hEq

  have hDomMaps : Set.MapsTo P (S_int ∪ S_half)
      (surf2Carrier N_sd (tris_sd.map dTriFinset)) := by
    rintro z (hz | hz)
    · rw [← hPushCarrier]; exact Set.mem_image_of_mem P hz.1
    · rw [← hPushCarrier]; exact Set.mem_image_of_mem P (hHalfSub hz)

  have hConj4 : Set.InjOn π_gl (S_int ∪ S_half) :=
    hInj_ι.comp hPushDomInj hDomMaps

  
  have hSymmA : ∀ (r : ℕ) (hr_le : r ≤ L_a) (h_so : r < cyc_D.length)
      (h_no : 2 * L_a + L_b - r < cyc_D.length),
      fc1tpsOrig α β (cyc_D[r]'h_so) =
        fc1tpsOrig α β (cyc_D[2 * L_a + L_b - r]'h_no) := by
    intro r hr_le h_so h_no
    rw [hOrigCyc r h_so, hOrigCyc (2 * L_a + L_b - r) h_no]
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
    · rw [hBdry0 _ rfl, hBdry6 _ rfl]
    · rcases lt_or_eq_of_le hr_le with hr_lt | rfl
      · rw [hBdry1 _ (by dsimp only; omega) (by dsimp only; omega),
            hBdry5 _ (by dsimp only; omega) (by dsimp only; omega)]
        refine hGetCongr α ?_ _ _
        dsimp only
        omega
      · rw [hBdry2 _ rfl, hBdry4 _ (by dsimp only; omega)]

  have hConj5 : ∀ k : ℕ, k < L_a →
      ∀ (hk0 : k < cyc_D.length) (hk1 : k + 1 < cyc_D.length)
        (hn0 : 2 * L_a + L_b - k < cyc_D.length)
        (hn1 : 2 * L_a + L_b - k - 1 < cyc_D.length) (t : ℝ),
        π_gl ((1 - t) • (Pi.single (cyc_D[k]'hk0) 1 : Fin N_D → ℝ) +
              t • (Pi.single (cyc_D[k + 1]'hk1) 1 : Fin N_D → ℝ)) =
          π_gl ((1 - t) • (Pi.single (cyc_D[2 * L_a + L_b - k]'hn0) 1 : Fin N_D → ℝ) +
                t • (Pi.single (cyc_D[2 * L_a + L_b - k - 1]'hn1) 1 : Fin N_D → ℝ)) := by
    intro k hk hk0 hk1 hn0 hn1 t
    have hn1' : 2 * L_a + L_b - (k + 1) < cyc_D.length := by omega
    have hGetN1 : cyc_D[2 * L_a + L_b - k - 1]'hn1 =
        cyc_D[2 * L_a + L_b - (k + 1)]'hn1' :=
      hGetCongr cyc_D (by omega) hn1 hn1'
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hGlSingle, hGlSingle, hGlSingle, hGlSingle, hGetN1,
      hSymmA k (by omega) hk0 hn0, hSymmA (k + 1) (by omega) hk1 hn1']

  have hSymmB : ∀ (r : ℕ) (hr_le : r ≤ L_b) (h_ea : L_a + r < cyc_D.length)
      (h_we : (2 * L_a + 2 * L_b - r) % cyc_D.length < cyc_D.length),
      fc1tpsOrig α β (cyc_D[L_a + r]'h_ea) =
        fc1tpsOrig α β (cyc_D[(2 * L_a + 2 * L_b - r) % cyc_D.length]'h_we) := by
    intro r hr_le h_ea h_we
    rw [hEastOrig r hr_le h_ea, hOrigCyc _ h_we]
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
    · have hMod0 : (2 * L_a + 2 * L_b - 0) % cyc_D.length = 0 := by
        rw [hCycLen, Nat.sub_zero, Nat.mod_self]
      rw [hBdry0 _ hMod0, hBaseEq]
      exact hGetCongr β (by rw [Nat.sub_zero, Nat.mod_self]) _ hLb_pos
    · rcases lt_or_eq_of_le hr_le with hr_lt | rfl
      · have hModR : (2 * L_a + 2 * L_b - r) % cyc_D.length = 2 * L_a + 2 * L_b - r := by
          rw [hCycLen]; exact Nat.mod_eq_of_lt (by omega)
        rw [hBdry7 _ (by dsimp only; rw [hModR]; omega)]
        refine hGetCongr β ?_ _ _
        dsimp only
        rw [hModR, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hModLb : (2 * L_a + 2 * L_b - L_b) % cyc_D.length = 2 * L_a + L_b := by
          rw [hCycLen, show 2 * L_a + 2 * L_b - L_b = 2 * L_a + L_b by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hBdry6 _ hModLb, hBaseEq]
        exact hGetCongr β (by simp) _ hLb_pos

  have hConj6 : ∀ j : ℕ, j < L_b →
      ∀ (hj0 : L_a + j < cyc_D.length) (hj1 : L_a + j + 1 < cyc_D.length)
        (hw0 : (2 * L_a + 2 * L_b - j) % cyc_D.length < cyc_D.length)
        (hw1 : 2 * L_a + 2 * L_b - j - 1 < cyc_D.length) (t : ℝ),
        π_gl ((1 - t) • (Pi.single (cyc_D[L_a + j]'hj0) 1 : Fin N_D → ℝ) +
              t • (Pi.single (cyc_D[L_a + j + 1]'hj1) 1 : Fin N_D → ℝ)) =
          π_gl ((1 - t) • (Pi.single (cyc_D[(2 * L_a + 2 * L_b - j) % cyc_D.length]'hw0) 1 : Fin N_D → ℝ) +
                t • (Pi.single (cyc_D[2 * L_a + 2 * L_b - j - 1]'hw1) 1 : Fin N_D → ℝ)) := by
    intro j hj hj0 hj1 hw0 hw1 t
    have hj1' : L_a + (j + 1) < cyc_D.length := by omega
    have hw1_mod : (2 * L_a + 2 * L_b - (j + 1)) % cyc_D.length < cyc_D.length :=
      Nat.mod_lt _ (by omega)
    have hIdxW1 : 2 * L_a + 2 * L_b - j - 1 =
        (2 * L_a + 2 * L_b - (j + 1)) % cyc_D.length := by
      rw [hCycLen, Nat.mod_eq_of_lt (by omega)]
      omega
    have hGetJ1 : cyc_D[L_a + j + 1]'hj1 = cyc_D[L_a + (j + 1)]'hj1' :=
      hGetCongr cyc_D (by omega) hj1 hj1'
    have hGetW1 : cyc_D[2 * L_a + 2 * L_b - j - 1]'hw1 =
        cyc_D[(2 * L_a + 2 * L_b - (j + 1)) % cyc_D.length]'hw1_mod :=
      hGetCongr cyc_D hIdxW1 hw1 hw1_mod
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hGlSingle, hGlSingle, hGlSingle, hGlSingle, hGetJ1, hGetW1,
      hSymmB j (by omega) hj0 hw0, hSymmB (j + 1) (by omega) hj1' hw1_mod]

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6⟩


theorem fc1tp_slit_torus_to_periodic_comb_disk : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
      (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (α β : List (Fin N_sd)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      IsFC1TPTransverseTorusCut tris_ori N_sd tris_sd ι_sd α β →
      ∃ (N_D : ℕ) (tris_D : List (Finset (Fin N_D)))
        (cyc_D : List (Fin N_D))
        (π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
        IsFC1TPPeriodicCombDisk tris_ori α.length β.length N_D tris_D cyc_D π_gl :=
by
  intro N₁ tris_ori N_sd tris_sd ι_sd α β hOri₁ hNodup₁ hCut
  have hLa : 3 ≤ α.length := hCut.2.2.2.2.2.2.2.1
  have hLb : 3 ≤ β.length := hCut.2.2.2.2.2.2.2.2.2.1
  let N_D := N_sd + (2 * α.length + 2 * β.length)
  let tris_D := fc1tpsTrisD tris_sd α β
  let cyc_D := fc1tpsCycD N_sd α.length β.length
  let π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) := ι_sd.comp (fc1tpsPushOrig α β)
  have hCycLen : cyc_D.length = 2 * α.length + 2 * β.length := by
    simp [cyc_D, fc1tpsCycD]
  have hSlot :=
    fc1tps_link_walk_and_off_cut_constancy N₁ tris_ori N_sd tris_sd ι_sd α β hCut
  have hLink :=
    fc1tps_slit_sector_link_paths_and_cycles N₁ tris_ori N_sd tris_sd ι_sd α β hCut hSlot
  obtain ⟨hDisk, hWalk⟩ :=
    fc1tps_slit_comb_disk_and_bdry_walk N₁ tris_ori N_sd tris_sd ι_sd α β hCut hSlot hLink
  obtain ⟨hImg, hVert, hSimp, hInj, hPerA, hPerB⟩ :=
    fc1tps_slit_gluing_map_and_half_bdry_inj N₁ tris_ori N_sd tris_sd ι_sd α β
      hOri₁ hNodup₁ hCut hSlot hLink hDisk hWalk
  exact ⟨N_D, tris_D, cyc_D, π_gl,
    hLa, hLb, hCycLen, hDisk, hWalk, hImg, hVert, hSimp, hInj, hPerA, hPerB⟩


theorem fc1tp_symm_sq_poly_geom_and_weak_convex : ∀ (L_a L_b : ℕ), 3 ≤ L_a → 3 ≤ L_b →
      let Q := fc1tpSymmSqPoly L_a L_b
      Q.length = 2 * L_a + 2 * L_b ∧
      IsWeakConvexCCW Q ∧
      convexHull ℝ {q : ℝ × ℝ | q ∈ Q} = closedSquare2 (1 / 2) ∧
      polyEdgeSet2D Q = {p : ℝ × ℝ | p ∈ closedSquare2 (1 / 2) ∧ max (|p.1|) (|p.2|) = 1 / 2} ∧
      ((polyDirEdges Q).map (fun e : (ℝ × ℝ) × (ℝ × ℝ) => ((-e.2.1, e.2.2), (-e.1.1, e.1.2)))).Perm
        (polyDirEdges Q) :=
by
  intro L_a L_b hLa hLb
  dsimp only
  set Q := fc1tpSymmSqPoly L_a L_b
  have hLa_pos : (0 : ℝ) < (L_a : ℝ) := by exact_mod_cast (show 0 < L_a by omega)
  have hLb_pos : (0 : ℝ) < (L_b : ℝ) := by exact_mod_cast (show 0 < L_b by omega)
  have hLa_ne : (L_a : ℝ) ≠ 0 := ne_of_gt hLa_pos
  have hLb_ne : (L_b : ℝ) ≠ 0 := ne_of_gt hLb_pos
  have hInvLa_pos : (0 : ℝ) < 1 / (L_a : ℝ) := div_pos one_pos hLa_pos
  have hInvLb_pos : (0 : ℝ) < 1 / (L_b : ℝ) := div_pos one_pos hLb_pos

  
  let x_S : ℕ → ℝ := fun k => -(1 / 2 : ℝ) + (k : ℝ) / (L_a : ℝ)
  let y_E : ℕ → ℝ := fun j => -(1 / 2 : ℝ) + (j : ℝ) / (L_b : ℝ)
  let x_N : ℕ → ℝ := fun k => (1 / 2 : ℝ) - (k : ℝ) / (L_a : ℝ)
  let y_W : ℕ → ℝ := fun j => (1 / 2 : ℝ) - (j : ℝ) / (L_b : ℝ)
  let S_list : List (ℝ × ℝ) := (List.range L_a).map (fun k : ℕ => (x_S k, -(1 / 2 : ℝ)))
  let E_list : List (ℝ × ℝ) := (List.range L_b).map (fun j : ℕ => ((1 / 2 : ℝ), y_E j))
  let N_list : List (ℝ × ℝ) := (List.range L_a).map (fun k : ℕ => (x_N k, (1 / 2 : ℝ)))
  let W_list : List (ℝ × ℝ) := (List.range L_b).map (fun j : ℕ => (-(1 / 2 : ℝ), y_W j))
  have hQ_lists : Q = ((S_list ++ E_list) ++ N_list) ++ W_list := by
    simp [Q, fc1tpSymmSqPoly, S_list, E_list, N_list, W_list, x_S, y_E, x_N, y_W,
          ← List.map_eq_flatMap, Function.comp_def]
  have hS_len : S_list.length = L_a := by simp [S_list]
  have hE_len : E_list.length = L_b := by simp [E_list]
  have hN_len : N_list.length = L_a := by simp [N_list]
  have hW_len : W_list.length = L_b := by simp [W_list]
  have hSE_len : (S_list ++ E_list).length = L_a + L_b := by
    simp [List.length_append, hS_len, hE_len]
  have hSEN_len : ((S_list ++ E_list) ++ N_list).length = 2 * L_a + L_b := by
    rw [List.length_append, hSE_len, hN_len]; omega
  have hLen : Q.length = 2 * L_a + 2 * L_b := by
    rw [hQ_lists, List.length_append, hSEN_len, hW_len]; omega
  have hLen_pos : 0 < Q.length := by omega
  have hIdxQ : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < Q.length) (h₂ : k₂ < Q.length),
      k₁ = k₂ → Q[k₁]'h₁ = Q[k₂]'h₂ := by
    rintro _ _ _ _ rfl; rfl
  have hGet_congr : ∀ {L₁ L₂ : List (ℝ × ℝ)} (h : L₁ = L₂) (i : ℕ)
      (h₁ : i < L₁.length) (h₂ : i < L₂.length), L₁[i]'h₁ = L₂[i]'h₂ := by
    rintro L₁ _ rfl _ _ _; rfl

  have hxS_0 : x_S 0 = -(1 / 2 : ℝ) := by simp [x_S]
  have hxS_La : x_S L_a = (1 / 2 : ℝ) := by dsimp [x_S]; rw [div_self hLa_ne]; norm_num
  have hyE_0 : y_E 0 = -(1 / 2 : ℝ) := by simp [y_E]
  have hyE_Lb : y_E L_b = (1 / 2 : ℝ) := by dsimp [y_E]; rw [div_self hLb_ne]; norm_num
  have hxN_0 : x_N 0 = (1 / 2 : ℝ) := by simp [x_N]
  have hxN_La : x_N L_a = -(1 / 2 : ℝ) := by dsimp [x_N]; rw [div_self hLa_ne]; norm_num
  have hyW_0 : y_W 0 = (1 / 2 : ℝ) := by simp [y_W]
  have hyW_Lb : y_W L_b = -(1 / 2 : ℝ) := by dsimp [y_W]; rw [div_self hLb_ne]; norm_num
  have hxS_lt : ∀ {a b : ℕ}, a < b → x_S a < x_S b := by
    intro a b hab; dsimp [x_S]
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith [div_lt_div_of_pos_right hlt hLa_pos]
  have hxS_le : ∀ {a b : ℕ}, a ≤ b → x_S a ≤ x_S b := by
    intro a b hab; rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_of_lt (hxS_lt hlt)
    · exact le_rfl
  have hyE_lt : ∀ {a b : ℕ}, a < b → y_E a < y_E b := by
    intro a b hab; dsimp [y_E]
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith [div_lt_div_of_pos_right hlt hLb_pos]
  have hyE_le : ∀ {a b : ℕ}, a ≤ b → y_E a ≤ y_E b := by
    intro a b hab; rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_of_lt (hyE_lt hlt)
    · exact le_rfl
  have hxN_lt : ∀ {a b : ℕ}, a < b → x_N b < x_N a := by
    intro a b hab; dsimp [x_N]
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith [div_lt_div_of_pos_right hlt hLa_pos]
  have hxN_le : ∀ {a b : ℕ}, a ≤ b → x_N b ≤ x_N a := by
    intro a b hab; rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_of_lt (hxN_lt hlt)
    · exact le_rfl
  have hyW_lt : ∀ {a b : ℕ}, a < b → y_W b < y_W a := by
    intro a b hab; dsimp [y_W]
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith [div_lt_div_of_pos_right hlt hLb_pos]
  have hyW_le : ∀ {a b : ℕ}, a ≤ b → y_W b ≤ y_W a := by
    intro a b hab; rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_of_lt (hyW_lt hlt)
    · exact le_rfl

  
  have hVert_S : ∀ (i : ℕ) (hi : i < Q.length), i < L_a →
      Q[i]'hi = (x_S i, -(1 / 2 : ℝ)) := by
    intro i hi hS
    have hi4 : i < (((S_list ++ E_list) ++ N_list) ++ W_list).length := hQ_lists ▸ hi
    rw [hGet_congr hQ_lists i hi hi4,
        List.getElem_append_left (by rw [hSEN_len]; omega),
        List.getElem_append_left (by rw [hSE_len]; omega),
        List.getElem_append_left (by rw [hS_len]; omega)]
    simp [S_list]
  have hVert_E : ∀ (i : ℕ) (hi : i < Q.length), L_a ≤ i → i < L_a + L_b →
      Q[i]'hi = ((1 / 2 : ℝ), y_E (i - L_a)) := by
    intro i hi h1 h2
    have hi4 : i < (((S_list ++ E_list) ++ N_list) ++ W_list).length := hQ_lists ▸ hi
    rw [hGet_congr hQ_lists i hi hi4,
        List.getElem_append_left (by rw [hSEN_len]; omega),
        List.getElem_append_left (by rw [hSE_len]; omega),
        List.getElem_append_right (by rw [hS_len]; omega)]
    simp [hS_len, E_list]
  have hVert_N : ∀ (i : ℕ) (hi : i < Q.length), L_a + L_b ≤ i → i < 2 * L_a + L_b →
      Q[i]'hi = (x_N (i - (L_a + L_b)), (1 / 2 : ℝ)) := by
    intro i hi h1 h2
    have hi4 : i < (((S_list ++ E_list) ++ N_list) ++ W_list).length := hQ_lists ▸ hi
    rw [hGet_congr hQ_lists i hi hi4,
        List.getElem_append_left (by rw [hSEN_len]; omega),
        List.getElem_append_right (by rw [hSE_len]; omega)]
    simp [hSE_len, N_list]
  have hVert_W : ∀ (i : ℕ) (hi : i < Q.length), 2 * L_a + L_b ≤ i →
      Q[i]'hi = (-(1 / 2 : ℝ), y_W (i - (2 * L_a + L_b))) := by
    intro i hi h1
    have hi4 : i < (((S_list ++ E_list) ++ N_list) ++ W_list).length := hQ_lists ▸ hi
    rw [hGet_congr hQ_lists i hi hi4,
        List.getElem_append_right (by rw [hSEN_len]; omega)]
    simp only [W_list, List.getElem_map, List.getElem_range, hSEN_len]

  have hNext_S : ∀ (i : ℕ) (hn : (i + 1) % Q.length < Q.length), i < L_a →
      Q[(i + 1) % Q.length]'hn = (x_S (i + 1), -(1 / 2 : ℝ)) := by
    intro i hn hS
    have hmod : (i + 1) % Q.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hi1 : i + 1 < Q.length := by omega
    rw [hIdxQ _ (i + 1) hn hi1 hmod]
    by_cases hlt : i + 1 < L_a
    · exact hVert_S (i + 1) hi1 hlt
    · have heq : i + 1 = L_a := by omega
      have hsub : i + 1 - L_a = 0 := by omega
      rw [hVert_E (i + 1) hi1 (by omega) (by omega), hsub, hyE_0, heq, hxS_La]
  have hNext_E : ∀ (i : ℕ) (hn : (i + 1) % Q.length < Q.length), L_a ≤ i → i < L_a + L_b →
      Q[(i + 1) % Q.length]'hn = ((1 / 2 : ℝ), y_E (i - L_a + 1)) := by
    intro i hn h1 h2
    have hmod : (i + 1) % Q.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hi1 : i + 1 < Q.length := by omega
    rw [hIdxQ _ (i + 1) hn hi1 hmod]
    by_cases hlt : i + 1 < L_a + L_b
    · rw [hVert_E (i + 1) hi1 (by omega) hlt]
      have hsub : i + 1 - L_a = i - L_a + 1 := by omega
      rw [hsub]
    · have heq : i + 1 = L_a + L_b := by omega
      have hsub : i - L_a + 1 = L_b := by omega
      rw [hVert_N (i + 1) hi1 (by omega) (by omega), show i + 1 - (L_a + L_b) = 0 by omega,
        hxN_0, hsub, hyE_Lb]
  have hNext_N : ∀ (i : ℕ) (hn : (i + 1) % Q.length < Q.length),
      L_a + L_b ≤ i → i < 2 * L_a + L_b →
      Q[(i + 1) % Q.length]'hn = (x_N (i - (L_a + L_b) + 1), (1 / 2 : ℝ)) := by
    intro i hn h1 h2
    have hmod : (i + 1) % Q.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hi1 : i + 1 < Q.length := by omega
    rw [hIdxQ _ (i + 1) hn hi1 hmod]
    by_cases hlt : i + 1 < 2 * L_a + L_b
    · rw [hVert_N (i + 1) hi1 (by omega) hlt]
      have hsub : i + 1 - (L_a + L_b) = i - (L_a + L_b) + 1 := by omega
      rw [hsub]
    · have heq : i + 1 = 2 * L_a + L_b := by omega
      have hsub : i - (L_a + L_b) + 1 = L_a := by omega
      rw [hVert_W (i + 1) hi1 (by omega), show i + 1 - (2 * L_a + L_b) = 0 by omega,
        hyW_0, hsub, hxN_La]
  have hNext_W : ∀ (i : ℕ) (hi : i < Q.length) (hn : (i + 1) % Q.length < Q.length),
      2 * L_a + L_b ≤ i →
      Q[(i + 1) % Q.length]'hn = (-(1 / 2 : ℝ), y_W (i - (2 * L_a + L_b) + 1)) := by
    intro i hi hn h1
    by_cases hlt : i + 1 < Q.length
    · have hmod : (i + 1) % Q.length = i + 1 := Nat.mod_eq_of_lt hlt
      rw [hIdxQ _ (i + 1) hn hlt hmod, hVert_W (i + 1) hlt (by omega)]
      have hsub : i + 1 - (2 * L_a + L_b) = i - (2 * L_a + L_b) + 1 := by omega
      rw [hsub]
    · have heq : i + 1 = Q.length := by omega
      have hmod : (i + 1) % Q.length = 0 := by rw [heq, Nat.mod_self]
      have hsub : i - (2 * L_a + L_b) + 1 = L_b := by omega
      rw [hIdxQ _ 0 hn hLen_pos hmod, hVert_S 0 hLen_pos (by omega), hxS_0, hsub, hyW_Lb]

  
  have hConv1D : ∀ {a b u v : ℝ}, 0 ≤ u → 0 ≤ v → u + v = 1 → a ≤ b →
      a ≤ u * a + v * b ∧ u * a + v * b ≤ b := by
    intro a b u v hu hv huv hab
    constructor
    · calc a = (u + v) * a := by rw [huv, one_mul]
        _ = u * a + v * a := by ring
        _ ≤ u * a + v * b := add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hv)
    · calc u * a + v * b
        ≤ u * b + v * b := add_le_add (mul_le_mul_of_nonneg_left hab hu) le_rfl
        _ = (u + v) * b := by ring
        _ = b := by rw [huv, one_mul]
  let segOf : (i : ℕ) → i < Q.length → Set (ℝ × ℝ) := fun i hi =>
    segment ℝ (Q[i]'hi) (Q[(i + 1) % Q.length]'(Nat.mod_lt _ hLen_pos))
  have hSeg_S : ∀ (i : ℕ) (hi : i < Q.length), i < L_a → ∀ {p : ℝ × ℝ},
      p ∈ segOf i hi → x_S i ≤ p.1 ∧ p.1 ≤ x_S (i + 1) ∧ p.2 = -(1 / 2 : ℝ) := by
    intro i hi hS p hp
    dsimp only [segOf] at hp
    rw [hVert_S i hi hS, hNext_S i _ hS] at hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨h1, h2⟩ := hConv1D hu hv huv (hxS_le (Nat.le_succ i))
    exact ⟨h1, h2, by dsimp; linarith⟩
  have hSeg_E : ∀ (i : ℕ) (hi : i < Q.length), L_a ≤ i → i < L_a + L_b → ∀ {p : ℝ × ℝ},
      p ∈ segOf i hi → p.1 = (1 / 2 : ℝ) ∧ y_E (i - L_a) ≤ p.2 ∧ p.2 ≤ y_E (i - L_a + 1) := by
    intro i hi h1 h2 p hp
    dsimp only [segOf] at hp
    rw [hVert_E i hi h1 h2, hNext_E i _ h1 h2] at hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨hb1, hb2⟩ := hConv1D hu hv huv (hyE_le (show i - L_a ≤ i - L_a + 1 by omega))
    exact ⟨by dsimp; linarith, hb1, hb2⟩
  have hSeg_N : ∀ (i : ℕ) (hi : i < Q.length),
      L_a + L_b ≤ i → i < 2 * L_a + L_b → ∀ {p : ℝ × ℝ},
      p ∈ segOf i hi →
        x_N (i - (L_a + L_b) + 1) ≤ p.1 ∧ p.1 ≤ x_N (i - (L_a + L_b)) ∧ p.2 = (1 / 2 : ℝ) := by
    intro i hi h1 h2 p hp
    dsimp only [segOf] at hp
    rw [hVert_N i hi h1 h2, hNext_N i _ h1 h2] at hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨hb1, hb2⟩ :=
      hConv1D hv hu (by linarith) (hxN_le (show i - (L_a + L_b) ≤ i - (L_a + L_b) + 1 by omega))
    exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
  have hSeg_W : ∀ (i : ℕ) (hi : i < Q.length), 2 * L_a + L_b ≤ i → ∀ {p : ℝ × ℝ},
      p ∈ segOf i hi →
        p.1 = -(1 / 2 : ℝ) ∧ y_W (i - (2 * L_a + L_b) + 1) ≤ p.2 ∧ p.2 ≤ y_W (i - (2 * L_a + L_b)) := by
    intro i hi h1 p hp
    dsimp only [segOf] at hp
    rw [hVert_W i hi h1, hNext_W i hi _ h1] at hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨hb1, hb2⟩ :=
      hConv1D hv hu (by linarith) (hyW_le (show i - (2 * L_a + L_b) ≤ i - (2 * L_a + L_b) + 1 by omega))
    exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩

  have hDisjLt : ∀ (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
      a < b → (a + 1) % Q.length ≠ b → (b + 1) % Q.length ≠ a →
      Disjoint (segOf a ha) (segOf b hb) := by
    intro a b ha hb hab hne_ab hne_ba
    have ha1_mod : (a + 1) % Q.length = a + 1 := Nat.mod_eq_of_lt (by omega)
    have ha2 : a + 2 ≤ b := by omega
    have hnot_wrap : ¬ (a = 0 ∧ b + 1 = Q.length) := by
      rintro ⟨rfl, hbM⟩
      apply hne_ba
      rw [hbM, Nat.mod_self]
    rw [Set.disjoint_left]
    intro p hpa hpb
    by_cases haS : a < L_a
    · obtain ⟨hpa1_lo, hpa1_hi, hpa2⟩ := hSeg_S a ha haS hpa
      by_cases hbS : b < L_a
      · obtain ⟨hpb1_lo, _, _⟩ := hSeg_S b hb hbS hpb
        linarith [hxS_lt (show a + 1 < b by omega)]
      · by_cases hbE : b < L_a + L_b
        · obtain ⟨hpb1, hpb2_lo, _⟩ := hSeg_E b hb (by omega) hbE hpb
          by_cases ha1 : a + 1 < L_a
          · linarith [hxS_lt ha1, hxS_La]
          · have hb_pos : 0 < b - L_a := by omega
            linarith [hyE_lt hb_pos, hyE_0]
        · by_cases hbN : b < 2 * L_a + L_b
          · obtain ⟨_, _, hpb2⟩ := hSeg_N b hb (by omega) hbN hpb
            linarith
          · obtain ⟨hpb1, hpb2_lo, _⟩ := hSeg_W b hb (by omega) hpb
            by_cases ha0 : 0 < a
            · linarith [hxS_lt ha0, hxS_0]
            · have hbw : b - (2 * L_a + L_b) + 1 < L_b := by omega
              linarith [hyW_lt hbw, hyW_Lb]
    · by_cases haE : a < L_a + L_b
      · obtain ⟨hpa1, _, hpa2_hi⟩ := hSeg_E a ha (by omega) haE hpa
        by_cases hbE : b < L_a + L_b
        · obtain ⟨_, hpb2_lo, _⟩ := hSeg_E b hb (by omega) hbE hpb
          linarith [hyE_lt (show a - L_a + 1 < b - L_a by omega)]
        · by_cases hbN : b < 2 * L_a + L_b
          · obtain ⟨_, hpb1_hi, hpb2⟩ := hSeg_N b hb (by omega) hbN hpb
            by_cases ha1 : a + 1 < L_a + L_b
            · linarith [hyE_lt (show a - L_a + 1 < L_b by omega), hyE_Lb]
            · have hb_pos : 0 < b - (L_a + L_b) := by omega
              linarith [hxN_lt hb_pos, hxN_0]
          · obtain ⟨hpb1, _, _⟩ := hSeg_W b hb (by omega) hpb
            linarith
      · by_cases haN : a < 2 * L_a + L_b
        · obtain ⟨hpa1_lo, _, hpa2⟩ := hSeg_N a ha (by omega) haN hpa
          by_cases hbN : b < 2 * L_a + L_b
          · obtain ⟨_, hpb1_hi, _⟩ := hSeg_N b hb (by omega) hbN hpb
            linarith [hxN_lt (show a - (L_a + L_b) + 1 < b - (L_a + L_b) by omega)]
          · obtain ⟨hpb1, _, hpb2_hi⟩ := hSeg_W b hb (by omega) hpb
            by_cases ha1 : a + 1 < 2 * L_a + L_b
            · linarith [hxN_lt (show a - (L_a + L_b) + 1 < L_a by omega), hxN_La]
            · have hb_pos : 0 < b - (2 * L_a + L_b) := by omega
              linarith [hyW_lt hb_pos, hyW_0]
        · obtain ⟨_, hpa2_lo, _⟩ := hSeg_W a ha (by omega) hpa
          obtain ⟨_, _, hpb2_hi⟩ := hSeg_W b hb (by omega) hpb
          linarith [hyW_lt (show a - (2 * L_a + L_b) + 1 < b - (2 * L_a + L_b) by omega)]

  have hSimple : IsSimplePoly2D Q := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hi := i.isLt
      have hn : (i.val + 1) % Q.length < Q.length := Nat.mod_lt _ hLen_pos
      by_cases hS : i.val < L_a
      · rw [hVert_S i.val hi hS, hNext_S i.val hn hS]
        intro hEq
        have := congrArg Prod.fst hEq
        dsimp at this
        linarith [hxS_lt (Nat.lt_succ_self i.val)]
      · by_cases hE : i.val < L_a + L_b
        · rw [hVert_E i.val hi (by omega) hE, hNext_E i.val hn (by omega) hE]
          intro hEq
          have := congrArg Prod.snd hEq
          dsimp at this
          linarith [hyE_lt (Nat.lt_succ_self (i.val - L_a))]
        · by_cases hN : i.val < 2 * L_a + L_b
          · rw [hVert_N i.val hi (by omega) hN, hNext_N i.val hn (by omega) hN]
            intro hEq
            have := congrArg Prod.fst hEq
            dsimp at this
            linarith [hxN_lt (Nat.lt_succ_self (i.val - (L_a + L_b)))]
          · rw [hVert_W i.val hi (by omega), hNext_W i.val hi hn (by omega)]
            intro hEq
            have := congrArg Prod.snd hEq
            dsimp at this
            linarith [hyW_lt (Nat.lt_succ_self (i.val - (2 * L_a + L_b)))]
    · intro i p ⟨hp1, hp2⟩
      rw [Set.mem_singleton_iff]
      have hi := i.isLt
      have hn : (i.val + 1) % Q.length < Q.length := Nat.mod_lt _ hLen_pos
      have hn2 : (i.val + 2) % Q.length < Q.length := Nat.mod_lt _ hLen_pos
      have hp2_k : ∀ (k : ℕ) (hk : k < Q.length),
          (i.val + 1) % Q.length = k → p ∈ segOf k hk := by
        intro k hk hmod1
        dsimp only [segOf]
        have h2 : (i.val + 2) % Q.length = (k + 1) % Q.length := by
          rw [← hmod1, Nat.mod_add_mod]
        rwa [hIdxQ _ k hn hk hmod1, hIdxQ _ ((k + 1) % Q.length) hn2 _ h2] at hp2
      by_cases hS : i.val < L_a
      · obtain ⟨_, hp1_hi, hp2_eq⟩ := hSeg_S i.val hi hS hp1
        have hmod1 : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hi1 : i.val + 1 < Q.length := by omega
        rw [hIdxQ _ (i.val + 1) hn hi1 hmod1]
        have hp2'' := hp2_k (i.val + 1) hi1 hmod1
        by_cases hS1 : i.val + 1 < L_a
        · obtain ⟨hq_lo, _, _⟩ := hSeg_S (i.val + 1) hi1 hS1 hp2''
          rw [hVert_S (i.val + 1) hi1 hS1]
          exact Prod.ext (by linarith) hp2_eq
        · obtain ⟨hq1, _, _⟩ := hSeg_E (i.val + 1) hi1 (by omega) (by omega) hp2''
          rw [hVert_E (i.val + 1) hi1 (by omega) (by omega), show i.val + 1 - L_a = 0 by omega, hyE_0]
          exact Prod.ext hq1 hp2_eq
      · by_cases hE : i.val < L_a + L_b
        · obtain ⟨hp1_eq, _, hp2_hi⟩ := hSeg_E i.val hi (by omega) hE hp1
          have hmod1 : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hi1 : i.val + 1 < Q.length := by omega
          rw [hIdxQ _ (i.val + 1) hn hi1 hmod1]
          have hp2'' := hp2_k (i.val + 1) hi1 hmod1
          by_cases hE1 : i.val + 1 < L_a + L_b
          · obtain ⟨_, hq_lo, _⟩ := hSeg_E (i.val + 1) hi1 (by omega) hE1 hp2''
            rw [hVert_E (i.val + 1) hi1 (by omega) hE1, show i.val + 1 - L_a = i.val - L_a + 1 by omega]
            rw [show i.val + 1 - L_a = i.val - L_a + 1 by omega] at hq_lo
            exact Prod.ext hp1_eq (by linarith)
          · obtain ⟨_, _, hq2⟩ := hSeg_N (i.val + 1) hi1 (by omega) (by omega) hp2''
            rw [hVert_N (i.val + 1) hi1 (by omega) (by omega),
                show i.val + 1 - (L_a + L_b) = 0 by omega, hxN_0]
            exact Prod.ext hp1_eq hq2
        · by_cases hN : i.val < 2 * L_a + L_b
          · obtain ⟨hp1_lo, _, hp2_eq⟩ := hSeg_N i.val hi (by omega) hN hp1
            have hmod1 : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hi1 : i.val + 1 < Q.length := by omega
            rw [hIdxQ _ (i.val + 1) hn hi1 hmod1]
            have hp2'' := hp2_k (i.val + 1) hi1 hmod1
            by_cases hN1 : i.val + 1 < 2 * L_a + L_b
            · obtain ⟨_, hq_hi, _⟩ := hSeg_N (i.val + 1) hi1 (by omega) hN1 hp2''
              rw [hVert_N (i.val + 1) hi1 (by omega) hN1,
                  show i.val + 1 - (L_a + L_b) = i.val - (L_a + L_b) + 1 by omega]
              rw [show i.val + 1 - (L_a + L_b) = i.val - (L_a + L_b) + 1 by omega] at hq_hi
              exact Prod.ext (by linarith) hp2_eq
            · obtain ⟨hq1, _, _⟩ := hSeg_W (i.val + 1) hi1 (by omega) hp2''
              rw [hVert_W (i.val + 1) hi1 (by omega),
                  show i.val + 1 - (2 * L_a + L_b) = 0 by omega, hyW_0]
              exact Prod.ext hq1 hp2_eq
          · obtain ⟨hp1_eq, hp2_lo, _⟩ := hSeg_W i.val hi (by omega) hp1
            by_cases hW1 : i.val + 1 < Q.length
            · have hmod1 : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt hW1
              rw [hIdxQ _ (i.val + 1) hn hW1 hmod1]
              have hp2'' := hp2_k (i.val + 1) hW1 hmod1
              obtain ⟨_, _, hq_hi⟩ := hSeg_W (i.val + 1) hW1 (by omega) hp2''
              rw [hVert_W (i.val + 1) hW1 (by omega),
                  show i.val + 1 - (2 * L_a + L_b) = i.val - (2 * L_a + L_b) + 1 by omega]
              rw [show i.val + 1 - (2 * L_a + L_b) = i.val - (2 * L_a + L_b) + 1 by omega] at hq_hi
              exact Prod.ext hp1_eq (by linarith)
            · have heq : i.val + 1 = Q.length := by omega
              have hmod1 : (i.val + 1) % Q.length = 0 := by rw [heq, Nat.mod_self]
              rw [hIdxQ _ 0 hn hLen_pos hmod1]
              have hp2'' := hp2_k 0 hLen_pos hmod1
              obtain ⟨_, _, hq2⟩ := hSeg_S 0 hLen_pos (by omega) hp2''
              rw [hVert_S 0 hLen_pos (by omega), hxS_0]
              exact Prod.ext hp1_eq hq2
    · intro i j hij hne_ij hne_ji
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hDisjLt i.val j.val i.isLt j.isLt hlt hne_ij hne_ji
      · exact (hDisjLt j.val i.val j.isLt i.isLt hgt hne_ji hne_ij).symm

  
  have hGridCell : ∀ (t : ℝ) (L : ℕ), 0 < L → 0 ≤ t → t < 1 →
      ∃ (m : ℕ) (α : ℝ), m < L ∧ 0 ≤ α ∧ α ≤ 1 ∧ t = ((m : ℝ) + α) / (L : ℝ) := by
    intro t L hL ht0 ht1
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    let u : ℝ := t * (L : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg ht0 (le_of_lt hL_pos)
    have huL : u < (L : ℝ) := by dsimp [u]; nlinarith
    let m : ℕ := Nat.floor u
    have hm_lt : m < L := (Nat.floor_lt hu0).mpr huL
    have hm_le : (m : ℝ) ≤ u := Nat.floor_le hu0
    have hu_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    refine ⟨m, u - (m : ℝ), hm_lt, by linarith, by linarith, ?_⟩
    have hadd : (m : ℝ) + (u - (m : ℝ)) = t * (L : ℝ) := by dsimp [u]; ring
    rw [hadd, mul_div_cancel_right₀ t hL_ne]

  have hEdgeSet :
      polyEdgeSet2D Q = {p : ℝ × ℝ | p ∈ closedSquare2 (1 / 2) ∧ max (|p.1|) (|p.2|) = 1 / 2} := by
    ext p
    simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_ofPred_eq, closedSquare2]
    constructor
    · rintro ⟨i, hp⟩
      have hi := i.isLt
      by_cases hS : i.val < L_a
      · obtain ⟨h1_lo, h1_hi, h2_eq⟩ := hSeg_S i.val hi hS hp
        have h1a : -(1 / 2 : ℝ) ≤ p.1 := by linarith [hxS_le (Nat.zero_le i.val), hxS_0]
        have h1b : p.1 ≤ (1 / 2 : ℝ) := by linarith [hxS_le (show i.val + 1 ≤ L_a by omega), hxS_La]
        have habs1 : |p.1| ≤ 1 / 2 := abs_le.mpr ⟨h1a, h1b⟩
        have habs2 : |p.2| = 1 / 2 := by rw [h2_eq]; norm_num
        exact ⟨⟨habs1, by linarith⟩, le_antisymm (max_le habs1 (by linarith)) (by rw [← habs2]; exact le_max_right _ _)⟩
      · by_cases hE : i.val < L_a + L_b
        · obtain ⟨h1_eq, h2_lo, h2_hi⟩ := hSeg_E i.val hi (by omega) hE hp
          have h2a : -(1 / 2 : ℝ) ≤ p.2 := by linarith [hyE_le (Nat.zero_le (i.val - L_a)), hyE_0]
          have h2b : p.2 ≤ (1 / 2 : ℝ) := by
            linarith [hyE_le (show i.val - L_a + 1 ≤ L_b by omega), hyE_Lb]
          have habs1 : |p.1| = 1 / 2 := by rw [h1_eq]; norm_num
          have habs2 : |p.2| ≤ 1 / 2 := abs_le.mpr ⟨h2a, h2b⟩
          exact ⟨⟨by linarith, habs2⟩, le_antisymm (max_le (by linarith) habs2) (by rw [← habs1]; exact le_max_left _ _)⟩
        · by_cases hN : i.val < 2 * L_a + L_b
          · obtain ⟨h1_lo, h1_hi, h2_eq⟩ := hSeg_N i.val hi (by omega) hN hp
            have h1a : -(1 / 2 : ℝ) ≤ p.1 := by
              linarith [hxN_le (show i.val - (L_a + L_b) + 1 ≤ L_a by omega), hxN_La]
            have h1b : p.1 ≤ (1 / 2 : ℝ) := by
              linarith [hxN_le (Nat.zero_le (i.val - (L_a + L_b))), hxN_0]
            have habs1 : |p.1| ≤ 1 / 2 := abs_le.mpr ⟨h1a, h1b⟩
            have habs2 : |p.2| = 1 / 2 := by rw [h2_eq]; norm_num
            exact ⟨⟨habs1, by linarith⟩, le_antisymm (max_le habs1 (by linarith)) (by rw [← habs2]; exact le_max_right _ _)⟩
          · obtain ⟨h1_eq, h2_lo, h2_hi⟩ := hSeg_W i.val hi (by omega) hp
            have h2a : -(1 / 2 : ℝ) ≤ p.2 := by
              linarith [hyW_le (show i.val - (2 * L_a + L_b) + 1 ≤ L_b by omega), hyW_Lb]
            have h2b : p.2 ≤ (1 / 2 : ℝ) := by
              linarith [hyW_le (Nat.zero_le (i.val - (2 * L_a + L_b))), hyW_0]
            have habs1 : |p.1| = 1 / 2 := by rw [h1_eq]; norm_num
            have habs2 : |p.2| ≤ 1 / 2 := abs_le.mpr ⟨h2a, h2b⟩
            exact ⟨⟨by linarith, habs2⟩, le_antisymm (max_le (by linarith) habs2) (by rw [← habs1]; exact le_max_left _ _)⟩
    · rintro ⟨⟨hp1_abs, hp2_abs⟩, hmax⟩
      rcases abs_le.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
      have h4cases : (p.2 = -(1 / 2 : ℝ) ∧ p.1 < (1 / 2 : ℝ)) ∨
          (p.1 = (1 / 2 : ℝ) ∧ p.2 < (1 / 2 : ℝ)) ∨
          (p.2 = (1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) < p.1) ∨
          (p.1 = -(1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) < p.2) := by
        rcases max_eq_iff.mp hmax with ⟨h1, _⟩ | ⟨h2, _⟩
        · rcases eq_or_eq_neg_of_abs_eq h1 with h1p | h1n
          · rcases lt_or_eq_of_le hp2_hi with hlt | heq
            · exact Or.inr (Or.inl ⟨h1p, hlt⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨heq, by linarith⟩))
          · rcases eq_or_lt_of_le hp2_lo with heq' | hlt'
            · exact Or.inl ⟨heq'.symm, by linarith⟩
            · exact Or.inr (Or.inr (Or.inr ⟨h1n, hlt'⟩))
        · rcases eq_or_eq_neg_of_abs_eq h2 with h2p | h2n
          · rcases eq_or_lt_of_le hp1_lo with heq | hlt
            · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, by linarith⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨h2p, hlt⟩))
          · rcases lt_or_eq_of_le hp1_hi with hlt | heq
            · exact Or.inl ⟨h2n, hlt⟩
            · exact Or.inr (Or.inl ⟨heq, by linarith⟩)
      rcases h4cases with ⟨hp2_eq, hp1_lt⟩ | ⟨hp1_eq, hp2_lt⟩ | ⟨hp2_eq, hp1_gt⟩ | ⟨hp1_eq, hp2_gt⟩
      · obtain ⟨m, α, hm, hα0, hα1, ht⟩ :=
          hGridCell (p.1 + 1 / 2) L_a (by omega) (by linarith) (by linarith)
        have hmQ : m < Q.length := by omega
        refine ⟨⟨m, hmQ⟩, ?_⟩
        rw [hVert_S m hmQ hm, hNext_S m _ hm]
        refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
        ext
        · dsimp [x_S]; push_cast
          calc (1 - α) * (-(1 / 2 : ℝ) + (m : ℝ) / (L_a : ℝ)) +
                α * (-(1 / 2 : ℝ) + ((m : ℝ) + 1) / (L_a : ℝ))
              = -(1 / 2 : ℝ) + ((m : ℝ) + α) / (L_a : ℝ) := by ring
            _ = -(1 / 2 : ℝ) + (p.1 + 1 / 2) := by rw [← ht]
            _ = p.1 := by ring
        · dsimp; rw [hp2_eq]; ring
      · obtain ⟨m, α, hm, hα0, hα1, ht⟩ :=
          hGridCell (p.2 + 1 / 2) L_b (by omega) (by linarith) (by linarith)
        have hiQ : L_a + m < Q.length := by omega
        refine ⟨⟨L_a + m, hiQ⟩, ?_⟩
        rw [hVert_E (L_a + m) hiQ (by omega) (by omega),
            hNext_E (L_a + m) _ (by omega) (by omega),
            show L_a + m - L_a = m by omega]
        refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
        ext
        · dsimp; rw [hp1_eq]; ring
        · dsimp [y_E]; push_cast
          calc (1 - α) * (-(1 / 2 : ℝ) + (m : ℝ) / (L_b : ℝ)) +
                α * (-(1 / 2 : ℝ) + ((m : ℝ) + 1) / (L_b : ℝ))
              = -(1 / 2 : ℝ) + ((m : ℝ) + α) / (L_b : ℝ) := by ring
            _ = -(1 / 2 : ℝ) + (p.2 + 1 / 2) := by rw [← ht]
            _ = p.2 := by ring
      · obtain ⟨m, α, hm, hα0, hα1, ht⟩ :=
          hGridCell (1 / 2 - p.1) L_a (by omega) (by linarith) (by linarith)
        have hiQ : L_a + L_b + m < Q.length := by omega
        refine ⟨⟨L_a + L_b + m, hiQ⟩, ?_⟩
        rw [hVert_N (L_a + L_b + m) hiQ (by omega) (by omega),
            hNext_N (L_a + L_b + m) _ (by omega) (by omega),
            show L_a + L_b + m - (L_a + L_b) = m by omega]
        refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
        ext
        · dsimp [x_N]; push_cast
          calc (1 - α) * ((1 / 2 : ℝ) - (m : ℝ) / (L_a : ℝ)) +
                α * ((1 / 2 : ℝ) - ((m : ℝ) + 1) / (L_a : ℝ))
              = (1 / 2 : ℝ) - ((m : ℝ) + α) / (L_a : ℝ) := by ring
            _ = (1 / 2 : ℝ) - (1 / 2 - p.1) := by rw [← ht]
            _ = p.1 := by ring
        · dsimp; rw [hp2_eq]; ring
      · obtain ⟨m, α, hm, hα0, hα1, ht⟩ :=
          hGridCell (1 / 2 - p.2) L_b (by omega) (by linarith) (by linarith)
        have hiQ : 2 * L_a + L_b + m < Q.length := by omega
        refine ⟨⟨2 * L_a + L_b + m, hiQ⟩, ?_⟩
        rw [hVert_W (2 * L_a + L_b + m) hiQ (by omega),
            hNext_W (2 * L_a + L_b + m) hiQ _ (by omega),
            show 2 * L_a + L_b + m - (2 * L_a + L_b) = m by omega]
        refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
        ext
        · dsimp; rw [hp1_eq]; ring
        · dsimp [y_W]; push_cast
          calc (1 - α) * ((1 / 2 : ℝ) - (m : ℝ) / (L_b : ℝ)) +
                α * ((1 / 2 : ℝ) - ((m : ℝ) + 1) / (L_b : ℝ))
              = (1 / 2 : ℝ) - ((m : ℝ) + α) / (L_b : ℝ) := by ring
            _ = (1 / 2 : ℝ) - (1 / 2 - p.2) := by rw [← ht]
            _ = p.2 := by ring

  
  have hConvSq : Convex ℝ (closedSquare2 (1 / 2)) := by
    intro p hp q hq a b ha hb hab
    rcases hp with ⟨hp1, hp2⟩
    rcases hq with ⟨hq1, hq2⟩
    refine ⟨?_, ?_⟩
    · dsimp
      calc |a * p.1 + b * q.1|
          ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
        _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 / 2) + b * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
        _ = 1 / 2 := by linarith
    · dsimp
      calc |a * p.2 + b * q.2|
          ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
        _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 / 2) + b * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
        _ = 1 / 2 := by linarith

  have hQ_in_sq : {q : ℝ × ℝ | q ∈ Q} ⊆ closedSquare2 (1 / 2) := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
    have hmem_edge : Q[i] ∈ polyEdgeSet2D Q := by
      rw [polyEdgeSet2D, Set.mem_iUnion]
      exact ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩
    rw [hEdgeSet] at hmem_edge
    exact hmem_edge.1

  have hHull : convexHull ℝ {q : ℝ × ℝ | q ∈ Q} = closedSquare2 (1 / 2) := by
    refine Set.Subset.antisymm (convexHull_min hQ_in_sq hConvSq) ?_
    intro p ⟨hp1_abs, hp2_abs⟩
    rcases abs_le.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
    let C := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
    have hConvC : Convex ℝ C := convex_convexHull ℝ _
    have hc00 : (-(1 / 2 : ℝ), -(1 / 2 : ℝ)) ∈ C := by
      apply subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
      have h0 : Q[0]'hLen_pos ∈ Q := List.getElem_mem hLen_pos
      rwa [hVert_S 0 hLen_pos (by omega), hxS_0] at h0
    have hc10 : ((1 / 2 : ℝ), -(1 / 2 : ℝ)) ∈ C := by
      apply subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
      have h1 : Q[L_a]'(by omega) ∈ Q := List.getElem_mem (by omega)
      rwa [hVert_E L_a (by omega) le_rfl (by omega), Nat.sub_self, hyE_0] at h1
    have hc11 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ C := by
      apply subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
      have h2 : Q[L_a + L_b]'(by omega) ∈ Q := List.getElem_mem (by omega)
      rwa [hVert_N (L_a + L_b) (by omega) le_rfl (by omega), Nat.sub_self, hxN_0] at h2
    have hc01 : (-(1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ C := by
      apply subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
      have h3 : Q[2 * L_a + L_b]'(by omega) ∈ Q := List.getElem_mem (by omega)
      rwa [hVert_W (2 * L_a + L_b) (by omega) le_rfl, Nat.sub_self, hyW_0] at h3
    let α : ℝ := p.1 + 1 / 2
    let β : ℝ := p.2 + 1 / 2
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : 0 ≤ 1 - α := by dsimp [α]; linarith
    have hβ0 : 0 ≤ β := by dsimp [β]; linarith
    have hβ1 : 0 ≤ 1 - β := by dsimp [β]; linarith
    have hp_bot : (p.1, -(1 / 2 : ℝ)) ∈ C := by
      have hm := hConvC hc00 hc10 hα1 hα0 (by ring)
      convert hm using 1
      ext <;> dsimp [α] <;> ring
    have hp_top : (p.1, (1 / 2 : ℝ)) ∈ C := by
      have hm := hConvC hc01 hc11 hα1 hα0 (by ring)
      convert hm using 1
      ext <;> dsimp [α] <;> ring
    have hp_mid := hConvC hp_bot hp_top hβ1 hβ0 (by ring)
    convert hp_mid using 1
    ext <;> dsimp [β] <;> ring

  let dOf : Fin Q.length → ℝ × ℝ → ℝ := fun i p =>
    det2D (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hLen_pos) - Q[i.val]'i.isLt)
          (p - Q[i.val]'i.isLt)
  have hd_S : ∀ (i : Fin Q.length), i.val < L_a → ∀ p : ℝ × ℝ,
      dOf i p = (1 / (L_a : ℝ)) * (p.2 + 1 / 2) := by
    intro i hS p
    dsimp only [dOf]
    rw [hVert_S i.val i.isLt hS, hNext_S i.val _ hS]
    dsimp [det2D, x_S]; push_cast; ring
  have hd_E : ∀ (i : Fin Q.length), L_a ≤ i.val → i.val < L_a + L_b → ∀ p : ℝ × ℝ,
      dOf i p = (1 / (L_b : ℝ)) * (1 / 2 - p.1) := by
    intro i h1 h2 p
    dsimp only [dOf]
    rw [hVert_E i.val i.isLt h1 h2, hNext_E i.val _ h1 h2]
    dsimp [det2D, y_E]; push_cast; ring
  have hd_N : ∀ (i : Fin Q.length), L_a + L_b ≤ i.val → i.val < 2 * L_a + L_b → ∀ p : ℝ × ℝ,
      dOf i p = (1 / (L_a : ℝ)) * (1 / 2 - p.2) := by
    intro i h1 h2 p
    dsimp only [dOf]
    rw [hVert_N i.val i.isLt h1 h2, hNext_N i.val _ h1 h2]
    dsimp [det2D, x_N]; push_cast; ring
  have hd_W : ∀ (i : Fin Q.length), 2 * L_a + L_b ≤ i.val → ∀ p : ℝ × ℝ,
      dOf i p = (1 / (L_b : ℝ)) * (p.1 + 1 / 2) := by
    intro i h1 p
    dsimp only [dOf]
    rw [hVert_W i.val i.isLt h1, hNext_W i.val i.isLt _ h1]
    dsimp [det2D, y_W]; push_cast; ring

  have hHalfIff : ∀ p : ℝ × ℝ, p ∈ closedSquare2 (1 / 2) ↔ ∀ i : Fin Q.length, 0 ≤ dOf i p := by
    intro p
    constructor
    · rintro ⟨hp1_abs, hp2_abs⟩ i
      rcases abs_le.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
      by_cases hS : i.val < L_a
      · rw [hd_S i hS p]; exact mul_nonneg (le_of_lt hInvLa_pos) (by linarith)
      · by_cases hE : i.val < L_a + L_b
        · rw [hd_E i (by omega) hE p]; exact mul_nonneg (le_of_lt hInvLb_pos) (by linarith)
        · by_cases hN : i.val < 2 * L_a + L_b
          · rw [hd_N i (by omega) hN p]; exact mul_nonneg (le_of_lt hInvLa_pos) (by linarith)
          · rw [hd_W i (by omega) p]; exact mul_nonneg (le_of_lt hInvLb_pos) (by linarith)
    · intro hAll
      have h0 := hAll ⟨0, hLen_pos⟩
      rw [hd_S ⟨0, hLen_pos⟩ (by dsimp; omega) p] at h0
      have hp2_lo : -(1 / 2 : ℝ) ≤ p.2 := by nlinarith
      have h1 := hAll ⟨L_a, by omega⟩
      rw [hd_E ⟨L_a, by omega⟩ le_rfl (by dsimp; omega) p] at h1
      have hp1_hi : p.1 ≤ (1 / 2 : ℝ) := by nlinarith
      have h2 := hAll ⟨L_a + L_b, by omega⟩
      rw [hd_N ⟨L_a + L_b, by omega⟩ le_rfl (by dsimp; omega) p] at h2
      have hp2_hi : p.2 ≤ (1 / 2 : ℝ) := by nlinarith
      have h3 := hAll ⟨2 * L_a + L_b, by omega⟩
      rw [hd_W ⟨2 * L_a + L_b, by omega⟩ le_rfl p] at h3
      have hp1_lo : -(1 / 2 : ℝ) ≤ p.1 := by nlinarith
      exact ⟨abs_le.mpr ⟨hp1_lo, hp1_hi⟩, abs_le.mpr ⟨hp2_lo, hp2_hi⟩⟩

  have hPos0 : ∀ i : Fin Q.length, 0 < dOf i (0, 0) := by
    intro i
    by_cases hS : i.val < L_a
    · rw [hd_S i hS (0, 0)]; dsimp; linarith
    · by_cases hE : i.val < L_a + L_b
      · rw [hd_E i (by omega) hE (0, 0)]; dsimp; linarith
      · by_cases hN : i.val < 2 * L_a + L_b
        · rw [hd_N i (by omega) hN (0, 0)]; dsimp; linarith
        · rw [hd_W i (by omega) (0, 0)]; dsimp; linarith

  have hwRay0 : wRay Q (0, 0) = 1 := by
    unfold wRay
    rw [← Fin.sum_univ_def]
    let j_star : ℕ := L_b / 2
    have hj_star_lt : j_star < L_b := by dsimp [j_star]; omega
    let i_star : Fin Q.length := ⟨L_a + j_star, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_star)]
    have h2j_le : 2 * (j_star : ℝ) ≤ (L_b : ℝ) := by
      exact_mod_cast (show 2 * j_star ≤ L_b by dsimp [j_star]; omega)
    have hLb_lt2 : (L_b : ℝ) < 2 * ((j_star : ℝ) + 1) := by
      exact_mod_cast (show L_b < 2 * (j_star + 1) by dsimp [j_star]; omega)
    have hCross_star :
        edgeCrossInt (Q[i_star.val]'i_star.isLt)
          (Q[(i_star.val + 1) % Q.length]'(Nat.mod_lt _ hLen_pos)) (0, 0) = 1 := by
      rw [hVert_E i_star.val i_star.isLt (by dsimp [i_star]; omega) (by dsimp [i_star]; omega),
          hNext_E i_star.val _ (by dsimp [i_star]; omega) (by dsimp [i_star]; omega)]
      have hsub : i_star.val - L_a = j_star := by dsimp [i_star]; omega
      rw [hsub]
      have ha2 : y_E j_star ≤ 0 := by
        dsimp [y_E]
        have hdiv : (j_star : ℝ) / (L_b : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hLb_pos two_pos]; linarith
        linarith
      have hb2 : 0 < y_E (j_star + 1) := by
        dsimp [y_E]; push_cast
        have hdiv : (1 : ℝ) / 2 < ((j_star : ℝ) + 1) / (L_b : ℝ) := by
          rw [div_lt_div_iff₀ two_pos hLb_pos]; linarith
        linarith
      have hdiff : y_E (j_star + 1) - y_E j_star = 1 / (L_b : ℝ) := by
        dsimp [y_E]; push_cast; ring
      have hx_lt : ((0 : ℝ) - (1 / 2 : ℝ)) * (y_E (j_star + 1) - y_E j_star) <
          ((1 / 2 : ℝ) - (1 / 2 : ℝ)) * ((0 : ℝ) - y_E j_star) := by
        rw [hdiff]; linarith
      simp only [edgeCrossInt, ha2, hb2, and_self, hx_lt, ↓reduceIte]
    have hCross_other : ∀ i ∈ Finset.univ.erase i_star,
        edgeCrossInt (Q[i.val]'i.isLt)
          (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hLen_pos)) (0, 0) = 0 := by
      intro i hi_mem
      have hne : i.val ≠ L_a + j_star := by
        intro heq
        exact (Finset.mem_erase.mp hi_mem).1 (Fin.ext heq)
      by_cases hS : i.val < L_a
      · rw [hVert_S i.val i.isLt hS, hNext_S i.val _ hS]
        unfold edgeCrossInt; norm_num
      · by_cases hE : i.val < L_a + L_b
        · rw [hVert_E i.val i.isLt (by omega) hE, hNext_E i.val _ (by omega) hE]
          let j := i.val - L_a
          have hj_ne : j ≠ j_star := by dsimp [j]; omega
          have hlt_ab : y_E j < y_E (j + 1) := hyE_lt (Nat.lt_succ_self j)
          have hnot2 : ¬ (y_E (j + 1) ≤ 0 ∧ 0 < y_E j) := by
            rintro ⟨hA, hB⟩; linarith
          have hnot1 : ¬ (y_E j ≤ 0 ∧ 0 < y_E (j + 1)) := by
            rintro ⟨hA, hB⟩
            rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
            · have h2j1 : 2 * ((j : ℝ) + 1) ≤ (L_b : ℝ) := by
                have : 2 * (j + 1) ≤ 2 * j_star := by omega
                exact_mod_cast (le_trans this (show 2 * j_star ≤ L_b by dsimp [j_star]; omega))
              have hb2_le : y_E (j + 1) ≤ 0 := by
                dsimp [y_E]; push_cast
                have hdiv : ((j : ℝ) + 1) / (L_b : ℝ) ≤ 1 / 2 := by
                  rw [div_le_div_iff₀ hLb_pos two_pos]; linarith
                linarith
              linarith
            · have h2j : (L_b : ℝ) < 2 * (j : ℝ) := by
                have : 2 * (j_star + 1) ≤ 2 * j := by omega
                exact_mod_cast (lt_of_lt_of_le (show L_b < 2 * (j_star + 1) by dsimp [j_star]; omega) this)
              have ha2_pos : 0 < y_E j := by
                dsimp [y_E]
                have hdiv : (1 : ℝ) / 2 < (j : ℝ) / (L_b : ℝ) := by
                  rw [div_lt_div_iff₀ two_pos hLb_pos]; linarith
                linarith
              linarith
          dsimp only [j] at hnot1 hnot2
          simp only [edgeCrossInt, hnot1, hnot2, ↓reduceIte]
        · by_cases hN : i.val < 2 * L_a + L_b
          · rw [hVert_N i.val i.isLt (by omega) hN, hNext_N i.val _ (by omega) hN]
            unfold edgeCrossInt; norm_num
          · rw [hVert_W i.val i.isLt (by omega), hNext_W i.val i.isLt _ (by omega)]
            let j := i.val - (2 * L_a + L_b)
            have hlt_ba : y_W (j + 1) < y_W j := hyW_lt (Nat.lt_succ_self j)
            have hnot1 : ¬ (y_W j ≤ 0 ∧ 0 < y_W (j + 1)) := by
              rintro ⟨hA, hB⟩; linarith
            have hdiff : y_W j - y_W (j + 1) = 1 / (L_b : ℝ) := by
              dsimp [y_W]; push_cast; ring
            have hnot_x : ¬ (((0 : ℝ) - -(1 / 2 : ℝ)) * (y_W j - y_W (j + 1)) <
                (-(1 / 2 : ℝ) - -(1 / 2 : ℝ)) * ((0 : ℝ) - y_W (j + 1))) := by
              rw [hdiff]; linarith
            dsimp only [j] at hnot1 hnot_x
            simp only [edgeCrossInt, hnot1, hnot_x, ↓reduceIte, ite_self]
    rw [hCross_star, Finset.sum_eq_zero hCross_other, add_zero]

  have hWeak : IsWeakConvexCCW Q := by
    refine ⟨hSimple, ?_, ?_, ⟨(0, 0), hPos0, hwRay0⟩⟩
    · intro i p hpC
      rw [hHull] at hpC
      exact (hHalfIff p).mp hpC i
    · rw [hHull]
      ext p
      exact hHalfIff p

  
  let revRefl : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun e => ((-e.2.1, e.2.2), (-e.1.1, e.1.2))
  let D := polyDirEdges Q
  have hD_len : D.length = Q.length := by simp [D, polyDirEdges]
  have hD_get : ∀ (i : ℕ) (hi : i < D.length),
      D[i]'hi = (Q[i]'(hD_len ▸ hi), Q[(i + 1) % Q.length]'(Nat.mod_lt _ hLen_pos)) := by
    intro i hi
    simp only [D, polyDirEdges, List.getElem_map, List.getElem_finRange]
    rfl
  have hrefl_S : ∀ r : ℕ, r ≤ L_a → -x_S r = x_S (L_a - r) := by
    intro r hr; dsimp [x_S]; rw [Nat.cast_sub hr]; field_simp [hLa_ne]; ring
  have hrefl_N : ∀ r : ℕ, r ≤ L_a → -x_N r = x_N (L_a - r) := by
    intro r hr; dsimp [x_N]; rw [Nat.cast_sub hr]; field_simp [hLa_ne]; ring
  have hrefl_EW : ∀ r : ℕ, r ≤ L_b → y_E r = y_W (L_b - r) := by
    intro r hr; dsimp [y_E, y_W]; rw [Nat.cast_sub hr]; field_simp [hLb_ne]; ring
  have hrefl_WE : ∀ r : ℕ, r ≤ L_b → y_W r = y_E (L_b - r) := by
    intro r hr; dsimp [y_E, y_W]; rw [Nat.cast_sub hr]; field_simp [hLb_ne]; ring

  have hTwoRev : D.map revRefl = (D.take L_a).reverse ++ (D.drop L_a).reverse := by
    have hTake_len : (D.take L_a).length = L_a := by
      rw [List.length_take, hD_len, hLen]; omega
    have hDrop_len : (D.drop L_a).length = Q.length - L_a := by
      rw [List.length_drop, hD_len]
    refine List.ext_getElem ?_ ?_
    · rw [List.length_map, List.length_append, List.length_reverse, List.length_reverse,
          hTake_len, hDrop_len, hD_len]
      omega
    · intro i hiL hiR
      rw [List.getElem_map]
      have hiD : i < D.length := by rwa [List.length_map] at hiL
      have hiQ : i < Q.length := hD_len ▸ hiD
      by_cases hS : i < L_a
      · rw [List.getElem_append_left (by rw [List.length_reverse, hTake_len]; exact hS),
            List.getElem_reverse (by rw [List.length_reverse, hTake_len]; exact hS)]
        simp only [hTake_len, List.getElem_take]
        have htQ : L_a - 1 - i < Q.length := by omega
        have htD : L_a - 1 - i < D.length := by omega
        rw [hD_get i hiD, hD_get (L_a - 1 - i) htD,
            hVert_S i hiQ hS, hNext_S i _ hS,
            hVert_S (L_a - 1 - i) htQ (by omega), hNext_S (L_a - 1 - i) _ (by omega)]
        dsimp [revRefl]
        rw [hrefl_S (i + 1) (by omega), hrefl_S i (by omega),
            show L_a - (i + 1) = L_a - 1 - i by omega,
            show L_a - 1 - i + 1 = L_a - i by omega]
      · rw [List.getElem_append_right (by rw [List.length_reverse, hTake_len]; omega)]
        simp only [List.length_reverse, hTake_len]
        rw [List.getElem_reverse (by rw [List.length_reverse, hDrop_len]; omega)]
        simp only [hDrop_len, List.getElem_drop]
        let t : ℕ := Q.length + L_a - 1 - i
        have ht_eq : L_a + (Q.length - L_a - 1 - (i - L_a)) = t := by dsimp [t]; omega
        have htD : t < D.length := by dsimp [t]; omega
        have htQ : t < Q.length := by dsimp [t]; omega
        have hD_idx : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < D.length) (h₂ : k₂ < D.length),
            k₁ = k₂ → D[k₁]'h₁ = D[k₂]'h₂ := by rintro _ _ _ _ rfl; rfl
        rw [hD_idx _ t _ htD ht_eq, hD_get i hiD, hD_get t htD]
        by_cases hE : i < L_a + L_b
        · rw [hVert_E i hiQ (by omega) hE, hNext_E i _ (by omega) hE,
              hVert_W t htQ (by dsimp [t]; omega), hNext_W t htQ _ (by dsimp [t]; omega)]
          dsimp [revRefl]
          rw [hrefl_EW (i - L_a + 1) (by omega), hrefl_EW (i - L_a) (by omega),
              show L_b - (i - L_a + 1) = t - (2 * L_a + L_b) by dsimp [t]; omega,
              show L_b - (i - L_a) = t - (2 * L_a + L_b) + 1 by dsimp [t]; omega]
        · by_cases hN : i < 2 * L_a + L_b
          · rw [hVert_N i hiQ (by omega) hN, hNext_N i _ (by omega) hN,
                hVert_N t htQ (by dsimp [t]; omega) (by dsimp [t]; omega),
                hNext_N t _ (by dsimp [t]; omega) (by dsimp [t]; omega)]
            dsimp [revRefl]
            rw [hrefl_N (i - (L_a + L_b) + 1) (by omega),
                hrefl_N (i - (L_a + L_b)) (by omega),
                show L_a - (i - (L_a + L_b) + 1) = t - (L_a + L_b) by dsimp [t]; omega,
                show L_a - (i - (L_a + L_b)) = t - (L_a + L_b) + 1 by dsimp [t]; omega]
          · rw [hVert_W i hiQ (by omega), hNext_W i hiQ _ (by omega),
                hVert_E t htQ (by dsimp [t]; omega) (by dsimp [t]; omega),
                hNext_E t _ (by dsimp [t]; omega) (by dsimp [t]; omega)]
            dsimp [revRefl]
            rw [hrefl_WE (i - (2 * L_a + L_b) + 1) (by omega),
                hrefl_WE (i - (2 * L_a + L_b)) (by omega),
                show L_b - (i - (2 * L_a + L_b) + 1) = t - L_a by dsimp [t]; omega,
                show L_b - (i - (2 * L_a + L_b)) = t - L_a + 1 by dsimp [t]; omega]
            norm_num

  have hPerm : (D.map revRefl).Perm D := by
    rw [hTwoRev]
    exact ((List.reverse_perm (D.take L_a)).append
      (List.reverse_perm (D.drop L_a))).trans (List.Perm.of_eq (List.take_append_drop L_a D))

  exact ⟨hLen, hWeak, hHull, hEdgeSet, hPerm⟩


theorem fc1tp_mid_subdiv_once_conforming_step : ∀ (A B : ℕ) (B_len : ℝ) (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      3 ≤ A → 3 ≤ B →
      convexHull ℝ {q : ℝ × ℝ | q ∈ fc1tpSymmSqPoly A B} = closedSquare2 (1 / 2) →
      convexHull ℝ {q : ℝ × ℝ | q ∈ fc1tpSymmSqPoly (2 * A) (2 * B)} = closedSquare2 (1 / 2) →
      IsConformingPolyTri2D (fc1tpSymmSqPoly A B) pTris →
      (∀ T ∈ pTris,
        |(T.2.1 - T.1).1| ≤ B_len ∧ |(T.2.1 - T.1).2| ≤ B_len ∧
        |(T.2.2 - T.1).1| ≤ B_len ∧ |(T.2.2 - T.1).2| ≤ B_len ∧
        |(T.2.2 - T.2.1).1| ≤ B_len ∧ |(T.2.2 - T.2.1).2| ≤ B_len) →
      let pTris' := fc1tpMidSubdivOnce pTris
      IsConformingPolyTri2D (fc1tpSymmSqPoly (2 * A) (2 * B)) pTris' ∧
      (∀ T' ∈ pTris',
        |(T'.2.1 - T'.1).1| ≤ B_len / 2 ∧ |(T'.2.1 - T'.1).2| ≤ B_len / 2 ∧
        |(T'.2.2 - T'.1).1| ≤ B_len / 2 ∧ |(T'.2.2 - T'.1).2| ≤ B_len / 2 ∧
        |(T'.2.2 - T'.2.1).1| ≤ B_len / 2 ∧ |(T'.2.2 - T'.2.1).2| ≤ B_len / 2) ∧
      (∀ T' ∈ pTris', ∃ T ∈ pTris, triHull2D T' ⊆ triHull2D T) :=
by
  intro A B B_len pTris hA hB hHull1 hHull2 hConf hBnd
  obtain ⟨hDet, hVertsNe, hInter, hDisj, hCov, _hBdrySeg, ⟨intEdges, hPerm⟩⟩ := hConf
  let split4 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun T =>
    let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
    let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
    let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
    [(T.1, m01, m20), (m01, T.2.1, m12), (m20, m12, T.2.2), (m12, m20, m01)]

  
  have hGetCongr : ∀ {α : Type} (L : List α) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro _ _ _ _ _ _ rfl; rfl

  have hFlatMapBlock : ∀ {α β : Type} (K : ℕ) (hK : 0 < K) (L : List α) (g : α → List β),
      (∀ x ∈ L, (g x).length = K) →
      (L.flatMap g).length = K * L.length ∧
      ∀ (r : ℕ) (hr : r < (L.flatMap g).length),
        ∃ (hi : r / K < L.length) (hm : r % K < (g (L[r / K]'hi)).length),
          (L.flatMap g)[r]'hr = (g (L[r / K]'hi))[r % K]'hm := by
    intro α β K hK L g
    induction L with
    | nil =>
      intro _
      refine ⟨by simp, fun r hr => ?_⟩
      simp at hr
    | cons x xs ih =>
      intro hlen
      have hx : (g x).length = K := hlen x List.mem_cons_self
      obtain ⟨ih_len, ih_get⟩ := ih (fun y hy => hlen y (List.mem_cons_of_mem x hy))
      have hlen_cons : ((x :: xs).flatMap g).length = K * (x :: xs).length := by
        rw [List.flatMap_cons, List.length_append, hx, ih_len, List.length_cons]
        ring
      refine ⟨hlen_cons, fun r hr => ?_⟩
      by_cases hrK : r < K
      · have hdiv0 : r / K = 0 := Nat.div_eq_of_lt hrK
        have hmod : r % K = r := Nat.mod_eq_of_lt hrK
        have hi : r / K < (x :: xs).length := by simp [hdiv0]
        have hx_eq : (x :: xs)[r / K]'hi = x := by simp [hdiv0]
        have hm : r % K < (g ((x :: xs)[r / K]'hi)).length := by rw [hx_eq, hx, hmod]; exact hrK
        refine ⟨hi, hm, ?_⟩
        have hr_gx : r < (g x).length := by omega
        have h1 : ((x :: xs).flatMap g)[r]'hr = (g x)[r]'hr_gx := by
          simp only [List.flatMap_cons]
          exact List.getElem_append_left hr_gx
        rw [h1]
        revert hm
        rw [hx_eq]
        intro hm'
        exact hGetCongr (g x) r (r % K) hr_gx hm' hmod.symm
      · have hKr : K ≤ r := Nat.le_of_not_lt hrK
        let r' : ℕ := r - K
        have hr_eq : r = r' + K := (Nat.sub_add_cancel hKr).symm
        have hdiv : r / K = r' / K + 1 := by rw [hr_eq, Nat.add_div_right r' hK]
        have hmod : r % K = r' % K := by rw [hr_eq, Nat.add_mod_right]
        have hr'_lt : r' < (xs.flatMap g).length := by
          rw [ih_len]
          rw [hlen_cons, List.length_cons] at hr
          dsimp [r']
          have : K * (xs.length + 1) = K * xs.length + K := by ring
          omega
        obtain ⟨hi', hm', hget'⟩ := ih_get r' hr'_lt
        have hi : r / K < (x :: xs).length := by
          rw [hdiv, List.length_cons]
          omega
        have hxs_eq : (x :: xs)[r / K]'hi = xs[r' / K]'hi' := by
          have hidx : (x :: xs)[r' / K + 1]'(by simp; omega) = xs[r' / K]'hi' := rfl
          rw [← hidx]
          exact hGetCongr (x :: xs) (r / K) (r' / K + 1) hi _ hdiv
        have hm : r % K < (g ((x :: xs)[r / K]'hi)).length := by
          rw [hxs_eq, hmod]; exact hm'
        refine ⟨hi, hm, ?_⟩
        have hgx_le : (g x).length ≤ r := by omega
        have hr_sub_lt : r - (g x).length < (xs.flatMap g).length := by
          rw [hx]; exact hr'_lt
        have h1 : ((x :: xs).flatMap g)[r]'hr = (xs.flatMap g)[r - (g x).length]'hr_sub_lt := by
          simp only [List.flatMap_cons]
          exact List.getElem_append_right hgx_le
        have h2 : (xs.flatMap g)[r - (g x).length]'hr_sub_lt = (xs.flatMap g)[r']'hr'_lt :=
          hGetCongr (xs.flatMap g) (r - (g x).length) r' hr_sub_lt hr'_lt (by rw [hx])
        rw [h1, h2, hget']
        revert hm
        rw [hxs_eq]
        intro hm2
        exact hGetCongr (g (xs[r' / K]'hi')) (r' % K) (r % K) hm' hm2 hmod.symm

  
  have hComb2Hull : ∀ {S : Set (ℝ × ℝ)} {x y : ℝ × ℝ},
      x ∈ S → y ∈ S → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ∈ convexHull ℝ S := by
    intro S x y hx hy a b ha hb hab
    exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hx) (subset_convexHull ℝ S hy) ha hb hab

  have hComb3Mem : ∀ {S : Set (ℝ × ℝ)}, Convex ℝ S →
      ∀ {x₀ x₁ x₂ : ℝ × ℝ}, x₀ ∈ S → x₁ ∈ S → x₂ ∈ S →
      ∀ {c₀ c₁ c₂ : ℝ}, 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      c₀ • x₀ + c₁ • x₁ + c₂ • x₂ ∈ S := by
    intro S hConv x₀ x₁ x₂ hx₀ hx₁ hx₂ c₀ c₁ c₂ hc₀ hc₁ hc₂ hsum
    by_cases h12 : c₁ + c₂ = 0
    · have hc₁0 : c₁ = 0 := by linarith
      have hc₂0 : c₂ = 0 := by linarith
      have hc₀1 : c₀ = 1 := by linarith
      subst hc₁0 hc₂0 hc₀1
      simpa using hx₀
    · have h12_pos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hy : (c₁ / (c₁ + c₂)) • x₁ + (c₂ / (c₁ + c₂)) • x₂ ∈ S :=
        hConv hx₁ hx₂ (div_nonneg hc₁ (le_of_lt h12_pos))
          (div_nonneg hc₂ (le_of_lt h12_pos)) (by field_simp [h12])
      have hmem : c₀ • x₀ + (c₁ + c₂) • ((c₁ / (c₁ + c₂)) • x₁ + (c₂ / (c₁ + c₂)) • x₂) ∈ S :=
        hConv hx₀ hy hc₀ (le_of_lt h12_pos) (by linarith)
      have heq : c₀ • x₀ + (c₁ + c₂) • ((c₁ / (c₁ + c₂)) • x₁ + (c₂ / (c₁ + c₂)) • x₂) =
          c₀ • x₀ + c₁ • x₁ + c₂ • x₂ := by
        ext <;> simp <;> field_simp [h12] <;> ring
      rwa [heq] at hmem

  have hInterHullSup : ∀ (U₁ U₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) ⊆ triHull2D U₁ ∩ triHull2D U₂ := by
    intro U₁ U₂
    refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    intro x hx
    exact ⟨subset_convexHull ℝ _ hx.1, subset_convexHull ℝ _ hx.2⟩

  have hBaryProps : ∀ (W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (W.2.1 - W.1) (W.2.2 - W.1) →
      (∀ p : ℝ × ℝ, pcr_bary0 W p + pcr_bary1 W p + pcr_bary2 W p = 1) ∧
      (∀ p : ℝ × ℝ, pcr_bary0 W p • W.1 + pcr_bary1 W p • W.2.1 + pcr_bary2 W p • W.2.2 = p) ∧
      (∀ (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        let p := c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2
        pcr_bary0 W p = c₀ ∧ pcr_bary1 W p = c₁ ∧ pcr_bary2 W p = c₂) ∧
      (∀ p : ℝ × ℝ, p ∈ triHull2D W ↔
        (0 ≤ pcr_bary0 W p ∧ 0 ≤ pcr_bary1 W p ∧ 0 ≤ pcr_bary2 W p)) ∧
      (interior (triHull2D W)).Nonempty ∧
      (∀ p : ℝ × ℝ, p ∈ interior (triHull2D W) →
        0 < pcr_bary0 W p ∧ 0 < pcr_bary1 W p ∧ 0 < pcr_bary2 W p) := by
    intro W hDW
    let D : ℝ := det2D (W.2.1 - W.1) (W.2.2 - W.1)
    have hDne : D ≠ 0 := ne_of_gt hDW
    have hSum : ∀ p : ℝ × ℝ, pcr_bary0 W p + pcr_bary1 W p + pcr_bary2 W p = 1 := by
      intro p; unfold pcr_bary0; ring
    have hRec : ∀ p : ℝ × ℝ,
        pcr_bary0 W p • W.1 + pcr_bary1 W p • W.2.1 + pcr_bary2 W p • W.2.2 = p := by
      intro p
      have hμ1D : pcr_bary1 W p * D = det2D (p - W.1) (W.2.2 - W.1) :=
        div_mul_cancel₀ _ hDne
      have hμ2D : pcr_bary2 W p * D = det2D (W.2.1 - W.1) (p - W.1) :=
        div_mul_cancel₀ _ hDne
      have hμ0D : pcr_bary0 W p * D = D - pcr_bary1 W p * D - pcr_bary2 W p * D := by
        unfold pcr_bary0; ring
      ext
      · apply mul_right_cancel₀ hDne
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc (pcr_bary0 W p * W.1.1 + pcr_bary1 W p * W.2.1.1 + pcr_bary2 W p * W.2.2.1) * D
            = (pcr_bary0 W p * D) * W.1.1 + (pcr_bary1 W p * D) * W.2.1.1 +
                (pcr_bary2 W p * D) * W.2.2.1 := by ring
          _ = p.1 * D := by
              rw [hμ0D, hμ1D, hμ2D]
              dsimp [D, det2D]
              ring
      · apply mul_right_cancel₀ hDne
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc (pcr_bary0 W p * W.1.2 + pcr_bary1 W p * W.2.1.2 + pcr_bary2 W p * W.2.2.2) * D
            = (pcr_bary0 W p * D) * W.1.2 + (pcr_bary1 W p * D) * W.2.1.2 +
                (pcr_bary2 W p * D) * W.2.2.2 := by ring
          _ = p.2 * D := by
              rw [hμ0D, hμ1D, hμ2D]
              dsimp [D, det2D]
              ring
    have hAff : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        pcr_bary0 W (a • x + b • y) = a * pcr_bary0 W x + b * pcr_bary0 W y ∧
        pcr_bary1 W (a • x + b • y) = a * pcr_bary1 W x + b * pcr_bary1 W y ∧
        pcr_bary2 W (a • x + b • y) = a * pcr_bary2 W x + b * pcr_bary2 W y := by
      intro x y a b hab
      have hb : b = 1 - a := by linarith
      subst hb
      have h1 : pcr_bary1 W (a • x + (1 - a) • y) =
          a * pcr_bary1 W x + (1 - a) * pcr_bary1 W y := by
        have hnum : det2D (a • x + (1 - a) • y - W.1) (W.2.2 - W.1) =
            a * det2D (x - W.1) (W.2.2 - W.1) + (1 - a) * det2D (y - W.1) (W.2.2 - W.1) := by
          dsimp [det2D]; ring
        unfold pcr_bary1
        change det2D (a • x + (1 - a) • y - W.1) (W.2.2 - W.1) / D =
          a * (det2D (x - W.1) (W.2.2 - W.1) / D) + (1 - a) * (det2D (y - W.1) (W.2.2 - W.1) / D)
        rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
      have h2 : pcr_bary2 W (a • x + (1 - a) • y) =
          a * pcr_bary2 W x + (1 - a) * pcr_bary2 W y := by
        have hnum : det2D (W.2.1 - W.1) (a • x + (1 - a) • y - W.1) =
            a * det2D (W.2.1 - W.1) (x - W.1) + (1 - a) * det2D (W.2.1 - W.1) (y - W.1) := by
          dsimp [det2D]; ring
        unfold pcr_bary2
        change det2D (W.2.1 - W.1) (a • x + (1 - a) • y - W.1) / D =
          a * (det2D (W.2.1 - W.1) (x - W.1) / D) + (1 - a) * (det2D (W.2.1 - W.1) (y - W.1) / D)
        rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
      have h0 : pcr_bary0 W (a • x + (1 - a) • y) =
          a * pcr_bary0 W x + (1 - a) * pcr_bary0 W y := by
        unfold pcr_bary0; rw [h1, h2]; ring
      exact ⟨h0, h1, h2⟩
    have hUniq : ∀ (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        let p := c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2
        pcr_bary0 W p = c₀ ∧ pcr_bary1 W p = c₁ ∧ pcr_bary2 W p = c₂ := by
      intro c₀ c₁ c₂ hc
      have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
      dsimp only
      have h1 : pcr_bary1 W (c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2) = c₁ := by
        have hnum : det2D (c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2 - W.1) (W.2.2 - W.1) = c₁ * D := by
          rw [hc₀]; dsimp [D, det2D]; ring
        unfold pcr_bary1
        change det2D (c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2 - W.1) (W.2.2 - W.1) / D = c₁
        rw [hnum, mul_div_cancel_right₀ c₁ hDne]
      have h2 : pcr_bary2 W (c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2) = c₂ := by
        have hnum : det2D (W.2.1 - W.1) (c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2 - W.1) = c₂ * D := by
          rw [hc₀]; dsimp [D, det2D]; ring
        unfold pcr_bary2
        change det2D (W.2.1 - W.1) (c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2 - W.1) / D = c₂
        rw [hnum, mul_div_cancel_right₀ c₂ hDne]
      have h0 : pcr_bary0 W (c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2) = c₀ := by
        unfold pcr_bary0; rw [h1, h2]; linarith
      exact ⟨h0, h1, h2⟩
    have hv0 := hUniq 1 0 0 (by norm_num)
    have hv1 := hUniq 0 1 0 (by norm_num)
    have hv2 := hUniq 0 0 1 (by norm_num)
    simp only [one_smul, zero_smul, add_zero, zero_add] at hv0 hv1 hv2
    have hHull : ∀ p : ℝ × ℝ, p ∈ triHull2D W ↔
        (0 ≤ pcr_bary0 W p ∧ 0 ≤ pcr_bary1 W p ∧ 0 ≤ pcr_bary2 W p) := by
      let H : Set (ℝ × ℝ) := {p | 0 ≤ pcr_bary0 W p ∧ 0 ≤ pcr_bary1 W p ∧ 0 ≤ pcr_bary2 W p}
      have hConvH : Convex ℝ H := by
        intro x hx y hy a b ha hb hab
        obtain ⟨ha0, ha1, ha2⟩ := hAff x y a b hab
        exact ⟨by rw [ha0]; nlinarith [hx.1, hy.1],
               by rw [ha1]; nlinarith [hx.2.1, hy.2.1],
               by rw [ha2]; nlinarith [hx.2.2, hy.2.2]⟩
      have hSubH : triHull2D W ⊆ H := by
        refine convexHull_min ?_ hConvH
        rintro p (rfl | rfl | rfl)
        · exact ⟨by linarith [hv0.1], by linarith [hv0.2.1], by linarith [hv0.2.2]⟩
        · exact ⟨by linarith [hv1.1], by linarith [hv1.2.1], by linarith [hv1.2.2]⟩
        · exact ⟨by linarith [hv2.1], by linarith [hv2.2.1], by linarith [hv2.2.2]⟩
      intro p
      constructor
      · exact fun hp => hSubH hp
      · rintro ⟨h0, h1, h2⟩
        rw [← hRec p]
        exact hComb3Mem (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          h0 h1 h2 (hSum p)
    have hCont1 : Continuous (pcr_bary1 W) := by
      unfold pcr_bary1 det2D
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
    have hCont2 : Continuous (pcr_bary2 W) := by
      unfold pcr_bary2 det2D
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
    have hCont0 : Continuous (pcr_bary0 W) :=
      (continuous_const.sub hCont1).sub hCont2
    have hOpenO : IsOpen {p : ℝ × ℝ | 0 < pcr_bary0 W p ∧ 0 < pcr_bary1 W p ∧ 0 < pcr_bary2 W p} :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    have hOSubInt : {p : ℝ × ℝ | 0 < pcr_bary0 W p ∧ 0 < pcr_bary1 W p ∧ 0 < pcr_bary2 W p} ⊆
        interior (triHull2D W) := by
      refine interior_maximal (fun p hp => ?_) hOpenO
      rw [hHull p]
      exact ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩
    have hCent := hUniq (1 / 3) (1 / 3) (1 / 3) (by norm_num)
    have hIntNe : (interior (triHull2D W)).Nonempty :=
      ⟨(1 / 3 : ℝ) • W.1 + (1 / 3 : ℝ) • W.2.1 + (1 / 3 : ℝ) • W.2.2,
       hOSubInt ⟨by linarith [hCent.1], by linarith [hCent.2.1], by linarith [hCent.2.2]⟩⟩
    have hIntPos : ∀ p : ℝ × ℝ, p ∈ interior (triHull2D W) →
        0 < pcr_bary0 W p ∧ 0 < pcr_bary1 W p ∧ 0 < pcr_bary2 W p := by
      intro p hp
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      have hStep : ∀ q : ℝ × ℝ, ∃ δ : ℝ, 0 < δ ∧
          (1 + δ) • p + (-δ) • q ∈ triHull2D W := by
        intro q
        have hden : 0 < ‖p - q‖ + 1 := by linarith [norm_nonneg (p - q)]
        let δ : ℝ := ε / (2 * (‖p - q‖ + 1))
        have hδ : 0 < δ := div_pos hε (by linarith)
        refine ⟨δ, hδ, interior_subset (hBall ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : ((1 + δ) • p + (-δ) • q) - p = δ • (p - q) := by
          ext <;> simp <;> ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        have hle : δ * ‖p - q‖ ≤ δ * (‖p - q‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)
        have heq : δ * (‖p - q‖ + 1) = ε / 2 := by
          dsimp [δ]; field_simp [ne_of_gt hden]
        linarith
      obtain ⟨δ₀, hδ₀, hp₀⟩ := hStep W.1
      obtain ⟨δ₁, hδ₁, hp₁⟩ := hStep W.2.1
      obtain ⟨δ₂, hδ₂, hp₂⟩ := hStep W.2.2
      have hb₀ : 0 ≤ pcr_bary0 W ((1 + δ₀) • p + (-δ₀) • W.1) := ((hHull _).mp hp₀).1
      have hb₁ : 0 ≤ pcr_bary1 W ((1 + δ₁) • p + (-δ₁) • W.2.1) := ((hHull _).mp hp₁).2.1
      have hb₂ : 0 ≤ pcr_bary2 W ((1 + δ₂) • p + (-δ₂) • W.2.2) := ((hHull _).mp hp₂).2.2
      rw [(hAff p W.1 (1 + δ₀) (-δ₀) (by ring)).1, hv0.1] at hb₀
      rw [(hAff p W.2.1 (1 + δ₁) (-δ₁) (by ring)).2.1, hv1.2.1] at hb₁
      rw [(hAff p W.2.2 (1 + δ₂) (-δ₂) (by ring)).2.2, hv2.2.2] at hb₂
      refine ⟨?_, ?_, ?_⟩
      · by_contra hle; push_neg at hle; nlinarith
      · by_contra hle; push_neg at hle; nlinarith
      · by_contra hle; push_neg at hle; nlinarith
    exact ⟨hSum, hRec, hUniq, hHull, hIntNe, hIntPos⟩

  
  have hSingleTri : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (T.1 ≠ T.2.1 ∧ T.2.1 ≠ T.2.2 ∧ T.2.2 ≠ T.1) ∧
      (∀ U ∈ split4 T, 0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) ∧ (interior (triHull2D U)).Nonempty) ∧
      ((|(T.2.1 - T.1).1| ≤ B_len ∧ |(T.2.1 - T.1).2| ≤ B_len ∧
        |(T.2.2 - T.1).1| ≤ B_len ∧ |(T.2.2 - T.1).2| ≤ B_len ∧
        |(T.2.2 - T.2.1).1| ≤ B_len ∧ |(T.2.2 - T.2.1).2| ≤ B_len) →
        ∀ U ∈ split4 T,
          |(U.2.1 - U.1).1| ≤ B_len / 2 ∧ |(U.2.1 - U.1).2| ≤ B_len / 2 ∧
          |(U.2.2 - U.1).1| ≤ B_len / 2 ∧ |(U.2.2 - U.1).2| ≤ B_len / 2 ∧
          |(U.2.2 - U.2.1).1| ≤ B_len / 2 ∧ |(U.2.2 - U.2.1).2| ≤ B_len / 2) ∧
      triHull2D T = {p : ℝ × ℝ | ∃ U ∈ split4 T, p ∈ triHull2D U} ∧
      (∀ (a b : ℕ) (ha : a < (split4 T).length) (hb : b < (split4 T).length),
        a ≠ b →
        Disjoint (interior (triHull2D ((split4 T)[a]'ha)))
                 (interior (triHull2D ((split4 T)[b]'hb)))) ∧
      (∀ U₁ ∈ split4 T, ∀ U₂ ∈ split4 T,
        triHull2D U₁ ∩ triHull2D U₂ = convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂)) ∧
      (∀ w ∈ tri2Verts T, ∀ U ∈ split4 T, w ∈ triHull2D U → w ∈ tri2Verts U) ∧
      (∀ u ∈ tri2Verts T, ∀ w ∈ tri2Verts T, u ≠ w →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ U ∈ split4 T,
        (1 - t) • u + t • w ∈ triHull2D U →
        (1 / 2 : ℝ) • (u + w) ∈ tri2Verts U ∧
        (t < 1 / 2 → u ∈ tri2Verts U) ∧
        (1 / 2 < t → w ∈ tri2Verts U)) := by
    intro T hDT
    obtain ⟨hSumT, hRecT, hUniqT, hHullT, _, _⟩ := hBaryProps T hDT
    let v₀ : ℝ × ℝ := T.1
    let v₁ : ℝ × ℝ := T.2.1
    let v₂ : ℝ × ℝ := T.2.2
    let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (v₀ + v₁)
    let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (v₁ + v₂)
    let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (v₂ + v₀)
    let T₀ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (v₀, m01, m20)
    let T₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (m01, v₁, m12)
    let T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (m20, m12, v₂)
    let T₃ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (m12, m20, m01)
    have hSplitEq : split4 T = [T₀, T₁, T₂, T₃] := rfl
    have hv0_b := hUniqT 1 0 0 (by norm_num)
    have hv1_b := hUniqT 0 1 0 (by norm_num)
    have hv2_b := hUniqT 0 0 1 (by norm_num)
    simp only [one_smul, zero_smul, add_zero, zero_add] at hv0_b hv1_b hv2_b
    have hDistV : v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₂ ≠ v₀ := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h1 := hv0_b.1; change pcr_bary0 T v₀ = 1 at h1
        have h2 := hv1_b.1; change pcr_bary0 T v₁ = 0 at h2
        rw [h] at h1; linarith
      · have h1 := hv1_b.2.1; change pcr_bary1 T v₁ = 1 at h1
        have h2 := hv2_b.2.1; change pcr_bary1 T v₂ = 0 at h2
        rw [h] at h1; linarith
      · have h1 := hv2_b.2.2; change pcr_bary2 T v₂ = 1 at h1
        have h2 := hv0_b.2.2; change pcr_bary2 T v₀ = 0 at h2
        rw [h] at h1; linarith
    have hDet0 : 0 < det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
      have : det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) = (1 / 4 : ℝ) * det2D (v₁ - v₀) (v₂ - v₀) := by
        dsimp [T₀, m01, m20, v₀, v₁, v₂, det2D]; ring
      linarith
    have hDet1 : 0 < det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) := by
      have : det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) = (1 / 4 : ℝ) * det2D (v₁ - v₀) (v₂ - v₀) := by
        dsimp [T₁, m01, m12, v₀, v₁, v₂, det2D]; ring
      linarith
    have hDet2 : 0 < det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) := by
      have : det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) = (1 / 4 : ℝ) * det2D (v₁ - v₀) (v₂ - v₀) := by
        dsimp [T₂, m20, m12, v₀, v₁, v₂, det2D]; ring
      linarith
    have hDet3 : 0 < det2D (T₃.2.1 - T₃.1) (T₃.2.2 - T₃.1) := by
      have : det2D (T₃.2.1 - T₃.1) (T₃.2.2 - T₃.1) = (1 / 4 : ℝ) * det2D (v₁ - v₀) (v₂ - v₀) := by
        dsimp [T₃, m12, m20, m01, v₀, v₁, v₂, det2D]; ring
      linarith
    obtain ⟨_, _, hUniq0, hHull0, hIntNe0, hIntPos0⟩ := hBaryProps T₀ hDet0
    obtain ⟨_, _, hUniq1, hHull1_sub, hIntNe1, hIntPos1⟩ := hBaryProps T₁ hDet1
    obtain ⟨_, _, hUniq2, hHull2_sub, hIntNe2, hIntPos2⟩ := hBaryProps T₂ hDet2
    obtain ⟨_, _, hUniq3, hHull3_sub, hIntNe3, hIntPos3⟩ := hBaryProps T₃ hDet3

    have hDetAndInt : ∀ U ∈ split4 T,
        0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) ∧ (interior (triHull2D U)).Nonempty := by
      intro U hU
      simp only [hSplitEq, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · exact ⟨hDet0, hIntNe0⟩
      · exact ⟨hDet1, hIntNe1⟩
      · exact ⟨hDet2, hIntNe2⟩
      · exact ⟨hDet3, hIntNe3⟩

    have hHalfAbsPos : ∀ {x c : ℝ}, |x| ≤ c → |(1 / 2 : ℝ) * x| ≤ c / 2 := by
      intro x c hx
      rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      linarith
    have hHalfAbsNeg : ∀ {x c : ℝ}, |x| ≤ c → |-(1 / 2 : ℝ) * x| ≤ c / 2 := by
      intro x c hx
      rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      linarith
    have hEdgeBnds : (|(T.2.1 - T.1).1| ≤ B_len ∧ |(T.2.1 - T.1).2| ≤ B_len ∧
        |(T.2.2 - T.1).1| ≤ B_len ∧ |(T.2.2 - T.1).2| ≤ B_len ∧
        |(T.2.2 - T.2.1).1| ≤ B_len ∧ |(T.2.2 - T.2.1).2| ≤ B_len) →
        ∀ U ∈ split4 T,
          |(U.2.1 - U.1).1| ≤ B_len / 2 ∧ |(U.2.1 - U.1).2| ≤ B_len / 2 ∧
          |(U.2.2 - U.1).1| ≤ B_len / 2 ∧ |(U.2.2 - U.1).2| ≤ B_len / 2 ∧
          |(U.2.2 - U.2.1).1| ≤ B_len / 2 ∧ |(U.2.2 - U.2.1).2| ≤ B_len / 2 := by
      rintro ⟨h10x, h10y, h20x, h20y, h21x, h21y⟩ U hU
      simp only [hSplitEq, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · convert hHalfAbsPos h10x using 2; dsimp [T₀, m01, v₀, v₁]; ring
        · convert hHalfAbsPos h10y using 2; dsimp [T₀, m01, v₀, v₁]; ring
        · convert hHalfAbsPos h20x using 2; dsimp [T₀, m20, v₀, v₂]; ring
        · convert hHalfAbsPos h20y using 2; dsimp [T₀, m20, v₀, v₂]; ring
        · convert hHalfAbsPos h21x using 2; dsimp [T₀, m01, m20, v₀, v₁, v₂]; ring
        · convert hHalfAbsPos h21y using 2; dsimp [T₀, m01, m20, v₀, v₁, v₂]; ring
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · convert hHalfAbsPos h10x using 2; dsimp [T₁, m01, v₀, v₁]; ring
        · convert hHalfAbsPos h10y using 2; dsimp [T₁, m01, v₀, v₁]; ring
        · convert hHalfAbsPos h20x using 2; dsimp [T₁, m01, m12, v₀, v₁, v₂]; ring
        · convert hHalfAbsPos h20y using 2; dsimp [T₁, m01, m12, v₀, v₁, v₂]; ring
        · convert hHalfAbsPos h21x using 2; dsimp [T₁, m12, v₁, v₂]; ring
        · convert hHalfAbsPos h21y using 2; dsimp [T₁, m12, v₁, v₂]; ring
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · convert hHalfAbsPos h10x using 2; dsimp [T₂, m20, m12, v₀, v₁, v₂]; ring
        · convert hHalfAbsPos h10y using 2; dsimp [T₂, m20, m12, v₀, v₁, v₂]; ring
        · convert hHalfAbsPos h20x using 2; dsimp [T₂, m20, v₀, v₂]; ring
        · convert hHalfAbsPos h20y using 2; dsimp [T₂, m20, v₀, v₂]; ring
        · convert hHalfAbsPos h21x using 2; dsimp [T₂, m12, v₁, v₂]; ring
        · convert hHalfAbsPos h21y using 2; dsimp [T₂, m12, v₁, v₂]; ring
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · convert hHalfAbsNeg h10x using 2; dsimp [T₃, m12, m20, v₀, v₁, v₂]; ring
        · convert hHalfAbsNeg h10y using 2; dsimp [T₃, m12, m20, v₀, v₁, v₂]; ring
        · convert hHalfAbsNeg h20x using 2; dsimp [T₃, m12, m01, v₀, v₁, v₂]; ring
        · convert hHalfAbsNeg h20y using 2; dsimp [T₃, m12, m01, v₀, v₁, v₂]; ring
        · convert hHalfAbsNeg h21x using 2; dsimp [T₃, m20, m01, v₀, v₁, v₂]; ring
        · convert hHalfAbsNeg h21y using 2; dsimp [T₃, m20, m01, v₀, v₁, v₂]; ring

    
    have hBaryT0 : ∀ p : ℝ × ℝ,
        pcr_bary0 T₀ p = 2 * pcr_bary0 T p - 1 ∧
        pcr_bary1 T₀ p = 2 * pcr_bary1 T p ∧
        pcr_bary2 T₀ p = 2 * pcr_bary2 T p := by
      intro p
      have hs := hSumT p
      have hvec : (2 * pcr_bary0 T p - 1) • T₀.1 + (2 * pcr_bary1 T p) • T₀.2.1 +
          (2 * pcr_bary2 T p) • T₀.2.2 = p := by
        conv_rhs => rw [← hRecT p]
        have h0 : pcr_bary0 T p = 1 - pcr_bary1 T p - pcr_bary2 T p := by linarith
        rw [h0]
        ext <;> simp [T₀, m01, m20, v₀, v₁, v₂] <;> ring
      have hu := hUniq0 (2 * pcr_bary0 T p - 1) (2 * pcr_bary1 T p) (2 * pcr_bary2 T p) (by linarith)
      dsimp only at hu
      rwa [hvec] at hu
    have hBaryT1 : ∀ p : ℝ × ℝ,
        pcr_bary0 T₁ p = 2 * pcr_bary0 T p ∧
        pcr_bary1 T₁ p = 2 * pcr_bary1 T p - 1 ∧
        pcr_bary2 T₁ p = 2 * pcr_bary2 T p := by
      intro p
      have hs := hSumT p
      have hvec : (2 * pcr_bary0 T p) • T₁.1 + (2 * pcr_bary1 T p - 1) • T₁.2.1 +
          (2 * pcr_bary2 T p) • T₁.2.2 = p := by
        conv_rhs => rw [← hRecT p]
        have h1 : pcr_bary1 T p = 1 - pcr_bary0 T p - pcr_bary2 T p := by linarith
        rw [h1]
        ext <;> simp [T₁, m01, m12, v₀, v₁, v₂] <;> ring
      have hu := hUniq1 (2 * pcr_bary0 T p) (2 * pcr_bary1 T p - 1) (2 * pcr_bary2 T p) (by linarith)
      dsimp only at hu
      rwa [hvec] at hu
    have hBaryT2 : ∀ p : ℝ × ℝ,
        pcr_bary0 T₂ p = 2 * pcr_bary0 T p ∧
        pcr_bary1 T₂ p = 2 * pcr_bary1 T p ∧
        pcr_bary2 T₂ p = 2 * pcr_bary2 T p - 1 := by
      intro p
      have hs := hSumT p
      have hvec : (2 * pcr_bary0 T p) • T₂.1 + (2 * pcr_bary1 T p) • T₂.2.1 +
          (2 * pcr_bary2 T p - 1) • T₂.2.2 = p := by
        conv_rhs => rw [← hRecT p]
        have h2 : pcr_bary2 T p = 1 - pcr_bary0 T p - pcr_bary1 T p := by linarith
        rw [h2]
        ext <;> simp [T₂, m20, m12, v₀, v₁, v₂] <;> ring
      have hu := hUniq2 (2 * pcr_bary0 T p) (2 * pcr_bary1 T p) (2 * pcr_bary2 T p - 1) (by linarith)
      dsimp only at hu
      rwa [hvec] at hu
    have hBaryT3 : ∀ p : ℝ × ℝ,
        pcr_bary0 T₃ p = 1 - 2 * pcr_bary0 T p ∧
        pcr_bary1 T₃ p = 1 - 2 * pcr_bary1 T p ∧
        pcr_bary2 T₃ p = 1 - 2 * pcr_bary2 T p := by
      intro p
      have hs := hSumT p
      have hvec : (1 - 2 * pcr_bary0 T p) • T₃.1 + (1 - 2 * pcr_bary1 T p) • T₃.2.1 +
          (1 - 2 * pcr_bary2 T p) • T₃.2.2 = p := by
        conv_rhs => rw [← hRecT p]
        have h0 : pcr_bary0 T p = 1 - pcr_bary1 T p - pcr_bary2 T p := by linarith
        rw [h0]
        ext <;> simp [T₃, m12, m20, m01, v₀, v₁, v₂] <;> ring
      have hu := hUniq3 (1 - 2 * pcr_bary0 T p) (1 - 2 * pcr_bary1 T p) (1 - 2 * pcr_bary2 T p) (by linarith)
      dsimp only at hu
      rwa [hvec] at hu

    have hMem0 : ∀ p : ℝ × ℝ, p ∈ triHull2D T₀ ↔
        (1 / 2 ≤ pcr_bary0 T p ∧ 0 ≤ pcr_bary1 T p ∧ 0 ≤ pcr_bary2 T p) := by
      intro p; rw [hHull0 p, (hBaryT0 p).1, (hBaryT0 p).2.1, (hBaryT0 p).2.2]
      exact ⟨fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, by linarith⟩,
             fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
    have hMem1 : ∀ p : ℝ × ℝ, p ∈ triHull2D T₁ ↔
        (0 ≤ pcr_bary0 T p ∧ 1 / 2 ≤ pcr_bary1 T p ∧ 0 ≤ pcr_bary2 T p) := by
      intro p; rw [hHull1_sub p, (hBaryT1 p).1, (hBaryT1 p).2.1, (hBaryT1 p).2.2]
      exact ⟨fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, by linarith⟩,
             fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
    have hMem2 : ∀ p : ℝ × ℝ, p ∈ triHull2D T₂ ↔
        (0 ≤ pcr_bary0 T p ∧ 0 ≤ pcr_bary1 T p ∧ 1 / 2 ≤ pcr_bary2 T p) := by
      intro p; rw [hHull2_sub p, (hBaryT2 p).1, (hBaryT2 p).2.1, (hBaryT2 p).2.2]
      exact ⟨fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, by linarith⟩,
             fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
    have hMem3 : ∀ p : ℝ × ℝ, p ∈ triHull2D T₃ ↔
        (pcr_bary0 T p ≤ 1 / 2 ∧ pcr_bary1 T p ≤ 1 / 2 ∧ pcr_bary2 T p ≤ 1 / 2) := by
      intro p; rw [hHull3_sub p, (hBaryT3 p).1, (hBaryT3 p).2.1, (hBaryT3 p).2.2]
      exact ⟨fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, by linarith⟩,
             fun ⟨a, b, c⟩ => ⟨by linarith, by linarith, by linarith⟩⟩

    have hPart : triHull2D T = {p : ℝ × ℝ | ∃ U ∈ split4 T, p ∈ triHull2D U} := by
      ext p
      rw [hHullT p, Set.mem_setOf_eq, hSplitEq]
      constructor
      · rintro ⟨h0, h1, h2⟩
        by_cases hc0 : 1 / 2 ≤ pcr_bary0 T p
        · exact ⟨T₀, by simp, (hMem0 p).mpr ⟨hc0, h1, h2⟩⟩
        · by_cases hc1 : 1 / 2 ≤ pcr_bary1 T p
          · exact ⟨T₁, by simp, (hMem1 p).mpr ⟨h0, hc1, h2⟩⟩
          · by_cases hc2 : 1 / 2 ≤ pcr_bary2 T p
            · exact ⟨T₂, by simp, (hMem2 p).mpr ⟨h0, h1, hc2⟩⟩
            · exact ⟨T₃, by simp, (hMem3 p).mpr ⟨by linarith, by linarith, by linarith⟩⟩
      · rintro ⟨U, hU, hpU⟩
        have hs := hSumT p
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
        rcases hU with rfl | rfl | rfl | rfl
        · obtain ⟨a, b, c⟩ := (hMem0 p).mp hpU; exact ⟨by linarith, b, c⟩
        · obtain ⟨a, b, c⟩ := (hMem1 p).mp hpU; exact ⟨a, by linarith, c⟩
        · obtain ⟨a, b, c⟩ := (hMem2 p).mp hpU; exact ⟨a, b, by linarith⟩
        · obtain ⟨a, b, c⟩ := (hMem3 p).mp hpU; exact ⟨by linarith, by linarith, by linarith⟩

    have hInt0 : ∀ p ∈ interior (triHull2D T₀),
        1 / 2 < pcr_bary0 T p ∧ 0 < pcr_bary1 T p ∧ 0 < pcr_bary2 T p := by
      intro p hp
      obtain ⟨a, b, c⟩ := hIntPos0 p hp
      rw [(hBaryT0 p).1] at a; rw [(hBaryT0 p).2.1] at b; rw [(hBaryT0 p).2.2] at c
      exact ⟨by linarith, by linarith, by linarith⟩
    have hInt1 : ∀ p ∈ interior (triHull2D T₁),
        0 < pcr_bary0 T p ∧ 1 / 2 < pcr_bary1 T p ∧ 0 < pcr_bary2 T p := by
      intro p hp
      obtain ⟨a, b, c⟩ := hIntPos1 p hp
      rw [(hBaryT1 p).1] at a; rw [(hBaryT1 p).2.1] at b; rw [(hBaryT1 p).2.2] at c
      exact ⟨by linarith, by linarith, by linarith⟩
    have hInt2 : ∀ p ∈ interior (triHull2D T₂),
        0 < pcr_bary0 T p ∧ 0 < pcr_bary1 T p ∧ 1 / 2 < pcr_bary2 T p := by
      intro p hp
      obtain ⟨a, b, c⟩ := hIntPos2 p hp
      rw [(hBaryT2 p).1] at a; rw [(hBaryT2 p).2.1] at b; rw [(hBaryT2 p).2.2] at c
      exact ⟨by linarith, by linarith, by linarith⟩
    have hInt3 : ∀ p ∈ interior (triHull2D T₃),
        pcr_bary0 T p < 1 / 2 ∧ pcr_bary1 T p < 1 / 2 ∧ pcr_bary2 T p < 1 / 2 := by
      intro p hp
      obtain ⟨a, b, c⟩ := hIntPos3 p hp
      rw [(hBaryT3 p).1] at a; rw [(hBaryT3 p).2.1] at b; rw [(hBaryT3 p).2.2] at c
      exact ⟨by linarith, by linarith, by linarith⟩

    have hIntDisj : ∀ (a b : ℕ) (ha : a < (split4 T).length) (hb : b < (split4 T).length),
        a ≠ b →
        Disjoint (interior (triHull2D ((split4 T)[a]'ha)))
                 (interior (triHull2D ((split4 T)[b]'hb))) := by
      intro a b ha hb hne
      rw [Set.disjoint_left]
      intro p hpa hpb
      have hs := hSumT p
      have ha4 : a < 4 := ha
      have hb4 : b < 4 := hb
      interval_cases a <;> interval_cases b
      · exact hne rfl
      · obtain ⟨a0, a1, a2⟩ := hInt0 p hpa; obtain ⟨b0, b1, b2⟩ := hInt1 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt0 p hpa; obtain ⟨b0, b1, b2⟩ := hInt2 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt0 p hpa; obtain ⟨b0, b1, b2⟩ := hInt3 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt1 p hpa; obtain ⟨b0, b1, b2⟩ := hInt0 p hpb; linarith
      · exact hne rfl
      · obtain ⟨a0, a1, a2⟩ := hInt1 p hpa; obtain ⟨b0, b1, b2⟩ := hInt2 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt1 p hpa; obtain ⟨b0, b1, b2⟩ := hInt3 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt2 p hpa; obtain ⟨b0, b1, b2⟩ := hInt0 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt2 p hpa; obtain ⟨b0, b1, b2⟩ := hInt1 p hpb; linarith
      · exact hne rfl
      · obtain ⟨a0, a1, a2⟩ := hInt2 p hpa; obtain ⟨b0, b1, b2⟩ := hInt3 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt3 p hpa; obtain ⟨b0, b1, b2⟩ := hInt0 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt3 p hpa; obtain ⟨b0, b1, b2⟩ := hInt1 p hpb; linarith
      · obtain ⟨a0, a1, a2⟩ := hInt3 p hpa; obtain ⟨b0, b1, b2⟩ := hInt2 p hpb; linarith
      · exact hne rfl

    
    have hI01 : triHull2D T₀ ∩ triHull2D T₁ ⊆ convexHull ℝ (tri2Verts T₀ ∩ tri2Verts T₁) := by
      rintro p ⟨hp0, hp1⟩
      obtain ⟨a0, a1, a2⟩ := (hMem0 p).mp hp0
      obtain ⟨b0, b1, b2⟩ := (hMem1 p).mp hp1
      have hs := hSumT p
      have h0 : pcr_bary0 T p = 1 / 2 := by linarith
      have h1 : pcr_bary1 T p = 1 / 2 := by linarith
      have h2 : pcr_bary2 T p = 0 := by linarith
      have hp_eq : p = m01 := by
        rw [← hRecT p, h0, h1, h2]
        ext <;> simp [m01, v₀, v₁] <;> ring
      rw [hp_eq]
      exact subset_convexHull ℝ _ ⟨by simp [T₀, tri2Verts], by simp [T₁, tri2Verts]⟩
    have hI02 : triHull2D T₀ ∩ triHull2D T₂ ⊆ convexHull ℝ (tri2Verts T₀ ∩ tri2Verts T₂) := by
      rintro p ⟨hp0, hp2⟩
      obtain ⟨a0, a1, a2⟩ := (hMem0 p).mp hp0
      obtain ⟨b0, b1, b2⟩ := (hMem2 p).mp hp2
      have hs := hSumT p
      have h0 : pcr_bary0 T p = 1 / 2 := by linarith
      have h1 : pcr_bary1 T p = 0 := by linarith
      have h2 : pcr_bary2 T p = 1 / 2 := by linarith
      have hp_eq : p = m20 := by
        rw [← hRecT p, h0, h1, h2]
        ext <;> simp [m20, v₀, v₂] <;> ring
      rw [hp_eq]
      exact subset_convexHull ℝ _ ⟨by simp [T₀, tri2Verts], by simp [T₂, tri2Verts]⟩
    have hI12 : triHull2D T₁ ∩ triHull2D T₂ ⊆ convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
      rintro p ⟨hp1, hp2⟩
      obtain ⟨a0, a1, a2⟩ := (hMem1 p).mp hp1
      obtain ⟨b0, b1, b2⟩ := (hMem2 p).mp hp2
      have hs := hSumT p
      have h0 : pcr_bary0 T p = 0 := by linarith
      have h1 : pcr_bary1 T p = 1 / 2 := by linarith
      have h2 : pcr_bary2 T p = 1 / 2 := by linarith
      have hp_eq : p = m12 := by
        rw [← hRecT p, h0, h1, h2]
        ext <;> simp [m12, v₁, v₂] <;> ring
      rw [hp_eq]
      exact subset_convexHull ℝ _ ⟨by simp [T₁, tri2Verts], by simp [T₂, tri2Verts]⟩
    have hI03 : triHull2D T₀ ∩ triHull2D T₃ ⊆ convexHull ℝ (tri2Verts T₀ ∩ tri2Verts T₃) := by
      rintro p ⟨hp0, hp3⟩
      obtain ⟨a0, a1, a2⟩ := (hMem0 p).mp hp0
      obtain ⟨b0, b1, b2⟩ := (hMem3 p).mp hp3
      have hs := hSumT p
      have h0 : pcr_bary0 T p = 1 / 2 := by linarith
      have h2 : pcr_bary2 T p = 1 / 2 - pcr_bary1 T p := by linarith
      have hp_eq : p = (2 * pcr_bary1 T p) • m01 + (2 * pcr_bary2 T p) • m20 := by
        conv_lhs => rw [← hRecT p]
        rw [h0, h2]
        ext <;> simp [m01, m20, v₀, v₁, v₂] <;> ring
      rw [hp_eq]
      refine hComb2Hull ?_ ?_ (by linarith) (by linarith) (by linarith)
      · exact ⟨by simp [T₀, tri2Verts], by simp [T₃, tri2Verts]⟩
      · exact ⟨by simp [T₀, tri2Verts], by simp [T₃, tri2Verts]⟩
    have hI13 : triHull2D T₁ ∩ triHull2D T₃ ⊆ convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₃) := by
      rintro p ⟨hp1, hp3⟩
      obtain ⟨a0, a1, a2⟩ := (hMem1 p).mp hp1
      obtain ⟨b0, b1, b2⟩ := (hMem3 p).mp hp3
      have hs := hSumT p
      have h1 : pcr_bary1 T p = 1 / 2 := by linarith
      have h2 : pcr_bary2 T p = 1 / 2 - pcr_bary0 T p := by linarith
      have hp_eq : p = (2 * pcr_bary0 T p) • m01 + (2 * pcr_bary2 T p) • m12 := by
        conv_lhs => rw [← hRecT p]
        rw [h1, h2]
        ext <;> simp [m01, m12, v₀, v₁, v₂] <;> ring
      rw [hp_eq]
      refine hComb2Hull ?_ ?_ (by linarith) (by linarith) (by linarith)
      · exact ⟨by simp [T₁, tri2Verts], by simp [T₃, tri2Verts]⟩
      · exact ⟨by simp [T₁, tri2Verts], by simp [T₃, tri2Verts]⟩
    have hI23 : triHull2D T₂ ∩ triHull2D T₃ ⊆ convexHull ℝ (tri2Verts T₂ ∩ tri2Verts T₃) := by
      rintro p ⟨hp2, hp3⟩
      obtain ⟨a0, a1, a2⟩ := (hMem2 p).mp hp2
      obtain ⟨b0, b1, b2⟩ := (hMem3 p).mp hp3
      have hs := hSumT p
      have h2 : pcr_bary2 T p = 1 / 2 := by linarith
      have h1 : pcr_bary1 T p = 1 / 2 - pcr_bary0 T p := by linarith
      have hp_eq : p = (2 * pcr_bary0 T p) • m20 + (2 * pcr_bary1 T p) • m12 := by
        conv_lhs => rw [← hRecT p]
        rw [h2, h1]
        ext <;> simp [m20, m12, v₀, v₁, v₂] <;> ring
      rw [hp_eq]
      refine hComb2Hull ?_ ?_ (by linarith) (by linarith) (by linarith)
      · exact ⟨by simp [T₂, tri2Verts], by simp [T₃, tri2Verts]⟩
      · exact ⟨by simp [T₂, tri2Verts], by simp [T₃, tri2Verts]⟩

    have hWithinInter : ∀ U₁ ∈ split4 T, ∀ U₂ ∈ split4 T,
        triHull2D U₁ ∩ triHull2D U₂ = convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) := by
      intro U₁ hU₁ U₂ hU₂
      refine Set.Subset.antisymm ?_ (hInterHullSup U₁ U₂)
      simp only [hSplitEq, List.mem_cons, List.not_mem_nil, or_false] at hU₁ hU₂
      rcases hU₁ with rfl | rfl | rfl | rfl <;>
        rcases hU₂ with rfl | rfl | rfl | rfl
      · rw [Set.inter_self, Set.inter_self]; exact fun _ h => h
      · exact hI01
      · exact hI02
      · exact hI03
      · rw [Set.inter_comm (triHull2D T₁), Set.inter_comm (tri2Verts T₁)]; exact hI01
      · rw [Set.inter_self, Set.inter_self]; exact fun _ h => h
      · exact hI12
      · exact hI13
      · rw [Set.inter_comm (triHull2D T₂), Set.inter_comm (tri2Verts T₂)]; exact hI02
      · rw [Set.inter_comm (triHull2D T₂), Set.inter_comm (tri2Verts T₂)]; exact hI12
      · rw [Set.inter_self, Set.inter_self]; exact fun _ h => h
      · exact hI23
      · rw [Set.inter_comm (triHull2D T₃), Set.inter_comm (tri2Verts T₃)]; exact hI03
      · rw [Set.inter_comm (triHull2D T₃), Set.inter_comm (tri2Verts T₃)]; exact hI13
      · rw [Set.inter_comm (triHull2D T₃), Set.inter_comm (tri2Verts T₃)]; exact hI23
      · rw [Set.inter_self, Set.inter_self]; exact fun _ h => h

    
    have hTrace0 : ∀ w ∈ tri2Verts T, ∀ U ∈ split4 T, w ∈ triHull2D U → w ∈ tri2Verts U := by
      rintro w (rfl | rfl | rfl) U hU hwU <;>
        simp only [hSplitEq, List.mem_cons, List.not_mem_nil, or_false] at hU <;>
        rcases hU with rfl | rfl | rfl | rfl
      · simp [T₀, v₀, tri2Verts]
      · exfalso; obtain ⟨_, h1, _⟩ := (hMem1 T.1).mp hwU; linarith [hv0_b.2.1]
      · exfalso; obtain ⟨_, _, h2⟩ := (hMem2 T.1).mp hwU; linarith [hv0_b.2.2]
      · exfalso; obtain ⟨h0, _, _⟩ := (hMem3 T.1).mp hwU; linarith [hv0_b.1]
      · exfalso; obtain ⟨h0, _, _⟩ := (hMem0 T.2.1).mp hwU; linarith [hv1_b.1]
      · simp [T₁, v₁, tri2Verts]
      · exfalso; obtain ⟨_, _, h2⟩ := (hMem2 T.2.1).mp hwU; linarith [hv1_b.2.2]
      · exfalso; obtain ⟨_, h1, _⟩ := (hMem3 T.2.1).mp hwU; linarith [hv1_b.2.1]
      · exfalso; obtain ⟨h0, _, _⟩ := (hMem0 T.2.2).mp hwU; linarith [hv2_b.1]
      · exfalso; obtain ⟨_, h1, _⟩ := (hMem1 T.2.2).mp hwU; linarith [hv2_b.2.1]
      · simp [T₂, v₂, tri2Verts]
      · exfalso; obtain ⟨_, _, h2⟩ := (hMem3 T.2.2).mp hwU; linarith [hv2_b.2.2]

    
    have hFwd01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ U ∈ split4 T,
        (1 - t) • v₀ + t • v₁ ∈ triHull2D U →
        (1 / 2 : ℝ) • (v₀ + v₁) ∈ tri2Verts U ∧
        (t < 1 / 2 → v₀ ∈ tri2Verts U) ∧
        (1 / 2 < t → v₁ ∈ tri2Verts U) := by
      intro t ht U hU hpU
      let p : ℝ × ℝ := (1 - t) • v₀ + t • v₁
      have hb := hUniqT (1 - t) t 0 (by ring)
      simp only [zero_smul, add_zero] at hb
      change pcr_bary0 T p = 1 - t ∧ pcr_bary1 T p = t ∧ pcr_bary2 T p = 0 at hb
      simp only [hSplitEq, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · obtain ⟨c0, _, _⟩ := (hMem0 p).mp hpU
        exact ⟨by simp [T₀, m01, tri2Verts], fun _ => by simp [T₀, tri2Verts],
               fun hgt => by linarith [hb.1]⟩
      · obtain ⟨_, c1, _⟩ := (hMem1 p).mp hpU
        exact ⟨by simp [T₁, m01, tri2Verts], fun hlt => by linarith [hb.2.1],
               fun _ => by simp [T₁, tri2Verts]⟩
      · obtain ⟨_, _, c2⟩ := (hMem2 p).mp hpU
        exfalso; linarith [hb.2.2]
      · obtain ⟨c0, c1, _⟩ := (hMem3 p).mp hpU
        exact ⟨by simp [T₃, m01, tri2Verts], fun hlt => by linarith [hb.1],
               fun hgt => by linarith [hb.2.1]⟩

    have hFwd12 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ U ∈ split4 T,
        (1 - t) • v₁ + t • v₂ ∈ triHull2D U →
        (1 / 2 : ℝ) • (v₁ + v₂) ∈ tri2Verts U ∧
        (t < 1 / 2 → v₁ ∈ tri2Verts U) ∧
        (1 / 2 < t → v₂ ∈ tri2Verts U) := by
      intro t ht U hU hpU
      let p : ℝ × ℝ := (1 - t) • v₁ + t • v₂
      have hb := hUniqT 0 (1 - t) t (by ring)
      simp only [zero_smul, zero_add] at hb
      change pcr_bary0 T p = 0 ∧ pcr_bary1 T p = 1 - t ∧ pcr_bary2 T p = t at hb
      simp only [hSplitEq, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · obtain ⟨c0, _, _⟩ := (hMem0 p).mp hpU
        exfalso; linarith [hb.1]
      · obtain ⟨_, c1, _⟩ := (hMem1 p).mp hpU
        exact ⟨by simp [T₁, m12, tri2Verts], fun _ => by simp [T₁, tri2Verts],
               fun hgt => by linarith [hb.2.1]⟩
      · obtain ⟨_, _, c2⟩ := (hMem2 p).mp hpU
        exact ⟨by simp [T₂, m12, tri2Verts], fun hlt => by linarith [hb.2.2],
               fun _ => by simp [T₂, tri2Verts]⟩
      · obtain ⟨_, c1, c2⟩ := (hMem3 p).mp hpU
        exact ⟨by simp [T₃, m12, tri2Verts], fun hlt => by linarith [hb.2.1],
               fun hgt => by linarith [hb.2.2]⟩

    have hFwd20 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ U ∈ split4 T,
        (1 - t) • v₂ + t • v₀ ∈ triHull2D U →
        (1 / 2 : ℝ) • (v₂ + v₀) ∈ tri2Verts U ∧
        (t < 1 / 2 → v₂ ∈ tri2Verts U) ∧
        (1 / 2 < t → v₀ ∈ tri2Verts U) := by
      intro t ht U hU hpU
      let p : ℝ × ℝ := (1 - t) • v₂ + t • v₀
      have hb := hUniqT t 0 (1 - t) (by ring)
      have hp_eq : t • T.1 + (0 : ℝ) • T.2.1 + (1 - t) • T.2.2 = p := by
        ext <;> simp [p, v₀, v₂] <;> ring
      dsimp only at hb
      rw [hp_eq] at hb
      simp only [hSplitEq, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · obtain ⟨c0, _, _⟩ := (hMem0 p).mp hpU
        exact ⟨by simp [T₀, m20, tri2Verts], fun hlt => by linarith [hb.1],
               fun _ => by simp [T₀, tri2Verts]⟩
      · obtain ⟨_, c1, _⟩ := (hMem1 p).mp hpU
        exfalso; linarith [hb.2.1]
      · obtain ⟨_, _, c2⟩ := (hMem2 p).mp hpU
        exact ⟨by simp [T₂, m20, tri2Verts], fun _ => by simp [T₂, tri2Verts],
               fun hgt => by linarith [hb.2.2]⟩
      · obtain ⟨c0, _, c2⟩ := (hMem3 p).mp hpU
        exact ⟨by simp [T₃, m20, tri2Verts], fun hlt => by linarith [hb.2.2],
               fun hgt => by linarith [hb.1]⟩

    have hRevEdge : ∀ {a b : ℝ × ℝ},
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ U ∈ split4 T,
          (1 - t) • a + t • b ∈ triHull2D U →
          (1 / 2 : ℝ) • (a + b) ∈ tri2Verts U ∧
          (t < 1 / 2 → a ∈ tri2Verts U) ∧
          (1 / 2 < t → b ∈ tri2Verts U)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ U ∈ split4 T,
          (1 - t) • b + t • a ∈ triHull2D U →
          (1 / 2 : ℝ) • (b + a) ∈ tri2Verts U ∧
          (t < 1 / 2 → b ∈ tri2Verts U) ∧
          (1 / 2 < t → a ∈ tri2Verts U) := by
      intro a b hFwd t ht U hU hpU
      have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hp' : (1 - (1 - t)) • a + (1 - t) • b ∈ triHull2D U := by
        convert hpU using 1; ext <;> simp <;> ring
      obtain ⟨hm, hlt', hgt'⟩ := hFwd (1 - t) ht' U hU hp'
      rw [add_comm b a]
      exact ⟨hm, fun hlt => hgt' (by linarith), fun hgt => hlt' (by linarith)⟩

    have hTrace1 : ∀ u ∈ tri2Verts T, ∀ w ∈ tri2Verts T, u ≠ w →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ U ∈ split4 T,
        (1 - t) • u + t • w ∈ triHull2D U →
        (1 / 2 : ℝ) • (u + w) ∈ tri2Verts U ∧
        (t < 1 / 2 → u ∈ tri2Verts U) ∧
        (1 / 2 < t → w ∈ tri2Verts U) := by
      rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) hne
      · exact absurd rfl hne
      · exact hFwd01
      · exact hRevEdge hFwd20
      · exact hRevEdge hFwd01
      · exact absurd rfl hne
      · exact hFwd12
      · exact hFwd20
      · exact hRevEdge hFwd12
      · exact absurd rfl hne

    exact ⟨hDistV, hDetAndInt, hEdgeBnds, hPart, hIntDisj, hWithinInter, hTrace0, hTrace1⟩

  
  have hEdgesPerm : ∃ intEdges' : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (triDirEdges (fc1tpMidSubdivOnce pTris)).Perm
        (polyDirEdges (fc1tpSymmSqPoly (2 * A) (2 * B)) ++ intEdges' ++
          intEdges'.map Prod.swap) := by
    let subdivDirEdge : ((ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun e =>
      [(e.1, (1 / 2 : ℝ) • (e.1 + e.2)), ((1 / 2 : ℝ) • (e.1 + e.2), e.2)]
    let newIntOf : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun T =>
      let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
      let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
      let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
      [(m01, m20), (m12, m01), (m20, m12)]
    have hOneTriPerm : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (triDirEdges (split4 T)).Perm
          (([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)].flatMap subdivDirEdge) ++
            newIntOf T ++ (newIntOf T).map Prod.swap) := by
      intro T
      let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
      let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
      let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
      change ([(T.1, m01)] ++ [(m01, m20)] ++ [(m20, T.1)] ++
              [(m01, T.2.1)] ++ [(T.2.1, m12)] ++ [(m12, m01)] ++
              [(m20, m12)] ++ [(m12, T.2.2)] ++ [(T.2.2, m20)] ++
              [(m12, m20)] ++ [(m20, m01)] ++ [(m01, m12)]).Perm
             ([(T.1, m01)] ++ [(m01, T.2.1)] ++ [(T.2.1, m12)] ++
              [(m12, T.2.2)] ++ [(T.2.2, m20)] ++ [(m20, T.1)] ++
              [(m01, m20)] ++ [(m12, m01)] ++ [(m20, m12)] ++
              [(m20, m01)] ++ [(m01, m12)] ++ [(m12, m20)])
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add]
      abel
    have hAllTrisPerm : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (triDirEdges (fc1tpMidSubdivOnce L)).Perm
          ((triDirEdges L).flatMap subdivDirEdge ++ L.flatMap newIntOf ++
            (L.flatMap newIntOf).map Prod.swap) := by
      intro L
      induction L with
      | nil => simp [fc1tpMidSubdivOnce, triDirEdges]
      | cons T tl ih =>
        have hLHS : triDirEdges (fc1tpMidSubdivOnce (T :: tl)) =
            triDirEdges (split4 T) ++ triDirEdges (fc1tpMidSubdivOnce tl) := by
          simp only [fc1tpMidSubdivOnce, List.flatMap_cons, triDirEdges, List.flatMap_append]
          rfl
        rw [hLHS]
        have hComb := (hOneTriPerm T).append ih
        refine hComb.trans ?_
        rw [← Multiset.coe_eq_coe]
        have hE : triDirEdges (T :: tl) =
            [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ++ triDirEdges tl := by
          simp [triDirEdges]
        rw [hE]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.map_append, List.append_nil, ← Multiset.coe_add]
        abel
    have hSwapSubdiv : ∀ (es : List ((ℝ × ℝ) × (ℝ × ℝ))),
        ((es.map Prod.swap).flatMap subdivDirEdge).Perm
          ((es.flatMap subdivDirEdge).map Prod.swap) := by
      intro es
      induction es with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append]
        refine List.Perm.append ?_ ih
        dsimp only [subdivDirEdge, Prod.swap]
        simp only [List.map_cons, List.map_nil]
        rw [add_comm e.2 e.1]
        exact List.Perm.swap _ _ []

    
    have hPolySpec : ∀ (La Lb : ℕ),
        let P := fc1tpSymmSqPoly La Lb
        P.length = 2 * La + 2 * Lb ∧
        (∀ (i : ℕ) (hi : i < P.length),
          (i < La → P[i]'hi = (-(1 / 2 : ℝ) + (i : ℝ) / (La : ℝ), -(1 / 2 : ℝ))) ∧
          (La ≤ i ∧ i < La + Lb →
            P[i]'hi = ((1 / 2 : ℝ), -(1 / 2 : ℝ) + ((i - La : ℕ) : ℝ) / (Lb : ℝ))) ∧
          (La + Lb ≤ i ∧ i < 2 * La + Lb →
            P[i]'hi = ((1 / 2 : ℝ) - ((i - (La + Lb) : ℕ) : ℝ) / (La : ℝ), (1 / 2 : ℝ))) ∧
          (2 * La + Lb ≤ i →
            P[i]'hi = (-(1 / 2 : ℝ), (1 / 2 : ℝ) - ((i - (2 * La + Lb) : ℕ) : ℝ) / (Lb : ℝ)))) := by
      intro La Lb
      let S := (List.range La).map (fun k => (-(1 / 2 : ℝ) + (k : ℝ) / (La : ℝ), -(1 / 2 : ℝ)))
      let E := (List.range Lb).map (fun j => ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (j : ℝ) / (Lb : ℝ)))
      let N := (List.range La).map (fun k => ((1 / 2 : ℝ) - (k : ℝ) / (La : ℝ), (1 / 2 : ℝ)))
      let W := (List.range Lb).map (fun j => (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (j : ℝ) / (Lb : ℝ)))
      have hPEq : fc1tpSymmSqPoly La Lb = ((S ++ E) ++ N) ++ W := rfl
      have hLenS : S.length = La := by simp [S]
      have hLenE : E.length = Lb := by simp [E]
      have hLenN : N.length = La := by simp [N]
      have hLenW : W.length = Lb := by simp [W]
      have hLenSE : (S ++ E).length = La + Lb := by simp [hLenS, hLenE]
      have hLenSEN : ((S ++ E) ++ N).length = 2 * La + Lb := by
        rw [List.length_append, hLenSE, hLenN]; omega
      have hLenP : (fc1tpSymmSqPoly La Lb).length = 2 * La + 2 * Lb := by
        rw [hPEq, List.length_append, hLenSEN, hLenW]; omega
      have hRangeCastGet : ∀ (n r : ℕ) (hr : r < ((List.range n).flatMap (fun a : ℕ => [(a : ℝ)])).length),
          ((List.range n).flatMap (fun a : ℕ => [(a : ℝ)]))[r]'hr = (r : ℝ) := by
        intro n r hr
        obtain ⟨_, hGet1⟩ := hFlatMapBlock 1 (by decide) (List.range n)
          (fun a : ℕ => [(a : ℝ)]) (fun (_ : ℕ) _ => rfl)
        obtain ⟨hi1, hm1, hEq1⟩ := hGet1 r hr
        rw [hEq1]
        clear hEq1 hGet1
        have hdiv1 : r / 1 = r := Nat.div_one r
        have hmod1 : r % 1 = 0 := Nat.mod_one r
        revert hm1
        rw [hmod1]
        intro _
        dsimp only [List.getElem_cons_zero]
        have hrg : (List.range n)[r / 1]'hi1 = r / 1 := List.getElem_range hi1
        rw [hrg, hdiv1]
      refine ⟨hLenP, fun i hi => ⟨?_, ?_, ?_, ?_⟩⟩
      · intro hiLa
        have h1 : (((S ++ E) ++ N) ++ W)[i]'(hPEq ▸ hi) = (((S ++ E) ++ N)[i]'(by omega)) :=
          List.getElem_append_left (by omega)
        have h2 : ((S ++ E) ++ N)[i]'(by omega) = (S ++ E)[i]'(by omega) :=
          List.getElem_append_left (by omega)
        have h3 : (S ++ E)[i]'(by omega) = S[i]'(by omega) :=
          List.getElem_append_left (by omega)
        change (((S ++ E) ++ N) ++ W)[i]'(hPEq ▸ hi) = _
        rw [h1, h2, h3]
        simp only [S, List.getElem_map]
        change (-(1 / 2 : ℝ) + ((List.range La).flatMap (fun a : ℕ => [(a : ℝ)]))[i]'_ / (La : ℝ), -(1 / 2 : ℝ)) = _
        rw [hRangeCastGet La i]
      · rintro ⟨hge, hlt⟩
        have h1 : (((S ++ E) ++ N) ++ W)[i]'(hPEq ▸ hi) = (((S ++ E) ++ N)[i]'(by omega)) :=
          List.getElem_append_left (by omega)
        have h2 : ((S ++ E) ++ N)[i]'(by omega) = (S ++ E)[i]'(by omega) :=
          List.getElem_append_left (by omega)
        have h3 : (S ++ E)[i]'(by omega) = E[i - S.length]'(by omega) :=
          List.getElem_append_right (by omega)
        change (((S ++ E) ++ N) ++ W)[i]'(hPEq ▸ hi) = _
        rw [h1, h2, h3]
        have hsub : i - S.length = i - La := by rw [hLenS]
        have he_idx : E[i - S.length]'(by omega) = E[i - La]'(by omega) :=
          hGetCongr E _ _ _ _ hsub
        rw [he_idx]
        simp only [E, List.getElem_map]
        change ((1 / 2 : ℝ), -(1 / 2 : ℝ) + ((List.range Lb).flatMap (fun a : ℕ => [(a : ℝ)]))[i - La]'_ / (Lb : ℝ)) = _
        rw [hRangeCastGet Lb (i - La)]
      · rintro ⟨hge, hlt⟩
        have h1 : (((S ++ E) ++ N) ++ W)[i]'(hPEq ▸ hi) = (((S ++ E) ++ N)[i]'(by omega)) :=
          List.getElem_append_left (by omega)
        have h2 : ((S ++ E) ++ N)[i]'(by omega) = N[i - (S ++ E).length]'(by omega) :=
          List.getElem_append_right (by omega)
        change (((S ++ E) ++ N) ++ W)[i]'(hPEq ▸ hi) = _
        rw [h1, h2]
        have hsub : i - (S ++ E).length = i - (La + Lb) := by rw [hLenSE]
        have hn_idx : N[i - (S ++ E).length]'(by omega) = N[i - (La + Lb)]'(by omega) :=
          hGetCongr N _ _ _ _ hsub
        rw [hn_idx]
        simp only [N, List.getElem_map]
        change ((1 / 2 : ℝ) - ((List.range La).flatMap (fun a : ℕ => [(a : ℝ)]))[i - (La + Lb)]'_ / (La : ℝ), (1 / 2 : ℝ)) = _
        rw [hRangeCastGet La (i - (La + Lb))]
      · intro hge
        have h1 : (((S ++ E) ++ N) ++ W)[i]'(hPEq ▸ hi) = W[i - ((S ++ E) ++ N).length]'(by omega) :=
          List.getElem_append_right (by omega)
        change (((S ++ E) ++ N) ++ W)[i]'(hPEq ▸ hi) = _
        rw [h1]
        have hsub : i - ((S ++ E) ++ N).length = i - (2 * La + Lb) := by rw [hLenSEN]
        have hw_idx : W[i - ((S ++ E) ++ N).length]'(by omega) = W[i - (2 * La + Lb)]'(by omega) :=
          hGetCongr W _ _ _ _ hsub
        rw [hw_idx]
        simp only [W, List.getElem_map]
        change (-(1 / 2 : ℝ), (1 / 2 : ℝ) - ((List.range Lb).flatMap (fun a : ℕ => [(a : ℝ)]))[i - (2 * La + Lb)]'_ / (Lb : ℝ)) = _
        rw [hRangeCastGet Lb (i - (2 * La + Lb))]

    let Q := fc1tpSymmSqPoly A B
    let Q2 := fc1tpSymmSqPoly (2 * A) (2 * B)
    obtain ⟨hLenQ, hGetQ⟩ := hPolySpec A B
    obtain ⟨hLenQ2, hGetQ2⟩ := hPolySpec (2 * A) (2 * B)
    let M : ℕ := 2 * A + 2 * B
    have hM_pos : 0 < M := by omega
    have hAR_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (show A ≠ 0 by omega)
    have hBR_ne : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)

    have hQ2Even : ∀ (i : ℕ) (hi : i < M),
        Q2[2 * i]'(by rw [hLenQ2]; omega) = Q[i]'(by rw [hLenQ]; exact hi) := by
      intro i hi
      have hQi := hGetQ i (by rw [hLenQ]; exact hi)
      have hQ2i := hGetQ2 (2 * i) (by rw [hLenQ2]; omega)
      by_cases h1 : i < A
      · rw [hQi.1 h1, hQ2i.1 (by omega)]
        push_cast; ext <;> dsimp <;> field_simp [hAR_ne]
      · by_cases h2 : i < A + B
        · have hge : A ≤ i := by omega
          rw [hQi.2.1 ⟨hge, h2⟩, hQ2i.2.1 ⟨by omega, by omega⟩]
          have hsub : 2 * i - 2 * A = 2 * (i - A) := by omega
          rw [hsub]; push_cast; ext <;> dsimp <;> field_simp [hBR_ne]
        · by_cases h3 : i < 2 * A + B
          · have hge : A + B ≤ i := by omega
            rw [hQi.2.2.1 ⟨hge, h3⟩, hQ2i.2.2.1 ⟨by omega, by omega⟩]
            have hsub : 2 * i - (2 * A + 2 * B) = 2 * (i - (A + B)) := by omega
            rw [hsub]; push_cast; ext <;> dsimp <;> field_simp [hAR_ne]
          · have hge : 2 * A + B ≤ i := by omega
            rw [hQi.2.2.2 hge, hQ2i.2.2.2 (by omega)]
            have hsub : 2 * i - (2 * (2 * A) + 2 * B) = 2 * (i - (2 * A + B)) := by omega
            rw [hsub]; push_cast; ext <;> dsimp <;> field_simp [hBR_ne]

    have hQ2Odd : ∀ (i : ℕ) (hi : i < M),
        Q2[2 * i + 1]'(by rw [hLenQ2]; omega) =
          (1 / 2 : ℝ) • (Q[i]'(by rw [hLenQ]; exact hi) +
            Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos)) := by
      intro i hi
      have hQi := hGetQ i (by rw [hLenQ]; exact hi)
      have hQ2o := hGetQ2 (2 * i + 1) (by rw [hLenQ2]; omega)
      by_cases h1 : i < A
      · rw [hQi.1 h1, hQ2o.1 (by omega)]
        have hmod : (i + 1) % M = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hNext : Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos) =
            Q[i + 1]'(by rw [hLenQ]; omega) := hGetCongr Q _ _ _ _ hmod
        rw [hNext]
        by_cases h1' : i + 1 < A
        · rw [(hGetQ (i + 1) (by rw [hLenQ]; omega)).1 h1']
          push_cast; ext <;> simp <;> field_simp [hAR_ne] <;> ring
        · have hiA : i + 1 = A := by omega
          have hQA : Q[i + 1]'(by rw [hLenQ]; omega) = ((1 / 2 : ℝ), -(1 / 2 : ℝ)) := by
            rw [(hGetQ (i + 1) (by rw [hLenQ]; omega)).2.1 ⟨by omega, by omega⟩]
            have : i + 1 - A = 0 := by omega
            simp [this]
          rw [hQA]
          have hiR : (i : ℝ) + 1 = (A : ℝ) := by exact_mod_cast hiA
          push_cast; ext <;> simp <;> field_simp [hAR_ne] <;> linarith
      · by_cases h2 : i < A + B
        · have hge : A ≤ i := by omega
          rw [hQi.2.1 ⟨hge, h2⟩, hQ2o.2.1 ⟨by omega, by omega⟩]
          have hsub2 : 2 * i + 1 - 2 * A = 2 * (i - A) + 1 := by omega
          rw [hsub2]
          have hmod : (i + 1) % M = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hNext : Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos) =
              Q[i + 1]'(by rw [hLenQ]; omega) := hGetCongr Q _ _ _ _ hmod
          rw [hNext]
          by_cases h2' : i + 1 < A + B
          · rw [(hGetQ (i + 1) (by rw [hLenQ]; omega)).2.1 ⟨by omega, h2'⟩]
            have hsub1 : i + 1 - A = (i - A) + 1 := by omega
            rw [hsub1]; push_cast; ext <;> simp <;> field_simp [hBR_ne] <;> ring
          · have hjB : (i - A) + 1 = B := by omega
            have hQAB : Q[i + 1]'(by rw [hLenQ]; omega) = ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
              rw [(hGetQ (i + 1) (by rw [hLenQ]; omega)).2.2.1 ⟨by omega, by omega⟩]
              have : i + 1 - (A + B) = 0 := by omega
              simp [this]
            rw [hQAB]
            have hjR : ((i - A : ℕ) : ℝ) + 1 = (B : ℝ) := by exact_mod_cast hjB
            push_cast; ext <;> simp <;> field_simp [hBR_ne] <;> linarith
        · by_cases h3 : i < 2 * A + B
          · have hge : A + B ≤ i := by omega
            rw [hQi.2.2.1 ⟨hge, h3⟩, hQ2o.2.2.1 ⟨by omega, by omega⟩]
            have hsub2 : 2 * i + 1 - (2 * A + 2 * B) = 2 * (i - (A + B)) + 1 := by omega
            rw [hsub2]
            have hmod : (i + 1) % M = i + 1 := Nat.mod_eq_of_lt (by omega)
            have hNext : Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos) =
                Q[i + 1]'(by rw [hLenQ]; omega) := hGetCongr Q _ _ _ _ hmod
            rw [hNext]
            by_cases h3' : i + 1 < 2 * A + B
            · rw [(hGetQ (i + 1) (by rw [hLenQ]; omega)).2.2.1 ⟨by omega, h3'⟩]
              have hsub1 : i + 1 - (A + B) = (i - (A + B)) + 1 := by omega
              rw [hsub1]; push_cast; ext <;> simp <;> field_simp [hAR_ne] <;> ring
            · have hkA : (i - (A + B)) + 1 = A := by omega
              have hQ2AB : Q[i + 1]'(by rw [hLenQ]; omega) = (-(1 / 2 : ℝ), (1 / 2 : ℝ)) := by
                rw [(hGetQ (i + 1) (by rw [hLenQ]; omega)).2.2.2 (by omega)]
                have : i + 1 - (2 * A + B) = 0 := by omega
                simp [this]
              rw [hQ2AB]
              have hkR : ((i - (A + B) : ℕ) : ℝ) + 1 = (A : ℝ) := by exact_mod_cast hkA
              push_cast; ext <;> simp <;> field_simp [hAR_ne] <;> linarith
          · have hge : 2 * A + B ≤ i := by omega
            rw [hQi.2.2.2 hge, hQ2o.2.2.2 (by omega)]
            have hsub2 : 2 * i + 1 - (2 * (2 * A) + 2 * B) = 2 * (i - (2 * A + B)) + 1 := by omega
            rw [hsub2]
            by_cases h4' : i + 1 < M
            · have hmod : (i + 1) % M = i + 1 := Nat.mod_eq_of_lt h4'
              have hNext : Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos) =
                  Q[i + 1]'(by rw [hLenQ]; exact h4') := hGetCongr Q _ _ _ _ hmod
              rw [hNext, (hGetQ (i + 1) (by rw [hLenQ]; exact h4')).2.2.2 (by omega)]
              have hsub1 : i + 1 - (2 * A + B) = (i - (2 * A + B)) + 1 := by omega
              rw [hsub1]; push_cast; ext <;> simp <;> field_simp [hBR_ne] <;> ring
            · have hiM : i + 1 = M := by omega
              have hjB : (i - (2 * A + B)) + 1 = B := by omega
              have hmod : (i + 1) % M = 0 := by rw [hiM, Nat.mod_self]
              have hNext : Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos) =
                  Q[0]'(by rw [hLenQ]; exact hM_pos) := hGetCongr Q _ _ _ _ hmod
              rw [hNext, (hGetQ 0 (by rw [hLenQ]; exact hM_pos)).1 (by omega)]
              simp only [Nat.cast_zero, zero_div, add_zero]
              have hjR : ((i - (2 * A + B) : ℕ) : ℝ) + 1 = (B : ℝ) := by exact_mod_cast hjB
              push_cast; ext <;> simp <;> field_simp [hBR_ne] <;> linarith

    have hPolySubdivEq : (polyDirEdges Q).flatMap subdivDirEdge = polyDirEdges Q2 := by
      obtain ⟨hLenFlat, hGetFlat⟩ :=
        hFlatMapBlock 2 (by decide) (polyDirEdges Q) subdivDirEdge
          (fun (_ : (ℝ × ℝ) × (ℝ × ℝ)) _ => rfl)
      have hLenPDE_Q : (polyDirEdges Q).length = M := by simp [polyDirEdges, Q, hLenQ, M]
      have hLenPDE_Q2 : (polyDirEdges Q2).length = 2 * M := by
        simp [polyDirEdges, Q2, hLenQ2, M]; omega
      refine List.ext_getElem (by rw [hLenFlat, hLenPDE_Q, hLenPDE_Q2]) (fun r hr1 hr2 => ?_)
      obtain ⟨hi, hm, hget⟩ := hGetFlat r hr1
      rw [hget]
      clear hget
      let i : ℕ := r / 2
      have hiM : i < M := by rw [hLenPDE_Q] at hi; exact hi
      have hPDE_i : (polyDirEdges Q)[i]'hi =
          (Q[i]'(by rw [hLenQ]; exact hiM),
           Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos)) := by
        have hfin_i : ((List.finRange Q.length)[i]'(by simp [Q, hLenQ]; exact hiM)).val = i := by
          simp
        have hmod_i : (((List.finRange Q.length)[i]'(by simp [Q, hLenQ]; exact hiM)).val + 1) %
            Q.length = (i + 1) % M := by
          rw [hfin_i]; change (i + 1) % (fc1tpSymmSqPoly A B).length = (i + 1) % M; rw [hLenQ]
        simp only [polyDirEdges, List.getElem_map]
        exact Prod.ext (hGetCongr Q _ _ _ _ hfin_i) (hGetCongr Q _ _ _ _ hmod_i)
      have hPDE2_r : (polyDirEdges Q2)[r]'hr2 =
          (Q2[r]'(by rw [hLenQ2]; omega),
           Q2[(r + 1) % (2 * M)]'(by rw [hLenQ2]; have := Nat.mod_lt (r + 1) (show 0 < 2 * M by omega); omega)) := by
        have hr2M : r < 2 * M := by rw [hLenPDE_Q2] at hr2; exact hr2
        have hfin_r : ((List.finRange Q2.length)[r]'(by simp [Q2, hLenQ2]; omega)).val = r := by
          simp
        have hmod_r : (((List.finRange Q2.length)[r]'(by simp [Q2, hLenQ2]; omega)).val + 1) %
            Q2.length = (r + 1) % (2 * M) := by
          rw [hfin_r]
          change (r + 1) % (fc1tpSymmSqPoly (2 * A) (2 * B)).length = (r + 1) % (2 * M)
          rw [hLenQ2]; congr 1; omega
        simp only [polyDirEdges, List.getElem_map]
        exact Prod.ext (hGetCongr Q2 _ _ _ _ hfin_r) (hGetCongr Q2 _ _ _ _ hmod_r)
      rw [hPDE2_r]
      revert hm
      rw [hPDE_i]
      intro hm2
      rcases Nat.mod_two_eq_zero_or_one r with hrem | hrem
      · have hr_eq : r = 2 * i := by dsimp [i]; omega
        revert hm2; rw [hrem]; intro _
        dsimp only [subdivDirEdge, List.getElem_cons_zero]
        have h1 : Q[i]'(by rw [hLenQ]; exact hiM) = Q2[r]'(by rw [hLenQ2]; omega) := by
          rw [← hQ2Even i hiM]
          exact hGetCongr Q2 (2 * i) r _ _ hr_eq.symm
        have hmod2 : (r + 1) % (2 * M) = 2 * i + 1 := by
          rw [hr_eq]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (1 / 2 : ℝ) • (Q[i]'(by rw [hLenQ]; exact hiM) +
            Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos)) =
            Q2[(r + 1) % (2 * M)]'(by rw [hLenQ2]; have := Nat.mod_lt (r + 1) (show 0 < 2 * M by omega); omega) := by
          rw [← hQ2Odd i hiM]
          exact hGetCongr Q2 (2 * i + 1) ((r + 1) % (2 * M)) _ _ hmod2.symm
        exact Prod.ext h1 h2
      · have hr_eq : r = 2 * i + 1 := by dsimp [i]; omega
        revert hm2; rw [hrem]; intro _
        dsimp only [subdivDirEdge, List.getElem_cons_succ, List.getElem_cons_zero]
        have h1 : (1 / 2 : ℝ) • (Q[i]'(by rw [hLenQ]; exact hiM) +
            Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos)) =
            Q2[r]'(by rw [hLenQ2]; omega) := by
          rw [← hQ2Odd i hiM]
          exact hGetCongr Q2 (2 * i + 1) r _ _ hr_eq.symm
        have hmod2 : (r + 1) % (2 * M) = 2 * ((i + 1) % M) := by
          have : r + 1 = 2 * (i + 1) := by omega
          rw [this, Nat.mul_mod_mul_left 2 (i + 1) M]
        have h2 : Q[(i + 1) % M]'(by rw [hLenQ]; exact Nat.mod_lt _ hM_pos) =
            Q2[(r + 1) % (2 * M)]'(by rw [hLenQ2]; have := Nat.mod_lt (r + 1) (show 0 < 2 * M by omega); omega) := by
          rw [← hQ2Even ((i + 1) % M) (Nat.mod_lt _ hM_pos)]
          exact hGetCongr Q2 (2 * ((i + 1) % M)) ((r + 1) % (2 * M)) _ _ hmod2.symm
        exact Prod.ext h1 h2

    refine ⟨intEdges.flatMap subdivDirEdge ++ pTris.flatMap newIntOf, ?_⟩
    have hP1 := hAllTrisPerm pTris
    have hP2 : ((triDirEdges pTris).flatMap subdivDirEdge).Perm
        ((polyDirEdges Q).flatMap subdivDirEdge ++
          intEdges.flatMap subdivDirEdge ++
          (intEdges.map Prod.swap).flatMap subdivDirEdge) := by
      simpa only [List.flatMap_append, List.append_assoc] using
        hPerm.flatMap (fun _ _ => List.Perm.rfl)
    rw [hPolySubdivEq] at hP2
    have hP3 := hSwapSubdiv intEdges
    refine hP1.trans ?_
    have hMid : ((triDirEdges pTris).flatMap subdivDirEdge ++ pTris.flatMap newIntOf ++
        (pTris.flatMap newIntOf).map Prod.swap).Perm
        ((polyDirEdges Q2 ++ intEdges.flatMap subdivDirEdge ++
          (intEdges.flatMap subdivDirEdge).map Prod.swap) ++
          pTris.flatMap newIntOf ++ (pTris.flatMap newIntOf).map Prod.swap) := by
      refine List.Perm.append (List.Perm.append ?_ List.Perm.rfl) List.Perm.rfl
      exact hP2.trans (List.Perm.append List.Perm.rfl hP3)
    refine hMid.trans ?_
    rw [← Multiset.coe_eq_coe, List.map_append]
    simp only [← Multiset.coe_add]
    abel

  
  let pTris' := fc1tpMidSubdivOnce pTris
  obtain ⟨hLen4, hGet4⟩ :=
    hFlatMapBlock 4 (by decide) pTris split4
      (fun (_ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) _ => rfl)

  have hSubParent : ∀ T' ∈ pTris', ∃ T ∈ pTris, triHull2D T' ⊆ triHull2D T := by
    intro T' hT'
    obtain ⟨T, hT, hU⟩ := List.mem_flatMap.mp hT'
    obtain ⟨_, _, _, hPartT, _, _, _, _⟩ := hSingleTri T (hDet T hT)
    refine ⟨T, hT, fun p hp => ?_⟩
    rw [hPartT]
    exact ⟨T', hU, hp⟩

  have hHalvedBnd : ∀ T' ∈ pTris',
      |(T'.2.1 - T'.1).1| ≤ B_len / 2 ∧ |(T'.2.1 - T'.1).2| ≤ B_len / 2 ∧
      |(T'.2.2 - T'.1).1| ≤ B_len / 2 ∧ |(T'.2.2 - T'.1).2| ≤ B_len / 2 ∧
      |(T'.2.2 - T'.2.1).1| ≤ B_len / 2 ∧ |(T'.2.2 - T'.2.1).2| ≤ B_len / 2 := by
    intro T' hT'
    obtain ⟨T, hT, hU⟩ := List.mem_flatMap.mp hT'
    exact (hSingleTri T (hDet T hT)).2.2.1 (hBnd T hT) T' hU

  have hClause1 : ∀ T' ∈ pTris', 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) := by
    intro T' hT'
    obtain ⟨T, hT, hU⟩ := List.mem_flatMap.mp hT'
    exact ((hSingleTri T (hDet T hT)).2.1 T' hU).1

  have hClause4 : ∀ r s : Fin pTris'.length, r ≠ s →
      Disjoint (interior (triHull2D (pTris'[r.val]'r.isLt)))
               (interior (triHull2D (pTris'[s.val]'s.isLt))) := by
    intro r s hrs
    have hrval_ne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
    obtain ⟨hir, hmr, hgr⟩ := hGet4 r.val r.isLt
    obtain ⟨his, hms, hgs⟩ := hGet4 s.val s.isLt
    change Disjoint (interior (triHull2D ((pTris.flatMap split4)[r.val]'r.isLt)))
                    (interior (triHull2D ((pTris.flatMap split4)[s.val]'s.isLt)))
    rw [hgr, hgs]
    clear hgr hgs
    by_cases hq : r.val / 4 = s.val / 4
    · have hmod_ne : r.val % 4 ≠ s.val % 4 := by
        have h1 := Nat.div_add_mod r.val 4
        have h2 := Nat.div_add_mod s.val 4
        omega
      let T := pTris[r.val / 4]'hir
      have hT_mem : T ∈ pTris := List.getElem_mem hir
      have hTs_eq : pTris[s.val / 4]'his = T := hGetCongr pTris _ _ his hir hq.symm
      revert hms
      rw [hTs_eq]
      intro hms'
      exact (hSingleTri T (hDet T hT_mem)).2.2.2.2.1 (r.val % 4) (s.val % 4) hmr hms' hmod_ne
    · let i₁ : Fin pTris.length := ⟨r.val / 4, hir⟩
      let i₂ : Fin pTris.length := ⟨s.val / 4, his⟩
      have hi_ne : i₁ ≠ i₂ := fun h => hq (congrArg Fin.val h)
      have hDisjP := hDisj i₁ i₂ hi_ne
      have hSub1 : triHull2D ((split4 (pTris[r.val / 4]'hir))[r.val % 4]'hmr) ⊆
          triHull2D (pTris[r.val / 4]'hir) := by
        obtain ⟨_, _, _, hPart1, _, _, _, _⟩ :=
          hSingleTri (pTris[r.val / 4]'hir) (hDet _ (List.getElem_mem hir))
        intro p hp; rw [hPart1]; exact ⟨_, List.getElem_mem hmr, hp⟩
      have hSub2 : triHull2D ((split4 (pTris[s.val / 4]'his))[s.val % 4]'hms) ⊆
          triHull2D (pTris[s.val / 4]'his) := by
        obtain ⟨_, _, _, hPart2, _, _, _, _⟩ :=
          hSingleTri (pTris[s.val / 4]'his) (hDet _ (List.getElem_mem his))
        intro p hp; rw [hPart2]; exact ⟨_, List.getElem_mem hms, hp⟩
      exact Disjoint.mono (interior_mono hSub1) (interior_mono hSub2) hDisjP

  have hClause2 : ∀ r s : Fin pTris'.length, r ≠ s →
      tri2Verts (pTris'[r.val]'r.isLt) ≠ tri2Verts (pTris'[s.val]'s.isLt) := by
    intro r s hrs hEqV
    have hHullEq : triHull2D (pTris'[r.val]'r.isLt) = triHull2D (pTris'[s.val]'s.isLt) :=
      congrArg (convexHull ℝ) hEqV
    have hMem_r : pTris'[r.val]'r.isLt ∈ pTris' := List.getElem_mem r.isLt
    obtain ⟨T, hT, hUr⟩ := List.mem_flatMap.mp hMem_r
    obtain ⟨x, hx⟩ := ((hSingleTri T (hDet T hT)).2.1 _ hUr).2
    have hxs : x ∈ interior (triHull2D (pTris'[s.val]'s.isLt)) := hHullEq ▸ hx
    exact Disjoint.ne_of_mem (hClause4 r s hrs) hx hxs rfl

  
  have hPigeon3 : ∀ {a₀ a₁ a₂ : ℝ × ℝ} {S : Set (ℝ × ℝ)} {b₀ b₁ b₂ : ℝ × ℝ},
      a₀ ≠ a₁ → a₁ ≠ a₂ → a₂ ≠ a₀ →
      S = {b₀, b₁, b₂} →
      a₀ ∈ S → a₁ ∈ S → a₂ ∈ S →
      ({a₀, a₁, a₂} : Set (ℝ × ℝ)) = S := by
    intro a₀ a₁ a₂ S b₀ b₁ b₂ h01 h12 h20 hS ha0 ha1 ha2
    subst hS
    rcases ha0 with rfl | rfl | rfl <;>
      rcases ha1 with rfl | rfl | rfl <;>
      rcases ha2 with rfl | rfl | rfl <;>
      first | exact absurd rfl h01 | exact absurd rfl h12 | exact absurd rfl h20 |
        exact absurd rfl h01.symm | exact absurd rfl h12.symm | exact absurd rfl h20.symm |
        (ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; try tauto)

  have hClause3 : ∀ U₁ ∈ pTris', ∀ U₂ ∈ pTris',
      triHull2D U₁ ∩ triHull2D U₂ = convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) := by
    intro U₁ hU₁_mem U₂ hU₂_mem
    refine Set.Subset.antisymm ?_ (hInterHullSup U₁ U₂)
    obtain ⟨T₁, hT₁, hU₁⟩ := List.mem_flatMap.mp hU₁_mem
    obtain ⟨T₂, hT₂, hU₂⟩ := List.mem_flatMap.mp hU₂_mem
    obtain ⟨hDist1, _, _, hPart1, _, hWithin1, hTr0_1, hTr1_1⟩ := hSingleTri T₁ (hDet T₁ hT₁)
    obtain ⟨_, _, _, hPart2, _, _, hTr0_2, hTr1_2⟩ := hSingleTri T₂ (hDet T₂ hT₂)
    by_cases hEqT : T₁ = T₂
    · subst hEqT
      exact le_of_eq (hWithin1 U₁ hU₁ U₂ hU₂)
    · obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hT₁
      obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp hT₂
      have hk_ne : (⟨k₁, hk₁⟩ : Fin pTris.length) ≠ ⟨k₂, hk₂⟩ := by
        intro h
        exact hEqT (hGetCongr pTris k₁ k₂ hk₁ hk₂ (Fin.mk.inj h))
      have hVNe : tri2Verts (pTris[k₁]'hk₁) ≠ tri2Verts (pTris[k₂]'hk₂) :=
        hVertsNe ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hk_ne
      let P₁ := pTris[k₁]'hk₁
      let P₂ := pTris[k₂]'hk₂
      rintro p ⟨hpU1, hpU2⟩
      have hpP1 : p ∈ triHull2D P₁ := by rw [hPart1]; exact ⟨U₁, hU₁, hpU1⟩
      have hpP2 : p ∈ triHull2D P₂ := by rw [hPart2]; exact ⟨U₂, hU₂, hpU2⟩
      have hpInterP : p ∈ convexHull ℝ (tri2Verts P₁ ∩ tri2Verts P₂) := by
        rw [← hInter P₁ hT₁ P₂ hT₂]; exact ⟨hpP1, hpP2⟩

      have hSingCase : ∀ (w : ℝ × ℝ), tri2Verts P₁ ∩ tri2Verts P₂ = {w} →
          p ∈ convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) := by
        intro w hEqI
        have hpw : p = w := by
          rw [hEqI, convexHull_singleton] at hpInterP
          exact hpInterP
        subst hpw
        have hwI : p ∈ tri2Verts P₁ ∩ tri2Verts P₂ := by rw [hEqI]; exact rfl
        exact subset_convexHull ℝ _ ⟨hTr0_1 p hwI.1 U₁ hU₁ hpU1, hTr0_2 p hwI.2 U₂ hU₂ hpU2⟩

      have hPairCase : ∀ (u w : ℝ × ℝ), u ≠ w →
          tri2Verts P₁ ∩ tri2Verts P₂ = {u, w} →
          p ∈ convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) := by
        intro u w huw hEqI
        have huI : u ∈ tri2Verts P₁ ∩ tri2Verts P₂ := by rw [hEqI]; simp
        have hwI : w ∈ tri2Verts P₁ ∩ tri2Verts P₂ := by rw [hEqI]; simp
        rw [hEqI, convexHull_pair, segment_eq_image] at hpInterP
        rcases hpInterP with ⟨t, ht, hp_eq⟩
        dsimp only at hp_eq
        rw [← hp_eq] at hpU1 hpU2 ⊢
        obtain ⟨hm1, hlt1, hgt1⟩ := hTr1_1 u huI.1 w hwI.1 huw t ht U₁ hU₁ hpU1
        obtain ⟨hm2, hlt2, hgt2⟩ := hTr1_2 u huI.2 w hwI.2 huw t ht U₂ hU₂ hpU2
        let m : ℝ × ℝ := (1 / 2 : ℝ) • (u + w)
        have hm12_mem : m ∈ tri2Verts U₁ ∩ tri2Verts U₂ := ⟨hm1, hm2⟩
        rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
        · have hu12_mem : u ∈ tri2Verts U₁ ∩ tri2Verts U₂ := ⟨hlt1 hlt, hlt2 hlt⟩
          have hrew : (1 - t) • u + t • w = (1 - 2 * t) • u + (2 * t) • m := by
            ext <;> simp [m] <;> ring
          rw [hrew]
          exact hComb2Hull hu12_mem hm12_mem (by linarith [ht.1]) (by linarith [ht.1]) (by ring)
        · have hrew : (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • w = m := by
            ext <;> simp only [m, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> ring
          rw [hrew]
          exact subset_convexHull ℝ _ hm12_mem
        · have hw12_mem : w ∈ tri2Verts U₁ ∩ tri2Verts U₂ := ⟨hgt1 hgt, hgt2 hgt⟩
          have hrew : (1 - t) • u + t • w = (2 - 2 * t) • m + (2 * t - 1) • w := by
            ext <;> simp [m] <;> ring
          rw [hrew]
          exact hComb2Hull hm12_mem hw12_mem (by linarith [ht.2]) (by linarith) (by ring)

      by_cases hb0 : P₁.1 ∈ tri2Verts P₂ <;>
        by_cases hb1 : P₁.2.1 ∈ tri2Verts P₂ <;>
        by_cases hb2 : P₁.2.2 ∈ tri2Verts P₂
      · exfalso
        exact hVNe (hPigeon3 hDist1.1 hDist1.2.1 hDist1.2.2 rfl hb0 hb1 hb2)
      · refine hPairCase P₁.1 P₁.2.1 hDist1.1 ?_
        ext x; simp only [tri2Verts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx2⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx2 hb2
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hb0⟩
          · exact ⟨Or.inr (Or.inl rfl), hb1⟩
      · refine hPairCase P₁.1 P₁.2.2 hDist1.2.2.symm ?_
        ext x; simp only [tri2Verts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx2⟩
          · exact Or.inl rfl
          · exact absurd hx2 hb1
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hb0⟩
          · exact ⟨Or.inr (Or.inr rfl), hb2⟩
      · refine hSingCase P₁.1 ?_
        ext x; simp only [tri2Verts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx2⟩
          · rfl
          · exact absurd hx2 hb1
          · exact absurd hx2 hb2
        · rintro rfl; exact ⟨Or.inl rfl, hb0⟩
      · refine hPairCase P₁.2.1 P₁.2.2 hDist1.2.1 ?_
        ext x; simp only [tri2Verts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx2⟩
          · exact absurd hx2 hb0
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hb1⟩
          · exact ⟨Or.inr (Or.inr rfl), hb2⟩
      · refine hSingCase P₁.2.1 ?_
        ext x; simp only [tri2Verts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx2⟩
          · exact absurd hx2 hb0
          · rfl
          · exact absurd hx2 hb2
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb1⟩
      · refine hSingCase P₁.2.2 ?_
        ext x; simp only [tri2Verts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx2⟩
          · exact absurd hx2 hb0
          · exact absurd hx2 hb1
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hb2⟩
      · exfalso
        have hEmpty : tri2Verts P₁ ∩ tri2Verts P₂ = ∅ := by
          ext x; simp only [tri2Verts, Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨rfl | rfl | rfl, hx2⟩
          · exact hb0 hx2
          · exact hb1 hx2
          · exact hb2 hx2
        rw [hEmpty, convexHull_empty] at hpInterP
        exact hpInterP

  have hClause5 : convexHull ℝ {q : ℝ × ℝ | q ∈ fc1tpSymmSqPoly (2 * A) (2 * B)} =
      {p : ℝ × ℝ | ∃ T' ∈ pTris', p ∈ triHull2D T'} := by
    rw [hHull2, ← hHull1, hCov]
    ext p
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨T, hT, hpT⟩
      rw [(hSingleTri T (hDet T hT)).2.2.2.1] at hpT
      obtain ⟨U, hU, hpU⟩ := hpT
      exact ⟨U, List.mem_flatMap.mpr ⟨T, hT, hU⟩, hpU⟩
    · rintro ⟨U, hU_mem, hpU⟩
      obtain ⟨T, hT, hU⟩ := List.mem_flatMap.mp hU_mem
      refine ⟨T, hT, ?_⟩
      rw [(hSingleTri T (hDet T hT)).2.2.2.1]
      exact ⟨U, hU, hpU⟩

  obtain ⟨intEdges', hPerm'⟩ := hEdgesPerm
  have hClause6 : ∀ r : Fin (fc1tpSymmSqPoly (2 * A) (2 * B)).length,
      ∃ T' ∈ pTris',
        (fc1tpSymmSqPoly (2 * A) (2 * B))[r.val]'r.isLt ∈ tri2Verts T' ∧
        (fc1tpSymmSqPoly (2 * A) (2 * B))[(r.val + 1) %
          (fc1tpSymmSqPoly (2 * A) (2 * B)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) ∈
            tri2Verts T' := by
    intro r
    let Q2 := fc1tpSymmSqPoly (2 * A) (2 * B)
    let e : (ℝ × ℝ) × (ℝ × ℝ) :=
      (Q2[r.val]'r.isLt, Q2[(r.val + 1) % Q2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
    have he_pde : e ∈ polyDirEdges Q2 := by
      dsimp only [polyDirEdges]
      exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    have he_rhs : e ∈ polyDirEdges Q2 ++ intEdges' ++ intEdges'.map Prod.swap :=
      List.mem_append_left _ (List.mem_append_left _ he_pde)
    have he_lhs : e ∈ triDirEdges pTris' := hPerm'.symm.mem_iff.mp he_rhs
    obtain ⟨T', hT', heT'⟩ := List.mem_flatMap.mp he_lhs
    refine ⟨T', hT', ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at heT'
    rcases heT' with h01 | h12 | h20
    · have h1 : Q2[r.val]'r.isLt = T'.1 := congrArg Prod.fst h01
      have h2 : Q2[(r.val + 1) % Q2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = T'.2.1 :=
        congrArg Prod.snd h01
      exact ⟨by rw [h1]; simp [tri2Verts], by rw [h2]; simp [tri2Verts]⟩
    · have h1 : Q2[r.val]'r.isLt = T'.2.1 := congrArg Prod.fst h12
      have h2 : Q2[(r.val + 1) % Q2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = T'.2.2 :=
        congrArg Prod.snd h12
      exact ⟨by rw [h1]; simp [tri2Verts], by rw [h2]; simp [tri2Verts]⟩
    · have h1 : Q2[r.val]'r.isLt = T'.2.2 := congrArg Prod.fst h20
      have h2 : Q2[(r.val + 1) % Q2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = T'.1 :=
        congrArg Prod.snd h20
      exact ⟨by rw [h1]; simp [tri2Verts], by rw [h2]; simp [tri2Verts]⟩

  exact ⟨⟨hClause1, hClause2, hClause3, hClause4, hClause5, hClause6, ⟨intEdges', hPerm'⟩⟩,
         hHalvedBnd, hSubParent⟩


theorem fc1tp_disk_pushforward_periodicity_and_fund_inj : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (L_a L_b N_D : ℕ) (tris_D : List (Finset (Fin N_D))) (cyc_D : List (Fin N_D))
      (π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (pTris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N_D → ℝ)),
      let Q := fc1tpSymmSqPoly L_a L_b
      let Ψ₀ : ℝ × ℝ → (Fin N₁ → ℝ) := fun p => π_gl (Φ p)
      convexHull ℝ {q : ℝ × ℝ | q ∈ Q} = closedSquare2 (1 / 2) →
      polyEdgeSet2D Q = {p : ℝ × ℝ | p ∈ closedSquare2 (1 / 2) ∧ max (|p.1|) (|p.2|) = 1 / 2} →
      IsFC1TPPeriodicCombDisk tris_ori L_a L_b N_D tris_D cyc_D π_gl →
      ConvexDiskParamData N_D tris_D cyc_D Q pTris₀ Φ →
      ContinuousOn Ψ₀ (closedSquare2 (1 / 2)) ∧
      Ψ₀ '' (closedSquare2 (1 / 2)) = surf2Carrier N₁ (tris_ori.map dTriFinset) ∧
      Set.InjOn Ψ₀ fc1tpHalfFundSq ∧
      (∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ₀ (x, -(1 / 2 : ℝ)) = Ψ₀ (x, (1 / 2 : ℝ))) ∧
      (∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ₀ (-(1 / 2 : ℝ), y) = Ψ₀ ((1 / 2 : ℝ), y)) :=
by
  intro N₁ tris_ori L_a L_b N_D tris_D cyc_D π_gl pTris₀ Φ Q Ψ₀ hHull hEdge hDiskPer hConvData
  rcases hDiskPer with ⟨hLa, hLb, hCycLen, _, _, hCarrierπ, _, _, hInjπ, hSN_π, hEW_π⟩
  rcases hConvData with
    ⟨hQLen_raw, _, _, _, _, _, _, _, hContΦ_raw, hInjΦ_raw, hImgΦ_raw, _, hBdryΦ_raw, hSegΦ⟩
  have hQLen : Q.length = cyc_D.length := hQLen_raw
  have hQLen_val : Q.length = 2 * L_a + 2 * L_b := hQLen.trans hCycLen
  have hLa_pos : (0 : ℝ) < (L_a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLb_pos : (0 : ℝ) < (L_b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLa_ne : (L_a : ℝ) ≠ 0 := ne_of_gt hLa_pos
  have hLb_ne : (L_b : ℝ) ≠ 0 := ne_of_gt hLb_pos
  have hContΦ : ContinuousOn Φ (closedSquare2 (1 / 2)) := by
    rw [← hHull]; exact hContΦ_raw
  have hInjΦ : Set.InjOn Φ (closedSquare2 (1 / 2)) := by
    rw [← hHull]; exact hInjΦ_raw
  have hImgΦ : Φ '' (closedSquare2 (1 / 2)) = surf2Carrier N_D tris_D := by
    rw [← hHull]; exact hImgΦ_raw
  have hBdryΦ : ∀ p ∈ closedSquare2 (1 / 2),
      Φ p ∈ surf2BdryCarrier N_D tris_D ↔ p ∈ polyEdgeSet2D Q := by
    rw [← hHull]; exact hBdryΦ_raw
  have hStd : ∀ w : Fin N_D, stdSimplexVert N_D w = Pi.single w (1 : ℝ) := by
    intro w
    ext j
    simp [stdSimplexVert, Pi.single_apply]
  have hgetQ : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < Q.length) (h₂ : k₂ < Q.length),
      k₁ = k₂ → Q[k₁]'h₁ = Q[k₂]'h₂ := by
    rintro _ _ _ _ rfl
    rfl
  have hgetCyc : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < cyc_D.length) (h₂ : k₂ < cyc_D.length),
      k₁ = k₂ → cyc_D[k₁]'h₁ = cyc_D[k₂]'h₂ := by
    rintro _ _ _ _ rfl
    rfl

  
  have hCont_π : Continuous π_gl := LinearMap.continuous_of_finiteDimensional π_gl
  have hContΨ₀ : ContinuousOn Ψ₀ (closedSquare2 (1 / 2)) :=
    hCont_π.comp_continuousOn' hContΦ

  
  have hImgΨ₀ : Ψ₀ '' (closedSquare2 (1 / 2)) = surf2Carrier N₁ (tris_ori.map dTriFinset) := by
    change (fun p => π_gl (Φ p)) '' (closedSquare2 (1 / 2)) =
      surf2Carrier N₁ (tris_ori.map dTriFinset)
    rw [← Set.image_image, hImgΦ]
    exact hCarrierπ

  
  have hFlatSingle : ∀ (l : List ℕ),
      List.flatMap (fun a : ℕ => [(a : ℝ)]) l = l.map (fun a : ℕ => (a : ℝ)) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]
  let S_list : List (ℝ × ℝ) :=
    (List.range L_a).map (fun k => (-(1 / 2 : ℝ) + (k : ℝ) / (L_a : ℝ), -(1 / 2 : ℝ)))
  let E_list : List (ℝ × ℝ) :=
    (List.range L_b).map (fun j => ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (j : ℝ) / (L_b : ℝ)))
  let N_list : List (ℝ × ℝ) :=
    (List.range L_a).map (fun k => ((1 / 2 : ℝ) - (k : ℝ) / (L_a : ℝ), (1 / 2 : ℝ)))
  let W_list : List (ℝ × ℝ) :=
    (List.range L_b).map (fun j => (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (j : ℝ) / (L_b : ℝ)))
  have hLenS : S_list.length = L_a := by simp [S_list]
  have hLenE : E_list.length = L_b := by simp [E_list]
  have hLenN : N_list.length = L_a := by simp [N_list]
  have hLenW : W_list.length = L_b := by simp [W_list]

  have hQ_S_lt : ∀ (r : ℕ) (_ : r < L_a) (hr : r < Q.length),
      Q[r]'hr = (-(1 / 2 : ℝ) + (r : ℝ) / (L_a : ℝ), -(1 / 2 : ℝ)) := by
    intro r hr_lt hr
    have h1 : r < (S_list ++ E_list ++ N_list).length := by
      simp only [List.length_append, hLenS, hLenE, hLenN]; omega
    have h2 : r < (S_list ++ E_list).length := by
      simp only [List.length_append, hLenS, hLenE]; omega
    have h3 : r < S_list.length := by rw [hLenS]; exact hr_lt
    calc Q[r]'hr
        = (S_list ++ E_list ++ N_list)[r]'h1 := List.getElem_append_left h1
      _ = (S_list ++ E_list)[r]'h2 := List.getElem_append_left h2
      _ = S_list[r]'h3 := List.getElem_append_left h3
      _ = (-(1 / 2 : ℝ) + (r : ℝ) / (L_a : ℝ), -(1 / 2 : ℝ)) := by
          simp [S_list, hFlatSingle]

  have hQ_E_lt : ∀ (r : ℕ) (_ : r < L_b) (hr : L_a + r < Q.length),
      Q[L_a + r]'hr = ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (r : ℝ) / (L_b : ℝ)) := by
    intro r hr_lt hr
    have h1 : L_a + r < (S_list ++ E_list ++ N_list).length := by
      simp only [List.length_append, hLenS, hLenE, hLenN]; omega
    have h2 : L_a + r < (S_list ++ E_list).length := by
      simp only [List.length_append, hLenS, hLenE]; omega
    have h3 : S_list.length ≤ L_a + r := by rw [hLenS]; omega
    have h4 : (L_a + r) - S_list.length < E_list.length := by
      rw [hLenS, hLenE]; omega
    have hsub : (L_a + r) - S_list.length = r := by rw [hLenS]; omega
    calc Q[L_a + r]'hr
        = (S_list ++ E_list ++ N_list)[L_a + r]'h1 := List.getElem_append_left h1
      _ = (S_list ++ E_list)[L_a + r]'h2 := List.getElem_append_left h2
      _ = E_list[(L_a + r) - S_list.length]'h4 := List.getElem_append_right h3
      _ = ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (r : ℝ) / (L_b : ℝ)) := by
          simp [E_list, hsub, hFlatSingle]

  have hQ_N_lt : ∀ (r : ℕ) (_ : r < L_a) (hr : L_a + L_b + r < Q.length),
      Q[L_a + L_b + r]'hr = ((1 / 2 : ℝ) - (r : ℝ) / (L_a : ℝ), (1 / 2 : ℝ)) := by
    intro r hr_lt hr
    have h1 : L_a + L_b + r < (S_list ++ E_list ++ N_list).length := by
      simp only [List.length_append, hLenS, hLenE, hLenN]; omega
    have h2 : (S_list ++ E_list).length ≤ L_a + L_b + r := by
      simp only [List.length_append, hLenS, hLenE]; omega
    have h3 : (L_a + L_b + r) - (S_list ++ E_list).length < N_list.length := by
      simp only [List.length_append, hLenS, hLenE, hLenN]; omega
    calc Q[L_a + L_b + r]'hr
        = (S_list ++ E_list ++ N_list)[L_a + L_b + r]'h1 := List.getElem_append_left h1
      _ = N_list[(L_a + L_b + r) - (S_list ++ E_list).length]'h3 := List.getElem_append_right h2
      _ = ((1 / 2 : ℝ) - (r : ℝ) / (L_a : ℝ), (1 / 2 : ℝ)) := by
          simp [N_list, hFlatSingle]
          exact congrArg (· / (L_a : ℝ)) (congrArg Nat.cast (by rw [hLenS, hLenE]; omega))

  have hQ_W_lt : ∀ (r : ℕ) (_ : r < L_b) (hr : 2 * L_a + L_b + r < Q.length),
      Q[2 * L_a + L_b + r]'hr = (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (r : ℝ) / (L_b : ℝ)) := by
    intro r hr_lt hr
    have h1 : (S_list ++ E_list ++ N_list).length ≤ 2 * L_a + L_b + r := by
      simp only [List.length_append, hLenS, hLenE, hLenN]; omega
    have h2 : (2 * L_a + L_b + r) - (S_list ++ E_list ++ N_list).length < W_list.length := by
      simp only [List.length_append, hLenS, hLenE, hLenN, hLenW]; omega
    calc Q[2 * L_a + L_b + r]'hr
        = W_list[(2 * L_a + L_b + r) - (S_list ++ E_list ++ N_list).length]'h2 :=
            List.getElem_append_right h1
      _ = (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (r : ℝ) / (L_b : ℝ)) := by
            simp [W_list, hFlatSingle]
            exact congrArg (· / (L_b : ℝ)) (congrArg Nat.cast (by rw [hLenS, hLenE, hLenN]; omega))

  
  have hQ_S : ∀ (r : ℕ), r ≤ L_a → ∀ (hr : r < Q.length),
      Q[r]'hr = (-(1 / 2 : ℝ) + (r : ℝ) / (L_a : ℝ), -(1 / 2 : ℝ)) := by
    intro r hr_le hr
    rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
    · exact hQ_S_lt r hr_lt hr
    · have hr0 : L_a + 0 < Q.length := by omega
      rw [hgetQ r (L_a + 0) hr hr0 (by omega), hQ_E_lt 0 (by omega) hr0, hr_eq]
      ext <;> simp <;> field_simp <;> ring

  have hQ_E : ∀ (r : ℕ), r ≤ L_b → ∀ (hr : L_a + r < Q.length),
      Q[L_a + r]'hr = ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (r : ℝ) / (L_b : ℝ)) := by
    intro r hr_le hr
    rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
    · exact hQ_E_lt r hr_lt hr
    · have hr0 : L_a + L_b + 0 < Q.length := by omega
      rw [hgetQ (L_a + r) (L_a + L_b + 0) hr hr0 (by omega), hQ_N_lt 0 (by omega) hr0, hr_eq]
      ext <;> simp <;> field_simp <;> ring

  have hQ_N : ∀ (r : ℕ), r ≤ L_a → ∀ (hr : L_a + L_b + r < Q.length),
      Q[L_a + L_b + r]'hr = ((1 / 2 : ℝ) - (r : ℝ) / (L_a : ℝ), (1 / 2 : ℝ)) := by
    intro r hr_le hr
    rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
    · exact hQ_N_lt r hr_lt hr
    · have hr0 : 2 * L_a + L_b + 0 < Q.length := by omega
      rw [hgetQ (L_a + L_b + r) (2 * L_a + L_b + 0) hr hr0 (by omega),
        hQ_W_lt 0 (by omega) hr0, hr_eq]
      ext <;> simp <;> field_simp <;> ring

  have hQ_W_cur : ∀ (j : ℕ), j < L_b → ∀ (hw1 : 2 * L_a + 2 * L_b - j - 1 < Q.length),
      Q[2 * L_a + 2 * L_b - j - 1]'hw1 =
        (-(1 / 2 : ℝ), -(1 / 2 : ℝ) + ((j : ℝ) + 1) / (L_b : ℝ)) := by
    intro j hj_lt hw1
    have hidx : 2 * L_a + 2 * L_b - j - 1 = 2 * L_a + L_b + (L_b - 1 - j) := by omega
    have hw1' : 2 * L_a + L_b + (L_b - 1 - j) < Q.length := by omega
    have hcast1 : ((L_b - 1 - j : ℕ) : ℝ) = (L_b : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ L_b - 1), Nat.cast_sub (by omega : 1 ≤ L_b)]
      simp
    rw [hgetQ _ _ hw1 hw1' hidx, hQ_W_lt (L_b - 1 - j) (by omega) hw1', hcast1]
    ext <;> dsimp <;> field_simp <;> ring

  have hQ_W_next : ∀ (j : ℕ), j < L_b →
      ∀ (hw0 : (2 * L_a + 2 * L_b - j) % cyc_D.length < Q.length),
      Q[(2 * L_a + 2 * L_b - j) % cyc_D.length]'hw0 =
        (-(1 / 2 : ℝ), -(1 / 2 : ℝ) + (j : ℝ) / (L_b : ℝ)) := by
    intro j hj_lt hw0
    by_cases hj0 : j = 0
    · subst hj0
      have hmod : (2 * L_a + 2 * L_b - 0) % cyc_D.length = 0 := by
        rw [Nat.sub_zero, ← hCycLen, Nat.mod_self]
      have h0Q : 0 < Q.length := by omega
      rw [hgetQ _ 0 hw0 h0Q hmod, hQ_S_lt 0 (by omega) h0Q]
      ext <;> simp
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have hlt_cyc : 2 * L_a + 2 * L_b - j < cyc_D.length := by omega
      have hmod : (2 * L_a + 2 * L_b - j) % cyc_D.length = 2 * L_a + L_b + (L_b - j) := by
        rw [Nat.mod_eq_of_lt hlt_cyc]; omega
      have hw0' : 2 * L_a + L_b + (L_b - j) < Q.length := by omega
      have hcast : ((L_b - j : ℕ) : ℝ) = (L_b : ℝ) - (j : ℝ) :=
        Nat.cast_sub (le_of_lt hj_lt)
      rw [hgetQ _ _ hw0 hw0' hmod, hQ_W_lt (L_b - j) (by omega) hw0', hcast]
      ext <;> dsimp <;> field_simp <;> ring

  
  have hQuantClosed : ∀ (L : ℕ), 3 ≤ L → ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      ∃ (k : ℕ) (α : ℝ),
        k < L ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ t = -(1 / 2 : ℝ) + ((k : ℝ) + α) / (L : ℝ) := by
    intro L hL t ⟨ht_lo, ht_hi⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    let u : ℝ := (t + 1 / 2) * (L : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg (by linarith) (le_of_lt hL_pos)
    have huL : u ≤ (L : ℝ) := by
      calc u = (t + 1 / 2) * (L : ℝ) := rfl
        _ ≤ 1 * (L : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL_pos)
        _ = (L : ℝ) := one_mul _
    let m : ℕ := (Int.floor u).toNat
    have hfl_nn : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
    have hm_int : (m : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl_nn
    have hm_real : (m : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hm_int
    let k : ℕ := min (L - 1) m
    let α : ℝ := u - (k : ℝ)
    have hk_lt : k < L := by dsimp [k]; omega
    have ht_eq : t = -(1 / 2 : ℝ) + ((k : ℝ) + α) / (L : ℝ) := by
      dsimp [α, u]
      field_simp
      ring
    refine ⟨k, α, hk_lt, ?_, ht_eq⟩
    rcases le_or_gt m (L - 1) with hm_le | hm_gt
    · have hk_eq : k = m := min_eq_right hm_le
      have hk_real : (k : ℝ) = (Int.floor u : ℝ) := by rw [hk_eq, hm_real]
      refine ⟨?_, ?_⟩
      · dsimp [α]; rw [hk_real]; linarith [Int.floor_le u]
      · dsimp [α]; rw [hk_real]; linarith [Int.lt_floor_add_one u]
    · have hk_eq : k = L - 1 := min_eq_left (le_of_lt hm_gt)
      have hm_ge_L : L ≤ m := by omega
      have hm_ge_L_real : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_L
      have hu_ge_L : (L : ℝ) ≤ u := by
        calc (L : ℝ) ≤ (m : ℝ) := hm_ge_L_real
          _ = (Int.floor u : ℝ) := hm_real
          _ ≤ u := Int.floor_le u
      have hu_eq_L : u = (L : ℝ) := le_antisymm huL hu_ge_L
      have hk_real : (k : ℝ) = (L : ℝ) - 1 := by
        rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ L)]
        simp
      have hα_eq : α = 1 := by
        dsimp [α]
        rw [hu_eq_L, hk_real]
        ring
      rw [hα_eq]
      exact ⟨zero_le_one, le_rfl⟩

  have hQuantOpen : ∀ (L : ℕ), 3 ≤ L → ∀ w : ℝ, 0 < w → w < (L : ℝ) →
      ∃ (k : ℕ) (α : ℝ),
        k < L ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
        ¬ (k = 0 ∧ α = 0) ∧ ¬ (k + 1 = L ∧ α = 1) ∧ w = (k : ℝ) + α := by
    intro L _ w hw_pos hw_lt
    let k : ℕ := (Int.floor w).toNat
    let α : ℝ := w - (k : ℝ)
    have hfl_nn : 0 ≤ Int.floor w := Int.floor_nonneg.mpr (le_of_lt hw_pos)
    have hk_int : (k : ℤ) = Int.floor w := Int.toNat_of_nonneg hfl_nn
    have hk_real : (k : ℝ) = (Int.floor w : ℝ) := by exact_mod_cast hk_int
    have hk_lt_real : (k : ℝ) < (L : ℝ) := by
      rw [hk_real]
      exact lt_of_le_of_lt (Int.floor_le w) hw_lt
    have hk_lt : k < L := Nat.cast_lt.mp hk_lt_real
    have hα_lo : 0 ≤ α := by
      dsimp [α]; rw [hk_real]; linarith [Int.floor_le w]
    have hα_lt1 : α < 1 := by
      dsimp [α]; rw [hk_real]; linarith [Int.lt_floor_add_one w]
    have hw_eq : w = (k : ℝ) + α := by dsimp [α]; ring
    refine ⟨k, α, hk_lt, ⟨hα_lo, le_of_lt hα_lt1⟩, ?_, ?_, hw_eq⟩
    · rintro ⟨hk0, hα0⟩
      rw [hk0, hα0] at hw_eq
      norm_num at hw_eq
      linarith
    · rintro ⟨_, hα1⟩
      linarith

  
  have hPerSN : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      Ψ₀ (x, -(1 / 2 : ℝ)) = Ψ₀ (x, (1 / 2 : ℝ)) := by
    intro x hx
    obtain ⟨k, α, hk_lt, hα, hx_eq⟩ := hQuantClosed L_a hLa x hx
    have hk0 : k < cyc_D.length := by omega
    have hk1 : k + 1 < cyc_D.length := by omega
    have hn0 : 2 * L_a + L_b - k < cyc_D.length := by omega
    have hn1 : 2 * L_a + L_b - k - 1 < cyc_D.length := by omega
    have hk0Q : k < Q.length := by omega
    have hk1Q : k + 1 < Q.length := by omega
    have hn0Q : 2 * L_a + L_b - k < Q.length := by omega
    have hn1Q : 2 * L_a + L_b - k - 1 < Q.length := by omega
    
    let i_S : Fin cyc_D.length := ⟨k, hk0⟩
    have hiS_mod : (i_S.val + 1) % cyc_D.length = k + 1 := Nat.mod_eq_of_lt hk1
    have hjSQ : (i_S.val + 1) % cyc_D.length < Q.length := by rw [hiS_mod]; exact hk1Q
    have hPtS :
        (1 - α) • (Q[i_S.val]'hk0Q) + α • (Q[(i_S.val + 1) % cyc_D.length]'hjSQ) =
          (x, -(1 / 2 : ℝ)) := by
      rw [hgetQ _ (k + 1) hjSQ hk1Q hiS_mod,
        hQ_S k (by omega) hk0Q, hQ_S (k + 1) (by omega) hk1Q, hx_eq]
      ext <;> simp <;> field_simp <;> ring
    have hΦ_S :
        Φ (x, -(1 / 2 : ℝ)) =
          (1 - α) • Pi.single (cyc_D[k]'hk0) 1 + α • Pi.single (cyc_D[k + 1]'hk1) 1 := by
      have h := hSegΦ i_S hk0Q hjSQ α hα
      rw [hPtS, hStd, hStd,
        hgetCyc _ (k + 1) (Nat.mod_lt _ (Nat.zero_lt_of_lt i_S.isLt)) hk1 hiS_mod] at h
      exact h
    
    let i_N : Fin cyc_D.length := ⟨2 * L_a + L_b - k - 1, hn1⟩
    let β : ℝ := 1 - α
    have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
    have hiN_mod : (i_N.val + 1) % cyc_D.length = 2 * L_a + L_b - k := by
      have hsucc : i_N.val + 1 = 2 * L_a + L_b - k := by dsimp [i_N]; omega
      rw [hsucc, Nat.mod_eq_of_lt hn0]
    have hjNQ : (i_N.val + 1) % cyc_D.length < Q.length := by rw [hiN_mod]; exact hn0Q
    have hQN1 : Q[2 * L_a + L_b - k - 1]'hn1Q =
        (-(1 / 2 : ℝ) + ((k : ℝ) + 1) / (L_a : ℝ), (1 / 2 : ℝ)) := by
      have hidx : 2 * L_a + L_b - k - 1 = L_a + L_b + (L_a - 1 - k) := by omega
      have hn1Q' : L_a + L_b + (L_a - 1 - k) < Q.length := by omega
      have hcast : ((L_a - 1 - k : ℕ) : ℝ) = (L_a : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ L_a - 1), Nat.cast_sub (by omega : 1 ≤ L_a)]
        simp
      rw [hgetQ _ _ hn1Q hn1Q' hidx, hQ_N (L_a - 1 - k) (by omega) hn1Q', hcast]
      ext <;> dsimp <;> field_simp <;> ring
    have hQN0 : Q[2 * L_a + L_b - k]'hn0Q =
        (-(1 / 2 : ℝ) + (k : ℝ) / (L_a : ℝ), (1 / 2 : ℝ)) := by
      have hidx : 2 * L_a + L_b - k = L_a + L_b + (L_a - k) := by omega
      have hn0Q' : L_a + L_b + (L_a - k) < Q.length := by omega
      have hcast : ((L_a - k : ℕ) : ℝ) = (L_a : ℝ) - (k : ℝ) :=
        Nat.cast_sub (le_of_lt hk_lt)
      rw [hgetQ _ _ hn0Q hn0Q' hidx, hQ_N (L_a - k) (by omega) hn0Q', hcast]
      ext <;> dsimp <;> field_simp <;> ring
    have hPtN :
        (1 - β) • (Q[i_N.val]'hn1Q) + β • (Q[(i_N.val + 1) % cyc_D.length]'hjNQ) =
          (x, (1 / 2 : ℝ)) := by
      change (1 - (1 - α)) • (Q[2 * L_a + L_b - k - 1]'hn1Q) +
          (1 - α) • (Q[(i_N.val + 1) % cyc_D.length]'hjNQ) = (x, (1 / 2 : ℝ))
      rw [hgetQ _ (2 * L_a + L_b - k) hjNQ hn0Q hiN_mod, hQN1, hQN0, hx_eq]
      ext <;> simp <;> field_simp <;> ring
    have hΦ_N :
        Φ (x, (1 / 2 : ℝ)) =
          (1 - α) • Pi.single (cyc_D[2 * L_a + L_b - k]'hn0) 1 +
            α • Pi.single (cyc_D[2 * L_a + L_b - k - 1]'hn1) 1 := by
      have h := hSegΦ i_N hn1Q hjNQ β hβ
      rw [hPtN, hStd, hStd,
        hgetCyc _ (2 * L_a + L_b - k) (Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt)) hn0 hiN_mod] at h
      dsimp [i_N, β] at h
      rw [sub_sub_cancel, add_comm] at h
      exact h
    dsimp [Ψ₀]
    rw [hΦ_S, hΦ_N]
    exact hSN_π k hk_lt hk0 hk1 hn0 hn1 α

  
  have hPerWE : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      Ψ₀ (-(1 / 2 : ℝ), y) = Ψ₀ ((1 / 2 : ℝ), y) := by
    intro y hy
    obtain ⟨j, α, hj_lt, hα, hy_eq⟩ := hQuantClosed L_b hLb y hy
    have hj0 : L_a + j < cyc_D.length := by omega
    have hj1 : L_a + j + 1 < cyc_D.length := by omega
    have hw0 : (2 * L_a + 2 * L_b - j) % cyc_D.length < cyc_D.length :=
      Nat.mod_lt _ (by omega)
    have hw1 : 2 * L_a + 2 * L_b - j - 1 < cyc_D.length := by omega
    have hj0Q : L_a + j < Q.length := by omega
    have hj1Q' : L_a + (j + 1) < Q.length := by omega
    have hw0Q : (2 * L_a + 2 * L_b - j) % cyc_D.length < Q.length := by omega
    have hw1Q : 2 * L_a + 2 * L_b - j - 1 < Q.length := by omega
    
    let i_E : Fin cyc_D.length := ⟨L_a + j, hj0⟩
    have hiE_mod : (i_E.val + 1) % cyc_D.length = L_a + j + 1 := Nat.mod_eq_of_lt hj1
    have hjEQ : (i_E.val + 1) % cyc_D.length < Q.length := by rw [hiE_mod]; omega
    have hPtE :
        (1 - α) • (Q[i_E.val]'hj0Q) + α • (Q[(i_E.val + 1) % cyc_D.length]'hjEQ) =
          ((1 / 2 : ℝ), y) := by
      rw [hgetQ _ (L_a + (j + 1)) hjEQ hj1Q' (by rw [hiE_mod]; omega),
        hQ_E j (by omega) hj0Q, hQ_E (j + 1) (by omega) hj1Q', hy_eq]
      ext <;> simp <;> field_simp <;> ring
    have hΦ_E :
        Φ ((1 / 2 : ℝ), y) =
          (1 - α) • Pi.single (cyc_D[L_a + j]'hj0) 1 +
            α • Pi.single (cyc_D[L_a + j + 1]'hj1) 1 := by
      have h := hSegΦ i_E hj0Q hjEQ α hα
      rw [hPtE, hStd, hStd,
        hgetCyc _ (L_a + j + 1) (Nat.mod_lt _ (Nat.zero_lt_of_lt i_E.isLt)) hj1 hiE_mod] at h
      exact h
    
    let i_W : Fin cyc_D.length := ⟨2 * L_a + 2 * L_b - j - 1, hw1⟩
    let β : ℝ := 1 - α
    have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
    have hiW_mod : (i_W.val + 1) % cyc_D.length = (2 * L_a + 2 * L_b - j) % cyc_D.length := by
      have hsucc : i_W.val + 1 = 2 * L_a + 2 * L_b - j := by dsimp [i_W]; omega
      rw [hsucc]
    have hjWQ : (i_W.val + 1) % cyc_D.length < Q.length := by rw [hiW_mod]; exact hw0Q
    have hPtW :
        (1 - β) • (Q[i_W.val]'hw1Q) + β • (Q[(i_W.val + 1) % cyc_D.length]'hjWQ) =
          (-(1 / 2 : ℝ), y) := by
      change (1 - (1 - α)) • (Q[2 * L_a + 2 * L_b - j - 1]'hw1Q) +
          (1 - α) • (Q[(i_W.val + 1) % cyc_D.length]'hjWQ) = (-(1 / 2 : ℝ), y)
      rw [hgetQ _ ((2 * L_a + 2 * L_b - j) % cyc_D.length) hjWQ hw0Q hiW_mod,
        hQ_W_cur j hj_lt hw1Q, hQ_W_next j hj_lt hw0Q, hy_eq]
      ext <;> simp <;> field_simp <;> ring
    have hΦ_W :
        Φ (-(1 / 2 : ℝ), y) =
          (1 - α) • Pi.single (cyc_D[(2 * L_a + 2 * L_b - j) % cyc_D.length]'hw0) 1 +
            α • Pi.single (cyc_D[2 * L_a + 2 * L_b - j - 1]'hw1) 1 := by
      have h := hSegΦ i_W hw1Q hjWQ β hβ
      rw [hPtW, hStd, hStd,
        hgetCyc _ ((2 * L_a + 2 * L_b - j) % cyc_D.length)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i_W.isLt)) hw0 hiW_mod] at h
      dsimp [i_W, β] at h
      rw [sub_sub_cancel, add_comm] at h
      exact h
    dsimp [Ψ₀]
    rw [hΦ_W, hΦ_E]
    exact (hEW_π j hj_lt hj0 hj1 hw0 hw1 α).symm

  
  have hHalfSub : fc1tpHalfFundSq ⊆ closedSquare2 (1 / 2) := by
    rintro p ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩
    exact ⟨abs_le.mpr ⟨le_of_lt hx_lo, hx_hi⟩, abs_le.mpr ⟨le_of_lt hy_lo, hy_hi⟩⟩

  have hMapsHalf :
      Set.MapsTo Φ fc1tpHalfFundSq
        ((surf2Carrier N_D tris_D \ surf2BdryCarrier N_D tris_D) ∪
         fc1tpHalfBdrySet N_D cyc_D L_a L_b) := by
    rintro ⟨x, y⟩ hp
    have hp_sq : (x, y) ∈ closedSquare2 (1 / 2) := hHalfSub hp
    rcases hp with ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩
    dsimp at hx_lo hx_hi hy_lo hy_hi
    rcases lt_or_eq_of_le hx_hi with hx_lt | rfl
    · rcases lt_or_eq_of_le hy_hi with hy_lt | rfl
      · 
        left
        have hmem_carr : Φ (x, y) ∈ surf2Carrier N_D tris_D := by
          rw [← hImgΦ]
          exact Set.mem_image_of_mem Φ hp_sq
        have hmax_lt : max (|x|) (|y|) < 1 / 2 :=
          max_lt (abs_lt.mpr ⟨hx_lo, hx_lt⟩) (abs_lt.mpr ⟨hy_lo, hy_lt⟩)
        have hnot_edge : (x, y) ∉ polyEdgeSet2D Q := by
          rw [hEdge]
          rintro ⟨_, hmax_eq⟩
          dsimp at hmax_eq
          linarith
        have hnot_bdry : Φ (x, y) ∉ surf2BdryCarrier N_D tris_D :=
          mt (hBdryΦ (x, y) hp_sq).mp hnot_edge
        exact ⟨hmem_carr, hnot_bdry⟩
      · 
        right; right; right
        let w : ℝ := (1 / 2 - x) * (L_a : ℝ)
        have hw_pos : 0 < w := mul_pos (by linarith) hLa_pos
        have hw_lt : w < (L_a : ℝ) := by
          calc w = (1 / 2 - x) * (L_a : ℝ) := rfl
            _ < 1 * (L_a : ℝ) := mul_lt_mul_of_pos_right (by linarith) hLa_pos
            _ = (L_a : ℝ) := one_mul _
        obtain ⟨k, α, hk_lt, hα, hnot0, hnot1, hw_eq⟩ :=
          hQuantOpen L_a hLa w hw_pos hw_lt
        have hx_eq : x = (1 / 2 : ℝ) - ((k : ℝ) + α) / (L_a : ℝ) := by
          have hdiv : w / (L_a : ℝ) = 1 / 2 - x := by
            dsimp [w]; field_simp
          linarith [show ((k : ℝ) + α) / (L_a : ℝ) = w / (L_a : ℝ) by rw [hw_eq]]
        have hk0 : L_a + L_b + k < cyc_D.length := by omega
        have hk1 : L_a + L_b + k + 1 < cyc_D.length := by omega
        have hk0Q : L_a + L_b + k < Q.length := by omega
        have hk1Q' : L_a + L_b + (k + 1) < Q.length := by omega
        let i_N : Fin cyc_D.length := ⟨L_a + L_b + k, hk0⟩
        have hiN_mod : (i_N.val + 1) % cyc_D.length = L_a + L_b + k + 1 :=
          Nat.mod_eq_of_lt hk1
        have hjNQ : (i_N.val + 1) % cyc_D.length < Q.length := by rw [hiN_mod]; omega
        have hPt :
            (1 - α) • (Q[i_N.val]'hk0Q) + α • (Q[(i_N.val + 1) % cyc_D.length]'hjNQ) =
              (x, (1 / 2 : ℝ)) := by
          rw [hgetQ _ (L_a + L_b + (k + 1)) hjNQ hk1Q' (by rw [hiN_mod]; omega),
            hQ_N k (by omega) hk0Q, hQ_N (k + 1) (by omega) hk1Q', hx_eq]
          ext <;> simp <;> field_simp <;> ring
        have hΦp :
            Φ (x, (1 / 2 : ℝ)) =
              (1 - α) • Pi.single (cyc_D[L_a + L_b + k]'hk0) 1 +
                α • Pi.single (cyc_D[L_a + L_b + k + 1]'hk1) 1 := by
          have h := hSegΦ i_N hk0Q hjNQ α hα
          rw [hPt, hStd, hStd,
            hgetCyc _ (L_a + L_b + k + 1)
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt)) hk1 hiN_mod] at h
          exact h
        exact ⟨k, hk0, hk1, α, hk_lt, hα, hnot0, hnot1, hΦp⟩
    · rcases lt_or_eq_of_le hy_hi with hy_lt | rfl
      · 
        right; right; left
        let v : ℝ := (y + 1 / 2) * (L_b : ℝ)
        have hv_pos : 0 < v := mul_pos (by linarith) hLb_pos
        have hv_lt : v < (L_b : ℝ) := by
          calc v = (y + 1 / 2) * (L_b : ℝ) := rfl
            _ < 1 * (L_b : ℝ) := mul_lt_mul_of_pos_right (by linarith) hLb_pos
            _ = (L_b : ℝ) := one_mul _
        obtain ⟨j, α, hj_lt, hα, hnot0, hnot1, hv_eq⟩ :=
          hQuantOpen L_b hLb v hv_pos hv_lt
        have hy_eq : y = -(1 / 2 : ℝ) + ((j : ℝ) + α) / (L_b : ℝ) := by
          have hdiv : v / (L_b : ℝ) = y + 1 / 2 := by
            dsimp [v]; field_simp
          linarith [show ((j : ℝ) + α) / (L_b : ℝ) = v / (L_b : ℝ) by rw [hv_eq]]
        have hj0 : L_a + j < cyc_D.length := by omega
        have hj1 : L_a + j + 1 < cyc_D.length := by omega
        have hj0Q : L_a + j < Q.length := by omega
        have hj1Q' : L_a + (j + 1) < Q.length := by omega
        let i_E : Fin cyc_D.length := ⟨L_a + j, hj0⟩
        have hiE_mod : (i_E.val + 1) % cyc_D.length = L_a + j + 1 :=
          Nat.mod_eq_of_lt hj1
        have hjEQ : (i_E.val + 1) % cyc_D.length < Q.length := by rw [hiE_mod]; omega
        have hPt :
            (1 - α) • (Q[i_E.val]'hj0Q) + α • (Q[(i_E.val + 1) % cyc_D.length]'hjEQ) =
              ((1 / 2 : ℝ), y) := by
          rw [hgetQ _ (L_a + (j + 1)) hjEQ hj1Q' (by rw [hiE_mod]; omega),
            hQ_E j (by omega) hj0Q, hQ_E (j + 1) (by omega) hj1Q', hy_eq]
          ext <;> simp <;> field_simp <;> ring
        have hΦp :
            Φ ((1 / 2 : ℝ), y) =
              (1 - α) • Pi.single (cyc_D[L_a + j]'hj0) 1 +
                α • Pi.single (cyc_D[L_a + j + 1]'hj1) 1 := by
          have h := hSegΦ i_E hj0Q hjEQ α hα
          rw [hPt, hStd, hStd,
            hgetCyc _ (L_a + j + 1)
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i_E.isLt)) hj1 hiE_mod] at h
          exact h
        exact ⟨j, hj0, hj1, α, hj_lt, hα, hnot0, hnot1, hΦp⟩
      · 
        right; left
        have h_ne : L_a + L_b < cyc_D.length := by omega
        have h_neQ : L_a + L_b < Q.length := by omega
        let i_NE : Fin cyc_D.length := ⟨L_a + L_b, h_ne⟩
        have hjNEQ : (i_NE.val + 1) % cyc_D.length < Q.length := by
          rw [hQLen]
          exact Nat.mod_lt _ (by omega)
        have hQ_NE : Q[i_NE.val]'h_neQ = ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
          change Q[L_a + L_b]'h_neQ = ((1 / 2 : ℝ), (1 / 2 : ℝ))
          rw [hQ_E L_b le_rfl h_neQ]
          ext <;> simp <;> field_simp <;> ring
        have hPt :
            (1 - (0 : ℝ)) • (Q[i_NE.val]'h_neQ) +
                (0 : ℝ) • (Q[(i_NE.val + 1) % cyc_D.length]'hjNEQ) =
              ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
          rw [hQ_NE]
          simp
        have hΦp : Φ ((1 / 2 : ℝ), (1 / 2 : ℝ)) = Pi.single (cyc_D[L_a + L_b]'h_ne) 1 := by
          have h := hSegΦ i_NE h_neQ hjNEQ 0 ⟨le_rfl, zero_le_one⟩
          rw [hPt, hStd] at h
          simpa [i_NE] using h
        exact ⟨h_ne, hΦp⟩

  have hInjFundΨ₀ : Set.InjOn Ψ₀ fc1tpHalfFundSq :=
    Set.InjOn.comp hInjπ (Set.InjOn.mono hHalfSub hInjΦ) hMapsHalf

  exact ⟨hContΨ₀, hImgΨ₀, hInjFundΨ₀, hPerSN, hPerWE⟩

