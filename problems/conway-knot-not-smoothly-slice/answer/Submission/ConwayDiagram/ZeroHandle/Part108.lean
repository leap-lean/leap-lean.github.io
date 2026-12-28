import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06
import Submission.ConwayDiagram.SharedPL.Part32
import Submission.ConwayDiagram.ZeroHandle.Part107

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_rn_closed_orient_surf_even_euler_and_sphere : PECSPunctured2SphereContractibleProp →
    (∀ (S : PBTCCombSurf2), IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) →
    (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c)) →
    ∀ (N : ℕ) (C' : Finset (Fin N)) (oriC' : List (Fin N × Fin N × Fin N)),
      let trisC' := oriC'.map pbtcTriFinset
      let chiC' : ℤ := (C'.card : ℤ) - ((surf2Edges N trisC').card : ℤ) + (trisC'.length : ℤ)
      oriC' ≠ [] →
      trisC'.Nodup →
      (∀ τ ∈ oriC', (pbtcTriFinset τ).card = 3 ∧ pbtcTriFinset τ ⊆ C') →
      surf2Verts N trisC' = C' →
      IsSimpleGraphConn C' trisC' →
      (∀ e ∈ surf2Edges N trisC', (trisC'.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ τ₁ ∈ oriC', ∀ τ₂ ∈ oriC', τ₁ ≠ τ₂ → ∀ a b : Fin N,
        ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true)) →
      (∀ v ∈ C',
        let lkEdges := (trisC'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
      (1 - chiC').toNat = 0 →
      ∀ γ : ℝ → (Fin N → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (surf2Carrier N trisC') →
        IsZHNullhomotopicLoopIn (surf2Carrier N trisC') γ :=
by
  classical
  intro hPuncSphere hEulerLe2 hWalk N C' oriC' trisC' chiC'
    hori_ne hNodup hCardSub hVerts hConn hEdgeMult hNoDupDir hVertLk hToNat0
    γ hCont hClosed hMaps

  have hori_nodup : oriC'.Nodup := List.Nodup.of_map pbtcTriFinset hNodup
  have hori_inj : ∀ τ₁ ∈ oriC', ∀ τ₂ ∈ oriC', pbtcTriFinset τ₁ = pbtcTriFinset τ₂ → τ₁ = τ₂ :=
    List.inj_on_of_nodup_map hNodup

  have hTriDist : ∀ τ ∈ oriC', τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    have hcard := (hCardSub τ hτ).1
    dsimp [pbtcTriFinset] at hcard
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      rw [hEq, Finset.insert_eq_of_mem (by simp)] at hcard
      have hle := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin N))
      simp at hle; omega
    · intro hEq
      rw [hEq, show ({τ.2.2, τ.2.2} : Finset (Fin N)) = {τ.2.2} by simp] at hcard
      have hle := Finset.card_insert_le τ.1 ({τ.2.2} : Finset (Fin N))
      simp at hle; omega
    · intro hEq
      rw [hEq, Finset.insert_eq_of_mem (by simp)] at hcard
      have hle := Finset.card_insert_le τ.2.1 ({τ.1} : Finset (Fin N))
      simp at hle; omega

  have hTrisSub : ∀ f ∈ trisC', f.card = 3 ∧ f ⊆ C' := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
    exact hCardSub τ hτ

  
  
  
  have hEvenChi : Even chiC' := by
    let DartPred : Fin N → Fin N → Prop :=
      fun a b => ∃ τ ∈ oriC', pbtcTriHasDirEdge τ a b = true
    let D := {p : Fin N × Fin N // DartPred p.1 p.2}

    have hDirEdgeProps : ∀ τ ∈ oriC', ∀ a b : Fin N,
        pbtcTriHasDirEdge τ a b = true →
        a ≠ b ∧ a ∈ pbtcTriFinset τ ∧ b ∈ pbtcTriFinset τ ∧
          ¬ (pbtcTriHasDirEdge τ b a = true) := by
      intro τ hτ a b hdir
      obtain ⟨h12, h23, h31⟩ := hTriDist τ hτ
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir ⊢
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨h12, by simp [pbtcTriFinset], by simp [pbtcTriFinset], ?_⟩
        rintro (⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩)
        · exact h12 hA.symm
        · exact h31 hB.symm
        · exact h23 hA
      · refine ⟨h23, by simp [pbtcTriFinset], by simp [pbtcTriFinset], ?_⟩
        rintro (⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hB⟩)
        · exact h31 hA
        · exact h23 hA.symm
        · exact h12 hB.symm
      · refine ⟨h31, by simp [pbtcTriFinset], by simp [pbtcTriFinset], ?_⟩
        rintro (⟨_, hB⟩ | ⟨hA, _⟩ | ⟨hA, _⟩)
        · exact h23 hB.symm
        · exact h12 hA
        · exact h31 hA.symm

    have hDirEdgeDichot : ∀ τ ∈ oriC', ∀ a ∈ pbtcTriFinset τ, ∀ b ∈ pbtcTriFinset τ,
        a ≠ b → pbtcTriHasDirEdge τ a b = true ∨ pbtcTriHasDirEdge τ b a = true := by
      intro τ _ a ha b hb hab
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd rfl hab
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact absurd rfl hab

    have hDartEdgeMem : ∀ a b : Fin N, DartPred a b →
        a ≠ b ∧ a ∈ C' ∧ b ∈ C' ∧ ({a, b} : Finset (Fin N)) ∈ surf2Edges N trisC' := by
      rintro a b ⟨τ, hτ, hdir⟩
      obtain ⟨hab, ha_f, hb_f, _⟩ := hDirEdgeProps τ hτ a b hdir
      have hsubC := (hCardSub τ hτ).2
      have hf_mem : pbtcTriFinset τ ∈ trisC' := List.mem_map_of_mem hτ
      have he_sub : ({a, b} : Finset (Fin N)) ⊆ pbtcTriFinset τ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha_f
        · rw [Finset.mem_singleton.mp hx']; exact hb_f
      refine ⟨hab, hsubC ha_f, hsubC hb_f, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab,
        pbtcTriFinset τ, hf_mem, he_sub⟩

    have hDartSymm : ∀ {a b : Fin N}, DartPred a b → DartPred b a := by
      rintro a b hd
      obtain ⟨hab, _, _, he_mem⟩ := hDartEdgeMem a b hd
      rcases hd with ⟨τ₁, hτ₁, hdir₁⟩
      obtain ⟨_, ha_f1, hb_f1, _⟩ := hDirEdgeProps τ₁ hτ₁ a b hdir₁
      let e : Finset (Fin N) := {a, b}
      have he_sub1 : e ⊆ pbtcTriFinset τ₁ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha_f1
        · rw [Finset.mem_singleton.mp hx']; exact hb_f1
      let L_e := oriC'.filter (fun τ => decide (e ⊆ pbtcTriFinset τ))
      have hLe_len : L_e.length = 2 := by
        have h1 := hEdgeMult e he_mem
        dsimp only [trisC'] at h1
        rw [List.filter_map] at h1
        simpa [L_e, Function.comp_def] using h1
      have hLe_nodup : L_e.Nodup := hori_nodup.filter _
      have hτ₁_in : τ₁ ∈ L_e := List.mem_filter.mpr ⟨hτ₁, decide_eq_true he_sub1⟩
      have hex₂ : ∃ τ₂ ∈ L_e, τ₂ ≠ τ₁ := by
        rcases hL_eq : L_e with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
        · simp [hL_eq] at hLe_len
        · simp [hL_eq] at hLe_len
        · rw [hL_eq] at hLe_nodup hτ₁_in
          have hne12 : t₁ ≠ t₂ := (List.nodup_cons.mp hLe_nodup).1 ∘ (by simp)
          rcases List.mem_cons.mp hτ₁_in with rfl | hmem2
          · exact ⟨t₂, by simp, hne12.symm⟩
          · have hEq2 : τ₁ = t₂ := by simpa using hmem2
            subst hEq2
            exact ⟨t₁, by simp, hne12⟩
        · simp [hL_eq] at hLe_len
      obtain ⟨τ₂, hτ₂_in, hne21⟩ := hex₂
      obtain ⟨hτ₂, he_sub2_dec⟩ := List.mem_filter.mp hτ₂_in
      have he_sub2 : e ⊆ pbtcTriFinset τ₂ := of_decide_eq_true he_sub2_dec
      have ha_f2 : a ∈ pbtcTriFinset τ₂ := he_sub2 (by simp [e])
      have hb_f2 : b ∈ pbtcTriFinset τ₂ := he_sub2 (by simp [e])
      rcases hDirEdgeDichot τ₂ hτ₂ a ha_f2 b hb_f2 hab with hdir₂_ab | hdir₂_ba
      · exfalso
        exact hNoDupDir τ₁ hτ₁ τ₂ hτ₂ hne21.symm a b ⟨hdir₁, hdir₂_ab⟩
      · exact ⟨τ₂, hτ₂, hdir₂_ba⟩

    have hDartIffEdge : ∀ a b : Fin N,
        DartPred a b ↔ a ≠ b ∧ ({a, b} : Finset (Fin N)) ∈ surf2Edges N trisC' := by
      intro a b
      constructor
      · intro hd
        obtain ⟨hab, _, _, he⟩ := hDartEdgeMem a b hd
        exact ⟨hab, he⟩
      · rintro ⟨hab, he⟩
        rcases Finset.mem_filter.mp he with ⟨_, _, f, hf, he_sub⟩
        rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
        have ha_f : a ∈ pbtcTriFinset τ := he_sub (by simp)
        have hb_f : b ∈ pbtcTriFinset τ := he_sub (by simp)
        rcases hDirEdgeDichot τ hτ a ha_f b hb_f hab with h1 | h2
        · exact ⟨τ, hτ, h1⟩
        · exact hDartSymm ⟨τ, hτ, h2⟩

    
    have hEdgeMinMax : ∀ (e : Finset (Fin N)) (he : e ∈ surf2Edges N trisC'),
        let he_ne : e.Nonempty :=
          Finset.card_pos.mp (by have := (Finset.mem_filter.mp he).2.1; omega)
        e.min' he_ne < e.max' he_ne ∧ e = {e.min' he_ne, e.max' he_ne} := by
      intro e he he_ne
      have he_card : e.card = 2 := (Finset.mem_filter.mp he).2.1
      let u := e.min' he_ne
      let v := e.max' he_ne
      have hu : u ∈ e := Finset.min'_mem e he_ne
      have hv : v ∈ e := Finset.max'_mem e he_ne
      have huv_le : u ≤ v := Finset.min'_le e v hv
      have huv_ne : u ≠ v := by
        intro hEq
        have hsub : e ⊆ {u} := by
          intro x hx
          have h1 : u ≤ x := Finset.min'_le e x hx
          have h2 : x ≤ u := hEq ▸ Finset.le_max' e x hx
          exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
        have hle := Finset.card_le_card hsub
        simp at hle; omega
      have huv_lt : u < v := lt_of_le_of_ne huv_le huv_ne
      have hpair_sub : ({u, v} : Finset (Fin N)) ⊆ e := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.mp hx']; exact hv
      have hpair_eq : ({u, v} : Finset (Fin N)) = e :=
        Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair huv_ne, he_card])
      exact ⟨huv_lt, hpair_eq.symm⟩

    
    have hCardD_edges : Fintype.card D = 2 * (surf2Edges N trisC').card := by
      let fwd : ↥(surf2Edges N trisC') × Bool → D := fun ⟨⟨e, he⟩, b⟩ =>
        let he_ne : e.Nonempty :=
          Finset.card_pos.mp (by have := (Finset.mem_filter.mp he).2.1; omega)
        let u := e.min' he_ne
        let v := e.max' he_ne
        have h_mm := hEdgeMinMax e he
        if b then
          ⟨(u, v), (hDartIffEdge u v).mpr ⟨ne_of_lt h_mm.1, h_mm.2 ▸ he⟩⟩
        else
          ⟨(v, u), (hDartIffEdge v u).mpr ⟨(ne_of_lt h_mm.1).symm,
            by rw [Finset.pair_comm, ← h_mm.2]; exact he⟩⟩
      let bwd : D → ↥(surf2Edges N trisC') × Bool := fun d =>
        ⟨⟨{d.1.1, d.1.2}, ((hDartIffEdge d.1.1 d.1.2).mp d.2).2⟩, decide (d.1.1 < d.1.2)⟩
      have hLeft : Function.LeftInverse bwd fwd := by
        rintro ⟨⟨e, he⟩, b⟩
        have h_mm := hEdgeMinMax e he
        cases b
        · simp only [fwd, bwd, Bool.false_eq_true, ↓reduceIte, Finset.pair_comm]
          exact Prod.ext (Subtype.ext h_mm.2.symm) (decide_eq_false (lt_asymm h_mm.1))
        · simp only [fwd, bwd, ↓reduceIte]
          exact Prod.ext (Subtype.ext h_mm.2.symm) (decide_eq_true h_mm.1)
      have hRight : Function.RightInverse bwd fwd := by
        intro d
        rcases d with ⟨⟨a, b⟩, hd⟩
        obtain ⟨hab, he⟩ := (hDartIffEdge a b).mp hd
        have h_mm := hEdgeMinMax {a, b} he
        let he_ne : ({a, b} : Finset (Fin N)).Nonempty := ⟨a, by simp⟩
        let u := ({a, b} : Finset (Fin N)).min' he_ne
        let v := ({a, b} : Finset (Fin N)).max' he_ne
        have hu_mem : u ∈ ({a, b} : Finset (Fin N)) := Finset.min'_mem _ he_ne
        have hv_mem : v ∈ ({a, b} : Finset (Fin N)) := Finset.max'_mem _ he_ne
        have huv_lt : u < v := h_mm.1
        by_cases hlt : a < b
        · have hu_eq : u = a := by
            rcases Finset.mem_insert.mp hu_mem with h1 | h2
            · exact h1
            · exfalso
              have hvb : u = b := Finset.mem_singleton.mp h2
              have hle : u ≤ a := Finset.min'_le _ a (by simp)
              exact lt_irrefl a (lt_of_lt_of_le hlt (hvb ▸ hle))
          have hv_eq : v = b := by
            rcases Finset.mem_insert.mp hv_mem with h1 | h2
            · exfalso
              have hle : b ≤ v := Finset.le_max' _ b (by simp)
              exact lt_irrefl a (lt_of_lt_of_le hlt (h1 ▸ hle))
            · exact Finset.mem_singleton.mp h2
          simp only [bwd, fwd, decide_eq_true hlt, ↓reduceIte]
          exact Subtype.ext (Prod.ext hu_eq hv_eq)
        · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
          have hu_eq : u = b := by
            rcases Finset.mem_insert.mp hu_mem with h1 | h2
            · exfalso
              have hle : u ≤ b := Finset.min'_le _ b (by simp)
              exact lt_irrefl b (lt_of_lt_of_le hgt (h1 ▸ hle))
            · exact Finset.mem_singleton.mp h2
          have hv_eq : v = a := by
            rcases Finset.mem_insert.mp hv_mem with h1 | h2
            · exact h1
            · exfalso
              have hvb : v = b := Finset.mem_singleton.mp h2
              have hle : a ≤ v := Finset.le_max' _ a (by simp)
              exact lt_irrefl b (lt_of_lt_of_le hgt (hvb ▸ hle))
          simp only [bwd, fwd, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact Subtype.ext (Prod.ext hv_eq hu_eq)
      have hCard := Fintype.card_congr (Equiv.mk fwd bwd hLeft hRight)
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hCard
      omega

    
    let τ_of : D → Fin N × Fin N × Fin N := fun d => Classical.choose d.2
    have hτ_of_spec : ∀ d : D,
        τ_of d ∈ oriC' ∧ pbtcTriHasDirEdge (τ_of d) d.1.1 d.1.2 = true :=
      fun d => Classical.choose_spec d.2
    have hτ_of_uniq : ∀ (d : D) (τ : Fin N × Fin N × Fin N),
        τ ∈ oriC' → pbtcTriHasDirEdge τ d.1.1 d.1.2 = true → τ = τ_of d := by
      intro d τ hτ hdir
      by_contra hne
      exact hNoDupDir τ hτ (τ_of d) (hτ_of_spec d).1 hne d.1.1 d.1.2 ⟨hdir, (hτ_of_spec d).2⟩

    let d0_of : (τ : Fin N × Fin N × Fin N) → τ ∈ oriC' → D :=
      fun τ hτ => ⟨(τ.1, τ.2.1), ⟨τ, hτ, by simp [pbtcTriHasDirEdge]⟩⟩
    let d1_of : (τ : Fin N × Fin N × Fin N) → τ ∈ oriC' → D :=
      fun τ hτ => ⟨(τ.2.1, τ.2.2), ⟨τ, hτ, by simp [pbtcTriHasDirEdge]⟩⟩
    let d2_of : (τ : Fin N × Fin N × Fin N) → τ ∈ oriC' → D :=
      fun τ hτ => ⟨(τ.2.2, τ.1), ⟨τ, hτ, by simp [pbtcTriHasDirEdge]⟩⟩

    have hCardD_tris : Fintype.card D = 3 * trisC'.length := by
      let triDart : Fin oriC'.length × Fin 3 → D := fun ⟨j, k⟩ =>
        let τ := oriC'[j.val]'j.isLt
        have hτ : τ ∈ oriC' := List.getElem_mem j.isLt
        match k.val with
        | 0 => d0_of τ hτ
        | 1 => d1_of τ hτ
        | _ => d2_of τ hτ
      have hBij : Function.Bijective triDart := by
        constructor
        · rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hEq
          let τ₁ := oriC'[j₁.val]'j₁.isLt
          let τ₂ := oriC'[j₂.val]'j₂.isLt
          have hτ₁ : τ₁ ∈ oriC' := List.getElem_mem j₁.isLt
          have hτ₂ : τ₂ ∈ oriC' := List.getElem_mem j₂.isLt
          have hdir₁ : pbtcTriHasDirEdge τ₁ (triDart (j₁, k₁)).1.1 (triDart (j₁, k₁)).1.2 = true := by
            fin_cases k₁ <;> simp [triDart, d0_of, d1_of, d2_of, τ₁, pbtcTriHasDirEdge]
          have hdir₂ : pbtcTriHasDirEdge τ₂ (triDart (j₂, k₂)).1.1 (triDart (j₂, k₂)).1.2 = true := by
            fin_cases k₂ <;> simp [triDart, d0_of, d1_of, d2_of, τ₂, pbtcTriHasDirEdge]
          rw [hEq] at hdir₁
          have hτ_eq : τ₁ = τ₂ :=
            (hτ_of_uniq _ τ₁ hτ₁ hdir₁).trans (hτ_of_uniq _ τ₂ hτ₂ hdir₂).symm
          have hj_val : j₁.val = j₂.val :=
            (List.Nodup.getElem_inj_iff hori_nodup).mp hτ_eq
          have hj_eq : j₁ = j₂ := Fin.ext hj_val
          subst hj_eq
          obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ₁ hτ₁
          have hk_eq : k₁ = k₂ := by
            fin_cases k₁ <;> fin_cases k₂
            · rfl
            · exact absurd (congrArg (fun x : D => x.1.1) hEq) hd12
            · exact absurd (congrArg (fun x : D => x.1.1) hEq) hd31.symm
            · exact absurd (congrArg (fun x : D => x.1.1) hEq) hd12.symm
            · rfl
            · exact absurd (congrArg (fun x : D => x.1.1) hEq) hd23
            · exact absurd (congrArg (fun x : D => x.1.1) hEq) hd31
            · exact absurd (congrArg (fun x : D => x.1.1) hEq) hd23.symm
            · rfl
          exact Prod.ext rfl hk_eq
        · intro d
          have hτ : τ_of d ∈ oriC' := (hτ_of_spec d).1
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hτ
          have hdir := (hτ_of_spec d).2
          rw [← hget] at hdir
          simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir
          rcases hdir with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · refine ⟨(⟨j, hj⟩, ⟨0, by decide⟩), ?_⟩
            dsimp [triDart, d0_of]
            exact Subtype.ext (Prod.ext ha.symm hb.symm)
          · refine ⟨(⟨j, hj⟩, ⟨1, by decide⟩), ?_⟩
            dsimp [triDart, d1_of]
            exact Subtype.ext (Prod.ext ha.symm hb.symm)
          · refine ⟨(⟨j, hj⟩, ⟨2, by decide⟩), ?_⟩
            dsimp [triDart, d2_of]
            exact Subtype.ext (Prod.ext ha.symm hb.symm)
      have hCard := Fintype.card_of_bijective hBij
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hCard
      have hlen : trisC'.length = oriC'.length := List.length_map _
      omega

    have hEvenTris : Even trisC'.length := by
      have h23 : 2 * (surf2Edges N trisC').card = 3 * trisC'.length :=
        hCardD_edges.symm.trans hCardD_tris
      exact ⟨trisC'.length / 2, by omega⟩

    
    have hBlockPermProd : ∀ {β : Type} [DecidableEq β]
        (tag : D → β) (π : β → Equiv.Perm D) (L : List β),
        L.Nodup →
        (∀ b ∈ L, ∀ x : D, tag x ≠ b → π b x = x) →
        (∀ x : D, tag x ∉ L → (L.map π).prod x = x) ∧
        (∀ x : D, tag x ∈ L → (L.map π).prod x = π (tag x) x) := by
      intro β _ tag π L hL hFix
      have hTagPres : ∀ (b : β), (∀ x : D, tag x ≠ b → π b x = x) →
          ∀ x : D, tag x = b → tag (π b x) = b := by
        intro b hfb x htx
        by_contra hne
        have hfx : π b (π b x) = π b x := hfb (π b x) hne
        have hEq : π b x = x := (π b).injective hfx
        rw [hEq] at hne
        exact hne htx
      induction L with
      | nil =>
        simp
      | cons b bs ih =>
        obtain ⟨hb_not, hbs_nodup⟩ := List.nodup_cons.mp hL
        have hFix_bs : ∀ b' ∈ bs, ∀ x : D, tag x ≠ b' → π b' x = x :=
          fun b' hb' => hFix b' (List.mem_cons_of_mem b hb')
        obtain ⟨ih_out, ih_in⟩ := ih hbs_nodup hFix_bs
        constructor
        · intro x hx_not
          simp only [List.mem_cons, not_or] at hx_not
          simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
          rw [ih_out x hx_not.2]
          exact hFix b List.mem_cons_self x hx_not.1
        · intro x hx_in
          simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
          rcases List.mem_cons.mp hx_in with hEq | hMem
          · have hx_not_bs : tag x ∉ bs := hEq ▸ hb_not
            rw [ih_out x hx_not_bs, hEq]
          · have hne_b : tag x ≠ b := fun hEq => hb_not (hEq ▸ hMem)
            rw [ih_in x hMem]
            have htag_y : tag (π (tag x) x) = tag x :=
              hTagPres (tag x) (hFix (tag x) (List.mem_cons_of_mem b hMem)) x rfl
            exact hFix b List.mem_cons_self (π (tag x) x) (htag_y.symm ▸ hne_b)

    
    let cyclePerm : List D → Equiv.Perm D :=
      fun L => ((L.zip L.tail).map (fun p => Equiv.swap p.1 p.2)).prod
    have hCycNil : cyclePerm [] = 1 := rfl
    have hCycSingle : ∀ x : D, cyclePerm [x] = 1 := fun _ => rfl
    have hCycCons : ∀ (x y : D) (xs : List D),
        cyclePerm (x :: y :: xs) = Equiv.swap x y * cyclePerm (y :: xs) :=
      fun _ _ _ => rfl

    have hCycOut : ∀ (L : List D), ∀ z : D, z ∉ L → cyclePerm L z = z := by
      intro L
      induction L with
      | nil => intro z _; rfl
      | cons x rest ih =>
        cases rest with
        | nil => intro z _; rfl
        | cons y xs =>
          intro z hz
          have hz' : z ∉ y :: xs := fun h => hz (List.mem_cons_of_mem x h)
          simp only [List.mem_cons, not_or] at hz
          rw [hCycCons, Equiv.Perm.mul_apply, ih z hz']
          exact Equiv.swap_apply_of_ne_of_ne hz.1 hz.2.1

    have hCycStep : ∀ (L : List D), L.Nodup →
        ∀ (k : ℕ) (hk : k < L.length),
          cyclePerm L (L[k]'hk) =
            L[(k + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) := by
      intro L
      induction L with
      | nil => intro _ k hk; simp at hk
      | cons x rest ih =>
        cases rest with
        | nil =>
          intro _ k hk
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0
          simp [hCycSingle]
        | cons y xs =>
          intro hL k hk
          obtain ⟨hx_not, hyxs_nodup⟩ := List.nodup_cons.mp hL
          have hxy : x ≠ y := fun h => hx_not (by simp [h])
          rw [hCycCons, Equiv.Perm.mul_apply]
          cases k with
          | zero =>
            change Equiv.swap x y (cyclePerm (y :: xs) x) =
              (x :: y :: xs)[1 % (xs.length + 2)]'_
            rw [hCycOut (y :: xs) x hx_not, Equiv.swap_apply_left]
            have hmod : 1 % (xs.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
            simp [hmod]
          | succ k' =>
            have hk' : k' < (y :: xs).length := Nat.lt_of_succ_lt_succ hk
            change Equiv.swap x y (cyclePerm (y :: xs) ((y :: xs)[k']'hk')) = _
            rw [ih hyxs_nodup k' hk']
            by_cases hlast : k' + 1 < (y :: xs).length
            · have hmod1 : (k' + 1) % (y :: xs).length = k' + 1 := Nat.mod_eq_of_lt hlast
              have hmod2 : (k' + 1 + 1) % (x :: y :: xs).length = k' + 2 :=
                Nat.mod_eq_of_lt (Nat.succ_lt_succ hlast)
              simp only [hmod1, hmod2]
              have hmem_k1 : (y :: xs)[k' + 1]'hlast ∈ y :: xs := List.getElem_mem hlast
              have hne_x : (y :: xs)[k' + 1]'hlast ≠ x := fun h => hx_not (h ▸ hmem_k1)
              have hne_y : (y :: xs)[k' + 1]'hlast ≠ y := by
                intro h
                have h0 : (y :: xs)[0]'(by simp) = y := rfl
                have hinj := (List.Nodup.getElem_inj_iff hyxs_nodup).mp (h.trans h0.symm)
                omega
              exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
            · have hk'_eq : k' + 1 = (y :: xs).length := by omega
              have hmod1 : (k' + 1) % (y :: xs).length = 0 := by rw [hk'_eq, Nat.mod_self]
              have hmod2 : (k' + 1 + 1) % (x :: y :: xs).length = 0 := by
                have hlen_eq : k' + 1 + 1 = (x :: y :: xs).length := by
                  simpa using congrArg Nat.succ hk'_eq
                rw [hlen_eq, Nat.mod_self]
              simp only [hmod1, hmod2]
              exact Equiv.swap_apply_right x y

    have hCycSign : ∀ (L : List D), L.Nodup → L ≠ [] →
        Equiv.Perm.sign (cyclePerm L) * (-1 : ℤˣ) = (-1 : ℤˣ) ^ L.length := by
      intro L
      induction L with
      | nil => intro _ hne; exact absurd rfl hne
      | cons x rest ih =>
        cases rest with
        | nil =>
          intro _ _
          rw [hCycSingle, map_one, one_mul, List.length_singleton, pow_one]
        | cons y xs =>
          intro hL _
          obtain ⟨hx_not, hyxs_nodup⟩ := List.nodup_cons.mp hL
          have hxy : x ≠ y := fun h => hx_not (by simp [h])
          rw [hCycCons, map_mul, Equiv.Perm.sign_swap hxy, mul_assoc,
            ih hyxs_nodup (List.cons_ne_nil y xs)]
          change (-1 : ℤˣ) * (-1 : ℤˣ) ^ (y :: xs).length =
            (-1 : ℤˣ) ^ ((y :: xs).length + 1)
          rw [pow_succ']

    
    have hProdConst : ∀ {α : Type} (L : List α) (f : α → ℤˣ) (c : ℤˣ),
        (∀ a ∈ L, f a = c) → (L.map f).prod = c ^ L.length := by
      intro α L f c hf
      induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.prod_cons, hf a List.mem_cons_self,
          ih (fun b hb => hf b (List.mem_cons_of_mem a hb)), List.length_cons, pow_succ']

    
    let σ₂ : Equiv.Perm D := {
      toFun := fun d => ⟨(d.1.2, d.1.1), hDartSymm d.2⟩
      invFun := fun d => ⟨(d.1.2, d.1.1), hDartSymm d.2⟩
      left_inv := fun d => by ext <;> rfl
      right_inv := fun d => by ext <;> rfl
    }

    have hSign_σ₂ : Equiv.Perm.sign σ₂ = (-1 : ℤˣ) ^ (surf2Edges N trisC').card := by
      let L_E := (surf2Edges N trisC').toList
      let π_E : Finset (Fin N) → Equiv.Perm D := fun e =>
        if he : e ∈ surf2Edges N trisC' then
          let he_ne : e.Nonempty :=
            Finset.card_pos.mp (by have := (Finset.mem_filter.mp he).2.1; omega)
          let u := e.min' he_ne
          let v := e.max' he_ne
          have h_mm := hEdgeMinMax e he
          Equiv.swap
            ⟨(u, v), (hDartIffEdge u v).mpr ⟨ne_of_lt h_mm.1, h_mm.2 ▸ he⟩⟩
            ⟨(v, u), (hDartIffEdge v u).mpr ⟨(ne_of_lt h_mm.1).symm,
              by rw [Finset.pair_comm, ← h_mm.2]; exact he⟩⟩
        else 1
      let tag_E : D → Finset (Fin N) := fun d => {d.1.1, d.1.2}
      have hFix_E : ∀ e ∈ L_E, ∀ d : D, tag_E d ≠ e → π_E e d = d := by
        intro e he_L d hne_tag
        have he : e ∈ surf2Edges N trisC' := Finset.mem_toList.mp he_L
        have h_mm := hEdgeMinMax e he
        dsimp only [π_E]
        rw [dif_pos he]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro hd_eq
          apply hne_tag
          dsimp [tag_E]
          rw [show d.1.1 = _ from congrArg (fun x : D => x.1.1) hd_eq,
              show d.1.2 = _ from congrArg (fun x : D => x.1.2) hd_eq]
          exact h_mm.2.symm
        · intro hd_eq
          apply hne_tag
          dsimp [tag_E]
          rw [show d.1.1 = _ from congrArg (fun x : D => x.1.1) hd_eq,
              show d.1.2 = _ from congrArg (fun x : D => x.1.2) hd_eq,
              Finset.pair_comm]
          exact h_mm.2.symm
      obtain ⟨_, hIn_E⟩ := hBlockPermProd tag_E π_E L_E (Finset.nodup_toList _) hFix_E
      have hEq_σ₂ : σ₂ = (L_E.map π_E).prod := by
        ext d : 1
        have he_d : tag_E d ∈ surf2Edges N trisC' := ((hDartIffEdge d.1.1 d.1.2).mp d.2).2
        have he_L : tag_E d ∈ L_E := Finset.mem_toList.mpr he_d
        rw [hIn_E d he_L]
        dsimp only [π_E]
        rw [dif_pos he_d]
        have h_mm := hEdgeMinMax (tag_E d) he_d
        let he_ne : (tag_E d).Nonempty := ⟨d.1.1, by simp [tag_E]⟩
        let u := (tag_E d).min' he_ne
        let v := (tag_E d).max' he_ne
        have hab : d.1.1 ≠ d.1.2 := ((hDartIffEdge d.1.1 d.1.2).mp d.2).1
        have ha_uv : d.1.1 ∈ ({u, v} : Finset (Fin N)) := by rw [← h_mm.2]; simp [tag_E]
        have hb_uv : d.1.2 ∈ ({u, v} : Finset (Fin N)) := by rw [← h_mm.2]; simp [tag_E]
        let d_uv : D := ⟨(u, v), (hDartIffEdge u v).mpr ⟨ne_of_lt h_mm.1, h_mm.2 ▸ he_d⟩⟩
        let d_vu : D := ⟨(v, u), (hDartIffEdge v u).mpr ⟨(ne_of_lt h_mm.1).symm,
          by rw [Finset.pair_comm, ← h_mm.2]; exact he_d⟩⟩
        change σ₂ d = (Equiv.swap d_uv d_vu) d
        rcases Finset.mem_insert.mp ha_uv with ha_u | ha_v
        · have hb_v : d.1.2 = v := by
            rcases Finset.mem_insert.mp hb_uv with hb_u | hb_v'
            · exact absurd (ha_u.trans hb_u.symm) hab
            · exact Finset.mem_singleton.mp hb_v'
          have hd_uv : d = d_uv := Subtype.ext (Prod.ext ha_u hb_v)
          calc σ₂ d = d_vu := Subtype.ext (Prod.ext hb_v ha_u)
            _ = (Equiv.swap d_uv d_vu) d_uv := (Equiv.swap_apply_left d_uv d_vu).symm
            _ = (Equiv.swap d_uv d_vu) d := congrArg (Equiv.swap d_uv d_vu) hd_uv.symm
        · have ha_v' : d.1.1 = v := Finset.mem_singleton.mp ha_v
          have hb_u : d.1.2 = u := by
            rcases Finset.mem_insert.mp hb_uv with hb_u' | hb_v
            · exact hb_u'
            · exact absurd (ha_v'.trans (Finset.mem_singleton.mp hb_v).symm) hab
          have hd_vu : d = d_vu := Subtype.ext (Prod.ext ha_v' hb_u)
          calc σ₂ d = d_uv := Subtype.ext (Prod.ext hb_u ha_v')
            _ = (Equiv.swap d_uv d_vu) d_vu := (Equiv.swap_apply_right d_uv d_vu).symm
            _ = (Equiv.swap d_uv d_vu) d := congrArg (Equiv.swap d_uv d_vu) hd_vu.symm
      rw [hEq_σ₂, map_list_prod, List.map_map]
      have hEachNeg : ∀ e ∈ L_E, (Equiv.Perm.sign ∘ π_E) e = (-1 : ℤˣ) := by
        intro e he_L
        have he : e ∈ surf2Edges N trisC' := Finset.mem_toList.mp he_L
        have h_mm := hEdgeMinMax e he
        dsimp only [Function.comp_apply, π_E]
        rw [dif_pos he]
        refine Equiv.Perm.sign_swap ?_
        intro hEq
        have h1 := congrArg (fun x : D => x.1.1) hEq
        exact absurd h1 (ne_of_lt h_mm.1)
      rw [hProdConst L_E _ (-1 : ℤˣ) hEachNeg, Finset.length_toList]

    
    let π_F : (Fin N × Fin N × Fin N) → Equiv.Perm D := fun τ =>
      if hτ : τ ∈ oriC' then
        Equiv.swap (d0_of τ hτ) (d1_of τ hτ) * Equiv.swap (d1_of τ hτ) (d2_of τ hτ)
      else 1
    let σ₁ : Equiv.Perm D := (oriC'.map π_F).prod

    have hFix_F : ∀ τ ∈ oriC', ∀ d : D, τ_of d ≠ τ → π_F τ d = d := by
      intro τ hτ d hne
      dsimp only [π_F]
      rw [dif_pos hτ, Equiv.Perm.mul_apply]
      have hd0 : d ≠ d0_of τ hτ := fun h =>
        hne (h ▸ (hτ_of_uniq (d0_of τ hτ) τ hτ (by simp [d0_of, pbtcTriHasDirEdge])).symm)
      have hd1 : d ≠ d1_of τ hτ := fun h =>
        hne (h ▸ (hτ_of_uniq (d1_of τ hτ) τ hτ (by simp [d1_of, pbtcTriHasDirEdge])).symm)
      have hd2 : d ≠ d2_of τ hτ := fun h =>
        hne (h ▸ (hτ_of_uniq (d2_of τ hτ) τ hτ (by simp [d2_of, pbtcTriHasDirEdge])).symm)
      rw [Equiv.swap_apply_of_ne_of_ne hd1 hd2, Equiv.swap_apply_of_ne_of_ne hd0 hd1]

    have hσ₁_action : ∀ (τ : Fin N × Fin N × Fin N) (hτ : τ ∈ oriC'),
        σ₁ (d0_of τ hτ) = d1_of τ hτ ∧
        σ₁ (d1_of τ hτ) = d2_of τ hτ ∧
        σ₁ (d2_of τ hτ) = d0_of τ hτ := by
      obtain ⟨_, hIn_F⟩ := hBlockPermProd τ_of π_F oriC' hori_nodup hFix_F
      intro τ hτ
      obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ hτ
      have h01 : d0_of τ hτ ≠ d1_of τ hτ := fun h =>
        hd12 (congrArg (fun x : D => x.1.1) h)
      have h12_ne : d1_of τ hτ ≠ d2_of τ hτ := fun h =>
        hd23 (congrArg (fun x : D => x.1.1) h)
      have h20 : d2_of τ hτ ≠ d0_of τ hτ := fun h =>
        hd31 (congrArg (fun x : D => x.1.1) h)
      have ht0 : τ_of (d0_of τ hτ) = τ :=
        (hτ_of_uniq (d0_of τ hτ) τ hτ (by simp [d0_of, pbtcTriHasDirEdge])).symm
      have ht1 : τ_of (d1_of τ hτ) = τ :=
        (hτ_of_uniq (d1_of τ hτ) τ hτ (by simp [d1_of, pbtcTriHasDirEdge])).symm
      have ht2 : τ_of (d2_of τ hτ) = τ :=
        (hτ_of_uniq (d2_of τ hτ) τ hτ (by simp [d2_of, pbtcTriHasDirEdge])).symm
      have hmem0 : τ_of (d0_of τ hτ) ∈ oriC' := by rw [ht0]; exact hτ
      have hmem1 : τ_of (d1_of τ hτ) ∈ oriC' := by rw [ht1]; exact hτ
      have hmem2 : τ_of (d2_of τ hτ) ∈ oriC' := by rw [ht2]; exact hτ
      refine ⟨?_, ?_, ?_⟩
      · change (oriC'.map π_F).prod (d0_of τ hτ) = _
        rw [hIn_F _ hmem0, ht0]
        dsimp only [π_F]; simp only [hτ, ↓reduceDIte, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne h01 h20.symm, Equiv.swap_apply_left]
      · change (oriC'.map π_F).prod (d1_of τ hτ) = _
        rw [hIn_F _ hmem1, ht1]
        dsimp only [π_F]; simp only [hτ, ↓reduceDIte, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h20 h12_ne.symm]
      · change (oriC'.map π_F).prod (d2_of τ hτ) = _
        rw [hIn_F _ hmem2, ht2]
        dsimp only [π_F]; simp only [hτ, ↓reduceDIte, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]

    have hSign_σ₁ : Equiv.Perm.sign σ₁ = 1 := by
      dsimp only [σ₁]
      rw [map_list_prod, List.map_map]
      have hEachOne : ∀ τ ∈ oriC', (Equiv.Perm.sign ∘ π_F) τ = (1 : ℤˣ) := by
        intro τ hτ
        obtain ⟨hd12, hd23, _⟩ := hTriDist τ hτ
        have h01 : d0_of τ hτ ≠ d1_of τ hτ := fun h =>
          hd12 (congrArg (fun x : D => x.1.1) h)
        have h12_ne : d1_of τ hτ ≠ d2_of τ hτ := fun h =>
          hd23 (congrArg (fun x : D => x.1.1) h)
        dsimp only [Function.comp_apply, π_F]
        rw [dif_pos hτ, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12_ne]
        decide
      rw [hProdConst oriC' _ 1 hEachOne, one_pow]

    
    let τ_vert : Equiv.Perm D := σ₂ * σ₁⁻¹

    have hτ_vert_props : ∀ d : D,
        (τ_vert d).1.1 = d.1.1 ∧
        pbtcTriFinset (τ_of d) = {d.1.1, d.1.2, (τ_vert d).1.2} ∧
        d.1.2 ≠ (τ_vert d).1.2 ∧
        pbtcTriHasDirEdge (τ_of d) (τ_vert d).1.2 d.1.1 = true := by
      intro d
      have hspec := hτ_of_spec d
      set τ := τ_of d
      have hτ : τ ∈ oriC' := hspec.1
      obtain ⟨hact0, hact1, hact2⟩ := hσ₁_action τ hτ
      obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ hτ
      have hinv1 : σ₁.symm (d1_of τ hτ) = d0_of τ hτ := by
        rw [← hact0]; exact σ₁.symm_apply_apply _
      have hinv2 : σ₁.symm (d2_of τ hτ) = d1_of τ hτ := by
        rw [← hact1]; exact σ₁.symm_apply_apply _
      have hinv0 : σ₁.symm (d0_of τ hτ) = d2_of τ hτ := by
        rw [← hact2]; exact σ₁.symm_apply_apply _
      have htv_apply : ∀ x : D, τ_vert x = σ₂ (σ₁.symm x) := fun _ => rfl
      have hdir := hspec.2
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir
      rcases hdir with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hd_eq : d = d0_of τ hτ := Subtype.ext (Prod.ext ha hb)
        have htv : τ_vert d = σ₂ (d2_of τ hτ) := by
          rw [htv_apply, hd_eq, hinv0]
        rw [htv, ha, hb]
        refine ⟨rfl, ?_, hd23, by simp [σ₂, d2_of, pbtcTriHasDirEdge]⟩
        ext x; simp [pbtcTriFinset, σ₂, d2_of]
      · have hd_eq : d = d1_of τ hτ := Subtype.ext (Prod.ext ha hb)
        have htv : τ_vert d = σ₂ (d0_of τ hτ) := by
          rw [htv_apply, hd_eq, hinv1]
        rw [htv, ha, hb]
        refine ⟨rfl, ?_, hd31, by simp [σ₂, d0_of, pbtcTriHasDirEdge]⟩
        ext x; simp only [pbtcTriFinset, σ₂, d0_of, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · have hd_eq : d = d2_of τ hτ := Subtype.ext (Prod.ext ha hb)
        have htv : τ_vert d = σ₂ (d1_of τ hτ) := by
          rw [htv_apply, hd_eq, hinv2]
        rw [htv, ha, hb]
        refine ⟨rfl, ?_, hd12, by simp [σ₂, d1_of, pbtcTriHasDirEdge]⟩
        ext x; simp only [pbtcTriFinset, σ₂, d1_of, Finset.mem_insert, Finset.mem_singleton]
        tauto

    have hNoTwoCycle : ∀ d : D, τ_vert (τ_vert d) ≠ d := by
      intro d h2
      let d' := τ_vert d
      obtain ⟨h1_d, htri_d, _, hback_d⟩ := hτ_vert_props d
      obtain ⟨_, htri_d', _, _⟩ := hτ_vert_props d'
      have hfin_eq : pbtcTriFinset (τ_of d') = pbtcTriFinset (τ_of d) := by
        rw [htri_d', htri_d, show d'.1.1 = d.1.1 from h1_d, show (τ_vert d').1.2 = d.1.2 from
          congrArg (fun x : D => x.1.2) h2]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hτ_eq : τ_of d' = τ_of d :=
        hori_inj _ (hτ_of_spec d').1 _ (hτ_of_spec d).1 hfin_eq
      have hdir_d' : pbtcTriHasDirEdge (τ_of d) d.1.1 d'.1.2 = true := by
        rw [← hτ_eq, ← h1_d]
        exact (hτ_of_spec d').2
      obtain ⟨_, _, _, hnot_opp⟩ := hDirEdgeProps (τ_of d) (hτ_of_spec d).1 d.1.1 d'.1.2 hdir_d'
      exact hnot_opp hback_d

    
    have hExistsVertCycle : ∀ v ∈ C',
        ∃ L_v : List D,
          L_v ≠ [] ∧
          L_v.Nodup ∧
          (∀ d : D, d ∈ L_v ↔ d.1.1 = v) ∧
          (∀ d : D, d.1.1 = v → cyclePerm L_v d = τ_vert d) := by
      intro v hv
      let lkEdges := (trisC'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges, u ∈ s)
      obtain ⟨hLkConn, hLkDeg2⟩ := hVertLk v hv
      have hLkNodup : lkEdges.Nodup := by
        refine List.Nodup.map_on ?_ (hNodup.filter _)
        intro f₁ hf₁ f₂ hf₂ hEq
        have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        calc f₁ = insert v (f₁.erase v) := (Finset.insert_erase hv₁).symm
          _ = insert v (f₁ \ {v}) := by rw [Finset.sdiff_singleton_eq_erase]
          _ = insert v (f₂ \ {v}) := by rw [hEq]
          _ = insert v (f₂.erase v) := by rw [Finset.sdiff_singleton_eq_erase]
          _ = f₂ := Finset.insert_erase hv₂
      let E_c : Finset (Finset (Fin N)) := lkEdges.toFinset
      let V_c : Finset (Fin N) := Finset.univ.filter (fun u => ∃ e ∈ E_c, u ∈ e)
      have hVc_eq : V_c = lkVerts := by
        ext u; simp [V_c, E_c, lkVerts]
      have hEc_ne : E_c.Nonempty := by
        have hv_verts : v ∈ surf2Verts N trisC' := hVerts ▸ hv
        rcases Finset.mem_filter.mp hv_verts with ⟨_, f, hf, hvf⟩
        refine ⟨f \ {v}, List.mem_toFinset.mpr ?_⟩
        exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩, rfl⟩
      have hEc_card2 : ∀ e ∈ E_c, e.card = 2 := by
        intro e he
        rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨f, hf_filt, rfl⟩
        obtain ⟨hf, hvf_dec⟩ := List.mem_filter.mp hf_filt
        have hvf : v ∈ f := of_decide_eq_true hvf_dec
        have hf_card : f.card = 3 := (hTrisSub f hf).1
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf, hf_card]
      have hEc_conn : ∀ u ∈ V_c, ∀ w ∈ V_c,
          Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u w := by
        have hLiftRel : ∀ {x y : Fin N},
            Relation.ReflTransGen (fun a b => ∃ e ∈ lkEdges, a ∈ e ∧ b ∈ e) x y →
            Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) x y := by
          intro x y hrel
          induction hrel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨e, he, ha, hb⟩
            exact Relation.ReflTransGen.tail ih ⟨e, List.mem_toFinset.mpr he, ha, hb⟩
        intro u hu w hw
        have hu' : u ∈ lkVerts := by rwa [← hVc_eq]
        have hw' : w ∈ lkVerts := by rwa [← hVc_eq]
        exact hLiftRel (hLkConn.2 u hu' w hw')
      have hEc_deg2 : ∀ u ∈ V_c, (E_c.filter (fun e => u ∈ e)).card = 2 := by
        intro u hu
        have hu' : u ∈ lkVerts := by rwa [← hVc_eq]
        have hFiltEq : E_c.filter (fun e => u ∈ e) =
            (lkEdges.filter (fun s => decide (u ∈ s))).toFinset := by
          ext e; simp [E_c]
        rw [hFiltEq, List.toFinset_card_of_nodup (hLkNodup.filter _)]
        exact hLkDeg2 u hu'
      have hVc_dart : ∀ u : Fin N, u ∈ V_c ↔ DartPred v u := by
        intro u
        rw [hVc_eq]
        constructor
        · intro hu
          rcases Finset.mem_filter.mp hu with ⟨_, s, hs, hus⟩
          rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          obtain ⟨hf, hvf_dec⟩ := List.mem_filter.mp hf_filt
          have hvf : v ∈ f := of_decide_eq_true hvf_dec
          obtain ⟨huf, huv_ne⟩ := Finset.mem_sdiff.mp hus
          have hvu : v ≠ u := fun h => huv_ne (Finset.mem_singleton.mpr h.symm)
          have he_sub : ({v, u} : Finset (Fin N)) ⊆ f := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hvf
            · rw [Finset.mem_singleton.mp hx']; exact huf
          exact (hDartIffEdge v u).mpr ⟨hvu,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hvu, f, hf, he_sub⟩⟩
        · intro hd
          obtain ⟨hvu, _, _, _⟩ := hDartEdgeMem v u hd
          rcases hd with ⟨τ, hτ, hdir⟩
          obtain ⟨_, hv_t, hu_t, _⟩ := hDirEdgeProps τ hτ v u hdir
          have hf_mem : pbtcTriFinset τ ∈ trisC' := List.mem_map_of_mem hτ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, pbtcTriFinset τ \ {v}, ?_, ?_⟩
          · exact List.mem_map.mpr ⟨pbtcTriFinset τ,
              List.mem_filter.mpr ⟨hf_mem, decide_eq_true hv_t⟩, rfl⟩
          · exact Finset.mem_sdiff.mpr ⟨hu_t, by simp [hvu.symm]⟩
      have hStepInEc : ∀ d : D, d.1.1 = v → ({d.1.2, (τ_vert d).1.2} : Finset (Fin N)) ∈ E_c := by
        intro d hdv
        obtain ⟨_, htri, _, _⟩ := hτ_vert_props d
        have hf_mem : pbtcTriFinset (τ_of d) ∈ trisC' := List.mem_map_of_mem (hτ_of_spec d).1
        have hvd_ne1 : d.1.2 ≠ v := hdv ▸ ((hDartIffEdge d.1.1 d.1.2).mp d.2).1.symm
        have hvd_ne2 : (τ_vert d).1.2 ≠ v := by
          have hv_tv : (τ_vert d).1.1 = v := (hτ_vert_props d).1.trans hdv
          exact hv_tv ▸ ((hDartIffEdge _ _).mp (τ_vert d).2).1.symm
        have hvf : v ∈ pbtcTriFinset (τ_of d) := by rw [htri, hdv]; simp
        have hsdiff : pbtcTriFinset (τ_of d) \ {v} = {d.1.2, (τ_vert d).1.2} := by
          rw [htri, hdv]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxv⟩
            · exact absurd rfl hxv
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hvd_ne1⟩
            · exact ⟨Or.inr (Or.inr rfl), hvd_ne2⟩
        rw [← hsdiff]
        exact List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨pbtcTriFinset (τ_of d),
            List.mem_filter.mpr ⟨hf_mem, decide_eq_true hvf⟩, rfl⟩)

      
      have hWalkNbrDichot : ∀ (cyc : List (Fin N))
          (_hm3 : 3 ≤ cyc.length)
          (_hcyc_nodup : cyc.Nodup)
          (hcyc_mem : ∀ u : Fin N, u ∈ cyc ↔ u ∈ V_c)
          (_hcyc_edge : ∀ k : Fin cyc.length,
            ({cyc[k.val]'k.isLt,
              cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin N)) ∈ E_c)
          (k : ℕ) (hk : k < cyc.length),
            let m := cyc.length
            let u_cur := cyc[k]'hk
            let hd_cur : DartPred v u_cur := (hVc_dart u_cur).mp ((hcyc_mem u_cur).mp (List.getElem_mem hk))
            (τ_vert ⟨(v, u_cur), hd_cur⟩).1.2 =
              cyc[(k + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) ∨
            (τ_vert ⟨(v, u_cur), hd_cur⟩).1.2 =
              cyc[(k + m - 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) := by
        intro cyc hm3 hcyc_nodup hcyc_mem hcyc_edge k hk
        let m := cyc.length
        have hm_pos : 0 < m := by omega
        let idx_next := (k + 1) % m
        let idx_prev := (k + m - 1) % m
        have hnext_lt : idx_next < m := Nat.mod_lt _ hm_pos
        have hprev_lt : idx_prev < m := Nat.mod_lt _ hm_pos
        have hidx_prev_succ : (idx_prev + 1) % m = k := by
          dsimp only [idx_prev]
          rw [Nat.mod_add_mod]
          have hadd : k + m - 1 + 1 = k + m := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        have hidx_ne_np : idx_next ≠ idx_prev := by
          dsimp only [idx_next, idx_prev]
          by_cases hk1 : k + 1 < m
          · rw [Nat.mod_eq_of_lt hk1]
            by_cases hk0 : k = 0
            · subst hk0
              have hsub : (0 + m - 1) % m = m - 1 := by
                rw [Nat.zero_add]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hsub]; omega
            · have hsub : k + m - 1 = (k - 1) + m := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show k - 1 < m by omega)]; omega
          · have hk_last : k + 1 = m := by omega
            have h1 : (k + 1) % m = 0 := by rw [hk_last, Nat.mod_self]
            have hsub : k + m - 1 = (m - 2) + m := by omega
            rw [h1, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show m - 2 < m by omega)]; omega
        let u_cur := cyc[k]'hk
        let u_next := cyc[idx_next]'hnext_lt
        let u_prev := cyc[idx_prev]'hprev_lt
        have hun_ne_up : u_next ≠ u_prev := fun h =>
          hidx_ne_np ((List.Nodup.getElem_inj_iff hcyc_nodup).mp h)
        have he1_mem : ({u_cur, u_next} : Finset (Fin N)) ∈ E_c.filter (fun s => u_cur ∈ s) :=
          Finset.mem_filter.mpr ⟨hcyc_edge ⟨k, hk⟩, by simp⟩
        have he2_mem : ({u_cur, u_prev} : Finset (Fin N)) ∈ E_c.filter (fun s => u_cur ∈ s) := by
          refine Finset.mem_filter.mpr ⟨?_, by simp⟩
          rw [Finset.pair_comm]
          have hraw_prev := hcyc_edge ⟨idx_prev, hprev_lt⟩
          dsimp only [u_prev, u_cur]
          have hEqCur : cyc[(idx_prev + 1) % cyc.length]'(Nat.mod_lt _ hm_pos) = cyc[k]'hk := by
            congr 1
          rwa [← hEqCur]
        have he12_ne : ({u_cur, u_next} : Finset (Fin N)) ≠ {u_cur, u_prev} := by
          intro hEq
          have hmem : u_next ∈ ({u_cur, u_prev} : Finset (Fin N)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hmem with hcur | hprev
          · have hidx_eq := (List.Nodup.getElem_inj_iff hcyc_nodup).mp hcur
            dsimp only [idx_next] at hidx_eq
            by_cases hk1 : k + 1 < m
            · rw [Nat.mod_eq_of_lt hk1] at hidx_eq; omega
            · have hk_last : k + 1 = m := by omega
              rw [hk_last, Nat.mod_self] at hidx_eq; omega
          · exact hun_ne_up (Finset.mem_singleton.mp hprev)
        have hu_vc : u_cur ∈ V_c := (hcyc_mem u_cur).mp (List.getElem_mem hk)
        have hfilt_eq : E_c.filter (fun s => u_cur ∈ s) = {{u_cur, u_next}, {u_cur, u_prev}} := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact he1_mem
            · rw [Finset.mem_singleton.mp hx']; exact he2_mem
          · rw [hEc_deg2 u_cur hu_vc, Finset.card_pair he12_ne]
        let d_cur : D := ⟨(v, u_cur), (hVc_dart u_cur).mp hu_vc⟩
        have he_step : ({u_cur, (τ_vert d_cur).1.2} : Finset (Fin N)) ∈
            E_c.filter (fun s => u_cur ∈ s) :=
          Finset.mem_filter.mpr ⟨hStepInEc d_cur rfl, by simp⟩
        rw [hfilt_eq] at he_step
        have hw_ne_cur : (τ_vert d_cur).1.2 ≠ u_cur := (hτ_vert_props d_cur).2.2.1.symm
        rcases Finset.mem_insert.mp he_step with hEq1 | hEq2'
        · have hw_in : (τ_vert d_cur).1.2 ∈ ({u_cur, u_next} : Finset (Fin N)) := by
            rw [← hEq1]; simp
          rcases Finset.mem_insert.mp hw_in with h1 | h2
          · exact absurd h1 hw_ne_cur
          · exact Or.inl (Finset.mem_singleton.mp h2)
        · have hEq2 := Finset.mem_singleton.mp hEq2'
          have hw_in : (τ_vert d_cur).1.2 ∈ ({u_cur, u_prev} : Finset (Fin N)) := by
            rw [← hEq2]; simp
          rcases Finset.mem_insert.mp hw_in with h1 | h2
          · exact absurd h1 hw_ne_cur
          · exact Or.inr (Finset.mem_singleton.mp h2)

      obtain ⟨cyc_raw, hm3_raw, hraw_nodup, hraw_mem, hraw_edge⟩ :=
        hWalk N E_c hEc_ne hEc_card2 hEc_conn hEc_deg2

      
      have hrev_edge : ∀ k : Fin cyc_raw.reverse.length,
          ({cyc_raw.reverse[k.val]'k.isLt,
            cyc_raw.reverse[(k.val + 1) % cyc_raw.reverse.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Finset (Fin N)) ∈ E_c := by
        intro k
        let m := cyc_raw.length
        have hlen_rev : cyc_raw.reverse.length = m := List.length_reverse
        have hk_m : k.val < m := by omega
        by_cases hk1 : k.val + 1 < m
        · have hk1_rev : k.val + 1 < cyc_raw.reverse.length := by omega
          have hmod : (k.val + 1) % cyc_raw.reverse.length = k.val + 1 :=
            Nat.mod_eq_of_lt hk1_rev
          let j : Fin m := ⟨m - 1 - (k.val + 1), by omega⟩
          have hj1 : (j.val + 1) % m = m - 1 - k.val := by
            have hadd : j.val + 1 = m - 1 - k.val := by dsimp [j]; omega
            rw [hadd, Nat.mod_eq_of_lt (show m - 1 - k.val < m by omega)]
          have hA : cyc_raw.reverse[k.val]'k.isLt =
              cyc_raw[(j.val + 1) % m]'(Nat.mod_lt _ (by omega)) := by
            rw [List.getElem_reverse]
            congr 1
            exact hj1.symm
          have hB : cyc_raw.reverse[(k.val + 1) % cyc_raw.reverse.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = cyc_raw[j.val]'j.isLt := by
            rw [List.getElem_reverse]
            congr 1
            dsimp [j]
            omega
          rw [hA, hB, Finset.pair_comm]
          exact hraw_edge j
        · have hk_last_rev : k.val + 1 = cyc_raw.reverse.length := by omega
          have hmod : (k.val + 1) % cyc_raw.reverse.length = 0 := by
            rw [hk_last_rev, Nat.mod_self]
          let j : Fin m := ⟨m - 1, by omega⟩
          have hj1 : (j.val + 1) % m = 0 := by
            have hadd : j.val + 1 = m := by dsimp [j]; omega
            rw [hadd, Nat.mod_self]
          have hA : cyc_raw.reverse[k.val]'k.isLt =
              cyc_raw[(j.val + 1) % m]'(Nat.mod_lt _ (by omega)) := by
            rw [List.getElem_reverse]
            congr 1
            omega
          have hB : cyc_raw.reverse[(k.val + 1) % cyc_raw.reverse.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = cyc_raw[j.val]'j.isLt := by
            rw [List.getElem_reverse]
            congr 1
            dsimp [j]
            omega
          rw [hA, hB, Finset.pair_comm]
          exact hraw_edge j

      have h0_raw : 0 < cyc_raw.length := by omega
      have h1_raw : 1 < cyc_raw.length := by omega
      let d_raw0 : D := ⟨(v, cyc_raw[0]'h0_raw),
        (hVc_dart _).mp ((hraw_mem _).mp (List.getElem_mem h0_raw))⟩
      let cyc_v : List (Fin N) :=
        if (τ_vert d_raw0).1.2 = cyc_raw[1]'h1_raw then cyc_raw else cyc_raw.reverse

      have hcycv_props :
          3 ≤ cyc_v.length ∧
          cyc_v.Nodup ∧
          (∀ u : Fin N, u ∈ cyc_v ↔ u ∈ V_c) ∧
          (∀ k : Fin cyc_v.length,
            ({cyc_v[k.val]'k.isLt,
              cyc_v[(k.val + 1) % cyc_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin N)) ∈ E_c) := by
        by_cases hcond : (τ_vert d_raw0).1.2 = cyc_raw[1]'h1_raw
        · have hcv : cyc_v = cyc_raw := by dsimp [cyc_v]; simp [hcond]
          rw [hcv]
          exact ⟨hm3_raw, hraw_nodup, hraw_mem, hraw_edge⟩
        · have hcv : cyc_v = cyc_raw.reverse := by dsimp [cyc_v]; simp [hcond]
          rw [hcv]
          refine ⟨by simp [hm3_raw], List.nodup_reverse.mpr hraw_nodup, ?_, hrev_edge⟩
          intro u; rw [List.mem_reverse]; exact hraw_mem u

      obtain ⟨hm3_v, hnodup_v, hmem_v, hedge_v⟩ := hcycv_props
      have h0_v : 0 < cyc_v.length := by omega
      have h1_v : 1 < cyc_v.length := by omega

      have hAlign0 :
          (τ_vert ⟨(v, cyc_v[0]'h0_v),
            (hVc_dart _).mp ((hmem_v _).mp (List.getElem_mem h0_v))⟩).1.2 =
          cyc_v[1]'h1_v := by
        by_cases hcond : (τ_vert d_raw0).1.2 = cyc_raw[1]'h1_raw
        · have hcv : cyc_v = cyc_raw := by dsimp [cyc_v]; simp [hcond]
          have hd_eq0 : (⟨(v, cyc_v[0]'h0_v),
              (hVc_dart _).mp ((hmem_v _).mp (List.getElem_mem h0_v))⟩ : D) = d_raw0 := by
            refine Subtype.ext (Prod.ext rfl ?_)
            simp [hcv, d_raw0]
          have h1_eq : cyc_v[1]'h1_v = cyc_raw[1]'h1_raw := by simp [hcv]
          rw [hd_eq0, h1_eq]
          exact hcond
        · have hcv : cyc_v = cyc_raw.reverse := by dsimp [cyc_v]; simp [hcond]
          have hdich0 := hWalkNbrDichot cyc_raw hm3_raw hraw_nodup hraw_mem hraw_edge 0 h0_raw
          have hmod1_raw : (0 + 1) % cyc_raw.length = 1 := Nat.mod_eq_of_lt h1_raw
          have hmod_prev_raw : (0 + cyc_raw.length - 1) % cyc_raw.length = cyc_raw.length - 1 := by
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod1_raw, hmod_prev_raw] at hdich0
          have hraw0_to_last : (τ_vert d_raw0).1.2 =
              cyc_raw[cyc_raw.length - 1]'(by omega) :=
            hdich0.resolve_left hcond
          have hdich_rev0 := hWalkNbrDichot cyc_v hm3_v hnodup_v hmem_v hedge_v 0 h0_v
          have hmod1_v : (0 + 1) % cyc_v.length = 1 := Nat.mod_eq_of_lt h1_v
          have hmod_prev_v : (0 + cyc_v.length - 1) % cyc_v.length = cyc_v.length - 1 := by
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod1_v, hmod_prev_v] at hdich_rev0
          rcases hdich_rev0 with h_ok | h_bad
          · exact h_ok
          · exfalso
            have hcv0 : cyc_v[0]'h0_v = cyc_raw[cyc_raw.length - 1]'(by omega) := by
              simp [hcv]
            have hcv_last : cyc_v[cyc_v.length - 1]'(by omega) = cyc_raw[0]'h0_raw := by
              simp [hcv]
            let d_v0 : D := ⟨(v, cyc_v[0]'h0_v),
              (hVc_dart _).mp ((hmem_v _).mp (List.getElem_mem h0_v))⟩
            have htv1 : τ_vert d_raw0 = d_v0 := by
              refine Subtype.ext (Prod.ext (hτ_vert_props d_raw0).1 ?_)
              dsimp only [d_v0]
              exact hraw0_to_last.trans hcv0.symm
            have htv2 : τ_vert (τ_vert d_raw0) = d_raw0 := by
              rw [htv1]
              refine Subtype.ext (Prod.ext (hτ_vert_props d_v0).1 ?_)
              dsimp only [d_raw0]
              exact h_bad.trans hcv_last
            exact hNoTwoCycle d_raw0 htv2

      have hAlignAll : ∀ (k : ℕ) (hk : k < cyc_v.length),
          (τ_vert ⟨(v, cyc_v[k]'hk),
            (hVc_dart _).mp ((hmem_v _).mp (List.getElem_mem hk))⟩).1.2 =
          cyc_v[(k + 1) % cyc_v.length]'(Nat.mod_lt _ h0_v) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hmod : (0 + 1) % cyc_v.length = 1 := Nat.mod_eq_of_lt h1_v
          simpa only [hmod] using hAlign0
        | succ k' ih =>
          intro hk
          have hk' : k' < cyc_v.length := Nat.lt_of_succ_lt hk
          have hprev_step := ih hk'
          have hmod_k' : (k' + 1) % cyc_v.length = k' + 1 := Nat.mod_eq_of_lt hk
          simp only [hmod_k'] at hprev_step
          have hdich := hWalkNbrDichot cyc_v hm3_v hnodup_v hmem_v hedge_v (k' + 1) hk
          have hmod_back : (k' + 1 + cyc_v.length - 1) % cyc_v.length = k' := by
            have hadd : k' + 1 + cyc_v.length - 1 = k' + cyc_v.length := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hk']
          simp only [hmod_back] at hdich
          rcases hdich with h_ok | h_back
          · exact h_ok
          · exfalso
            let d_k' : D := ⟨(v, cyc_v[k']'hk'),
              (hVc_dart _).mp ((hmem_v _).mp (List.getElem_mem hk'))⟩
            let d_k1 : D := ⟨(v, cyc_v[k' + 1]'hk),
              (hVc_dart _).mp ((hmem_v _).mp (List.getElem_mem hk))⟩
            have htv1 : τ_vert d_k' = d_k1 :=
              Subtype.ext (Prod.ext (hτ_vert_props d_k').1 hprev_step)
            have htv2 : τ_vert (τ_vert d_k') = d_k' := by
              rw [htv1]
              exact Subtype.ext (Prod.ext (hτ_vert_props d_k1).1 h_back)
            exact hNoTwoCycle d_k' htv2

      let L_v : List D :=
        cyc_v.attach.map (fun ⟨u, hu⟩ => ⟨(v, u), (hVc_dart u).mp ((hmem_v u).mp hu)⟩)
      have hLv_len : L_v.length = cyc_v.length := by simp [L_v]
      have hLv_ne : L_v ≠ [] := by
        intro hnil
        have : L_v.length = 0 := by simp [hnil]
        omega
      have hLv_nodup : L_v.Nodup := by
        refine List.Nodup.map ?_ hnodup_v.attach
        rintro ⟨u₁, _⟩ ⟨u₂, _⟩ hEq
        have hu_eq : u₁ = u₂ := congrArg (fun x : D => x.1.2) hEq
        exact Subtype.ext hu_eq
      have hLv_mem : ∀ d : D, d ∈ L_v ↔ d.1.1 = v := by
        intro d
        constructor
        · intro hd_in
          rcases List.mem_map.mp hd_in with ⟨⟨u, _⟩, _, hEq⟩
          rw [← hEq]
        · intro hdv
          have hd_vu : DartPred v d.1.2 := hdv ▸ d.2
          have hu_in : d.1.2 ∈ cyc_v := (hmem_v d.1.2).mpr ((hVc_dart d.1.2).mpr hd_vu)
          refine List.mem_map.mpr ⟨⟨d.1.2, hu_in⟩, List.mem_attach _ _, ?_⟩
          exact Subtype.ext (Prod.ext hdv.symm rfl)
      have hLv_act : ∀ d : D, d.1.1 = v → cyclePerm L_v d = τ_vert d := by
        intro d hdv
        have hd_in : d ∈ L_v := (hLv_mem d).mpr hdv
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd_in
        rw [← hget, hCycStep L_v hLv_nodup k hk]
        have hk_cv : k < cyc_v.length := hLv_len ▸ hk
        let d_k : D := ⟨(v, cyc_v[k]'hk_cv),
          (hVc_dart _).mp ((hmem_v _).mp (List.getElem_mem hk_cv))⟩
        have hget_eq : L_v[k]'hk = d_k := by
          simp [L_v, d_k]
        have hget_next : L_v[(k + 1) % L_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) =
            ⟨(v, cyc_v[(k + 1) % cyc_v.length]'(Nat.mod_lt _ h0_v)),
              (hVc_dart _).mp ((hmem_v _).mp (List.getElem_mem (Nat.mod_lt _ h0_v)))⟩ := by
          simp [L_v, hLv_len]
        rw [hget_eq, hget_next]
        exact Subtype.ext (Prod.ext (hτ_vert_props d_k).1.symm (hAlignAll k hk_cv).symm)
      exact ⟨L_v, hLv_ne, hLv_nodup, hLv_mem, hLv_act⟩

    let Lv_of : (v : Fin N) → v ∈ C' → List D :=
      fun v hv => Classical.choose (hExistsVertCycle v hv)
    have hLv_spec : ∀ (v : Fin N) (hv : v ∈ C'),
        Lv_of v hv ≠ [] ∧
        (Lv_of v hv).Nodup ∧
        (∀ d : D, d ∈ Lv_of v hv ↔ d.1.1 = v) ∧
        (∀ d : D, d.1.1 = v → cyclePerm (Lv_of v hv) d = τ_vert d) :=
      fun v hv => Classical.choose_spec (hExistsVertCycle v hv)

    let L_V : List (Fin N) := C'.toList
    let π_V : Fin N → Equiv.Perm D := fun v =>
      if hv : v ∈ C' then cyclePerm (Lv_of v hv) else 1
    let tag_V : D → Fin N := fun d => d.1.1

    have hFix_V : ∀ v ∈ L_V, ∀ d : D, tag_V d ≠ v → π_V v d = d := by
      intro v hv_L d hne
      have hv : v ∈ C' := Finset.mem_toList.mp hv_L
      dsimp only [π_V]
      rw [dif_pos hv]
      have hd_not : d ∉ Lv_of v hv := fun hmem => hne (((hLv_spec v hv).2.2.1 d).mp hmem)
      exact hCycOut (Lv_of v hv) d hd_not

    have hEq_τ_vert : τ_vert = (L_V.map π_V).prod := by
      obtain ⟨_, hIn_V⟩ := hBlockPermProd tag_V π_V L_V (Finset.nodup_toList _) hFix_V
      ext d : 1
      have hv : d.1.1 ∈ C' := (hDartEdgeMem d.1.1 d.1.2 d.2).2.1
      have hv_L : tag_V d ∈ L_V := Finset.mem_toList.mpr hv
      rw [hIn_V d hv_L]
      dsimp only [π_V, tag_V]
      rw [dif_pos hv, (hLv_spec d.1.1 hv).2.2.2 d rfl]

    
    have hProdMulNegOne : ∀ {α : Type} (L : List α) (f : α → ℤˣ),
        (L.map f).prod * (-1 : ℤˣ) ^ L.length = (L.map (fun a => f a * (-1 : ℤˣ))).prod := by
      intro α L f
      induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ',
          List.map_cons, List.prod_cons, ← ih]
        ac_rfl

    have hProdNegOnePow : ∀ {α : Type} (L : List α) (g : α → ℕ),
        (L.map (fun a => (-1 : ℤˣ) ^ g a)).prod = (-1 : ℤˣ) ^ (L.map g).sum := by
      intro α L g
      induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, ← pow_add]

    let lenOf : Fin N → ℕ := fun v => if hv : v ∈ C' then (Lv_of v hv).length else 0

    have hSign_τ_vert : Equiv.Perm.sign τ_vert = (-1 : ℤˣ) ^ (surf2Edges N trisC').card := by
      dsimp only [τ_vert]
      rw [map_mul, map_inv, hSign_σ₂, hSign_σ₁, inv_one, mul_one]

    have hSignId :
        (-1 : ℤˣ) ^ ((surf2Edges N trisC').card + C'.card) =
          (-1 : ℤˣ) ^ (L_V.map lenOf).sum := by
      calc (-1 : ℤˣ) ^ ((surf2Edges N trisC').card + C'.card)
          = (-1 : ℤˣ) ^ (surf2Edges N trisC').card * (-1 : ℤˣ) ^ L_V.length := by
              rw [pow_add, Finset.length_toList]
        _ = Equiv.Perm.sign τ_vert * (-1 : ℤˣ) ^ L_V.length := by rw [← hSign_τ_vert]
        _ = (L_V.map (fun v => Equiv.Perm.sign (π_V v))).prod * (-1 : ℤˣ) ^ L_V.length := by
              rw [hEq_τ_vert, map_list_prod, List.map_map]; rfl
        _ = (L_V.map (fun v => Equiv.Perm.sign (π_V v) * (-1 : ℤˣ))).prod :=
              hProdMulNegOne L_V _
        _ = (L_V.map (fun v => (-1 : ℤˣ) ^ lenOf v)).prod := by
              congr 1
              refine List.map_congr_left (fun v hv_L => ?_)
              have hv : v ∈ C' := Finset.mem_toList.mp hv_L
              dsimp only [π_V, lenOf]
              rw [dif_pos hv, dif_pos hv]
              exact hCycSign (Lv_of v hv) (hLv_spec v hv).2.1 (hLv_spec v hv).1
        _ = (-1 : ℤˣ) ^ (L_V.map lenOf).sum := hProdNegOnePow L_V lenOf

    have hSumLen : (L_V.map lenOf).sum = Fintype.card D := by
      dsimp only [L_V]
      rw [Finset.sum_map_toList]
      have hCardFib : (Finset.univ : Finset D).card =
          ∑ v ∈ C', ((Finset.univ : Finset D).filter (fun d => d.1.1 = v)).card :=
        Finset.card_eq_sum_card_fiberwise
          (fun d _ => (hDartEdgeMem d.1.1 d.1.2 d.2).2.1)
      rw [← Finset.card_univ, hCardFib]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      dsimp only [lenOf]
      rw [dif_pos hv, ← List.toFinset_card_of_nodup (hLv_spec v hv).2.1]
      congr 1
      ext d
      simp [(hLv_spec v hv).2.2.1 d]

    have hPowOne : (-1 : ℤˣ) ^ ((surf2Edges N trisC').card + C'.card) = 1 := by
      rw [hSignId, hSumLen, hCardD_edges, pow_mul]
      have hsq : ((-1 : ℤˣ) ^ 2) = 1 := by decide
      rw [hsq, one_pow]

    have hEvenEV : Even ((surf2Edges N trisC').card + C'.card) := by
      let M_ev := (surf2Edges N trisC').card + C'.card
      have hdiv : M_ev = 2 * (M_ev / 2) + M_ev % 2 := (Nat.div_add_mod M_ev 2).symm
      by_cases hmod0 : M_ev % 2 = 0
      · exact ⟨M_ev / 2, by omega⟩
      · exfalso
        have hmod1 : M_ev % 2 = 1 := by omega
        have hpow_neg1 : (-1 : ℤˣ) ^ M_ev = -1 := by
          rw [hdiv, hmod1, pow_add, pow_mul, pow_one]
          have hsq : ((-1 : ℤˣ) ^ 2) = 1 := by decide
          rw [hsq, one_pow, one_mul]
        have h1_eq_neg1 : (-1 : ℤˣ) = 1 := hpow_neg1.symm.trans hPowOne
        exact absurd h1_eq_neg1 (by decide)

    obtain ⟨k_ev, hk_ev⟩ := hEvenEV
    obtain ⟨k_tr, hk_tr⟩ := hEvenTris
    refine ⟨(k_ev : ℤ) - ((surf2Edges N trisC').card : ℤ) + (k_tr : ℤ), ?_⟩
    dsimp only [chiC']
    omega

  
  
  
  
  have hGraphConnToPreconn : ∀ (m : ℕ) (verts : Finset (Fin m)) (cells : List (Finset (Fin m))),
      IsSimpleGraphConn verts cells →
      (∀ u ∈ verts, ∃ c ∈ cells, u ∈ c) →
      (∀ c ∈ cells, c.Nonempty ∧ c ⊆ verts) →
      IsPreconnected {w : Fin m → ℝ | ∃ c ∈ cells, w ∈ zhSimplexCarrier m c} := by
    intro m verts cells hConnG hCovG hSubG
    let X : Set (Fin m → ℝ) := {w : Fin m → ℝ | ∃ c ∈ cells, w ∈ zhSimplexCarrier m c}
    have hSingleMem : ∀ (c : Finset (Fin m)) {u : Fin m}, u ∈ c →
        Pi.single u (1 : ℝ) ∈ zhSimplexCarrier m c := by
      intro c u huc
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases h : i = u
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro i _ hne; exact Pi.single_eq_of_ne hne _
        · intro hnot; exact absurd (Finset.mem_univ u) hnot
      · intro i hi
        have hne : i ≠ u := fun h => hi (h ▸ huc)
        exact Pi.single_eq_of_ne hne _
    have hConvCell : ∀ c : Finset (Fin m), Convex ℝ (zhSimplexCarrier m c) := by
      intro c x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1]
        linarith
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi]
        ring
    have hPropSide : ∀ (A B : Set (Fin m → ℝ)),
        IsOpen A → IsOpen B → X ⊆ A ∪ B → X ∩ (A ∩ B) = ∅ →
        ∀ u₀ ∈ verts, Pi.single u₀ (1 : ℝ) ∈ A → X ⊆ A := by
      intro A B hA hB hAB hDisjAB u₀ hu₀ hu₀A
      have hCellSide : ∀ c ∈ cells, ∀ u ∈ c, Pi.single u (1 : ℝ) ∈ A →
          zhSimplexCarrier m c ⊆ A := by
        intro c hc u huc huA
        have hc_sub_X : zhSimplexCarrier m c ⊆ X := fun w hw => ⟨c, hc, hw⟩
        have hc_disj : zhSimplexCarrier m c ∩ (A ∩ B) = ∅ :=
          Set.subset_empty_iff.mp ((Set.inter_subset_inter_left _ hc_sub_X).trans (le_of_eq hDisjAB))
        rcases isPreconnected_iff_subset_of_disjoint.mp (hConvCell c).isPreconnected
            A B hA hB (hc_sub_X.trans hAB) hc_disj with hSubA | hSubB
        · exact hSubA
        · exfalso
          have hSingle_X : Pi.single u (1 : ℝ) ∈ X := ⟨c, hc, hSingleMem c huc⟩
          have h_in : Pi.single u (1 : ℝ) ∈ X ∩ (A ∩ B) :=
            ⟨hSingle_X, huA, hSubB (hSingleMem c huc)⟩
          rw [hDisjAB] at h_in
          exact h_in
      have hAllVerts : ∀ v : Fin m,
          Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) u₀ v →
          Pi.single v (1 : ℝ) ∈ A := by
        intro v hrel
        induction hrel with
        | refl => exact hu₀A
        | tail _ hstep ih =>
          rcases hstep with ⟨c, hc, ha_c, hb_c⟩
          exact hCellSide c hc _ ha_c ih (hSingleMem c hb_c)
      rintro w ⟨c, hc, hwc⟩
      obtain ⟨⟨u₁, hu₁_c⟩, hc_sub_v⟩ := hSubG c hc
      exact hCellSide c hc u₁ hu₁_c
        (hAllVerts u₁ (hConnG.2 u₀ hu₀ u₁ (hc_sub_v hu₁_c))) hwc
    rw [isPreconnected_iff_subset_of_disjoint]
    intro U V hU hV hUV hDisjUV
    obtain ⟨u₀, hu₀⟩ := hConnG.1
    obtain ⟨c₀, hc₀, hu₀_c₀⟩ := hCovG u₀ hu₀
    have hu₀_X : Pi.single u₀ (1 : ℝ) ∈ X := ⟨c₀, hc₀, hSingleMem c₀ hu₀_c₀⟩
    rcases hUV hu₀_X with hu₀U | hu₀V
    · exact Or.inl (hPropSide U V hU hV hUV hDisjUV u₀ hu₀ hu₀U)
    · have hVU : X ⊆ V ∪ U := by rw [Set.union_comm]; exact hUV
      have hDisjVU : X ∩ (V ∩ U) = ∅ := by rw [Set.inter_comm V U]; exact hDisjUV
      exact Or.inr (hPropSide V U hV hU hVU hDisjVU u₀ hu₀ hu₀V)

  have hM_pos : 0 < C'.card := by
    have hτ₀ : oriC'.head hori_ne ∈ oriC' := List.head_mem hori_ne
    obtain ⟨hcard₀, hsub₀⟩ := hCardSub _ hτ₀
    have hle := Finset.card_le_card hsub₀
    omega

  let M := C'.card
  let e_C : ↥C' ≃ Fin M := C'.equivFin
  let emb : Fin M → Fin N := fun i => (e_C.symm i).1
  have hemb_mem : ∀ i : Fin M, emb i ∈ C' := fun i => (e_C.symm i).2
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    exact e_C.symm.injective (Subtype.ext hij)
  let toFinM : Fin N → Fin M := fun v => if hv : v ∈ C' then e_C ⟨v, hv⟩ else ⟨0, hM_pos⟩
  have hto_emb : ∀ i : Fin M, toFinM (emb i) = i := by
    intro i
    dsimp only [toFinM, emb]
    rw [dif_pos (e_C.symm i).2]
    exact e_C.apply_symm_apply i
  have hemb_to : ∀ v ∈ C', emb (toFinM v) = v := by
    intro v hv
    dsimp only [toFinM, emb]
    rw [dif_pos hv]
    exact congrArg Subtype.val (e_C.symm_apply_apply ⟨v, hv⟩)
  have hinjOn_to : Set.InjOn toFinM (C' : Set (Fin N)) := by
    intro u hu v hv hEq
    rw [← hemb_to u hu, ← hemb_to v hv, hEq]

  let mapTri : Fin N × Fin N × Fin N → Fin M × Fin M × Fin M :=
    fun τ => (toFinM τ.1, toFinM τ.2.1, toFinM τ.2.2)
  let S : PBTCCombSurf2 := { n := M, tris := oriC'.map mapTri }

  have hTriFinMap : ∀ τ ∈ oriC',
      pbtcTriFinset (mapTri τ) = (pbtcTriFinset τ).image toFinM := by
    intro τ _
    ext i
    simp [pbtcTriFinset, mapTri]

  have hImgEmb_toFinM : ∀ s : Finset (Fin N), s ⊆ C' →
      (s.image toFinM).image emb = s := by
    intro s hs
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hemb_to y (hs hy)]
      exact hy
    · intro hx
      exact ⟨toFinM x, ⟨x, hx, rfl⟩, hemb_to x (hs hx)⟩

  have hImgToFinM_emb : ∀ s : Finset (Fin M),
      (s.image emb).image toFinM = s := by
    intro s
    ext i
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [hto_emb j]; exact hj
    · intro hi
      exact ⟨emb i, ⟨i, hi, rfl⟩, hto_emb i⟩

  have hMapTris : S.tris.map (fun f => (pbtcTriFinset f).image emb) = trisC' := by
    dsimp only [S, trisC']
    rw [List.map_map]
    refine List.map_congr_left (fun τ hτ => ?_)
    dsimp only [Function.comp_apply]
    rw [hTriFinMap τ hτ]
    exact hImgEmb_toFinM (pbtcTriFinset τ) (hCardSub τ hτ).2

  have hSTrisFinsets : S.tris.map pbtcTriFinset = trisC'.map (fun f₀ => f₀.image toFinM) := by
    dsimp only [S, trisC']
    rw [List.map_map, List.map_map]
    refine List.map_congr_left (fun τ hτ => ?_)
    exact hTriFinMap τ hτ

  have hEdgeSubEquiv : ∀ (e : Finset (Fin M)) (τ : Fin N × Fin N × Fin N),
      τ ∈ oriC' → (e ⊆ pbtcTriFinset (mapTri τ) ↔ e.image emb ⊆ pbtcTriFinset τ) := by
    intro e τ hτ
    rw [hTriFinMap τ hτ]
    have hsubC := (hCardSub τ hτ).2
    constructor
    · intro hsub x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp (hsub hi) with ⟨y, hy, hEq⟩
      rw [← hEq, hemb_to y (hsubC hy)]
      exact hy
    · intro hsub i hi
      have hmem : emb i ∈ pbtcTriFinset τ := hsub (Finset.mem_image_of_mem emb hi)
      rw [← hto_emb i]
      exact Finset.mem_image_of_mem toFinM hmem

  have hFilterEdgeLen : ∀ e : Finset (Fin M),
      (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length =
      (trisC'.filter (fun f₀ => decide (e.image emb ⊆ f₀))).length := by
    intro e
    dsimp only [S, trisC']
    rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
    congr 1
    refine List.filter_congr (fun τ hτ => ?_)
    simp [hEdgeSubEquiv e τ hτ]

  have hMapRelToFinM : ∀ {u w : Fin N} {cellsN : List (Finset (Fin N))},
      Relation.ReflTransGen (fun a b => ∃ s ∈ cellsN, a ∈ s ∧ b ∈ s) u w →
      Relation.ReflTransGen
        (fun a b => ∃ c ∈ cellsN.map (fun s => s.image toFinM), a ∈ c ∧ b ∈ c)
        (toFinM u) (toFinM w) := by
    intro u w cellsN hrel
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨s, hs, ha_s, hb_s⟩
      exact Relation.ReflTransGen.tail ih ⟨s.image toFinM, List.mem_map_of_mem hs,
        Finset.mem_image_of_mem toFinM ha_s, Finset.mem_image_of_mem toFinM hb_s⟩

  have hClosedS : IsPBTCClosedOrientSurf2 S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      dsimp only [S]
      intro hnil
      exact hori_ne (List.map_eq_nil_iff.mp hnil)
    · 
      rw [hSTrisFinsets]
      refine List.Nodup.map_on ?_ hNodup
      intro f₁ hf₁ f₂ hf₂ hEq
      rw [← hImgEmb_toFinM f₁ (hTrisSub f₁ hf₁).2, ← hImgEmb_toFinM f₂ (hTrisSub f₂ hf₂).2, hEq]
    · 
      intro f hf
      rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
      rw [hTriFinMap τ hτ,
        Finset.card_image_of_injOn (hinjOn_to.mono (hCardSub τ hτ).2)]
      exact (hCardSub τ hτ).1
    · 
      intro i
      have hi_verts : emb i ∈ surf2Verts N trisC' := hVerts ▸ hemb_mem i
      rcases Finset.mem_filter.mp hi_verts with ⟨_, f₀, hf₀, hi_f₀⟩
      rcases List.mem_map.mp hf₀ with ⟨τ, hτ, rfl⟩
      refine ⟨mapTri τ, List.mem_map_of_mem hτ, ?_⟩
      rw [hTriFinMap τ hτ, ← hto_emb i]
      exact Finset.mem_image_of_mem toFinM hi_f₀
    · 
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_pow, hlen_pos⟩
      have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he_pow).2
      rw [hFilterEdgeLen e] at hlen_pos ⊢
      obtain ⟨f₀, hf₀_filt⟩ := List.exists_mem_of_length_pos hlen_pos
      obtain ⟨hf₀, hsub_dec⟩ := List.mem_filter.mp hf₀_filt
      have he_img_mem : e.image emb ∈ surf2Edges N trisC' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Finset.card_image_of_injective e hemb_inj, he_card],
          f₀, hf₀, of_decide_eq_true hsub_dec⟩
      exact hEdgeMult (e.image emb) he_img_mem
    · 
      intro f₁ hf₁ f₂ hf₂ hne a b
      rcases List.mem_map.mp hf₁ with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp hf₂ with ⟨τ₂, hτ₂, rfl⟩
      have hτ_ne : τ₁ ≠ τ₂ := fun h => hne (congrArg mapTri h)
      have hDirLift : ∀ τ ∈ oriC', pbtcTriHasDirEdge (mapTri τ) a b = true →
          pbtcTriHasDirEdge τ (emb a) (emb b) = true := by
        intro τ hτ hdir
        have hsub := (hCardSub τ hτ).2
        have ht1 : τ.1 ∈ C' := hsub (by simp [pbtcTriFinset])
        have ht2 : τ.2.1 ∈ C' := hsub (by simp [pbtcTriFinset])
        have ht3 : τ.2.2 ∈ C' := hsub (by simp [pbtcTriFinset])
        simp only [pbtcTriHasDirEdge, mapTri, decide_eq_true_eq] at hdir ⊢
        rcases hdir with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨by rw [ha, hemb_to _ ht1], by rw [hb, hemb_to _ ht2]⟩
        · exact Or.inr (Or.inl ⟨by rw [ha, hemb_to _ ht2], by rw [hb, hemb_to _ ht3]⟩)
        · exact Or.inr (Or.inr ⟨by rw [ha, hemb_to _ ht3], by rw [hb, hemb_to _ ht1]⟩)
      rintro ⟨hd₁, hd₂⟩
      exact hNoDupDir τ₁ hτ₁ τ₂ hτ₂ hτ_ne (emb a) (emb b)
        ⟨hDirLift τ₁ hτ₁ hd₁, hDirLift τ₂ hτ₂ hd₂⟩
    · 
      intro i
      let v := emb i
      have hv : v ∈ C' := hemb_mem i
      let lkEdges_N := (trisC'.filter (fun f₀ => decide (v ∈ f₀))).map (fun f₀ => f₀ \ {v})
      let lkVerts_N := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges_N, u ∈ s)
      obtain ⟨hLkConn, _⟩ := hVertLk v hv
      let cells_i := lkEdges_N.map (fun s => s.image toFinM)
      let verts_i := lkVerts_N.image toFinM
      have hSetEq :
          {w : Fin S.n → ℝ |
            ∃ f ∈ S.tris, i ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {i})} =
          {w : Fin M → ℝ | ∃ c ∈ cells_i, w ∈ zhSimplexCarrier M c} := by
        ext w
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨f, hf, hi_f, hw⟩
          rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
          have hsubC := (hCardSub τ hτ).2
          rw [hTriFinMap τ hτ] at hi_f hw
          rcases Finset.mem_image.mp hi_f with ⟨y, hy, hy_eq⟩
          have hy_v : y = v := by
            dsimp only [v]
            rw [← hy_eq, hemb_to y (hsubC hy)]
          have hv_f₀ : v ∈ pbtcTriFinset τ := hy_v ▸ hy
          have hsdiff_eq : (pbtcTriFinset τ).image toFinM \ {i} =
              (pbtcTriFinset τ \ {v}).image toFinM := by
            ext j
            simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hji⟩
              refine ⟨x, ⟨hx, fun hxv => hji ?_⟩, rfl⟩
              rw [hxv]; dsimp [v]; exact hto_emb i
            · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩
              refine ⟨⟨x, hx, rfl⟩, fun hxi => hxv ?_⟩
              calc x = emb (toFinM x) := (hemb_to x (hsubC hx)).symm
                _ = emb i := congrArg emb hxi
          rw [hsdiff_eq] at hw
          refine ⟨(pbtcTriFinset τ \ {v}).image toFinM, ?_, hw⟩
          exact List.mem_map_of_mem
            (List.mem_map.mpr ⟨pbtcTriFinset τ,
              List.mem_filter.mpr ⟨List.mem_map_of_mem hτ, decide_eq_true hv_f₀⟩, rfl⟩)
        · rintro ⟨c, hc, hw⟩
          rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
          rcases List.mem_map.mp hs with ⟨f₀, hf₀_filt, rfl⟩
          obtain ⟨hf₀, hv_dec⟩ := List.mem_filter.mp hf₀_filt
          have hv_f₀ : v ∈ f₀ := of_decide_eq_true hv_dec
          rcases List.mem_map.mp hf₀ with ⟨τ, hτ, rfl⟩
          have hsubC := (hCardSub τ hτ).2
          have hsdiff_eq : (pbtcTriFinset τ \ {v}).image toFinM =
              pbtcTriFinset (mapTri τ) \ {i} := by
            rw [hTriFinMap τ hτ]
            ext j
            simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩
              refine ⟨⟨x, hx, rfl⟩, fun hxi => hxv ?_⟩
              calc x = emb (toFinM x) := (hemb_to x (hsubC hx)).symm
                _ = emb i := congrArg emb hxi
            · rintro ⟨⟨x, hx, rfl⟩, hji⟩
              refine ⟨x, ⟨hx, fun hxv => hji ?_⟩, rfl⟩
              rw [hxv]; dsimp [v]; exact hto_emb i
          refine ⟨mapTri τ, List.mem_map_of_mem hτ, ?_, ?_⟩
          · rw [hTriFinMap τ hτ, ← hto_emb i]
            exact Finset.mem_image_of_mem toFinM hv_f₀
          · rwa [← hsdiff_eq]
      rw [hSetEq]
      have hConn_i : IsSimpleGraphConn verts_i cells_i := by
        refine ⟨hLkConn.1.image toFinM, ?_⟩
        intro j₁ hj₁ j₂ hj₂
        rcases Finset.mem_image.mp hj₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hj₂ with ⟨u₂, hu₂, rfl⟩
        exact hMapRelToFinM (hLkConn.2 u₁ hu₁ u₂ hu₂)
      have hCov_i : ∀ j ∈ verts_i, ∃ c ∈ cells_i, j ∈ c := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨_, s, hs, hus⟩
        exact ⟨s.image toFinM, List.mem_map_of_mem hs, Finset.mem_image_of_mem toFinM hus⟩
      have hSub_i : ∀ c ∈ cells_i, c.Nonempty ∧ c ⊆ verts_i := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
        rcases List.mem_map.mp hs with ⟨f₀, hf₀_filt, hs_eq⟩
        obtain ⟨hf₀, hv_dec⟩ := List.mem_filter.mp hf₀_filt
        have hs_card : s.card = 2 := by
          rw [← hs_eq, Finset.sdiff_singleton_eq_erase,
            Finset.card_erase_of_mem (of_decide_eq_true hv_dec), (hTrisSub f₀ hf₀).1]
        have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨hs_ne.image toFinM, ?_⟩
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨u, hus, rfl⟩
        exact Finset.mem_image_of_mem toFinM
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hus⟩)
      exact hGraphConnToPreconn M verts_i cells_i hConn_i hCov_i hSub_i

  have hPreS : IsPreconnected S.carrier := by
    have hCarrEq : S.carrier =
        {w : Fin M → ℝ | ∃ c ∈ S.tris.map pbtcTriFinset, w ∈ zhSimplexCarrier M c} := by
      ext w
      constructor
      · rintro ⟨f, hf, hw⟩
        exact ⟨pbtcTriFinset f, List.mem_map_of_mem hf, hw⟩
      · rintro ⟨c, hc, hw⟩
        rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
        exact ⟨f, hf, hw⟩
    rw [hCarrEq]
    have hConnS : IsSimpleGraphConn (Finset.univ : Finset (Fin M)) (S.tris.map pbtcTriFinset) := by
      refine ⟨⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩, ?_⟩
      intro i _ j _
      rw [hSTrisFinsets, ← hto_emb i, ← hto_emb j]
      exact hMapRelToFinM (hConn.2 (emb i) (hemb_mem i) (emb j) (hemb_mem j))
    have hCovS : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        ∃ c ∈ S.tris.map pbtcTriFinset, i ∈ c := by
      intro i _
      obtain ⟨f, hf, hif⟩ := hClosedS.2.2.2.1 i
      exact ⟨pbtcTriFinset f, List.mem_map_of_mem hf, hif⟩
    have hSubS : ∀ c ∈ S.tris.map pbtcTriFinset, c.Nonempty ∧ c ⊆ Finset.univ := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
      have hcard := hClosedS.2.2.1 f hf
      exact ⟨Finset.card_pos.mp (by omega), Finset.subset_univ _⟩
    exact hGraphConnToPreconn M Finset.univ (S.tris.map pbtcTriFinset) hConnS hCovS hSubS

  have hEdgeCardEq : S.edgeSet.card = (surf2Edges N trisC').card := by
    refine Finset.card_bij (fun e _ => e.image emb) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he_pow, hlen_pos⟩
      have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he_pow).2
      rw [hFilterEdgeLen e] at hlen_pos
      obtain ⟨f₀, hf₀_filt⟩ := List.exists_mem_of_length_pos hlen_pos
      obtain ⟨hf₀, hsub_dec⟩ := List.mem_filter.mp hf₀_filt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Finset.card_image_of_injective e hemb_inj, he_card],
        f₀, hf₀, of_decide_eq_true hsub_dec⟩
    · intro e₁ _ e₂ _ hEq
      rw [← hImgToFinM_emb e₁, ← hImgToFinM_emb e₂, hEq]
    · intro e₀ he₀
      rcases Finset.mem_filter.mp he₀ with ⟨_, he₀_card, f₀, hf₀, he₀_sub⟩
      have he₀_subC : e₀ ⊆ C' := he₀_sub.trans (hTrisSub f₀ hf₀).2
      let e : Finset (Fin M) := e₀.image toFinM
      have he_img : e.image emb = e₀ := hImgEmb_toFinM e₀ he₀_subC
      have he_card : e.card = 2 := by
        dsimp only [e]
        rw [Finset.card_image_of_injOn (hinjOn_to.mono he₀_subC), he₀_card]
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he_card⟩, ?_⟩,
        he_img⟩
      rw [hFilterEdgeLen e, he_img, hEdgeMult e₀ he₀]
      omega

  have hEulerEq : pecsSurfEuler S = chiC' := by
    dsimp only [pecsSurfEuler, S, M, chiC', trisC']
    rw [hEdgeCardEq, List.length_map, List.length_map]

  
  have hChiGe1 : 1 ≤ chiC' := by
    have hle : 1 - chiC' ≤ 0 := Int.toNat_eq_zero.mp hToNat0
    omega
  have hChiLe2 : chiC' ≤ 2 := hEulerEq ▸ hEulerLe2 S hClosedS hPreS
  obtain ⟨m_chi, hm_chi⟩ := hEvenChi
  have hChi2 : chiC' = 2 := by omega
  have hSphere : IsPBTCComb2Sphere S := ⟨hClosedS, hPreS, hEulerEq.trans hChi2⟩

  
  
  
  let L_push : (Fin M → ℝ) →ₗ[ℝ] (Fin N → ℝ) := pbtcPushLinear emb
  let L_pull : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) := {
    toFun := fun w i => w (emb i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

  have hPushApplyEmb : ∀ (u : Fin M → ℝ) (j : Fin M), L_push u (emb j) = u j := by
    intro u j
    dsimp only [L_push, pbtcPushLinear]
    change (∑ i : Fin M, u i • Pi.single (emb i) (1 : ℝ)) (emb j) = u j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      have hne_emb : emb i ≠ emb j := fun h => hne (hemb_inj h)
      simp [Pi.single_eq_of_ne hne_emb.symm]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

  have hPushApplyOut : ∀ (u : Fin M → ℝ) (k : Fin N),
      (∀ i : Fin M, emb i ≠ k) → L_push u k = 0 := by
    intro u k hk_out
    dsimp only [L_push, pbtcPushLinear]
    change (∑ i : Fin M, u i • Pi.single (emb i) (1 : ℝ)) k = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp [Pi.single_eq_of_ne (hk_out i).symm]

  have hPushSum : ∀ u : Fin M → ℝ, (∑ k : Fin N, L_push u k) = ∑ i : Fin M, u i := by
    intro u
    dsimp only [L_push, pbtcPushLinear]
    change (∑ k : Fin N, (∑ i : Fin M, u i • Pi.single (emb i) (1 : ℝ)) k) = ∑ i : Fin M, u i
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_eq_single (emb i)]
    · simp
    · intro k _ hne; exact Pi.single_eq_of_ne hne _
    · intro hnot; exact absurd (Finset.mem_univ (emb i)) hnot

  have hPushMem : ∀ u ∈ S.carrier, L_push u ∈ surf2Carrier N trisC' := by
    rintro u ⟨f, hf, hu⟩
    have hf₀_mem : (pbtcTriFinset f).image emb ∈ trisC' := by
      rw [← hMapTris]
      exact List.mem_map_of_mem hf
    refine ⟨(pbtcTriFinset f).image emb, hf₀_mem, ?_, ?_, ?_⟩
    · intro k
      by_cases hex : ∃ j : Fin M, emb j = k
      · obtain ⟨j, rfl⟩ := hex
        rw [hPushApplyEmb]
        exact hu.1 j
      · push_neg at hex
        rw [hPushApplyOut u k hex]
    · rw [hPushSum, hu.2.1]
    · intro k hk_not
      by_cases hex : ∃ j : Fin M, emb j = k
      · obtain ⟨j, rfl⟩ := hex
        rw [hPushApplyEmb]
        exact hu.2.2 j (fun hj => hk_not (Finset.mem_image_of_mem emb hj))
      · push_neg at hex
        exact hPushApplyOut u k hex

  have hPushPullEq : ∀ w ∈ surf2Carrier N trisC', L_push (L_pull w) = w := by
    rintro w ⟨f₀, hf₀, hw⟩
    ext k
    by_cases hex : ∃ j : Fin M, emb j = k
    · obtain ⟨j, rfl⟩ := hex
      rw [hPushApplyEmb]
      rfl
    · push_neg at hex
      rw [hPushApplyOut (L_pull w) k hex]
      symm
      refine hw.2.2 k (fun hk_in => ?_)
      have hk_C : k ∈ C' := (hTrisSub f₀ hf₀).2 hk_in
      exact hex (toFinM k) (hemb_to k hk_C)

  have hPullMem : ∀ w ∈ surf2Carrier N trisC', L_pull w ∈ S.carrier := by
    intro w hw_carr
    have hEq_w : L_push (L_pull w) = w := hPushPullEq w hw_carr
    rcases hw_carr with ⟨f₀, hf₀, hw⟩
    rw [← hMapTris] at hf₀
    rcases List.mem_map.mp hf₀ with ⟨f, hf, rfl⟩
    refine ⟨f, hf, ?_, ?_, ?_⟩
    · intro i
      exact hw.1 (emb i)
    · rw [← hPushSum (L_pull w), hEq_w, hw.2.1]
    · intro i hi_not
      refine hw.2.2 (emb i) (fun hmem => hi_not ?_)
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq_emb⟩
      exact hemb_inj hEq_emb ▸ hj

  let γ_S : ℝ → (Fin S.n → ℝ) := fun t => L_pull (γ t)
  have hCont_S : ContinuousOn γ_S (Set.Icc (0 : ℝ) 1) :=
    L_pull.continuous_of_finiteDimensional.comp_continuousOn hCont
  have hClosed_S : γ_S 0 = γ_S 1 := congrArg L_pull hClosed
  have hMaps_S : Set.MapsTo γ_S (Set.Icc (0 : ℝ) 1) S.carrier :=
    fun t ht => hPullMem (γ t) (hMaps ht)

  obtain ⟨H_S, p₀_S, hp₀_S, hCont_HS, hMaps_HS, hPer_HS, hEnds_HS⟩ :=
    (hPuncSphere S hSphere).1 γ_S hCont_S hClosed_S hMaps_S

  refine ⟨fun q => L_push (H_S q), L_push p₀_S, hPushMem p₀_S hp₀_S,
    L_push.continuous_of_finiteDimensional.comp_continuousOn hCont_HS,
    fun s hs t ht => hPushMem (H_S (s, t)) (hMaps_HS s hs t ht),
    fun s hs => congrArg L_push (hPer_HS s hs),
    fun t ht => ?_⟩
  obtain ⟨h0, h1⟩ := hEnds_HS t ht
  refine ⟨?_, congrArg L_push h1⟩
  dsimp only
  rw [h0]
  exact hPushPullEq (γ t) (hMaps ht)


theorem cut2sh_two_bdry_double_cone_euler_nonpos : (∀ (S : PBTCCombSurf2), IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) →
    ∀ (N : ℕ) (C' : Finset (Fin N)) (oriC' : List (Fin N × Fin N × Fin N)) (cyc_m cyc_p : List (Fin N)),
      Cut2SHTwoBdryCompSpec N C' oriC' cyc_m cyc_p →
      let trisC' := oriC'.map pbtcTriFinset
      (C'.card : ℤ) - ((surf2Edges N trisC').card : ℤ) + (trisC'.length : ℤ) ≤ 0 :=
by
  intro hEulerLe2 N C' oriC' cyc_m cyc_p hSpec trisC'
  
  
  
  have hReflSymm : ∀ {α : Type} {R : α → α → Prop} {x y : α},
      Relation.ReflTransGen R x y → (∀ {a b}, R a b → R b a) →
        Relation.ReflTransGen R y x := by
    intro α R x y h hSymm
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hab _ ih => exact Relation.ReflTransGen.tail ih (hSymm hab)
  have hReflMono : ∀ {α : Type} {R₁ R₂ : α → α → Prop} {x y : α},
      Relation.ReflTransGen R₁ x y → (∀ {a b}, R₁ a b → R₂ a b) →
        Relation.ReflTransGen R₂ x y := by
    intro α R₁ R₂ x y h hImp
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hab _ ih => exact Relation.ReflTransGen.head (hImp hab) ih
  have hConnInsert : ∀ {M : ℕ} {V₀ : Finset (Fin M)}
      {E₀ E₁ : List (Finset (Fin M))} {p u₀ : Fin M} {s₀ : Finset (Fin M)},
      IsSimpleGraphConn V₀ E₀ →
      (∀ s ∈ E₀, s ∈ E₁) →
      u₀ ∈ V₀ → s₀ ∈ E₁ → p ∈ s₀ → u₀ ∈ s₀ →
      IsSimpleGraphConn (insert p V₀) E₁ := by
    intro M V₀ E₀ E₁ p u₀ s₀ hConn₀ hSub hu₀ hs₀ hp_s₀ hu₀_s₀
    refine ⟨Finset.insert_nonempty p V₀, ?_⟩
    have hReach : ∀ x ∈ insert p V₀,
        Relation.ReflTransGen (fun a b => ∃ s ∈ E₁, a ∈ s ∧ b ∈ s) u₀ x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx₀
      · exact Relation.ReflTransGen.single ⟨s₀, hs₀, hu₀_s₀, hp_s₀⟩
      · exact hReflMono (hConn₀.2 u₀ hu₀ x hx₀)
          (fun ⟨s, hs, ha, hb⟩ => ⟨s, hSub s hs, ha, hb⟩)
    intro x hx y hy
    have hxu := hReflSymm (hReach x hx) (fun ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩)
    exact Relation.ReflTransGen.trans hxu (hReach y hy)
  have hSimplexPreconn : ∀ {M : ℕ} (verts : Finset (Fin M))
      (cells : List (Finset (Fin M))),
      (∀ c ∈ cells, c.Nonempty ∧ c ⊆ verts) →
      IsSimpleGraphConn verts cells →
      IsPreconnected {w : Fin M → ℝ | ∃ c ∈ cells, w ∈ zhSimplexCarrier M c} := by
    intro M verts cells hCells hConnG
    let S : Set (Fin M → ℝ) := {w : Fin M → ℝ | ∃ c ∈ cells, w ∈ zhSimplexCarrier M c}
    have hSingleMem : ∀ {c : Finset (Fin M)} {u : Fin M},
        u ∈ c → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier M c := by
      intro c u hu
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · by_cases hiu : i = u
        · subst hiu; simp
        · simp [Pi.single_eq_of_ne hiu]
      · simp
      · have hiu : i ≠ u := fun h => hi (h ▸ hu)
        simp [Pi.single_eq_of_ne hiu]
    have hConvSimp : ∀ c : Finset (Fin M), Convex ℝ (zhSimplexCarrier M c) := by
      intro c w₁ hw₁ w₂ hw₂ a b ha hb hab
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi,
          mul_zero, add_zero]
    rw [isPreconnected_iff_subset_of_disjoint]
    intro U V hOpenU hOpenV hCov hDisj
    have hNotBoth : ∀ {z : Fin M → ℝ}, z ∈ S → z ∈ U → z ∈ V → False := by
      intro z hzS hzU hzV
      have hmem : z ∈ S ∩ (U ∩ V) := ⟨hzS, hzU, hzV⟩
      rw [hDisj] at hmem
      exact hmem
    have hCellDich : ∀ {c : Finset (Fin M)}, c ∈ cells →
        zhSimplexCarrier M c ⊆ U ∨ zhSimplexCarrier M c ⊆ V := by
      intro c hc
      have hSub : zhSimplexCarrier M c ⊆ S := fun z hz => ⟨c, hc, hz⟩
      refine (isPreconnected_iff_subset_of_disjoint.mp (hConvSimp c).isPreconnected)
        U V hOpenU hOpenV (Set.Subset.trans hSub hCov) ?_
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz_c, hzU, hzV⟩
      exact hNotBoth (hSub hz_c) hzU hzV
    have hCellInU : ∀ {c : Finset (Fin M)} {z : Fin M → ℝ},
        c ∈ cells → z ∈ zhSimplexCarrier M c → z ∈ U → zhSimplexCarrier M c ⊆ U := by
      intro c z hc hz hzU
      rcases hCellDich hc with hU | hV
      · exact hU
      · exact False.elim (hNotBoth ⟨c, hc, hz⟩ hzU (hV hz))
    have hCellInV : ∀ {c : Finset (Fin M)} {z : Fin M → ℝ},
        c ∈ cells → z ∈ zhSimplexCarrier M c → z ∈ V → zhSimplexCarrier M c ⊆ V := by
      intro c z hc hz hzV
      rcases hCellDich hc with hU | hV
      · exact False.elim (hNotBoth ⟨c, hc, hz⟩ (hU hz) hzV)
      · exact hV
    by_contra hNotSub
    rcases not_or.mp hNotSub with ⟨hNotU, hNotV⟩
    obtain ⟨x₀, hx₀S, hx₀_notU⟩ := Set.not_subset.mp hNotU
    obtain ⟨y₀, hy₀S, hy₀_notV⟩ := Set.not_subset.mp hNotV
    have hx₀V : x₀ ∈ V := by
      rcases hCov hx₀S with hU | hV
      · exact False.elim (hx₀_notU hU)
      · exact hV
    have hy₀U : y₀ ∈ U := by
      rcases hCov hy₀S with hU | hV
      · exact hU
      · exact False.elim (hy₀_notV hV)
    rcases hy₀S with ⟨c₁, hc₁, hy₀_c₁⟩
    rcases hx₀S with ⟨c₂, hc₂, hx₀_c₂⟩
    obtain ⟨u₁, hu₁_c₁⟩ := (hCells c₁ hc₁).1
    obtain ⟨u₂, hu₂_c₂⟩ := (hCells c₂ hc₂).1
    have hu₁_verts : u₁ ∈ verts := (hCells c₁ hc₁).2 hu₁_c₁
    have hu₂_verts : u₂ ∈ verts := (hCells c₂ hc₂).2 hu₂_c₂
    have hu₁_U : Pi.single u₁ (1 : ℝ) ∈ U :=
      hCellInU hc₁ hy₀_c₁ hy₀U (hSingleMem hu₁_c₁)
    have hu₂_V : Pi.single u₂ (1 : ℝ) ∈ V :=
      hCellInV hc₂ hx₀_c₂ hx₀V (hSingleMem hu₂_c₂)
    have hu₂_S : Pi.single u₂ (1 : ℝ) ∈ S := ⟨c₂, hc₂, hSingleMem hu₂_c₂⟩
    have hProp : ∀ a : Fin M,
        Relation.ReflTransGen (fun p q => ∃ c ∈ cells, p ∈ c ∧ q ∈ c) a u₂ →
        Pi.single a (1 : ℝ) ∈ U → Pi.single u₂ (1 : ℝ) ∈ U := by
      intro a hRel
      induction hRel using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hStep _ ih =>
          rcases hStep with ⟨c, hc, ha_c, hb_c⟩
          intro ha_U
          exact ih (hCellInU hc (hSingleMem ha_c) ha_U (hSingleMem hb_c))
    have hu₂_U : Pi.single u₂ (1 : ℝ) ∈ U :=
      hProp u₁ (hConnG.2 u₁ hu₁_verts u₂ hu₂_verts) hu₁_U
    exact hNotBoth hu₂_S hu₂_U hu₂_V

  
  
  
  have hCycEdgeInjCard : ∀ {M : ℕ} (cyc : List (Fin M)),
      3 ≤ cyc.length → cyc.Nodup →
      let cycEdge := fun k : Fin cyc.length =>
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin M))
      Function.Injective cycEdge ∧
      (∀ k : Fin cyc.length, (cycEdge k).card = 2) ∧
      ((Finset.univ : Finset (Fin cyc.length)).image cycEdge).card = cyc.length := by
    intro M cyc hL hNd cycEdge
    have hmod_succ : ∀ x < cyc.length,
        (x + 1) % cyc.length = if x + 1 < cyc.length then x + 1 else 0 := by
      intro x hx
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have hEq : x + 1 = cyc.length := by omega
        rw [hEq, Nat.mod_self]
    have hNeIdx : ∀ k : Fin cyc.length, (k.val + 1) % cyc.length ≠ k.val := by
      intro k
      rw [hmod_succ k.val k.isLt]
      split_ifs <;> omega
    have hNo2 : ∀ i j : Fin cyc.length,
        (i.val + 1) % cyc.length = j.val → (j.val + 1) % cyc.length = i.val → False := by
      intro i j hij hji
      rw [hmod_succ i.val i.isLt] at hij
      rw [hmod_succ j.val j.isLt] at hji
      split_ifs at hij hji <;> omega
    have hCard2 : ∀ k : Fin cyc.length, (cycEdge k).card = 2 := by
      intro k
      refine Finset.card_pair ?_
      intro hEq
      exact hNeIdx k ((hNd.getElem_inj_iff).mp hEq).symm
    have hInj : Function.Injective cycEdge := by
      intro i j hij
      have hui_mem : cyc[i.val]'i.isLt ∈ cycEdge j := by
        rw [← hij]
        exact Finset.mem_insert_self _ _
      have hvi_mem : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈ cycEdge j := by
        rw [← hij]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hui_mem with hu_eq | hu_nxt
      · exact Fin.ext ((hNd.getElem_inj_iff).mp hu_eq)
      · have hu_eq_vj : cyc[i.val]'i.isLt =
            cyc[(j.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
          Finset.mem_singleton.mp hu_nxt
        rcases Finset.mem_insert.mp hvi_mem with hv_eq_uj | hv_nxt
        · have hij1 : i.val = (j.val + 1) % cyc.length := (hNd.getElem_inj_iff).mp hu_eq_vj
          have hji1 : (i.val + 1) % cyc.length = j.val := (hNd.getElem_inj_iff).mp hv_eq_uj
          exact False.elim (hNo2 j i hij1.symm hji1)
        · have hv_eq_vj : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              cyc[(j.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
            Finset.mem_singleton.mp hv_nxt
          have hSame : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              cyc[i.val]'i.isLt := hv_eq_vj.trans hu_eq_vj.symm
          exact False.elim (hNeIdx i ((hNd.getElem_inj_iff).mp hSame))
    refine ⟨hInj, hCard2, ?_⟩
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]

  have hSingleCone : ∀ {M : ℕ} (p : Fin M) (cyc : List (Fin M)) (rev : Bool)
      (hL : 3 ≤ cyc.length), cyc.Nodup → p ∉ cyc →
      let cycEdge := fun k : Fin cyc.length =>
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin M))
      let cycEdges := (Finset.univ : Finset (Fin cyc.length)).image cycEdge
      let spokeEdges := cyc.toFinset.image (fun u => ({p, u} : Finset (Fin M)))
      let coneTuple := fun k : Fin cyc.length =>
        let u := cyc[k.val]'k.isLt
        let v := cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        if rev then (p, v, u) else (p, u, v)
      let cone := (List.finRange cyc.length).map coneTuple
      let coneTris := cone.map pbtcTriFinset
      cone.length = cyc.length ∧
      coneTris = (List.finRange cyc.length).map (fun k => insert p (cycEdge k)) ∧
      coneTris.Nodup ∧
      cycEdges.card = cyc.length ∧
      spokeEdges.card = cyc.length ∧
      (∀ c ∈ coneTris, c.card = 3 ∧ p ∈ c ∧ c ⊆ insert p cyc.toFinset) ∧
      (∃ c ∈ coneTris, p ∈ c ∧ cyc[0]'(by omega) ∈ c) ∧
      (∀ e : Finset (Fin M), e.card = 2 →
        ((p ∉ e ∧ e ∈ cycEdges) →
          (coneTris.filter (fun c => decide (e ⊆ c))).length = 1) ∧
        ((p ∉ e ∧ e ∉ cycEdges) →
          (coneTris.filter (fun c => decide (e ⊆ c))).length = 0) ∧
        ((p ∈ e ∧ e ∈ spokeEdges) →
          (coneTris.filter (fun c => decide (e ⊆ c))).length = 2) ∧
        ((p ∈ e ∧ e ∉ spokeEdges) →
          (coneTris.filter (fun c => decide (e ⊆ c))).length = 0)) ∧
      (let lk_p := (coneTris.filter (fun c => decide (p ∈ c))).map (fun c => c \ {p})
       let lkV_p := (Finset.univ : Finset (Fin M)).filter (fun u => ∃ s ∈ lk_p, u ∈ s)
       IsSimpleGraphConn lkV_p lk_p) ∧
      (∀ v : Fin M, v ≠ p →
        (v ∉ cyc → (coneTris.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v}) = []) ∧
        (v ∈ cyc →
          let lk_v := (coneTris.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
          (∀ s ∈ lk_v, ∃ u : Fin M, u ≠ v ∧ s = {p, u} ∧ ({v, u} : Finset (Fin M)) ∈ cycEdges) ∧
          (∃ u₀ : Fin M, ({p, u₀} : Finset (Fin M)) ∈ lk_v ∧ ({v, u₀} : Finset (Fin M)) ∈ cycEdges))) ∧
      (∀ f₁ ∈ cone, ∀ f₂ ∈ cone, f₁ ≠ f₂ → ∀ a b : Fin M,
        ¬ (pbtcTriHasDirEdge f₁ a b = true ∧ pbtcTriHasDirEdge f₂ a b = true)) ∧
      (∀ f ∈ cone, ∀ a b : Fin M, pbtcTriHasDirEdge f a b = true →
        a ∈ insert p cyc.toFinset ∧ b ∈ insert p cyc.toFinset ∧
        (a ≠ p → b ≠ p →
          ∃ k : Fin cyc.length,
            let u := cyc[k.val]'k.isLt
            let v := cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            if rev then a = v ∧ b = u else a = u ∧ b = v)) := by
    intro M p cyc rev hL hNd hp_not cycEdge cycEdges spokeEdges coneTuple cone coneTris
    obtain ⟨hInjEdge, hCardEdge, hCardCycEdges⟩ := hCycEdgeInjCard cyc hL hNd
    have hmod_succ : ∀ x < cyc.length,
        (x + 1) % cyc.length = if x + 1 < cyc.length then x + 1 else 0 := by
      intro x hx
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have hEq : x + 1 = cyc.length := by omega
        rw [hEq, Nat.mod_self]
    let nxt : Fin cyc.length → Fin cyc.length :=
      fun k => ⟨(k.val + 1) % cyc.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let prv : Fin cyc.length → Fin cyc.length :=
      fun k => if _ : k.val = 0 then ⟨cyc.length - 1, by omega⟩ else ⟨k.val - 1, by omega⟩
    have hNxtPrv : ∀ k : Fin cyc.length, nxt (prv k) = k := by
      intro k
      ext
      dsimp only [nxt, prv]
      split_ifs with hk
      · dsimp only
        rw [hmod_succ (cyc.length - 1) (by omega)]
        split_ifs <;> omega
      · dsimp only
        rw [hmod_succ (k.val - 1) (by omega)]
        split_ifs <;> omega
    have hNxtInj : Function.Injective nxt := by
      intro i j hij
      have hv : (nxt i).val = (nxt j).val := congrArg Fin.val hij
      dsimp only [nxt] at hv
      rw [hmod_succ i.val i.isLt, hmod_succ j.val j.isLt] at hv
      ext
      split_ifs at hv <;> omega
    have hNxtEqIff : ∀ i k : Fin cyc.length, nxt i = k ↔ i = prv k := by
      intro i k
      constructor
      · intro h; exact hNxtInj (h.trans (hNxtPrv k).symm)
      · rintro rfl; exact hNxtPrv k
    have hPrvNe : ∀ k : Fin cyc.length, prv k ≠ k := by
      intro k hEq
      have hv : (prv k).val = k.val := congrArg Fin.val hEq
      dsimp only [prv] at hv
      split_ifs at hv with hk <;> dsimp only at hv <;> omega
    have hp_not_edge : ∀ k : Fin cyc.length, p ∉ cycEdge k := by
      intro k hp_in
      rcases Finset.mem_insert.mp hp_in with h1 | h2
      · exact hp_not (h1 ▸ List.getElem_mem k.isLt)
      · exact hp_not ((Finset.mem_singleton.mp h2) ▸ List.getElem_mem (nxt k).isLt)
    have hTupleFinset : ∀ k : Fin cyc.length, pbtcTriFinset (coneTuple k) = insert p (cycEdge k) := by
      intro k
      dsimp only [coneTuple, cycEdge, pbtcTriFinset]
      cases rev
      · rfl
      · simp only [↓reduceIte]
        exact congrArg (insert p) (Finset.pair_comm _ _)
    have hConeTrisEq : coneTris = (List.finRange cyc.length).map (fun k => insert p (cycEdge k)) := by
      dsimp only [coneTris, cone]
      rw [List.map_map]
      exact List.map_congr_left (fun k _ => hTupleFinset k)
    have hConeLen : cone.length = cyc.length := by
      dsimp only [cone]
      rw [List.length_map, List.length_finRange]
    have hInjTri : Function.Injective (fun k : Fin cyc.length => insert p (cycEdge k)) := by
      intro i j hij
      have hErase : (insert p (cycEdge i)).erase p = (insert p (cycEdge j)).erase p :=
        congrArg (fun s => Finset.erase s p) hij
      rw [Finset.erase_insert (hp_not_edge i), Finset.erase_insert (hp_not_edge j)] at hErase
      exact hInjEdge hErase
    have hConeTrisNd : coneTris.Nodup := by
      rw [hConeTrisEq]
      exact (List.nodup_finRange cyc.length).map hInjTri
    have hCardSpoke : spokeEdges.card = cyc.length := by
      dsimp only [spokeEdges]
      have hInjSpoke : Set.InjOn (fun u : Fin M => ({p, u} : Finset (Fin M))) (cyc.toFinset : Set (Fin M)) := by
        intro u₁ hu₁ u₂ _ hEq
        dsimp only at hEq
        have hu₁_ne : u₁ ≠ p := fun h => hp_not (h ▸ List.mem_toFinset.mp hu₁)
        have hu₁_mem : u₁ ∈ ({p, u₂} : Finset (Fin M)) := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rcases Finset.mem_insert.mp hu₁_mem with h1 | h2
        · exact False.elim (hu₁_ne h1)
        · exact Finset.mem_singleton.mp h2
      rw [Finset.card_image_of_injOn hInjSpoke, List.toFinset_card_of_nodup hNd]
    have hConeTriProps : ∀ c ∈ coneTris, c.card = 3 ∧ p ∈ c ∧ c ⊆ insert p cyc.toFinset := by
      rw [hConeTrisEq]
      intro c hc
      rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
      refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
      · rw [Finset.card_insert_of_notMem (hp_not_edge k), hCardEdge k]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_e
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_)
          rcases Finset.mem_insert.mp hx_e with rfl | hx_v
          · exact List.getElem_mem k.isLt
          · rw [Finset.mem_singleton.mp hx_v]
            exact List.getElem_mem (nxt k).isLt
    have hCover0 : ∃ c ∈ coneTris, p ∈ c ∧ cyc[0]'(by omega) ∈ c := by
      rw [hConeTrisEq]
      let k0 : Fin cyc.length := ⟨0, by omega⟩
      exact ⟨insert p (cycEdge k0), List.mem_map_of_mem (List.mem_finRange k0),
        Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hFilterLenEq : ∀ (P : Fin cyc.length → Bool),
        ((List.finRange cyc.length).filter P).length =
          ((Finset.univ : Finset (Fin cyc.length)).filter (fun k => P k = true)).card := by
      intro P
      let fl := (List.finRange cyc.length).filter P
      have hfl_nd : fl.Nodup := (List.nodup_finRange cyc.length).filter P
      rw [← List.toFinset_card_of_nodup hfl_nd]
      congr 1
      ext k
      simp [fl]
    have hMult : ∀ e : Finset (Fin M), e.card = 2 →
        ((p ∉ e ∧ e ∈ cycEdges) →
          (coneTris.filter (fun c => decide (e ⊆ c))).length = 1) ∧
        ((p ∉ e ∧ e ∉ cycEdges) →
          (coneTris.filter (fun c => decide (e ⊆ c))).length = 0) ∧
        ((p ∈ e ∧ e ∈ spokeEdges) →
          (coneTris.filter (fun c => decide (e ⊆ c))).length = 2) ∧
        ((p ∈ e ∧ e ∉ spokeEdges) →
          (coneTris.filter (fun c => decide (e ⊆ c))).length = 0) := by
      intro e he2
      have hBaseLen : (coneTris.filter (fun c => decide (e ⊆ c))).length =
          ((Finset.univ : Finset (Fin cyc.length)).filter
            (fun k => e ⊆ insert p (cycEdge k))).card := by
        rw [hConeTrisEq, List.filter_map, List.length_map, Function.comp_def,
          hFilterLenEq (fun k => decide (e ⊆ insert p (cycEdge k)))]
        simp only [decide_eq_true_eq]
      have hNoP_iff : p ∉ e → ∀ k : Fin cyc.length,
          e ⊆ insert p (cycEdge k) ↔ e = cycEdge k := by
        intro hp_ne k
        constructor
        · intro hsub
          have hsub' : e ⊆ cycEdge k := by
            intro x hx
            rcases Finset.mem_insert.mp (hsub hx) with rfl | hx_k
            · exact False.elim (hp_ne hx)
            · exact hx_k
          exact Finset.eq_of_subset_of_card_le hsub' (by rw [he2, hCardEdge k])
        · rintro rfl
          exact Finset.subset_insert _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨hp_ne, he_cyc⟩
        rw [hBaseLen]
        rcases Finset.mem_image.mp he_cyc with ⟨k₀, _, hk₀⟩
        have hSet : (Finset.univ : Finset (Fin cyc.length)).filter
            (fun k => e ⊆ insert p (cycEdge k)) = {k₀} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hNoP_iff hp_ne k, ← hk₀]
          exact ⟨fun h => hInjEdge h.symm, fun h => h ▸ rfl⟩
        rw [hSet, Finset.card_singleton]
      · rintro ⟨hp_ne, he_ncyc⟩
        rw [hBaseLen]
        have hSet : (Finset.univ : Finset (Fin cyc.length)).filter
            (fun k => e ⊆ insert p (cycEdge k)) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [hNoP_iff hp_ne k]
          intro hEq
          exact he_ncyc (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
        rw [hSet, Finset.card_empty]
      · rintro ⟨hp_in, he_spoke⟩
        rw [hBaseLen]
        rcases Finset.mem_image.mp he_spoke with ⟨w, hw_tf, rfl⟩
        have hw_mem : w ∈ cyc := List.mem_toFinset.mp hw_tf
        have hw_ne_p : w ≠ p := fun h => hp_not (h ▸ hw_mem)
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hw_mem
        let k₀ : Fin cyc.length := ⟨i₀, hi₀⟩
        have hSubIff : ∀ k : Fin cyc.length,
            ({p, cyc[k₀.val]'k₀.isLt} : Finset (Fin M)) ⊆ insert p (cycEdge k) ↔
              (k = k₀ ∨ k = prv k₀) := by
          intro k
          constructor
          · intro hsub
            have hw_in : cyc[k₀.val]'k₀.isLt ∈ insert p (cycEdge k) :=
              hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            rcases Finset.mem_insert.mp hw_in with h_eq_p | hw_edge
            · exact False.elim (hw_ne_p h_eq_p)
            · rcases Finset.mem_insert.mp hw_edge with h_uk | h_vk
              · exact Or.inl (Fin.ext ((hNd.getElem_inj_iff).mp h_uk).symm)
              · have h_vk' : cyc[k₀.val]'k₀.isLt = cyc[(nxt k).val]'(nxt k).isLt :=
                  Finset.mem_singleton.mp h_vk
                have hNxtEq : nxt k = k₀ := Fin.ext ((hNd.getElem_inj_iff).mp h_vk').symm
                exact Or.inr ((hNxtEqIff k k₀).mp hNxtEq)
          · intro h_or x hx
            rcases Finset.mem_insert.mp hx with rfl | hx_w
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hx_w]
              refine Finset.mem_insert_of_mem ?_
              rcases h_or with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · have hEqNxt : nxt (prv k₀) = k₀ := hNxtPrv k₀
                have hElem : cyc[k₀.val]'k₀.isLt = cyc[(nxt (prv k₀)).val]'(nxt (prv k₀)).isLt := by
                  congr 1
                  exact (congrArg Fin.val hEqNxt).symm
                rw [hElem]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hSet : (Finset.univ : Finset (Fin cyc.length)).filter
            (fun k => ({p, cyc[k₀.val]'k₀.isLt} : Finset (Fin M)) ⊆ insert p (cycEdge k)) =
            {k₀, prv k₀} := by
          ext k
          simp [hSubIff k]
        rw [hSet, Finset.card_pair (Ne.symm (hPrvNe k₀))]
      · rintro ⟨hp_in, he_nspoke⟩
        rw [hBaseLen]
        have hCardErase : (e.erase p).card = 1 := by
          rw [Finset.card_erase_of_mem hp_in, he2]
        obtain ⟨w, hw_erase⟩ := Finset.card_eq_one.mp hCardErase
        have hw_mem_e : w ∈ e := Finset.mem_of_mem_erase (hw_erase ▸ Finset.mem_singleton_self w)
        have hw_ne_p : w ≠ p := Finset.ne_of_mem_erase (hw_erase ▸ Finset.mem_singleton_self w)
        have he_eq : e = {p, w} := by
          calc e = insert p (e.erase p) := (Finset.insert_erase hp_in).symm
            _ = {p, w} := by rw [hw_erase]
        have hw_not_cyc : w ∉ cyc := by
          intro hw_cyc
          apply he_nspoke
          rw [he_eq]
          exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hw_cyc)
        have hSet : (Finset.univ : Finset (Fin cyc.length)).filter
            (fun k => e ⊆ insert p (cycEdge k)) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hsub
          have hw_in : w ∈ insert p (cycEdge k) := hsub hw_mem_e
          rcases Finset.mem_insert.mp hw_in with rfl | hw_edge
          · exact hw_ne_p rfl
          · rcases Finset.mem_insert.mp hw_edge with rfl | hw_v
            · exact hw_not_cyc (List.getElem_mem k.isLt)
            · rw [Finset.mem_singleton.mp hw_v] at hw_not_cyc
              exact hw_not_cyc (List.getElem_mem (nxt k).isLt)
        rw [hSet, Finset.card_empty]
    have hApexLink :
        let lk_p := (coneTris.filter (fun c => decide (p ∈ c))).map (fun c => c \ {p})
        let lkV_p := (Finset.univ : Finset (Fin M)).filter (fun u => ∃ s ∈ lk_p, u ∈ s)
        IsSimpleGraphConn lkV_p lk_p := by
      intro lk_p lkV_p
      have hLkpEq : lk_p = (List.finRange cyc.length).map cycEdge := by
        dsimp only [lk_p]
        have hFiltSelf : coneTris.filter (fun c => decide (p ∈ c)) = coneTris :=
          List.filter_eq_self.mpr (fun c hc => decide_eq_true (hConeTriProps c hc).2.1)
        rw [hFiltSelf, hConeTrisEq, List.map_map]
        refine List.map_congr_left (fun k _ => ?_)
        rw [Function.comp_apply, Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hp_not_edge k)]
      have hLkVpEq : lkV_p = cyc.toFinset := by
        ext u
        simp only [lkV_p, hLkpEq, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
          List.mem_finRange, List.mem_toFinset]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, hu_k⟩
          rcases Finset.mem_insert.mp hu_k with rfl | hu_v
          · exact List.getElem_mem k.isLt
          · rw [Finset.mem_singleton.mp hu_v]
            exact List.getElem_mem (nxt k).isLt
        · intro hu_cyc
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu_cyc
          let k : Fin cyc.length := ⟨i, hi⟩
          exact ⟨cycEdge k, ⟨k, rfl⟩, Finset.mem_insert_self _ _⟩
      rw [hLkVpEq, hLkpEq]
      refine ⟨⟨cyc[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩, ?_⟩
      have hWalk0 : ∀ (r : ℕ) (hr : r < cyc.length),
          Relation.ReflTransGen
            (fun a b => ∃ s ∈ (List.finRange cyc.length).map cycEdge, a ∈ s ∧ b ∈ s)
            (cyc[0]'(by omega)) (cyc[r]'hr) := by
        intro r
        induction r with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ r ih =>
            intro hr1
            have hr : r < cyc.length := Nat.lt_of_succ_lt hr1
            let kr : Fin cyc.length := ⟨r, hr⟩
            have hNxtVal : (nxt kr).val = r + 1 := by
              dsimp only [nxt]
              rw [hmod_succ r hr]
              simp only [hr1, ↓reduceIte]
            have hStep : ∃ s ∈ (List.finRange cyc.length).map cycEdge,
                cyc[r]'hr ∈ s ∧ cyc[r + 1]'hr1 ∈ s := by
              refine ⟨cycEdge kr, List.mem_map_of_mem (List.mem_finRange kr),
                Finset.mem_insert_self _ _, ?_⟩
              have hEqElem : cyc[r + 1]'hr1 = cyc[(nxt kr).val]'(nxt kr).isLt := by
                congr 1
                exact hNxtVal.symm
              rw [hEqElem]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact Relation.ReflTransGen.tail (ih hr) hStep
      intro x hx y hy
      obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
      have hx0 := hReflSymm (hWalk0 ix hix) (fun ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩)
      exact Relation.ReflTransGen.trans hx0 (hWalk0 iy hiy)
    have hBaseLinks : ∀ v : Fin M, v ≠ p →
        (v ∉ cyc → (coneTris.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v}) = []) ∧
        (v ∈ cyc →
          let lk_v := (coneTris.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
          (∀ s ∈ lk_v, ∃ u : Fin M, u ≠ v ∧ s = {p, u} ∧ ({v, u} : Finset (Fin M)) ∈ cycEdges) ∧
          (∃ u₀ : Fin M, ({p, u₀} : Finset (Fin M)) ∈ lk_v ∧ ({v, u₀} : Finset (Fin M)) ∈ cycEdges)) := by
      intro v hv_ne_p
      refine ⟨?_, ?_⟩
      · intro hv_not_cyc
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro c hc
        simp only [decide_eq_true_eq]
        intro hv_in_c
        have hsub := (hConeTriProps c hc).2.2 hv_in_c
        rcases Finset.mem_insert.mp hsub with rfl | hv_tf
        · exact hv_ne_p rfl
        · exact hv_not_cyc (List.mem_toFinset.mp hv_tf)
      · intro hv_cyc lk_v
        refine ⟨?_, ?_⟩
        · intro s hs
          dsimp only [lk_v] at hs
          rcases List.mem_map.mp hs with ⟨c, hc_filt, rfl⟩
          rcases List.mem_filter.mp hc_filt with ⟨hc_mem, hv_dec⟩
          have hv_in_c : v ∈ c := of_decide_eq_true hv_dec
          rw [hConeTrisEq] at hc_mem
          rcases List.mem_map.mp hc_mem with ⟨k, _, rfl⟩
          have hv_edge : v ∈ cycEdge k := by
            rcases Finset.mem_insert.mp hv_in_c with rfl | hve
            · exact False.elim (hv_ne_p rfl)
            · exact hve
          have hCardUkVk : (cycEdge k).card = 2 := hCardEdge k
          let uk := cyc[k.val]'k.isLt
          let vk := cyc[(nxt k).val]'(nxt k).isLt
          have huk_ne_vk : uk ≠ vk := by
            intro hEq
            have h1 : (cycEdge k).card = 1 := by
              change ({uk, vk} : Finset (Fin M)).card = 1
              rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton]
            dsimp only [cycEdge] at h1 hCardUkVk
            omega
          rcases Finset.mem_insert.mp hv_edge with hv_uk | hv_vk
          · refine ⟨vk, hv_uk ▸ huk_ne_vk.symm, ?_, ?_⟩
            · ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, cycEdge]
              change (z = p ∨ z = uk ∨ z = vk) ∧ z ≠ v ↔ z = p ∨ z = vk
              subst hv_uk
              constructor
              · rintro ⟨rfl | rfl | rfl, hne⟩
                · exact Or.inl rfl
                · exact False.elim (hne rfl)
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hv_ne_p.symm⟩
                · exact ⟨Or.inr (Or.inr rfl), huk_ne_vk.symm⟩
            · subst hv_uk
              exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
          · have hv_vk' : v = vk := Finset.mem_singleton.mp hv_vk
            refine ⟨uk, hv_vk' ▸ huk_ne_vk, ?_, ?_⟩
            · ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, cycEdge]
              change (z = p ∨ z = uk ∨ z = vk) ∧ z ≠ v ↔ z = p ∨ z = uk
              subst hv_vk'
              constructor
              · rintro ⟨rfl | rfl | rfl, hne⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact False.elim (hne rfl)
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hv_ne_p.symm⟩
                · exact ⟨Or.inr (Or.inl rfl), huk_ne_vk⟩
            · subst hv_vk'
              rw [Finset.pair_comm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
        · obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hv_cyc
          let k₀ : Fin cyc.length := ⟨i₀, hi₀⟩
          let u₀ := cyc[(nxt k₀).val]'(nxt k₀).isLt
          have hu₀_ne : u₀ ≠ cyc[k₀.val]'k₀.isLt := by
            intro hEq
            have h1 : (cycEdge k₀).card = 1 := by
              change ({cyc[k₀.val]'k₀.isLt, u₀} : Finset (Fin M)).card = 1
              rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton]
            have h2 := hCardEdge k₀
            dsimp only [cycEdge] at h1 h2
            omega
          refine ⟨u₀, ?_, Finset.mem_image_of_mem _ (Finset.mem_univ k₀)⟩
          dsimp only [lk_v]
          rw [hConeTrisEq]
          have hc_mem : insert p (cycEdge k₀) ∈
              (List.finRange cyc.length).map (fun k => insert p (cycEdge k)) :=
            List.mem_map_of_mem (List.mem_finRange k₀)
          have hv_in : cyc[k₀.val]'k₀.isLt ∈ insert p (cycEdge k₀) :=
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hSdiffEq : insert p (cycEdge k₀) \ {cyc[k₀.val]'k₀.isLt} = {p, u₀} := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, cycEdge]
            change (z = p ∨ z = cyc[k₀.val]'k₀.isLt ∨ z = u₀) ∧ z ≠ cyc[k₀.val]'k₀.isLt ↔ z = p ∨ z = u₀
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact False.elim (hne rfl)
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hv_ne_p.symm⟩
              · exact ⟨Or.inr (Or.inr rfl), hu₀_ne⟩
          rw [← hSdiffEq]
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hc_mem, decide_eq_true hv_in⟩)
    have hElemNeP : ∀ k : Fin cyc.length, cyc[k.val]'k.isLt ≠ p :=
      fun k h => hp_not (h ▸ List.getElem_mem k.isLt)
    have hConeNoDupDir : ∀ f₁ ∈ cone, ∀ f₂ ∈ cone, f₁ ≠ f₂ → ∀ a b : Fin M,
        ¬ (pbtcTriHasDirEdge f₁ a b = true ∧ pbtcTriHasDirEdge f₂ a b = true) := by
      intro f₁ hf₁ f₂ hf₂ hne a b ⟨hd₁, hd₂⟩
      dsimp only [cone] at hf₁ hf₂
      rcases List.mem_map.mp hf₁ with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp hf₂ with ⟨k₂, _, rfl⟩
      have hk_ne : k₁ ≠ k₂ := fun h => hne (congrArg coneTuple h)
      dsimp only [coneTuple, pbtcTriHasDirEdge] at hd₁ hd₂
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂
        rcases of_decide_eq_true hd₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases of_decide_eq_true hd₂ with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hk_ne (Fin.ext ((hNd.getElem_inj_iff).mp h2))
          · exact hElemNeP k₂ h1.symm
          · exact hElemNeP k₁ h2
        · rcases of_decide_eq_true hd₂ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hElemNeP k₁ h1
          · exact hk_ne (Fin.ext ((hNd.getElem_inj_iff).mp h1))
          · exact hElemNeP (nxt k₁) h2
        · rcases of_decide_eq_true hd₂ with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hElemNeP (nxt k₁) h1
          · exact hElemNeP (nxt k₂) h2.symm
          · exact hk_ne (hNxtInj (Fin.ext ((hNd.getElem_inj_iff).mp h1)))
      · simp only [↓reduceIte] at hd₁ hd₂
        rcases of_decide_eq_true hd₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases of_decide_eq_true hd₂ with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hk_ne (hNxtInj (Fin.ext ((hNd.getElem_inj_iff).mp h2)))
          · exact hElemNeP (nxt k₂) h1.symm
          · exact hElemNeP (nxt k₁) h2
        · rcases of_decide_eq_true hd₂ with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hElemNeP (nxt k₁) h1
          · exact hk_ne (Fin.ext ((hNd.getElem_inj_iff).mp h2))
          · exact hElemNeP k₁ h2
        · rcases of_decide_eq_true hd₂ with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hElemNeP k₁ h1
          · exact hElemNeP k₂ h2.symm
          · exact hk_ne (Fin.ext ((hNd.getElem_inj_iff).mp h1))
    have hConeDirSupport : ∀ f ∈ cone, ∀ a b : Fin M, pbtcTriHasDirEdge f a b = true →
        a ∈ insert p cyc.toFinset ∧ b ∈ insert p cyc.toFinset ∧
        (a ≠ p → b ≠ p →
          ∃ k : Fin cyc.length,
            let u := cyc[k.val]'k.isLt
            let v := cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            if rev then a = v ∧ b = u else a = u ∧ b = v) := by
      intro f hf a b hd
      dsimp only [cone] at hf
      rcases List.mem_map.mp hf with ⟨k, _, rfl⟩
      dsimp only [coneTuple, pbtcTriHasDirEdge] at hd
      have hu_mem : cyc[k.val]'k.isLt ∈ insert p cyc.toFinset :=
        Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
      have hv_mem : cyc[(nxt k).val]'(nxt k).isLt ∈ insert p cyc.toFinset :=
        Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem (nxt k).isLt))
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
        rcases of_decide_eq_true hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_insert_self _ _, hu_mem, fun ha _ => False.elim (ha rfl)⟩
        · exact ⟨hu_mem, hv_mem, fun _ _ => ⟨k, rfl, rfl⟩⟩
        · exact ⟨hv_mem, Finset.mem_insert_self _ _, fun _ hb => False.elim (hb rfl)⟩
      · simp only [↓reduceIte] at hd ⊢
        rcases of_decide_eq_true hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_insert_self _ _, hv_mem, fun ha _ => False.elim (ha rfl)⟩
        · exact ⟨hv_mem, hu_mem, fun _ _ => ⟨k, rfl, rfl⟩⟩
        · exact ⟨hu_mem, Finset.mem_insert_self _ _, fun _ hb => False.elim (hb rfl)⟩
    exact ⟨hConeLen, hConeTrisEq, hConeTrisNd, hCardCycEdges, hCardSpoke, hConeTriProps,
      hCover0, hMult, hApexLink, hBaseLinks, hConeNoDupDir, hConeDirSupport⟩

  
  
  
  let E_m := (surf2BdryEdges N trisC').filter (fun e => e ⊆ cyc_m.toFinset)
  let E_p := (surf2BdryEdges N trisC').filter (fun e => e ⊆ cyc_p.toFinset)
  rcases hSpec with ⟨hori_ne, htris_nd, hCardSub, hVerts, hConn,
    hLen_m, hNd_m, hLen_p, hNd_p, hDisj_mp, hSub_m, hSub_p,
    hBdry_eq, _hMem_m, _hMem_p, hEdge_m, hEdge_p, hCard_Em, hCard_Ep,
    hEdgeMult, hNoDupDir, _hIntDir, hOri_m, hOri_p, hLkConn⟩

  let cycEdge_m_N := fun k : Fin cyc_m.length =>
    ({cyc_m[k.val]'k.isLt,
      cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin N))
  let cycEdges_m_N := (Finset.univ : Finset (Fin cyc_m.length)).image cycEdge_m_N
  let cycEdge_p_N := fun k : Fin cyc_p.length =>
    ({cyc_p[k.val]'k.isLt,
      cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin N))
  let cycEdges_p_N := (Finset.univ : Finset (Fin cyc_p.length)).image cycEdge_p_N

  have hEmEqCyc : cycEdges_m_N = E_m := by
    obtain ⟨_, _, hCard_cm⟩ := hCycEdgeInjCard cyc_m hLen_m hNd_m
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hCard_Em, hCard_cm])
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact hEdge_m k
  have hEpEqCyc : cycEdges_p_N = E_p := by
    obtain ⟨_, _, hCard_cp⟩ := hCycEdgeInjCard cyc_p hLen_p hNd_p
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hCard_Ep, hCard_cp])
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact hEdge_p k
  have hBdryEqN : surf2BdryEdges N trisC' = cycEdges_m_N ∪ cycEdges_p_N := by
    change surf2BdryEdges N (oriC'.map pbtcTriFinset) = E_m ∪ E_p at hBdry_eq
    change surf2BdryEdges N (oriC'.map pbtcTriFinset) = cycEdges_m_N ∪ cycEdges_p_N
    rw [hBdry_eq, ← hEmEqCyc, ← hEpEqCyc]

  let m : ℕ := C'.card
  let K : ℕ := m + 2
  let e_C : ↥C' ≃ Fin m := C'.equivFin
  let V_base : Finset (Fin K) := (Finset.univ : Finset (Fin m)).image (Fin.castAdd 2)
  let p_m : Fin K := ⟨m, by omega⟩
  let p_p : Fin K := ⟨m + 1, by omega⟩
  let ψ : Fin N → Fin K := fun x =>
    if hx : x ∈ C' then Fin.castAdd 2 (e_C ⟨x, hx⟩) else p_m

  have hMemVbase : ∀ z : Fin K, z ∈ V_base ↔ z.val < m := by
    intro z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact i.isLt
    · intro hlt
      exact Finset.mem_image.mpr ⟨⟨z.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hp_m_not_V : p_m ∉ V_base := by rw [hMemVbase]; dsimp [p_m]; omega
  have hp_p_not_V : p_p ∉ V_base := by rw [hMemVbase]; dsimp [p_p]; omega
  have hp_m_ne_p : p_m ≠ p_p := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [p_m, p_p] at hv
    omega
  have hVertCases : ∀ z : Fin K, z ∈ V_base ∨ z = p_m ∨ z = p_p := by
    intro z
    by_cases hz : z.val < m
    · exact Or.inl ((hMemVbase z).mpr hz)
    · have h1 : z.val = m ∨ z.val = m + 1 := by omega
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext h1))
  have hPsiInV : ∀ x : Fin N, ψ x ∈ V_base ↔ x ∈ C' := by
    intro x
    by_cases hx : x ∈ C'
    · simp only [ψ, hx, ↓reduceDIte, hMemVbase, Fin.val_castAdd]
      exact ⟨fun _ => trivial, fun _ => (e_C ⟨x, hx⟩).isLt⟩
    · simp only [ψ, hx, ↓reduceDIte, hp_m_not_V]
  have hInj1 : ∀ {x y : Fin N}, x ∈ C' → (ψ x = ψ y ↔ x = y) := by
    intro x y hx
    constructor
    · intro hEq
      have hy : y ∈ C' := (hPsiInV y).mp (hEq ▸ (hPsiInV x).mpr hx)
      simp only [ψ, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (e_C.injective (Fin.castAdd_injective m 2 hEq))
    · rintro rfl; rfl
  have hImgC' : C'.image ψ = V_base := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact (hPsiInV x).mpr hx
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      let x := e_C.symm i
      refine Finset.mem_image.mpr ⟨x.1, x.2, ?_⟩
      simp only [ψ, x.2, ↓reduceDIte]
      congr 1
      exact e_C.apply_symm_apply i
  have hCardImg : ∀ {s : Finset (Fin N)}, s ⊆ C' → (s.image ψ).card = s.card :=
    fun hs => Finset.card_image_of_injOn (fun _ hx _ _ hEq => (hInj1 (hs hx)).mp hEq)
  have hSubImgIff : ∀ {s t : Finset (Fin N)}, s ⊆ C' → (s.image ψ ⊆ t.image ψ ↔ s ⊆ t) := by
    intro s t hs
    constructor
    · intro h x hx
      rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem ψ hx)) with ⟨y, hy, hyx⟩
      rw [(hInj1 (hs hx)).mp hyx.symm]
      exact hy
    · exact Finset.image_subset_image
  have hEqImgIff : ∀ {s t : Finset (Fin N)}, s ⊆ C' → t ⊆ C' →
      (s.image ψ = t.image ψ ↔ s = t) := by
    intro s t hs ht
    constructor
    · intro h
      exact Finset.Subset.antisymm ((hSubImgIff hs).mp (le_of_eq h))
        ((hSubImgIff ht).mp (le_of_eq h.symm))
    · rintro rfl; rfl
  have hMemImgIff : ∀ {v : Fin N} {t : Finset (Fin N)}, v ∈ C' → (ψ v ∈ t.image ψ ↔ v ∈ t) := by
    intro v t hv
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨y, hy, hyv⟩
      rw [(hInj1 hv).mp hyv.symm]
      exact hy
    · exact Finset.mem_image_of_mem ψ
  have hSdiffImg : ∀ {v : Fin N} {f : Finset (Fin N)}, v ∈ C' →
      (f \ {v}).image ψ = f.image ψ \ {ψ v} := by
    intro v f hv
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun hEq => hxv ((hInj1 hv).mp hEq.symm).symm⟩
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, ⟨hx, fun hEq => hne (congrArg ψ hEq)⟩, rfl⟩

  let mapTri : Fin N × Fin N × Fin N → Fin K × Fin K × Fin K :=
    fun τ => (ψ τ.1, ψ τ.2.1, ψ τ.2.2)
  let ori_base : List (Fin K × Fin K × Fin K) := oriC'.map mapTri
  let tris_base : List (Finset (Fin K)) := ori_base.map pbtcTriFinset
  let cyc_m₂ : List (Fin K) := cyc_m.map ψ
  let cyc_p₂ : List (Fin K) := cyc_p.map ψ

  have hCardSubTris : ∀ f ∈ trisC', f.card = 3 ∧ f ⊆ C' := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
    exact hCardSub τ hτ
  have hEdgeSubC' : ∀ e ∈ surf2Edges N trisC', e.card = 2 ∧ e ⊆ C' := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, he2, f, hf, hef⟩
    exact ⟨he2, Finset.Subset.trans hef (hCardSubTris f hf).2⟩
  have hTrisBaseEq : tris_base = trisC'.map (fun f => f.image ψ) := by
    dsimp only [tris_base, ori_base, trisC']
    rw [List.map_map, List.map_map]
    refine List.map_congr_left (fun τ _ => ?_)
    simp [mapTri, pbtcTriFinset, Finset.image_insert, Finset.image_singleton]
  have hori_base_ne : ori_base ≠ [] :=
    fun hNil => hori_ne (List.map_eq_nil_iff.mp hNil)
  have htris_base_nd : tris_base.Nodup := by
    rw [hTrisBaseEq]
    exact htris_nd.map_on (fun f₁ hf₁ f₂ hf₂ hEq =>
      (hEqImgIff (hCardSubTris f₁ hf₁).2 (hCardSubTris f₂ hf₂).2).mp hEq)
  have hTrisBaseCardSub : ∀ c ∈ tris_base, c.card = 3 ∧ c ⊆ V_base := by
    rw [hTrisBaseEq]
    intro c hc
    rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
    obtain ⟨hf3, hf_sub⟩ := hCardSubTris f hf
    rw [hCardImg hf_sub, ← hImgC']
    exact ⟨hf3, Finset.image_subset_image hf_sub⟩
  have hVertCovBase : ∀ v' ∈ V_base, ∃ c ∈ tris_base, v' ∈ c := by
    intro v' hv'
    rw [← hImgC'] at hv'
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    have hv_verts : v ∈ surf2Verts N trisC' := hVerts ▸ hv
    rcases Finset.mem_filter.mp hv_verts with ⟨_, f, hf, hv_f⟩
    rw [hTrisBaseEq]
    exact ⟨f.image ψ, List.mem_map_of_mem hf, Finset.mem_image_of_mem ψ hv_f⟩
  have hPushWalk : ∀ {M₁ M₂ : ℕ} {cells : List (Finset (Fin M₁))} (g : Fin M₁ → Fin M₂)
      {u v : Fin M₁},
      Relation.ReflTransGen (fun a b => ∃ f ∈ cells, a ∈ f ∧ b ∈ f) u v →
      Relation.ReflTransGen (fun a' b' => ∃ c ∈ cells.map (fun f => f.image g), a' ∈ c ∧ b' ∈ c)
        (g u) (g v) := by
    intro M₁ M₂ cells g u v hRel
    induction hRel using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hStep _ ih =>
        rcases hStep with ⟨f, hf, ha, hb⟩
        exact Relation.ReflTransGen.head
          ⟨f.image g, List.mem_map_of_mem hf,
            Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩ ih
  have hConnBase : IsSimpleGraphConn V_base tris_base := by
    rw [← hImgC', hTrisBaseEq]
    refine ⟨hConn.1.image ψ, ?_⟩
    intro u' hu' v' hv'
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    exact hPushWalk ψ (hConn.2 u hu v hv)

  have hLen_m₂ : cyc_m₂.length = cyc_m.length := by simp [cyc_m₂]
  have hLen_p₂ : cyc_p₂.length = cyc_p.length := by simp [cyc_p₂]
  have h3_m₂ : 3 ≤ cyc_m₂.length := by omega
  have h3_p₂ : 3 ≤ cyc_p₂.length := by omega
  have hNd_m₂ : cyc_m₂.Nodup :=
    hNd_m.map_on (fun x hx _ _ hEq => (hInj1 (hSub_m (List.mem_toFinset.mpr hx))).mp hEq)
  have hNd_p₂ : cyc_p₂.Nodup :=
    hNd_p.map_on (fun x hx _ _ hEq => (hInj1 (hSub_p (List.mem_toFinset.mpr hx))).mp hEq)
  have hSub_m₂ : cyc_m₂.toFinset ⊆ V_base := by
    intro z hz
    rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨x, hx, rfl⟩
    exact (hPsiInV x).mpr (hSub_m (List.mem_toFinset.mpr hx))
  have hSub_p₂ : cyc_p₂.toFinset ⊆ V_base := by
    intro z hz
    rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨x, hx, rfl⟩
    exact (hPsiInV x).mpr (hSub_p (List.mem_toFinset.mpr hx))
  have hDisj_mp₂ : Disjoint cyc_m₂.toFinset cyc_p₂.toFinset := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases List.mem_map.mp (List.mem_toFinset.mp hz₁) with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hz₂) with ⟨y, hy, hyx⟩
    have hxy : x = y := (hInj1 (hSub_m (List.mem_toFinset.mpr hx))).mp hyx.symm
    subst hxy
    exact Finset.disjoint_left.mp hDisj_mp (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  have hp_m_not_cycm : p_m ∉ cyc_m₂ :=
    fun h => hp_m_not_V (hSub_m₂ (List.mem_toFinset.mpr h))
  have hp_m_not_cycp : p_m ∉ cyc_p₂ :=
    fun h => hp_m_not_V (hSub_p₂ (List.mem_toFinset.mpr h))
  have hp_p_not_cycm : p_p ∉ cyc_m₂ :=
    fun h => hp_p_not_V (hSub_m₂ (List.mem_toFinset.mpr h))
  have hp_p_not_cycp : p_p ∉ cyc_p₂ :=
    fun h => hp_p_not_V (hSub_p₂ (List.mem_toFinset.mpr h))

  have hEdgesBaseEq : surf2Edges K tris_base = (surf2Edges N trisC').image (fun e => e.image ψ) := by
    ext e'
    constructor
    · intro he'
      rcases Finset.mem_filter.mp he' with ⟨_, he'2, f', hf', he'f'⟩
      rw [hTrisBaseEq] at hf'
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      obtain ⟨e, hef, rfl⟩ := Finset.subset_image_iff.mp he'f'
      have he_sub : e ⊆ C' := Finset.Subset.trans hef (hCardSubTris f hf).2
      have he2 : e.card = 2 := by rw [← hCardImg he_sub]; exact he'2
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f, hf, hef⟩)
    · intro he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨_, he2, f, hf, hef⟩
      have he_sub : e ⊆ C' := Finset.Subset.trans hef (hCardSubTris f hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, f.image ψ, ?_, Finset.image_subset_image hef⟩
      · rw [hCardImg he_sub, he2]
      · rw [hTrisBaseEq]; exact List.mem_map_of_mem hf
  have hEdgesBaseCard : (surf2Edges K tris_base).card = (surf2Edges N trisC').card := by
    rw [hEdgesBaseEq]
    exact Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ hEq =>
      (hEqImgIff (hEdgeSubC' e₁ he₁).2 (hEdgeSubC' e₂ he₂).2).mp hEq)
  have hMultPush : ∀ {e : Finset (Fin N)}, e ⊆ C' →
      (tris_base.filter (fun c => decide (e.image ψ ⊆ c))).length =
        (trisC'.filter (fun f => decide (e ⊆ f))).length := by
    intro e he
    rw [hTrisBaseEq, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr (fun f _ => ?_)
    simp only [Function.comp_apply, decide_eq_decide]
    exact hSubImgIff he
  have hEdgeMultBase : ∀ e' ∈ surf2Edges K tris_base,
      (tris_base.filter (fun c => decide (e' ⊆ c))).length = 1 ∨
      (tris_base.filter (fun c => decide (e' ⊆ c))).length = 2 := by
    rw [hEdgesBaseEq]
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [hMultPush (hEdgeSubC' e he).2]
    exact hEdgeMult e he
  have hBdryBaseImg : surf2BdryEdges K tris_base =
      (surf2BdryEdges N trisC').image (fun e => e.image ψ) := by
    ext e'
    simp only [surf2BdryEdges, Finset.mem_filter, Finset.mem_image, hEdgesBaseEq]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hlen⟩
      refine ⟨e, ⟨he, ?_⟩, rfl⟩
      rwa [← hMultPush (hEdgeSubC' e he).2]
    · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
      refine ⟨⟨e, he, rfl⟩, ?_⟩
      rwa [hMultPush (hEdgeSubC' e he).2]

  let cycEdge_m₂ := fun k : Fin cyc_m₂.length =>
    ({cyc_m₂[k.val]'k.isLt,
      cyc_m₂[(k.val + 1) % cyc_m₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin K))
  let cycEdges_m₂ := (Finset.univ : Finset (Fin cyc_m₂.length)).image cycEdge_m₂
  let cycEdge_p₂ := fun k : Fin cyc_p₂.length =>
    ({cyc_p₂[k.val]'k.isLt,
      cyc_p₂[(k.val + 1) % cyc_p₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin K))
  let cycEdges_p₂ := (Finset.univ : Finset (Fin cyc_p₂.length)).image cycEdge_p₂

  have hCycEdgesImg_m : cycEdges_m_N.image (fun e => e.image ψ) = cycEdges_m₂ := by
    ext e'
    simp only [cycEdges_m_N, cycEdges_m₂, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨⟨k.val, hLen_m₂.symm ▸ k.isLt⟩, ?_⟩
      simp [cycEdge_m_N, cycEdge_m₂, cyc_m₂, Finset.image_insert, Finset.image_singleton]
    · rintro ⟨k₂, rfl⟩
      refine ⟨cycEdge_m_N ⟨k₂.val, hLen_m₂ ▸ k₂.isLt⟩, ⟨⟨k₂.val, hLen_m₂ ▸ k₂.isLt⟩, rfl⟩, ?_⟩
      simp [cycEdge_m_N, cycEdge_m₂, cyc_m₂, Finset.image_insert, Finset.image_singleton]
  have hCycEdgesImg_p : cycEdges_p_N.image (fun e => e.image ψ) = cycEdges_p₂ := by
    ext e'
    simp only [cycEdges_p_N, cycEdges_p₂, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨⟨k.val, hLen_p₂.symm ▸ k.isLt⟩, ?_⟩
      simp [cycEdge_p_N, cycEdge_p₂, cyc_p₂, Finset.image_insert, Finset.image_singleton]
    · rintro ⟨k₂, rfl⟩
      refine ⟨cycEdge_p_N ⟨k₂.val, hLen_p₂ ▸ k₂.isLt⟩, ⟨⟨k₂.val, hLen_p₂ ▸ k₂.isLt⟩, rfl⟩, ?_⟩
      simp [cycEdge_p_N, cycEdge_p₂, cyc_p₂, Finset.image_insert, Finset.image_singleton]
  have hBdryBaseEq : surf2BdryEdges K tris_base = cycEdges_m₂ ∪ cycEdges_p₂ := by
    rw [hBdryBaseImg, hBdryEqN, Finset.image_union, hCycEdgesImg_m, hCycEdgesImg_p]

  have hLkConnBase : ∀ v' ∈ V_base,
      let lkEdges := (tris_base.filter (fun c => decide (v' ∈ c))).map (fun c => c \ {v'})
      let lkVerts := (Finset.univ : Finset (Fin K)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges := by
    intro v' hv' lkEdges' lkVerts'
    rw [← hImgC'] at hv'
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    let lkEdges := (trisC'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := (Finset.univ : Finset (Fin N)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hConnV : IsSimpleGraphConn lkVerts lkEdges := hLkConn v hv
    have hLkEdgesEq : lkEdges' = lkEdges.map (fun s => s.image ψ) := by
      dsimp only [lkEdges', lkEdges]
      rw [hTrisBaseEq, List.filter_map, List.map_map, List.map_map]
      have hFiltEq : trisC'.filter ((fun c => decide (ψ v ∈ c)) ∘ fun f => f.image ψ) =
          trisC'.filter (fun f => decide (v ∈ f)) := by
        refine List.filter_congr (fun f _ => ?_)
        simp only [Function.comp_apply, decide_eq_decide]
        exact hMemImgIff hv
      rw [hFiltEq]
      refine List.map_congr_left (fun f _ => ?_)
      simp only [Function.comp_apply]
      exact (hSdiffImg hv).symm
    have hLkVertsEq : lkVerts' = lkVerts.image ψ := by
      ext u'
      simp only [lkVerts', hLkEdgesEq, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image, lkVerts]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hu'_s⟩
        rcases Finset.mem_image.mp hu'_s with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
      · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
        exact ⟨s.image ψ, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem ψ hu⟩
    rw [hLkVertsEq, hLkEdgesEq]
    refine ⟨hConnV.1.image ψ, ?_⟩
    intro x' hx' y' hy'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    exact hPushWalk ψ (hConnV.2 x hx y hy)

  have hDirPush : ∀ {τ : Fin N × Fin N × Fin N} {a b : Fin N},
      τ ∈ oriC' → a ∈ C' → b ∈ C' →
      pbtcTriHasDirEdge (mapTri τ) (ψ a) (ψ b) = pbtcTriHasDirEdge τ a b := by
    intro τ a b _ ha hb
    simp only [pbtcTriHasDirEdge, mapTri, decide_eq_decide]
    rw [hInj1 ha, hInj1 hb, hInj1 ha, hInj1 hb, hInj1 ha, hInj1 hb]
  have hDirMemTri : ∀ {M : ℕ} {f : Fin M × Fin M × Fin M} {a b : Fin M},
      pbtcTriHasDirEdge f a b = true → a ∈ pbtcTriFinset f ∧ b ∈ pbtcTriFinset f := by
    intro M f a b hd
    rcases of_decide_eq_true hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [pbtcTriFinset]
  have hNoDupDirBase : ∀ f₁ ∈ ori_base, ∀ f₂ ∈ ori_base, f₁ ≠ f₂ → ∀ a' b' : Fin K,
      ¬ (pbtcTriHasDirEdge f₁ a' b' = true ∧ pbtcTriHasDirEdge f₂ a' b' = true) := by
    intro f₁ hf₁ f₂ hf₂ hne a' b' ⟨hd₁, hd₂⟩
    rcases List.mem_map.mp hf₁ with ⟨τ₁, hτ₁, rfl⟩
    rcases List.mem_map.mp hf₂ with ⟨τ₂, hτ₂, rfl⟩
    have hτ_ne : τ₁ ≠ τ₂ := fun h => hne (congrArg mapTri h)
    obtain ⟨ha'_1, hb'_1⟩ := hDirMemTri hd₁
    have ha'_V : a' ∈ V_base :=
      (hTrisBaseCardSub _ (List.mem_map_of_mem hf₁)).2 ha'_1
    have hb'_V : b' ∈ V_base :=
      (hTrisBaseCardSub _ (List.mem_map_of_mem hf₁)).2 hb'_1
    rw [← hImgC'] at ha'_V hb'_V
    rcases Finset.mem_image.mp ha'_V with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb'_V with ⟨b, hb, rfl⟩
    rw [hDirPush hτ₁ ha hb] at hd₁
    rw [hDirPush hτ₂ ha hb] at hd₂
    exact hNoDupDir τ₁ hτ₁ τ₂ hτ₂ hτ_ne a b ⟨hd₁, hd₂⟩

  have hOri_m₂ :
      (∀ k : Fin cyc_m₂.length,
        ∃ f ∈ ori_base, pbtcTriHasDirEdge f (cyc_m₂[k.val]'k.isLt)
          (cyc_m₂[(k.val + 1) % cyc_m₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
      (∀ k : Fin cyc_m₂.length,
        ∃ f ∈ ori_base, pbtcTriHasDirEdge f
          (cyc_m₂[(k.val + 1) % cyc_m₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
          (cyc_m₂[k.val]'k.isLt) = true) := by
    rcases hOri_m with hFwd | hRev
    · left
      intro k₂
      let k : Fin cyc_m.length := ⟨k₂.val, hLen_m₂ ▸ k₂.isLt⟩
      obtain ⟨τ, hτ, hd⟩ := hFwd k
      have hu_C' : cyc_m[k.val]'k.isLt ∈ C' :=
        hSub_m (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
      have hv_C' : cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ C' :=
        hSub_m (List.mem_toFinset.mpr (List.getElem_mem _))
      refine ⟨mapTri τ, List.mem_map_of_mem hτ, ?_⟩
      simpa [cyc_m₂, k, hDirPush hτ hu_C' hv_C'] using hd
    · right
      intro k₂
      let k : Fin cyc_m.length := ⟨k₂.val, hLen_m₂ ▸ k₂.isLt⟩
      obtain ⟨τ, hτ, hd⟩ := hRev k
      have hu_C' : cyc_m[k.val]'k.isLt ∈ C' :=
        hSub_m (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
      have hv_C' : cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ C' :=
        hSub_m (List.mem_toFinset.mpr (List.getElem_mem _))
      refine ⟨mapTri τ, List.mem_map_of_mem hτ, ?_⟩
      simpa [cyc_m₂, k, hDirPush hτ hv_C' hu_C'] using hd

  have hOri_p₂ :
      (∀ k : Fin cyc_p₂.length,
        ∃ f ∈ ori_base, pbtcTriHasDirEdge f (cyc_p₂[k.val]'k.isLt)
          (cyc_p₂[(k.val + 1) % cyc_p₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
      (∀ k : Fin cyc_p₂.length,
        ∃ f ∈ ori_base, pbtcTriHasDirEdge f
          (cyc_p₂[(k.val + 1) % cyc_p₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
          (cyc_p₂[k.val]'k.isLt) = true) := by
    rcases hOri_p with hFwd | hRev
    · left
      intro k₂
      let k : Fin cyc_p.length := ⟨k₂.val, hLen_p₂ ▸ k₂.isLt⟩
      obtain ⟨τ, hτ, hd⟩ := hFwd k
      have hu_C' : cyc_p[k.val]'k.isLt ∈ C' :=
        hSub_p (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
      have hv_C' : cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ C' :=
        hSub_p (List.mem_toFinset.mpr (List.getElem_mem _))
      refine ⟨mapTri τ, List.mem_map_of_mem hτ, ?_⟩
      simpa [cyc_p₂, k, hDirPush hτ hu_C' hv_C'] using hd
    · right
      intro k₂
      let k : Fin cyc_p.length := ⟨k₂.val, hLen_p₂ ▸ k₂.isLt⟩
      obtain ⟨τ, hτ, hd⟩ := hRev k
      have hu_C' : cyc_p[k.val]'k.isLt ∈ C' :=
        hSub_p (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
      have hv_C' : cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ C' :=
        hSub_p (List.mem_toFinset.mpr (List.getElem_mem _))
      refine ⟨mapTri τ, List.mem_map_of_mem hτ, ?_⟩
      simpa [cyc_p₂, k, hDirPush hτ hv_C' hu_C'] using hd

  
  
  
  have hBdryNoOpp : ∀ {x y : Fin K}, x ≠ y →
      ({x, y} : Finset (Fin K)) ∈ surf2BdryEdges K tris_base →
      ∀ f₀ ∈ ori_base, pbtcTriHasDirEdge f₀ x y = true →
      ∀ f₁ ∈ ori_base, pbtcTriHasDirEdge f₁ y x ≠ true := by
    intro x y hxy he_bdry f₀ hf₀ hd₀ f₁ hf₁ hd₁
    have hf_ne : f₁ ≠ f₀ := by
      intro hEq
      subst hEq
      have hCard3 : (pbtcTriFinset f₁).card = 3 :=
        (hTrisBaseCardSub _ (List.mem_map_of_mem hf₁)).1
      rcases f₁ with ⟨c₁, c₂, c₃⟩
      have hc12 : c₁ ≠ c₂ := by
        rintro rfl
        have hle : ({c₁, c₁, c₃} : Finset (Fin K)).card ≤ 2 := by
          rw [Finset.insert_idem]
          exact Finset.card_le_two
        change ({c₁, c₁, c₃} : Finset (Fin K)).card = 3 at hCard3
        omega
      have hc23 : c₂ ≠ c₃ := by
        rintro rfl
        have hle : ({c₁, c₂, c₂} : Finset (Fin K)).card ≤ 2 := by
          rw [Finset.pair_eq_singleton]
          exact Finset.card_le_two
        change ({c₁, c₂, c₂} : Finset (Fin K)).card = 3 at hCard3
        omega
      have hc31 : c₃ ≠ c₁ := by
        rintro rfl
        have hEqSet : ({c₃, c₂, c₃} : Finset (Fin K)) = {c₃, c₂} := by
          ext z; simp [or_comm]
        have hle : ({c₃, c₂, c₃} : Finset (Fin K)).card ≤ 2 := by
          rw [hEqSet]
          exact Finset.card_le_two
        change ({c₃, c₂, c₃} : Finset (Fin K)).card = 3 at hCard3
        omega
      rcases of_decide_eq_true hd₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases of_decide_eq_true hd₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hxy h1.symm
      · exact hc31 h2.symm
      · exact hc23 h1
      · exact hc31 h1
      · exact hxy h1.symm
      · exact hc12 h2.symm
      · exact hc23 h2.symm
      · exact hc12 h1
      · exact hxy h1.symm
    have hTriNe : pbtcTriFinset f₁ ≠ pbtcTriFinset f₀ :=
      fun hEq => hf_ne (List.inj_on_of_nodup_map htris_base_nd hf₁ hf₀ hEq)
    obtain ⟨hx₀, hy₀⟩ := hDirMemTri hd₀
    obtain ⟨hy₁, hx₁⟩ := hDirMemTri hd₁
    have hSub₀ : ({x, y} : Finset (Fin K)) ⊆ pbtcTriFinset f₀ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact hx₀
      · rw [Finset.mem_singleton.mp hzy]; exact hy₀
    have hSub₁ : ({x, y} : Finset (Fin K)) ⊆ pbtcTriFinset f₁ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact hx₁
      · rw [Finset.mem_singleton.mp hzy]; exact hy₁
    let fl := tris_base.filter (fun c => decide (({x, y} : Finset (Fin K)) ⊆ c))
    have hLen1 : fl.length = 1 := (Finset.mem_filter.mp he_bdry).2
    have hNdFl : fl.Nodup := htris_base_nd.filter _
    have hMem₀ : pbtcTriFinset f₀ ∈ fl.toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_map_of_mem hf₀, decide_eq_true hSub₀⟩)
    have hMem₁ : pbtcTriFinset f₁ ∈ fl.toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_map_of_mem hf₁, decide_eq_true hSub₁⟩)
    have hPairSub : ({pbtcTriFinset f₁, pbtcTriFinset f₀} : Finset (Finset (Fin K))) ⊆ fl.toFinset := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc₀
      · exact hMem₁
      · rw [Finset.mem_singleton.mp hc₀]; exact hMem₀
    have h2le : 2 ≤ fl.length := by
      rw [← List.toFinset_card_of_nodup hNdFl, ← Finset.card_pair hTriNe]
      exact Finset.card_le_card hPairSub
    omega

  
  have hExConeM : ∃ rev_m : Bool,
      ∀ (k : Fin cyc_m₂.length),
        let u := cyc_m₂[k.val]'k.isLt
        let v := cyc_m₂[(k.val + 1) % cyc_m₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        ∃ f₀ ∈ ori_base, (if rev_m then pbtcTriHasDirEdge f₀ u v else pbtcTriHasDirEdge f₀ v u) = true := by
    rcases hOri_m₂ with hFwd | hRev
    · exact ⟨true, fun k => by simpa using hFwd k⟩
    · exact ⟨false, fun k => by simpa using hRev k⟩
  have hExConeP : ∃ rev_p : Bool,
      ∀ (k : Fin cyc_p₂.length),
        let u := cyc_p₂[k.val]'k.isLt
        let v := cyc_p₂[(k.val + 1) % cyc_p₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        ∃ f₀ ∈ ori_base, (if rev_p then pbtcTriHasDirEdge f₀ u v else pbtcTriHasDirEdge f₀ v u) = true := by
    rcases hOri_p₂ with hFwd | hRev
    · exact ⟨true, fun k => by simpa using hFwd k⟩
    · exact ⟨false, fun k => by simpa using hRev k⟩
  obtain ⟨rev_m, hBaseOri_m⟩ := hExConeM
  obtain ⟨rev_p, hBaseOri_p⟩ := hExConeP

  let coneTuple_m := fun k : Fin cyc_m₂.length =>
    let u := cyc_m₂[k.val]'k.isLt
    let v := cyc_m₂[(k.val + 1) % cyc_m₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    if rev_m then (p_m, v, u) else (p_m, u, v)
  let cone_m := (List.finRange cyc_m₂.length).map coneTuple_m
  let coneTris_m := cone_m.map pbtcTriFinset
  let spoke_m := cyc_m₂.toFinset.image (fun u => ({p_m, u} : Finset (Fin K)))

  let coneTuple_p := fun k : Fin cyc_p₂.length =>
    let u := cyc_p₂[k.val]'k.isLt
    let v := cyc_p₂[(k.val + 1) % cyc_p₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    if rev_p then (p_p, v, u) else (p_p, u, v)
  let cone_p := (List.finRange cyc_p₂.length).map coneTuple_p
  let coneTris_p := cone_p.map pbtcTriFinset
  let spoke_p := cyc_p₂.toFinset.image (fun u => ({p_p, u} : Finset (Fin K)))

  obtain ⟨hConeLen_m, _, hConeNd_m, hCardCyc_m₂, hCardSpoke_m, hConeProps_m,
    hCover0_m, hMult_m, hApexLk_m, hBaseLk_m, hConeNoDup_m, hConeSupp_m⟩ :=
    hSingleCone p_m cyc_m₂ rev_m h3_m₂ hNd_m₂ hp_m_not_cycm
  obtain ⟨hConeLen_p, _, hConeNd_p, hCardCyc_p₂, hCardSpoke_p, hConeProps_p,
    hCover0_p, hMult_p, hApexLk_p, hBaseLk_p, hConeNoDup_p, hConeSupp_p⟩ :=
    hSingleCone p_p cyc_p₂ rev_p h3_p₂ hNd_p₂ hp_p_not_cycp

  obtain ⟨_, hCardEdge_m₂, _⟩ := hCycEdgeInjCard cyc_m₂ h3_m₂ hNd_m₂
  obtain ⟨_, hCardEdge_p₂, _⟩ := hCycEdgeInjCard cyc_p₂ h3_p₂ hNd_p₂

  let ori_cap : List (Fin K × Fin K × Fin K) := ori_base ++ cone_m ++ cone_p
  let tris_cap : List (Finset (Fin K)) := tris_base ++ coneTris_m ++ coneTris_p
  let S_cap : PBTCCombSurf2 := { n := K, tris := ori_cap }

  have hMapCap : S_cap.tris.map pbtcTriFinset = tris_cap := by
    dsimp only [S_cap, ori_cap, tris_cap, tris_base, coneTris_m, coneTris_p]
    rw [List.map_append, List.map_append]

  
  have hBaseNoPm : ∀ c ∈ tris_base, p_m ∉ c :=
    fun c hc hp => hp_m_not_V ((hTrisBaseCardSub c hc).2 hp)
  have hBaseNoPp : ∀ c ∈ tris_base, p_p ∉ c :=
    fun c hc hp => hp_p_not_V ((hTrisBaseCardSub c hc).2 hp)
  have hConeMNoPp : ∀ c ∈ coneTris_m, p_p ∉ c := by
    intro c hc hp_in
    rcases Finset.mem_insert.mp ((hConeProps_m c hc).2.2 hp_in) with hEq | htf
    · exact hp_m_ne_p hEq.symm
    · exact hp_p_not_cycm (List.mem_toFinset.mp htf)
  have hConePNoPm : ∀ c ∈ coneTris_p, p_m ∉ c := by
    intro c hc hp_in
    rcases Finset.mem_insert.mp ((hConeProps_p c hc).2.2 hp_in) with hEq | htf
    · exact hp_m_ne_p hEq
    · exact hp_m_not_cycp (List.mem_toFinset.mp htf)

  
  have hCapNe : S_cap.tris ≠ [] := by
    dsimp only [S_cap, ori_cap]
    intro hNil
    have hNil1 := (List.append_eq_nil_iff.mp hNil).1
    exact hori_base_ne (List.append_eq_nil_iff.mp hNil1).1
  have hCapNd : (S_cap.tris.map pbtcTriFinset).Nodup := by
    rw [hMapCap]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨htris_base_nd, hConeNd_m, ?_⟩, hConeNd_p, ?_⟩
    · intro c₁ hc_b c₂ hc_m hEq
      subst hEq
      exact hBaseNoPm c₁ hc_b (hConeProps_m c₁ hc_m).2.1
    · intro c₁ hc_bm c₂ hc_p hEq
      subst hEq
      rcases List.mem_append.mp hc_bm with hc_b | hc_m
      · exact hBaseNoPp c₁ hc_b (hConeProps_p c₁ hc_p).2.1
      · exact hConeMNoPp c₁ hc_m (hConeProps_p c₁ hc_p).2.1
  have hCapCard3 : ∀ f ∈ S_cap.tris, (pbtcTriFinset f).card = 3 := by
    intro f hf
    have hc : pbtcTriFinset f ∈ tris_cap := by
      rw [← hMapCap]; exact List.mem_map_of_mem hf
    rcases List.mem_append.mp hc with hc_bm | hc_p
    · rcases List.mem_append.mp hc_bm with hc_b | hc_m
      · exact (hTrisBaseCardSub _ hc_b).1
      · exact (hConeProps_m _ hc_m).1
    · exact (hConeProps_p _ hc_p).1
  have hCapCov : ∀ v : Fin K, ∃ f ∈ S_cap.tris, v ∈ pbtcTriFinset f := by
    intro v
    have hExC : ∃ c ∈ tris_cap, v ∈ c := by
      rcases hVertCases v with hv_base | rfl | rfl
      · obtain ⟨c, hc, hv_c⟩ := hVertCovBase v hv_base
        exact ⟨c, List.mem_append_left _ (List.mem_append_left _ hc), hv_c⟩
      · obtain ⟨c, hc, hp_c, _⟩ := hCover0_m
        exact ⟨c, List.mem_append_left _ (List.mem_append_right _ hc), hp_c⟩
      · obtain ⟨c, hc, hp_c, _⟩ := hCover0_p
        exact ⟨c, List.mem_append_right _ hc, hp_c⟩
    rcases hExC with ⟨c, hc, hv_c⟩
    rw [← hMapCap] at hc
    rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
    exact ⟨f, hf, hv_c⟩

  
  have hDisjCycEdges₂ : Disjoint cycEdges_m₂ cycEdges_p₂ := by
    rw [Finset.disjoint_left]
    intro e he_m he_p
    rcases Finset.mem_image.mp he_m with ⟨km, _, rfl⟩
    have hu_in_e : cyc_m₂[km.val]'km.isLt ∈ cycEdge_m₂ km := Finset.mem_insert_self _ _
    rcases Finset.mem_image.mp he_p with ⟨kp, _, hEq⟩
    change cycEdge_p₂ kp = cycEdge_m₂ km at hEq
    rw [← hEq] at hu_in_e
    have hu_tf_m : cyc_m₂[km.val]'km.isLt ∈ cyc_m₂.toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem km.isLt)
    have hu_tf_p : cyc_m₂[km.val]'km.isLt ∈ cyc_p₂.toFinset := by
      rcases Finset.mem_insert.mp hu_in_e with h1 | h2
      · rw [h1]; exact List.mem_toFinset.mpr (List.getElem_mem kp.isLt)
      · rw [Finset.mem_singleton.mp h2]; exact List.mem_toFinset.mpr (List.getElem_mem _)
    exact Finset.disjoint_left.mp hDisj_mp₂ hu_tf_m hu_tf_p

  have hEdgeMult2AndChar : ∀ e : Finset (Fin K), e.card = 2 →
      ((e ∈ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p) →
        (tris_cap.filter (fun c => decide (e ⊆ c))).length = 2) ∧
      ((e ∉ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p) →
        (tris_cap.filter (fun c => decide (e ⊆ c))).length = 0) := by
    intro e he2
    have hSplitLen : (tris_cap.filter (fun c => decide (e ⊆ c))).length =
        (tris_base.filter (fun c => decide (e ⊆ c))).length +
        (coneTris_m.filter (fun c => decide (e ⊆ c))).length +
        (coneTris_p.filter (fun c => decide (e ⊆ c))).length := by
      dsimp only [tris_cap]
      rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
    have hBaseZeroOfNotEdges : e ∉ surf2Edges K tris_base →
        (tris_base.filter (fun c => decide (e ⊆ c))).length = 0 := by
      intro hne_ed
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro c hc
      simp only [decide_eq_true_eq]
      intro hsub
      exact hne_ed (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, c, hc, hsub⟩)
    have hEdgesBaseNoApex : e ∈ surf2Edges K tris_base → p_m ∉ e ∧ p_p ∉ e := by
      intro he_b
      rcases Finset.mem_filter.mp he_b with ⟨_, _, c, hc, hsub⟩
      exact ⟨fun hm => hBaseNoPm c hc (hsub hm), fun hp => hBaseNoPp c hc (hsub hp)⟩
    have hSpokeMChar : e ∈ spoke_m → p_m ∈ e ∧ p_p ∉ e := by
      intro he_sm
      rcases Finset.mem_image.mp he_sm with ⟨u, hu_tf, rfl⟩
      refine ⟨Finset.mem_insert_self _ _, fun hp_in => ?_⟩
      rcases Finset.mem_insert.mp hp_in with hEq | hEqU
      · exact hp_m_ne_p hEq.symm
      · exact hp_p_not_cycm ((Finset.mem_singleton.mp hEqU) ▸ List.mem_toFinset.mp hu_tf)
    have hSpokePChar : e ∈ spoke_p → p_m ∉ e ∧ p_p ∈ e := by
      intro he_sp
      rcases Finset.mem_image.mp he_sp with ⟨u, hu_tf, rfl⟩
      refine ⟨fun hm_in => ?_, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp hm_in with hEq | hEqU
      · exact hp_m_ne_p hEq
      · exact hp_m_not_cycp ((Finset.mem_singleton.mp hEqU) ▸ List.mem_toFinset.mp hu_tf)
    have hMult_m' :
        ((p_m ∉ e ∧ e ∈ cycEdges_m₂) → (coneTris_m.filter (fun c => decide (e ⊆ c))).length = 1) ∧
        ((p_m ∉ e ∧ e ∉ cycEdges_m₂) → (coneTris_m.filter (fun c => decide (e ⊆ c))).length = 0) ∧
        ((p_m ∈ e ∧ e ∈ spoke_m) → (coneTris_m.filter (fun c => decide (e ⊆ c))).length = 2) ∧
        ((p_m ∈ e ∧ e ∉ spoke_m) → (coneTris_m.filter (fun c => decide (e ⊆ c))).length = 0) :=
      hMult_m e he2
    have hMult_p' :
        ((p_p ∉ e ∧ e ∈ cycEdges_p₂) → (coneTris_p.filter (fun c => decide (e ⊆ c))).length = 1) ∧
        ((p_p ∉ e ∧ e ∉ cycEdges_p₂) → (coneTris_p.filter (fun c => decide (e ⊆ c))).length = 0) ∧
        ((p_p ∈ e ∧ e ∈ spoke_p) → (coneTris_p.filter (fun c => decide (e ⊆ c))).length = 2) ∧
        ((p_p ∈ e ∧ e ∉ spoke_p) → (coneTris_p.filter (fun c => decide (e ⊆ c))).length = 0) :=
      hMult_p e he2
    obtain ⟨hm_no_in, hm_no_out, hm_in_in, hm_in_out⟩ := hMult_m'
    obtain ⟨hp_no_in, hp_no_out, hp_in_in, hp_in_out⟩ := hMult_p'
    by_cases hpm : p_m ∈ e
    · have hnot_eb : e ∉ surf2Edges K tris_base := fun h => (hEdgesBaseNoApex h).1 hpm
      have hnot_sp : e ∉ spoke_p := fun h => (hSpokePChar h).1 hpm
      have hLb : (tris_base.filter (fun c => decide (e ⊆ c))).length = 0 :=
        hBaseZeroOfNotEdges hnot_eb
      by_cases hpp : p_p ∈ e
      · have hnot_sm : e ∉ spoke_m := fun h => (hSpokeMChar h).2 hpp
        have hLm := hm_in_out ⟨hpm, hnot_sm⟩
        have hLp := hp_in_out ⟨hpp, hnot_sp⟩
        have hNotU : e ∉ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p := by
          simp [hnot_eb, hnot_sm, hnot_sp]
        exact ⟨fun h => False.elim (hNotU h), fun _ => by rw [hSplitLen, hLb, hLm, hLp]⟩
      · have hLp := hp_no_out ⟨hpp, fun he_cp => by
          rcases Finset.mem_image.mp he_cp with ⟨k, _, hEq⟩
          rw [← hEq] at hpm
          rcases Finset.mem_insert.mp hpm with h1 | h2
          · exact hp_m_not_cycp (h1 ▸ List.getElem_mem k.isLt)
          · exact hp_m_not_cycp ((Finset.mem_singleton.mp h2) ▸ List.getElem_mem _)⟩
        by_cases hsm : e ∈ spoke_m
        · have hLm := hm_in_in ⟨hpm, hsm⟩
          have hInU : e ∈ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p := by simp [hsm]
          exact ⟨fun _ => by rw [hSplitLen, hLb, hLm, hLp], fun h => False.elim (h hInU)⟩
        · have hLm := hm_in_out ⟨hpm, hsm⟩
          have hNotU : e ∉ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p := by
            simp [hnot_eb, hsm, hnot_sp]
          exact ⟨fun h => False.elim (hNotU h), fun _ => by rw [hSplitLen, hLb, hLm, hLp]⟩
    · have hnot_sm : e ∉ spoke_m := fun h => hpm (hSpokeMChar h).1
      by_cases hpp : p_p ∈ e
      · have hnot_eb : e ∉ surf2Edges K tris_base := fun h => (hEdgesBaseNoApex h).2 hpp
        have hLb := hBaseZeroOfNotEdges hnot_eb
        have hLm := hm_no_out ⟨hpm, fun he_cm => by
          rcases Finset.mem_image.mp he_cm with ⟨k, _, hEq⟩
          rw [← hEq] at hpp
          rcases Finset.mem_insert.mp hpp with h1 | h2
          · exact hp_p_not_cycm (h1 ▸ List.getElem_mem k.isLt)
          · exact hp_p_not_cycm ((Finset.mem_singleton.mp h2) ▸ List.getElem_mem _)⟩
        by_cases hsp : e ∈ spoke_p
        · have hLp := hp_in_in ⟨hpp, hsp⟩
          have hInU : e ∈ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p := by simp [hsp]
          exact ⟨fun _ => by rw [hSplitLen, hLb, hLm, hLp], fun h => False.elim (h hInU)⟩
        · have hLp := hp_in_out ⟨hpp, hsp⟩
          have hNotU : e ∉ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p := by
            simp [hnot_eb, hnot_sm, hsp]
          exact ⟨fun h => False.elim (hNotU h), fun _ => by rw [hSplitLen, hLb, hLm, hLp]⟩
      · have hnot_sp : e ∉ spoke_p := fun h => hpp (hSpokePChar h).2
        by_cases heb : e ∈ surf2Edges K tris_base
        · have hInU : e ∈ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p := by simp [heb]
          by_cases hcm : e ∈ cycEdges_m₂
          · have hnot_cp : e ∉ cycEdges_p₂ := Finset.disjoint_left.mp hDisjCycEdges₂ hcm
            have he_bdry : e ∈ surf2BdryEdges K tris_base := by
              rw [hBdryBaseEq]; exact Finset.mem_union_left _ hcm
            have hLb : (tris_base.filter (fun c => decide (e ⊆ c))).length = 1 :=
              (Finset.mem_filter.mp he_bdry).2
            have hLm := hm_no_in ⟨hpm, hcm⟩
            have hLp := hp_no_out ⟨hpp, hnot_cp⟩
            exact ⟨fun _ => by rw [hSplitLen, hLb, hLm, hLp], fun h => False.elim (h hInU)⟩
          · by_cases hcp : e ∈ cycEdges_p₂
            · have he_bdry : e ∈ surf2BdryEdges K tris_base := by
                rw [hBdryBaseEq]; exact Finset.mem_union_right _ hcp
              have hLb : (tris_base.filter (fun c => decide (e ⊆ c))).length = 1 :=
                (Finset.mem_filter.mp he_bdry).2
              have hLm := hm_no_out ⟨hpm, hcm⟩
              have hLp := hp_no_in ⟨hpp, hcp⟩
              exact ⟨fun _ => by rw [hSplitLen, hLb, hLm, hLp], fun h => False.elim (h hInU)⟩
            · have hnot_bdry : e ∉ surf2BdryEdges K tris_base := by
                rw [hBdryBaseEq]; simp [hcm, hcp]
              have hLb : (tris_base.filter (fun c => decide (e ⊆ c))).length = 2 := by
                rcases hEdgeMultBase e heb with h1 | h2
                · exact False.elim (hnot_bdry (Finset.mem_filter.mpr ⟨heb, h1⟩))
                · exact h2
              have hLm := hm_no_out ⟨hpm, hcm⟩
              have hLp := hp_no_out ⟨hpp, hcp⟩
              exact ⟨fun _ => by rw [hSplitLen, hLb, hLm, hLp], fun h => False.elim (h hInU)⟩
        · have hNotU : e ∉ surf2Edges K tris_base ∪ spoke_m ∪ spoke_p := by
            simp [heb, hnot_sm, hnot_sp]
          have hnot_cm : e ∉ cycEdges_m₂ := by
            intro hcm
            have he_bdry : e ∈ surf2BdryEdges K tris_base := by
              rw [hBdryBaseEq]; exact Finset.mem_union_left _ hcm
            exact heb (Finset.mem_filter.mp he_bdry).1
          have hnot_cp : e ∉ cycEdges_p₂ := by
            intro hcp
            have he_bdry : e ∈ surf2BdryEdges K tris_base := by
              rw [hBdryBaseEq]; exact Finset.mem_union_right _ hcp
            exact heb (Finset.mem_filter.mp he_bdry).1
          have hLb := hBaseZeroOfNotEdges heb
          have hLm := hm_no_out ⟨hpm, hnot_cm⟩
          have hLp := hp_no_out ⟨hpp, hnot_cp⟩
          exact ⟨fun h => False.elim (hNotU h), fun _ => by rw [hSplitLen, hLb, hLm, hLp]⟩

  have hEdgeSetEq : S_cap.edgeSet = surf2Edges K tris_base ∪ spoke_m ∪ spoke_p := by
    ext e
    simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard_univ]
    have hLenMap : (S_cap.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length =
        (tris_cap.filter (fun c => decide (e ⊆ c))).length := by
      rw [← hMapCap, List.filter_map, List.length_map]
      rfl
    rw [hLenMap]
    constructor
    · rintro ⟨he2, hpos⟩
      by_contra hNotU
      have h0 : (tris_cap.filter (fun c => decide (e ⊆ c))).length = 0 :=
        (hEdgeMult2AndChar e he2).2 hNotU
      rw [h0] at hpos
      exact Nat.lt_irrefl 0 hpos
    · intro hInU
      have he2 : e.card = 2 := by
        rcases Finset.mem_union.mp hInU with hbm | hsp
        · rcases Finset.mem_union.mp hbm with heb | hsm
          · exact (Finset.mem_filter.mp heb).2.1
          · rcases Finset.mem_image.mp hsm with ⟨u, hu, rfl⟩
            exact Finset.card_pair (fun hEq => hp_m_not_cycm (hEq ▸ List.mem_toFinset.mp hu))
        · rcases Finset.mem_image.mp hsp with ⟨u, hu, rfl⟩
          exact Finset.card_pair (fun hEq => hp_p_not_cycp (hEq ▸ List.mem_toFinset.mp hu))
      have h2 : (tris_cap.filter (fun c => decide (e ⊆ c))).length = 2 :=
        (hEdgeMult2AndChar e he2).1 hInU
      rw [h2]
      exact ⟨he2, by decide⟩

  have hCapMult2 : ∀ e ∈ S_cap.edgeSet,
      (S_cap.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length = 2 := by
    intro e he
    have he_pow : e.card = 2 :=
      Finset.mem_powersetCard_univ.mp (Finset.mem_filter.mp he).1
    rw [hEdgeSetEq] at he
    have hLenMap : (S_cap.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length =
        (tris_cap.filter (fun c => decide (e ⊆ c))).length := by
      rw [← hMapCap, List.filter_map, List.length_map]
      rfl
    rw [hLenMap]
    exact (hEdgeMult2AndChar e he_pow).1 he

  have hEdgeSetCard : S_cap.edgeSet.card =
      (surf2Edges N trisC').card + cyc_m.length + cyc_p.length := by
    rw [hEdgeSetEq]
    have hDisj1 : Disjoint (surf2Edges K tris_base) spoke_m := by
      rw [Finset.disjoint_left]
      intro e heb hsm
      rcases Finset.mem_filter.mp heb with ⟨_, _, c, hc, hsub⟩
      rcases Finset.mem_image.mp hsm with ⟨u, _, rfl⟩
      exact hBaseNoPm c hc (hsub (Finset.mem_insert_self _ _))
    have hDisj2 : Disjoint (surf2Edges K tris_base ∪ spoke_m) spoke_p := by
      rw [Finset.disjoint_left]
      intro e he_bm hsp
      rcases Finset.mem_image.mp hsp with ⟨u, _, rfl⟩
      rcases Finset.mem_union.mp he_bm with heb | hsm
      · rcases Finset.mem_filter.mp heb with ⟨_, _, c, hc, hsub⟩
        exact hBaseNoPp c hc (hsub (Finset.mem_insert_self _ _))
      · rcases Finset.mem_image.mp hsm with ⟨w, hw_tf, hEq⟩
        change ({p_m, w} : Finset (Fin K)) = {p_p, u} at hEq
        have hp_in : p_p ∈ ({p_m, w} : Finset (Fin K)) := by
          rw [hEq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hp_in with h3 | h4
        · exact hp_m_ne_p h3.symm
        · exact hp_p_not_cycm ((Finset.mem_singleton.mp h4) ▸ List.mem_toFinset.mp hw_tf)
    rw [Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1,
      hEdgesBaseCard, hCardSpoke_m, hCardSpoke_p, hLen_m₂, hLen_p₂]

  
  have hBaseVsConeM : ∀ f_b ∈ ori_base, ∀ f_c ∈ cone_m, ∀ a b : Fin K,
      ¬ (pbtcTriHasDirEdge f_b a b = true ∧ pbtcTriHasDirEdge f_c a b = true) := by
    intro f_b hfb f_c hfc a b ⟨hdb, hdc⟩
    obtain ⟨ha_fb, hb_fb⟩ := hDirMemTri hdb
    have hc_base : pbtcTriFinset f_b ∈ tris_base := List.mem_map_of_mem hfb
    have ha_ne_pm : a ≠ p_m := fun h => hp_m_not_V ((hTrisBaseCardSub _ hc_base).2 (h ▸ ha_fb))
    have hb_ne_pm : b ≠ p_m := fun h => hp_m_not_V ((hTrisBaseCardSub _ hc_base).2 (h ▸ hb_fb))
    obtain ⟨_, _, hBaseEdge⟩ := hConeSupp_m f_c hfc a b hdc
    obtain ⟨k, hk_ab⟩ := hBaseEdge ha_ne_pm hb_ne_pm
    let u := cyc_m₂[k.val]'k.isLt
    let v := cyc_m₂[(k.val + 1) % cyc_m₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have huv_ne : u ≠ v := by
      intro hEq
      have h1 : (cycEdge_m₂ k).card = 1 := by
        change ({u, v} : Finset (Fin K)).card = 1
        rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton]
      have h2 : (cycEdge_m₂ k).card = 2 := hCardEdge_m₂ k
      omega
    have huv_bdry : ({u, v} : Finset (Fin K)) ∈ surf2BdryEdges K tris_base := by
      rw [hBdryBaseEq]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    obtain ⟨f₀, hf₀, hd₀⟩ := hBaseOri_m k
    cases rev_m
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk_ab hd₀
      rcases hk_ab with ⟨rfl, rfl⟩
      have hvu_bdry : ({v, u} : Finset (Fin K)) ∈ surf2BdryEdges K tris_base := by
        rwa [Finset.pair_comm]
      exact hBdryNoOpp huv_ne.symm hvu_bdry f₀ hf₀ hd₀ f_b hfb hdb
    · simp only [↓reduceIte] at hk_ab hd₀
      rcases hk_ab with ⟨rfl, rfl⟩
      exact hBdryNoOpp huv_ne huv_bdry f₀ hf₀ hd₀ f_b hfb hdb

  have hBaseVsConeP : ∀ f_b ∈ ori_base, ∀ f_c ∈ cone_p, ∀ a b : Fin K,
      ¬ (pbtcTriHasDirEdge f_b a b = true ∧ pbtcTriHasDirEdge f_c a b = true) := by
    intro f_b hfb f_c hfc a b ⟨hdb, hdc⟩
    obtain ⟨ha_fb, hb_fb⟩ := hDirMemTri hdb
    have hc_base : pbtcTriFinset f_b ∈ tris_base := List.mem_map_of_mem hfb
    have ha_ne_pp : a ≠ p_p := fun h => hp_p_not_V ((hTrisBaseCardSub _ hc_base).2 (h ▸ ha_fb))
    have hb_ne_pp : b ≠ p_p := fun h => hp_p_not_V ((hTrisBaseCardSub _ hc_base).2 (h ▸ hb_fb))
    obtain ⟨_, _, hBaseEdge⟩ := hConeSupp_p f_c hfc a b hdc
    obtain ⟨k, hk_ab⟩ := hBaseEdge ha_ne_pp hb_ne_pp
    let u := cyc_p₂[k.val]'k.isLt
    let v := cyc_p₂[(k.val + 1) % cyc_p₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have huv_ne : u ≠ v := by
      intro hEq
      have h1 : (cycEdge_p₂ k).card = 1 := by
        change ({u, v} : Finset (Fin K)).card = 1
        rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton]
      have h2 : (cycEdge_p₂ k).card = 2 := hCardEdge_p₂ k
      omega
    have huv_bdry : ({u, v} : Finset (Fin K)) ∈ surf2BdryEdges K tris_base := by
      rw [hBdryBaseEq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    obtain ⟨f₀, hf₀, hd₀⟩ := hBaseOri_p k
    cases rev_p
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk_ab hd₀
      rcases hk_ab with ⟨rfl, rfl⟩
      have hvu_bdry : ({v, u} : Finset (Fin K)) ∈ surf2BdryEdges K tris_base := by
        rwa [Finset.pair_comm]
      exact hBdryNoOpp huv_ne.symm hvu_bdry f₀ hf₀ hd₀ f_b hfb hdb
    · simp only [↓reduceIte] at hk_ab hd₀
      rcases hk_ab with ⟨rfl, rfl⟩
      exact hBdryNoOpp huv_ne huv_bdry f₀ hf₀ hd₀ f_b hfb hdb

  have hConeMVsConeP : ∀ f_m ∈ cone_m, ∀ f_p ∈ cone_p, ∀ a b : Fin K,
      ¬ (pbtcTriHasDirEdge f_m a b = true ∧ pbtcTriHasDirEdge f_p a b = true) := by
    intro f_m hfm f_p hfp a b ⟨hdm, hdp⟩
    have ha_m := (hConeSupp_m f_m hfm a b hdm).1
    have ha_p := (hConeSupp_p f_p hfp a b hdp).1
    rcases Finset.mem_insert.mp ha_m with rfl | ha_cm
    · rcases Finset.mem_insert.mp ha_p with hEq | ha_cp
      · exact hp_m_ne_p hEq
      · exact hp_m_not_cycp (List.mem_toFinset.mp ha_cp)
    · rcases Finset.mem_insert.mp ha_p with rfl | ha_cp
      · exact hp_p_not_cycm (List.mem_toFinset.mp ha_cm)
      · exact Finset.disjoint_left.mp hDisj_mp₂ ha_cm ha_cp

  have hCapNoDupDir : ∀ f₁ ∈ S_cap.tris, ∀ f₂ ∈ S_cap.tris, f₁ ≠ f₂ → ∀ a b : Fin K,
      ¬ (pbtcTriHasDirEdge f₁ a b = true ∧ pbtcTriHasDirEdge f₂ a b = true) := by
    intro f₁ hf₁ f₂ hf₂ hne a b hboth
    rcases hboth with ⟨hd₁, hd₂⟩
    dsimp only [S_cap, ori_cap] at hf₁ hf₂
    rcases List.mem_append.mp hf₁ with hf₁_bm | hf₁_p
    · rcases List.mem_append.mp hf₁_bm with hf₁_b | hf₁_m
      · rcases List.mem_append.mp hf₂ with hf₂_bm | hf₂_p
        · rcases List.mem_append.mp hf₂_bm with hf₂_b | hf₂_m
          · exact hNoDupDirBase f₁ hf₁_b f₂ hf₂_b hne a b ⟨hd₁, hd₂⟩
          · exact hBaseVsConeM f₁ hf₁_b f₂ hf₂_m a b ⟨hd₁, hd₂⟩
        · exact hBaseVsConeP f₁ hf₁_b f₂ hf₂_p a b ⟨hd₁, hd₂⟩
      · rcases List.mem_append.mp hf₂ with hf₂_bm | hf₂_p
        · rcases List.mem_append.mp hf₂_bm with hf₂_b | hf₂_m
          · exact hBaseVsConeM f₂ hf₂_b f₁ hf₁_m a b ⟨hd₂, hd₁⟩
          · exact hConeNoDup_m f₁ hf₁_m f₂ hf₂_m hne a b ⟨hd₁, hd₂⟩
        · exact hConeMVsConeP f₁ hf₁_m f₂ hf₂_p a b ⟨hd₁, hd₂⟩
    · rcases List.mem_append.mp hf₂ with hf₂_bm | hf₂_p
      · rcases List.mem_append.mp hf₂_bm with hf₂_b | hf₂_m
        · exact hBaseVsConeP f₂ hf₂_b f₁ hf₁_p a b ⟨hd₂, hd₁⟩
        · exact hConeMVsConeP f₂ hf₂_m f₁ hf₁_p a b ⟨hd₂, hd₁⟩
      · exact hConeNoDup_p f₁ hf₁_p f₂ hf₂_p hne a b ⟨hd₁, hd₂⟩

  
  have hCapLkConn : ∀ v : Fin K,
      let lk_cap := (tris_cap.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
      let lkV_cap := (Finset.univ : Finset (Fin K)).filter (fun u => ∃ s ∈ lk_cap, u ∈ s)
      IsSimpleGraphConn lkV_cap lk_cap := by
    intro v lk_cap lkV_cap
    let lk_b := (tris_base.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
    let lk_m := (coneTris_m.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
    let lk_p := (coneTris_p.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
    have hLkSplit : lk_cap = lk_b ++ lk_m ++ lk_p := by
      dsimp only [lk_cap, tris_cap, lk_b, lk_m, lk_p]
      rw [List.filter_append, List.filter_append, List.map_append, List.map_append]
    rcases hVertCases v with hv_base | rfl | rfl
    · have hv_ne_pm : v ≠ p_m := fun h => hp_m_not_V (h ▸ hv_base)
      have hv_ne_pp : v ≠ p_p := fun h => hp_p_not_V (h ▸ hv_base)
      let lkV_b := (Finset.univ : Finset (Fin K)).filter (fun u => ∃ s ∈ lk_b, u ∈ s)
      have hConnB : IsSimpleGraphConn lkV_b lk_b := hLkConnBase v hv_base
      have hCycMemLkB : ∀ {u : Fin K}, u ≠ v →
          ({v, u} : Finset (Fin K)) ∈ cycEdges_m₂ ∪ cycEdges_p₂ → u ∈ lkV_b := by
        intro u huv he_u
        have he_bdry : ({v, u} : Finset (Fin K)) ∈ surf2BdryEdges K tris_base :=
          hBdryBaseEq ▸ he_u
        have he_ed : ({v, u} : Finset (Fin K)) ∈ surf2Edges K tris_base :=
          (Finset.mem_filter.mp he_bdry).1
        rcases Finset.mem_filter.mp he_ed with ⟨_, _, c, hc, hsub⟩
        have hv_c : v ∈ c := hsub (Finset.mem_insert_self _ _)
        have hu_c : u ∈ c := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c \ {v},
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, decide_eq_true hv_c⟩),
          Finset.mem_sdiff.mpr ⟨hu_c, Finset.notMem_singleton.mpr huv⟩⟩
      by_cases hvm : v ∈ cyc_m₂
      · have hvp : v ∉ cyc_p₂ := fun h =>
          Finset.disjoint_left.mp hDisj_mp₂ (List.mem_toFinset.mpr hvm) (List.mem_toFinset.mpr h)
        have hLkpNil : lk_p = [] := (hBaseLk_p v hv_ne_pp).1 hvp
        obtain ⟨hAllM, ⟨u₀, hu₀_lkm, hu₀_ce⟩⟩ := (hBaseLk_m v hv_ne_pm).2 hvm
        obtain ⟨u₀', hu₀'_ne, hPairEq, _⟩ := hAllM {p_m, u₀} hu₀_lkm
        have hu₀_ne : u₀ ≠ v := by
          have hmem : u₀ ∈ ({p_m, u₀'} : Finset (Fin K)) := by
            rw [← hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hmem with rfl | hEq
          · exact hv_ne_pm.symm
          · exact (Finset.mem_singleton.mp hEq) ▸ hu₀'_ne
        have hu₀_lkVb : u₀ ∈ lkV_b := hCycMemLkB hu₀_ne (Finset.mem_union_left _ hu₀_ce)
        have hCapEqBM : lk_cap = lk_b ++ lk_m := by rw [hLkSplit, hLkpNil, List.append_nil]
        have hLkVEq : lkV_cap = insert p_m lkV_b := by
          ext w
          simp only [lkV_cap, hCapEqBM, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_append, Finset.mem_insert, lkV_b]
          constructor
          · rintro ⟨s, hs_b | hs_m, hw_s⟩
            · exact Or.inr ⟨s, hs_b, hw_s⟩
            · obtain ⟨u, hu_ne, rfl, hu_ce⟩ := hAllM s hs_m
              rcases Finset.mem_insert.mp hw_s with rfl | hw_u
              · exact Or.inl rfl
              · rw [Finset.mem_singleton.mp hw_u]
                have hu_in := hCycMemLkB hu_ne (Finset.mem_union_left _ hu_ce)
                exact Or.inr (Finset.mem_filter.mp hu_in).2
          · rintro (rfl | ⟨s, hs_b, hw_s⟩)
            · exact ⟨{p_m, u₀}, Or.inr hu₀_lkm, Finset.mem_insert_self _ _⟩
            · exact ⟨s, Or.inl hs_b, hw_s⟩
        rw [hLkVEq, hCapEqBM]
        exact hConnInsert hConnB (fun s hs => List.mem_append_left _ hs)
          hu₀_lkVb (List.mem_append_right _ hu₀_lkm)
          (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hLkmNil : lk_m = [] := (hBaseLk_m v hv_ne_pm).1 hvm
        by_cases hvp : v ∈ cyc_p₂
        · obtain ⟨hAllP, ⟨u₀, hu₀_lkp, hu₀_ce⟩⟩ := (hBaseLk_p v hv_ne_pp).2 hvp
          obtain ⟨u₀', hu₀'_ne, hPairEq, _⟩ := hAllP {p_p, u₀} hu₀_lkp
          have hu₀_ne : u₀ ≠ v := by
            have hmem : u₀ ∈ ({p_p, u₀'} : Finset (Fin K)) := by
              rw [← hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rcases Finset.mem_insert.mp hmem with rfl | hEq
            · exact hv_ne_pp.symm
            · exact (Finset.mem_singleton.mp hEq) ▸ hu₀'_ne
          have hu₀_lkVb : u₀ ∈ lkV_b := hCycMemLkB hu₀_ne (Finset.mem_union_right _ hu₀_ce)
          have hCapEqBP : lk_cap = lk_b ++ lk_p := by rw [hLkSplit, hLkmNil, List.append_nil]
          have hLkVEq : lkV_cap = insert p_p lkV_b := by
            ext w
            simp only [lkV_cap, hCapEqBP, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_append, Finset.mem_insert, lkV_b]
            constructor
            · rintro ⟨s, hs_b | hs_p, hw_s⟩
              · exact Or.inr ⟨s, hs_b, hw_s⟩
              · obtain ⟨u, hu_ne, rfl, hu_ce⟩ := hAllP s hs_p
                rcases Finset.mem_insert.mp hw_s with rfl | hw_u
                · exact Or.inl rfl
                · rw [Finset.mem_singleton.mp hw_u]
                  have hu_in := hCycMemLkB hu_ne (Finset.mem_union_right _ hu_ce)
                  exact Or.inr (Finset.mem_filter.mp hu_in).2
            · rintro (rfl | ⟨s, hs_b, hw_s⟩)
              · exact ⟨{p_p, u₀}, Or.inr hu₀_lkp, Finset.mem_insert_self _ _⟩
              · exact ⟨s, Or.inl hs_b, hw_s⟩
          rw [hLkVEq, hCapEqBP]
          exact hConnInsert hConnB (fun s hs => List.mem_append_left _ hs)
            hu₀_lkVb (List.mem_append_right _ hu₀_lkp)
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · have hLkpNil : lk_p = [] := (hBaseLk_p v hv_ne_pp).1 hvp
          have hCapEqB : lk_cap = lk_b := by rw [hLkSplit, hLkmNil, hLkpNil, List.append_nil, List.append_nil]
          have hLkVEq : lkV_cap = lkV_b := by dsimp only [lkV_cap, lkV_b]; rw [hCapEqB]
          rw [hLkVEq, hCapEqB]
          exact hConnB
    · have hLkbNil : lk_b = [] := by
        dsimp only [lk_b]
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro c hc; simp [hBaseNoPm c hc]
      have hLkpNil : lk_p = [] := (hBaseLk_p p_m hp_m_ne_p).1 hp_m_not_cycp
      have hCapEqM : lk_cap = lk_m := by rw [hLkSplit, hLkbNil, hLkpNil, List.nil_append, List.append_nil]
      dsimp only [lkV_cap]
      rw [hCapEqM]
      exact hApexLk_m
    · have hLkbNil : lk_b = [] := by
        dsimp only [lk_b]
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro c hc; simp [hBaseNoPp c hc]
      have hLkmNil : lk_m = [] := (hBaseLk_m p_p hp_m_ne_p.symm).1 hp_p_not_cycm
      have hCapEqP : lk_cap = lk_p := by rw [hLkSplit, hLkbNil, hLkmNil, List.nil_append, List.nil_append]
      dsimp only [lkV_cap]
      rw [hCapEqP]
      exact hApexLk_p

  have hCapLkPreconn : ∀ v : Fin K,
      IsPreconnected {w : Fin K → ℝ |
        ∃ f ∈ S_cap.tris, v ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier K (pbtcTriFinset f \ {v})} := by
    intro v
    let lk_cap := (tris_cap.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
    let lkV_cap := (Finset.univ : Finset (Fin K)).filter (fun u => ∃ s ∈ lk_cap, u ∈ s)
    have hSetEq : {w : Fin K → ℝ |
        ∃ f ∈ S_cap.tris, v ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier K (pbtcTriFinset f \ {v})} =
        {w : Fin K → ℝ | ∃ s ∈ lk_cap, w ∈ zhSimplexCarrier K s} := by
      ext w
      simp only [Set.mem_ofPred_eq, lk_cap, ← hMapCap, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨f, hf, hv_f, hw⟩
        exact ⟨pbtcTriFinset f \ {v}, ⟨pbtcTriFinset f, ⟨⟨f, hf, rfl⟩, hv_f⟩, rfl⟩, hw⟩
      · rintro ⟨_, ⟨_, ⟨⟨f, hf, rfl⟩, hv_f⟩, rfl⟩, hw⟩
        exact ⟨f, hf, hv_f, hw⟩
    rw [hSetEq]
    refine hSimplexPreconn lkV_cap lk_cap ?_ (hCapLkConn v)
    intro s hs
    dsimp only [lk_cap] at hs
    rcases List.mem_map.mp hs with ⟨c, hc_filt, rfl⟩
    rcases List.mem_filter.mp hc_filt with ⟨hc, hv_dec⟩
    have hv_c : v ∈ c := of_decide_eq_true hv_dec
    have hc3 : c.card = 3 := by
      rw [← hMapCap] at hc
      rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
      exact hCapCard3 f hf
    have hs_card : (c \ {v}).card = 2 := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_c, hc3]
    refine ⟨Finset.card_pos.mp (by omega), fun u hu => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c \ {v}, hs, hu⟩

  have hClosedCap : IsPBTCClosedOrientSurf2 S_cap :=
    ⟨hCapNe, hCapNd, hCapCard3, hCapCov, hCapMult2, hCapNoDupDir, hCapLkPreconn⟩

  have hGlobalConn : IsSimpleGraphConn (Finset.univ : Finset (Fin K)) tris_cap := by
    obtain ⟨cm0, hcm0, hpm_cm0, hu0_cm0⟩ := hCover0_m
    obtain ⟨cp0, hcp0, hpp_cp0, hv0_cp0⟩ := hCover0_p
    have hu0_V : cyc_m₂[0]'(by omega) ∈ V_base :=
      hSub_m₂ (List.mem_toFinset.mpr (List.getElem_mem _))
    have hv0_V : cyc_p₂[0]'(by omega) ∈ insert p_m V_base :=
      Finset.mem_insert_of_mem (hSub_p₂ (List.mem_toFinset.mpr (List.getElem_mem _)))
    have hConn1 : IsSimpleGraphConn (insert p_m V_base) (tris_base ++ coneTris_m) :=
      hConnInsert hConnBase (fun s hs => List.mem_append_left _ hs)
        hu0_V (List.mem_append_right _ hcm0) hpm_cm0 hu0_cm0
    have hConn2 : IsSimpleGraphConn (insert p_p (insert p_m V_base)) tris_cap :=
      hConnInsert hConn1 (fun s hs => List.mem_append_left _ hs)
        hv0_V (List.mem_append_right _ hcp0) hpp_cp0 hv0_cp0
    have hUnivEq : insert p_p (insert p_m V_base) = (Finset.univ : Finset (Fin K)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
      rcases hVertCases z with hz | rfl | rfl
      · exact Or.inr (Or.inr hz)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    rwa [hUnivEq] at hConn2

  have hPreCap : IsPreconnected S_cap.carrier := by
    have hCarrEq : S_cap.carrier =
        {w : Fin K → ℝ | ∃ c ∈ tris_cap, w ∈ zhSimplexCarrier K c} := by
      ext w
      simp only [PBTCCombSurf2.carrier, Set.mem_ofPred_eq, ← hMapCap, List.mem_map]
      constructor
      · rintro ⟨f, hf, hw⟩; exact ⟨pbtcTriFinset f, ⟨f, hf, rfl⟩, hw⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, hw⟩; exact ⟨f, hf, hw⟩
    rw [hCarrEq]
    refine hSimplexPreconn Finset.univ tris_cap ?_ hGlobalConn
    intro c hc
    rw [← hMapCap] at hc
    rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
    have h3 := hCapCard3 f hf
    exact ⟨Finset.card_pos.mp (by omega), Finset.subset_univ _⟩

  have hEulerBound : pecsSurfEuler S_cap ≤ 2 := hEulerLe2 S_cap hClosedCap hPreCap
  change ((C'.card + 2 : ℕ) : ℤ) - (S_cap.edgeSet.card : ℤ) + (S_cap.tris.length : ℤ) ≤ 2
    at hEulerBound
  have hCapTrisLen : S_cap.tris.length = trisC'.length + cyc_m.length + cyc_p.length := by
    dsimp only [S_cap, ori_cap]
    rw [List.length_append, List.length_append, hConeLen_m, hConeLen_p, hLen_m₂, hLen_p₂]
    have hori_len : ori_base.length = trisC'.length := by
      dsimp only [ori_base, trisC']
      rw [List.length_map, List.length_map]
    rw [hori_len]
  rw [hEdgeSetCard, hCapTrisLen] at hEulerBound
  omega


theorem cut2sh_two_bdry_single_cone_comb_disk2 : ∀ (N : ℕ) (C' : Finset (Fin N)) (oriC' : List (Fin N × Fin N × Fin N)) (cyc_m cyc_p : List (Fin N)),
      Cut2SHTwoBdryCompSpec N C' oriC' cyc_m cyc_p →
      let trisC' := oriC'.map pbtcTriFinset
      let E_m := (surf2BdryEdges N trisC').filter (fun e => e ⊆ cyc_m.toFinset)
      (C'.card : ℤ) - ((surf2Edges N trisC').card : ℤ) + (trisC'.length : ℤ) = 0 →
      ∃ (M : ℕ) (D_cap : List (Finset (Fin M))) (cyc_m_1 : List (Fin M))
        (a_plus : Fin M → ℝ) (lift_C : (Fin N → ℝ) → (Fin M → ℝ)) (r_cone : (Fin M → ℝ) → (Fin N → ℝ)),
        IsCombDisk2 M D_cap ∧
        IsBdryCycleWalk2 M D_cap cyc_m_1 ∧
        a_plus ∈ surf2Carrier M D_cap ∧
        a_plus ∉ surf2BdryCarrier M D_cap ∧
        Continuous lift_C ∧
        ContinuousOn r_cone (surf2Carrier M D_cap \ {a_plus}) ∧
        (∀ w ∈ surf2Carrier N trisC',
          lift_C w ∈ surf2Carrier M D_cap \ {a_plus} ∧ r_cone (lift_C w) = w) ∧
        Set.MapsTo r_cone (surf2Carrier M D_cap \ {a_plus}) (surf2Carrier N trisC') ∧
        Set.MapsTo r_cone (surf2BdryCarrier M D_cap)
          {w : Fin N → ℝ | ∃ e ∈ E_m, w ∈ simplexCarrier N e} :=
by
  intro N C' oriC' cyc_m cyc_p hSpec trisC' E_m hChi0
  
  have hCycleSpec : ∀ (cyc : List (Fin N)) (E : Finset (Finset (Fin N))),
      3 ≤ cyc.length →
      cyc.Nodup →
      (∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N)) ∈ E) →
      E.card = cyc.length →
      let C_list : List (Finset (Fin N)) :=
        (List.finRange cyc.length).map (fun k =>
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)))
      C_list ≠ [] ∧
      C_list.Nodup ∧
      C_list.length = cyc.length ∧
      C_list.toFinset = E ∧
      (∀ s ∈ C_list, s.card = 2 ∧ s ⊆ cyc.toFinset) ∧
      IsSimpleGraphConn cyc.toFinset C_list ∧
      (∀ u ∈ cyc.toFinset, (C_list.filter (fun s => decide (u ∈ s))).length = 2) := by
    clear hSpec trisC' E_m hChi0 oriC' C' cyc_m cyc_p
    intro cyc E hLen hNodup hEdgeMem hCardE C_list
    set L := cyc.length
    have hL_pos : 0 < L := by omega
    let g : Fin L → Finset (Fin N) := fun k =>
      {cyc[k.val]'k.isLt, cyc[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)}
    have hC_eq : C_list = (List.finRange L).map g := rfl
    have hC_len : C_list.length = L := by
      rw [hC_eq, List.length_map, List.length_finRange]
    have hC_ne : C_list ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    have hNextNe : ∀ k : Fin L, (k.val + 1) % L ≠ k.val := by
      intro k
      by_cases hk : k.val + 1 < L
      · rw [Nat.mod_eq_of_lt hk]; omega
      · have hk_eq : k.val + 1 = L := by omega
        rw [hk_eq, Nat.mod_self]; omega
    have hg_card_sub : ∀ k : Fin L, (g k).card = 2 ∧ g k ⊆ cyc.toFinset := by
      intro k
      have hne_idx : k.val ≠ (k.val + 1) % L := (hNextNe k).symm
      have hne_val : cyc[k.val]'k.isLt ≠ cyc[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos) := by
        intro hEq
        exact hne_idx ((hNodup.getElem_inj_iff).mp hEq)
      refine ⟨Finset.card_pair hne_val, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_sing
      · exact List.mem_toFinset.mpr (List.getElem_mem k.isLt)
      · rw [Finset.mem_singleton.mp hx_sing]
        exact List.mem_toFinset.mpr (List.getElem_mem (Nat.mod_lt _ hL_pos))
    have hC_card_sub : ∀ s ∈ C_list, s.card = 2 ∧ s ⊆ cyc.toFinset := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
      exact hg_card_sub k
    have hInj_g : Function.Injective g := by
      intro k₁ k₂ hEq
      have hmem1 : cyc[k₁.val]'k₁.isLt ∈ g k₂ := by
        rw [← hEq]
        exact Finset.mem_insert_self _ _
      have hmem2 : cyc[(k₁.val + 1) % L]'(Nat.mod_lt _ hL_pos) ∈ g k₂ := by
        rw [← hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hor1 : k₁.val = k₂.val ∨ k₁.val = (k₂.val + 1) % L := by
        rcases Finset.mem_insert.mp hmem1 with h | h
        · exact Or.inl ((hNodup.getElem_inj_iff).mp h)
        · exact Or.inr ((hNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp h))
      have hor2 : (k₁.val + 1) % L = k₂.val ∨ (k₁.val + 1) % L = (k₂.val + 1) % L := by
        rcases Finset.mem_insert.mp hmem2 with h | h
        · exact Or.inl ((hNodup.getElem_inj_iff).mp h)
        · exact Or.inr ((hNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp h))
      rcases hor1 with hk12 | hk1_next2
      · exact Fin.ext hk12
      · rcases hor2 with hnext1_k2 | hnext12
        · exfalso
          by_cases hk2 : k₂.val + 1 < L
          · have hn2 : (k₂.val + 1) % L = k₂.val + 1 := Nat.mod_eq_of_lt hk2
            have hk1_eq : k₁.val = k₂.val + 1 := hk1_next2.trans hn2
            by_cases hk2' : k₂.val + 2 < L
            · have hn1 : (k₁.val + 1) % L = k₂.val + 2 := by
                rw [hk1_eq, Nat.mod_eq_of_lt hk2']
              omega
            · have hk2_top : k₂.val + 2 = L := by omega
              have hn1 : (k₁.val + 1) % L = 0 := by
                rw [show k₁.val + 1 = L by omega, Nat.mod_self]
              omega
          · have hk2_eq : k₂.val + 1 = L := by omega
            have hn2 : (k₂.val + 1) % L = 0 := by rw [hk2_eq, Nat.mod_self]
            have hk1_zero : k₁.val = 0 := hk1_next2.trans hn2
            have hn1 : (k₁.val + 1) % L = 1 := by
              rw [hk1_zero, zero_add, Nat.mod_eq_of_lt (by omega : 1 < L)]
            omega
        · exfalso
          exact hNextNe k₁ (hnext12.trans hk1_next2.symm)
    have hC_nodup : C_list.Nodup :=
      (List.nodup_finRange L).map hInj_g
    have hC_toFinset : C_list.toFinset = E := by
      apply Finset.eq_of_subset_of_card_le
      · intro s hs
        rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨k, _, rfl⟩
        exact hEdgeMem k
      · rw [List.toFinset_card_of_nodup hC_nodup, hC_len, hCardE]
    have hC_conn : IsSimpleGraphConn cyc.toFinset C_list := by
      refine ⟨⟨cyc[0]'hL_pos, List.mem_toFinset.mpr (List.getElem_mem hL_pos)⟩, ?_⟩
      let R : Fin N → Fin N → Prop := fun a b => ∃ c ∈ C_list, a ∈ c ∧ b ∈ c
      have hSymm : ∀ {a b : Fin N}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨c, hc, hm, hb⟩
          exact Relation.ReflTransGen.head ⟨c, hc, hb, hm⟩ ih
      have hWalk : ∀ (d : ℕ) (hd : d < L),
          Relation.ReflTransGen R (cyc[0]'hL_pos) (cyc[d]'hd) := by
        intro d
        induction d with
        | zero => intro _; exact .refl
        | succ d ih =>
          intro hd1
          have hd : d < L := Nat.lt_of_succ_lt hd1
          let k_d : Fin L := ⟨d, hd⟩
          have hg_mem : g k_d ∈ C_list := List.mem_map_of_mem (List.mem_finRange k_d)
          have hmod : (k_d.val + 1) % L = d + 1 := Nat.mod_eq_of_lt hd1
          have h1 : cyc[d]'hd ∈ g k_d := Finset.mem_insert_self _ _
          have h2 : cyc[d + 1]'hd1 ∈ g k_d := by
            have hEqElem : cyc[(k_d.val + 1) % L]'(Nat.mod_lt _ hL_pos) = cyc[d + 1]'hd1 := by
              simp only [hmod]
            rw [← hEqElem]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (ih hd).tail ⟨g k_d, hg_mem, h1, h2⟩
      intro u hu v hv
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hu) with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hv) with ⟨j, hj, rfl⟩
      exact (hSymm (hWalk i hi)).trans (hWalk j hj)
    have hC_deg2 : ∀ u ∈ cyc.toFinset, (C_list.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hu) with ⟨i, hi, rfl⟩
      let k : Fin L := ⟨i, hi⟩
      let k_prev : Fin L := ⟨(i + L - 1) % L, Nat.mod_lt _ hL_pos⟩
      have hPrevNext : (k_prev.val + 1) % L = i := by
        dsimp only [k_prev]
        by_cases hi0 : i = 0
        · subst hi0
          rw [zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show L - 1 + 1 = L by omega, Nat.mod_self]
        · rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i - 1 < L),
            show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
      have hk_ne : k ≠ k_prev := by
        intro hEq
        have h1 : (k.val + 1) % L = i := by rw [hEq]; exact hPrevNext
        exact hNextNe k h1
      have hPrevIff : ∀ j : Fin L, (j.val + 1) % L = i ↔ j = k_prev := by
        intro j
        constructor
        · intro hj
          apply Fin.ext
          dsimp only [k_prev]
          by_cases hj1 : j.val + 1 < L
          · have hij : j.val + 1 = i := by rwa [Nat.mod_eq_of_lt hj1] at hj
            rw [show i + L - 1 = j.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have hj_top : j.val + 1 = L := by omega
            have hi0 : i = 0 := by rw [← hj, hj_top, Nat.mod_self]
            rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
            omega
        · rintro rfl; exact hPrevNext
      rw [hC_eq, List.filter_map, List.length_map]
      have hNodupFilt :
          ((List.finRange L).filter ((fun s => decide (cyc[i]'hi ∈ s)) ∘ g)).Nodup :=
        (List.nodup_finRange L).filter _
      rw [← List.toFinset_card_of_nodup hNodupFilt]
      have hSetEq :
          ((List.finRange L).filter ((fun s => decide (cyc[i]'hi ∈ s)) ∘ g)).toFinset =
            ({k, k_prev} : Finset (Fin L)) := by
        ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Function.comp_apply, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, g]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl (Fin.ext ((hNodup.getElem_inj_iff).mp h1).symm)
          · exact Or.inr ((hPrevIff j).mp ((hNodup.getElem_inj_iff).mp h2).symm)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · right
            have hEqElem : cyc[(k_prev.val + 1) % L]'(Nat.mod_lt _ hL_pos) = cyc[i]'hi := by
              simp only [hPrevNext]
            exact hEqElem.symm
      rw [hSetEq]
      exact Finset.card_pair hk_ne
    exact ⟨hC_ne, hC_nodup, hC_len, hC_toFinset, hC_card_sub, hC_conn, hC_deg2⟩

  
  let E_p := (surf2BdryEdges N trisC').filter (fun e => e ⊆ cyc_p.toFinset)
  rcases hSpec with ⟨hori_ne, hNodup_tris, hCardSub_ori, hVerts_tris, hConn_tris,
    hLen_m, hNodup_m, hLen_p, hNodup_p, hDisj_mp, hSub_m, hSub_p,
    hBdry_union, hMem_m, hMem_p, hCycEdge_m, hCycEdge_p, hCard_Em, hCard_Ep,
    hEdgeMult_tris, _, _, _, _, hVertLk_tris⟩
  have htris_ne : trisC' ≠ [] := fun hNil => hori_ne (List.map_eq_nil_iff.mp hNil)
  have hCardSub_tris : ∀ f ∈ trisC', f.card = 3 ∧ f ⊆ C' := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
    exact hCardSub_ori τ hτ
  have hDisj_EmEp : Disjoint E_m E_p := by
    rw [Finset.disjoint_left]
    intro e he_m he_p
    have he_bdry : e ∈ surf2BdryEdges N trisC' := (Finset.mem_filter.mp he_m).1
    have he_edge : e ∈ surf2Edges N trisC' := (Finset.mem_filter.mp he_bdry).1
    have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact Finset.disjoint_left.mp hDisj_mp
      ((Finset.mem_filter.mp he_m).2 hv) ((Finset.mem_filter.mp he_p).2 hv)
  have hEm_ne : E_m.Nonempty := Finset.card_pos.mp (by
    have hc : E_m.card = cyc_m.length := hCard_Em
    omega)

  
  let C_p : List (Finset (Fin N)) :=
    (List.finRange cyc_p.length).map (fun k =>
      ({cyc_p[k.val]'k.isLt,
        cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin N)))
  let C_m : List (Finset (Fin N)) :=
    (List.finRange cyc_m.length).map (fun k =>
      ({cyc_m[k.val]'k.isLt,
        cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin N)))
  obtain ⟨hCp_ne, hCp_nodup, hCp_len, hCp_toFinset, hCp_cardSub, hCp_conn, hCp_deg2⟩ :=
    hCycleSpec cyc_p E_p hLen_p hNodup_p hCycEdge_p hCard_Ep
  obtain ⟨hCm_ne, hCm_nodup, hCm_len, hCm_toFinset, hCm_cardSub, hCm_conn, hCm_deg2⟩ :=
    hCycleSpec cyc_m E_m hLen_m hNodup_m hCycEdge_m hCard_Em
  let V_p : Finset (Fin N) := cyc_p.toFinset
  have hVp_card : V_p.card = C_p.length := by
    rw [List.toFinset_card_of_nodup hNodup_p, hCp_len]
  have hCp_in_tris : ∀ s ∈ C_p, ∃ f ∈ trisC', s ⊆ f := by
    intro s hs
    have hs_Ep : s ∈ E_p := hCp_toFinset ▸ List.mem_toFinset.mpr hs
    have hs_bdry : s ∈ surf2BdryEdges N trisC' := (Finset.mem_filter.mp hs_Ep).1
    have hs_edge : s ∈ surf2Edges N trisC' := (Finset.mem_filter.mp hs_bdry).1
    exact (Finset.mem_filter.mp hs_edge).2.2
  have hVp_mem_Cp : ∀ u ∈ V_p, ∃ s ∈ C_p, u ∈ s := by
    intro u hu
    obtain ⟨e, he_Ep, hu_e⟩ := (hMem_p u).mp (List.mem_toFinset.mp hu)
    exact ⟨e, List.mem_toFinset.mp (hCp_toFinset.symm ▸ he_Ep), hu_e⟩

  
  have hInj : Function.Injective (Fin.castSucc : Fin N → Fin (N + 1)) := Fin.castSucc_injective N
  let tris_orig : List (Finset (Fin (N + 1))) := trisC'.map (fun f => f.image Fin.castSucc)
  let cone_p : List (Finset (Fin (N + 1))) :=
    C_p.map (fun s => insert (Fin.last N) (s.image Fin.castSucc))
  let D_cap : List (Finset (Fin (N + 1))) := tris_orig ++ cone_p
  let cyc_m_1 : List (Fin (N + 1)) := cyc_m.map Fin.castSucc
  let a_plus : Fin (N + 1) → ℝ := Pi.single (Fin.last N) (1 : ℝ)
  let lift_C : (Fin N → ℝ) → (Fin (N + 1) → ℝ) := fun w => Fin.lastCases (0 : ℝ) w
  let r_cone : (Fin (N + 1) → ℝ) → (Fin N → ℝ) :=
    fun z i => z (Fin.castSucc i) / (1 - z (Fin.last N))

  have hLastNotMem : ∀ s : Finset (Fin N), Fin.last N ∉ s.image Fin.castSucc := by
    intro s hp
    rcases Finset.mem_image.mp hp with ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i hi

  
  have hSkelBdryEuler :
      D_cap ≠ [] ∧
      D_cap.Nodup ∧
      (∀ f ∈ D_cap, f.card = 3) ∧
      surf2Verts (N + 1) D_cap = insert (Fin.last N) (C'.image Fin.castSucc) ∧
      (∀ e ∈ surf2Edges (N + 1) D_cap,
        (D_cap.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (D_cap.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      surf2BdryEdges (N + 1) D_cap = E_m.image (fun e => e.image Fin.castSucc) ∧
      (surf2BdryEdges (N + 1) D_cap).Nonempty ∧
      ((surf2Verts (N + 1) D_cap).card : ℤ) - ((surf2Edges (N + 1) D_cap).card : ℤ) +
        (D_cap.length : ℤ) = 1 := by
    have hD_ne : D_cap ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (fun hNil => htris_ne (List.map_eq_nil_iff.mp hNil)) _
    have hOrig_nodup : tris_orig.Nodup :=
      hNodup_tris.map (Finset.image_injective hInj)
    have hCone_inj :
        Function.Injective (fun s : Finset (Fin N) => insert (Fin.last N) (s.image Fin.castSucc)) := by
      intro s₁ s₂ hEq
      have hErase := congrArg (fun t => t.erase (Fin.last N)) hEq
      dsimp only at hErase
      rw [Finset.erase_insert (hLastNotMem s₁), Finset.erase_insert (hLastNotMem s₂)] at hErase
      exact Finset.image_injective hInj hErase
    have hCone_nodup : cone_p.Nodup := hCp_nodup.map hCone_inj
    have hD_nodup : D_cap.Nodup := by
      refine List.nodup_append.mpr ⟨hOrig_nodup, hCone_nodup, ?_⟩
      intro f hf_orig f₂ hf_cone hEq_f
      subst hEq_f
      rcases List.mem_map.mp hf_orig with ⟨f₀, _, rfl⟩
      rcases List.mem_map.mp hf_cone with ⟨s, _, hEq⟩
      have hp_in : Fin.last N ∈ f₀.image Fin.castSucc := hEq ▸ Finset.mem_insert_self _ _
      exact hLastNotMem f₀ hp_in
    have hD_card3 : ∀ f ∈ D_cap, f.card = 3 := by
      intro f hf
      rcases List.mem_append.mp hf with hf_orig | hf_cone
      · rcases List.mem_map.mp hf_orig with ⟨f₀, hf₀, rfl⟩
        rw [Finset.card_image_of_injective f₀ hInj, (hCardSub_tris f₀ hf₀).1]
      · rcases List.mem_map.mp hf_cone with ⟨s, hs, rfl⟩
        rw [Finset.card_insert_of_notMem (hLastNotMem s),
          Finset.card_image_of_injective s hInj, (hCp_cardSub s hs).1]
    have hD_verts : surf2Verts (N + 1) D_cap = insert (Fin.last N) (C'.image Fin.castSucc) := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine Fin.lastCases ?_ ?_ v
      · constructor
        · intro _; exact Finset.mem_insert_self _ _
        · intro _
          obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil C_p hCp_ne
          exact ⟨insert (Fin.last N) (s₀.image Fin.castSucc),
            List.mem_append_right _ (List.mem_map_of_mem hs₀),
            Finset.mem_insert_self _ _⟩
      · intro u
        simp only [Finset.mem_insert, Fin.castSucc_ne_last u, false_or, hInj.mem_finset_image]
        constructor
        · rintro ⟨f, hf, hu_f⟩
          rcases List.mem_append.mp hf with hf_orig | hf_cone
          · rcases List.mem_map.mp hf_orig with ⟨f₀, hf₀, rfl⟩
            exact (hCardSub_tris f₀ hf₀).2 (hInj.mem_finset_image.mp hu_f)
          · rcases List.mem_map.mp hf_cone with ⟨s, hs, rfl⟩
            have hu_s : u ∈ s := hInj.mem_finset_image.mp
              ((Finset.mem_insert.mp hu_f).resolve_left (Fin.castSucc_ne_last u))
            exact hSub_p ((hCp_cardSub s hs).2 hu_s)
        · intro hu_C'
          have hu_sv : u ∈ surf2Verts N trisC' := hVerts_tris.symm ▸ hu_C'
          rcases (Finset.mem_filter.mp hu_sv).2 with ⟨f₀, hf₀, hu_f₀⟩
          exact ⟨f₀.image Fin.castSucc, List.mem_append_left _ (List.mem_map_of_mem hf₀),
            Finset.mem_image_of_mem Fin.castSucc hu_f₀⟩
    
    let e_sp : Fin N → Finset (Fin (N + 1)) := fun u => {Fin.last N, Fin.castSucc u}
    have he_sp_card : ∀ u : Fin N, (e_sp u).card = 2 :=
      fun u => Finset.card_pair (Fin.castSucc_ne_last u).symm
    have hMultSpoke : ∀ u : Fin N,
        (D_cap.filter (fun f => decide (e_sp u ⊆ f))).length =
          if u ∈ V_p then 2 else 0 := by
      intro u
      have hOrig0 : (tris_orig.filter (fun f => decide (e_sp u ⊆ f))).length = 0 := by
        rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
        intro f hf
        rcases List.mem_filter.mp hf with ⟨hf_orig, hsub⟩
        rcases List.mem_map.mp hf_orig with ⟨f₀, _, rfl⟩
        exact hLastNotMem f₀ ((of_decide_eq_true hsub) (Finset.mem_insert_self _ _))
      have hConeEq : (cone_p.filter (fun f => decide (e_sp u ⊆ f))).length =
          (C_p.filter (fun s => decide (u ∈ s))).length := by
        dsimp only [cone_p]
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr (fun s _ => ?_)
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, decide_eq_true_eq, e_sp,
          Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_insert_self, true_and, Finset.mem_insert,
          Fin.castSucc_ne_last u, false_or, hInj.mem_finset_image]
      dsimp only [D_cap]
      rw [List.filter_append, List.length_append, hOrig0, zero_add, hConeEq]
      split_ifs with hu_Vp
      · exact hCp_deg2 u hu_Vp
      · rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
        intro s hs
        rcases List.mem_filter.mp hs with ⟨hs_Cp, hu_s⟩
        exact hu_Vp ((hCp_cardSub s hs_Cp).2 (of_decide_eq_true hu_s))
    have hMultLift : ∀ e : Finset (Fin N), e.card = 2 →
        (D_cap.filter (fun f => decide (e.image Fin.castSucc ⊆ f))).length =
          (trisC'.filter (fun f₀ => decide (e ⊆ f₀))).length +
            (if e ∈ E_p then 1 else 0) := by
      intro e he_card
      have hOrigEq : (tris_orig.filter (fun f => decide (e.image Fin.castSucc ⊆ f))).length =
          (trisC'.filter (fun f₀ => decide (e ⊆ f₀))).length := by
        dsimp only [tris_orig]
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr (fun f₀ _ => ?_)
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, decide_eq_true_eq, Finset.image_subset_image_iff hInj]
      have hConeEq : (cone_p.filter (fun f => decide (e.image Fin.castSucc ⊆ f))).length =
          if e ∈ E_p then 1 else 0 := by
        dsimp only [cone_p]
        rw [List.filter_map, List.length_map]
        have hFiltEq : C_p.filter ((fun f => decide (e.image Fin.castSucc ⊆ f)) ∘
            (fun s => insert (Fin.last N) (s.image Fin.castSucc))) =
            C_p.filter (fun s => decide (e = s)) := by
          refine List.filter_congr (fun s hs => ?_)
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, decide_eq_true_eq]
          constructor
          · intro hsub
            have hsub' : e.image Fin.castSucc ⊆ s.image Fin.castSucc := by
              intro x hx
              exact (Finset.mem_insert.mp (hsub hx)).resolve_left
                (fun hxp => hLastNotMem e (hxp ▸ hx))
            have he_sub_s : e ⊆ s := (Finset.image_subset_image_iff hInj).mp hsub'
            exact Finset.eq_of_subset_of_card_le he_sub_s
              (by rw [(hCp_cardSub s hs).1, he_card])
          · rintro rfl
            exact Finset.Subset.trans (Finset.Subset.rfl) (Finset.subset_insert _ _)
        rw [hFiltEq]
        split_ifs with he_Ep
        · have he_Cp : e ∈ C_p := List.mem_toFinset.mp (hCp_toFinset.symm ▸ he_Ep)
          rw [← List.toFinset_card_of_nodup (hCp_nodup.filter _)]
          have hToFin : (C_p.filter (fun s => decide (e = s))).toFinset = {e} := by
            ext s
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
            exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ he_Cp, h.symm⟩⟩
          rw [hToFin, Finset.card_singleton]
        · rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
          intro s hs
          rcases List.mem_filter.mp hs with ⟨hs_Cp, hes⟩
          have heq : e = s := of_decide_eq_true hes
          exact he_Ep (hCp_toFinset ▸ List.mem_toFinset.mpr (heq ▸ hs_Cp))
      dsimp only [D_cap]
      rw [List.filter_append, List.length_append, hOrigEq, hConeEq]
    have hEp_mult1 : ∀ e ∈ E_p,
        e ∈ surf2Edges N trisC' ∧
        (trisC'.filter (fun f₀ => decide (e ⊆ f₀))).length = 1 := by
      intro e he_Ep
      have he_bdry : e ∈ surf2BdryEdges N trisC' := (Finset.mem_filter.mp he_Ep).1
      exact Finset.mem_filter.mp he_bdry
    have hCard2Exhaust : ∀ e' : Finset (Fin (N + 1)), e'.card = 2 →
        (∃ u : Fin N, e' = e_sp u) ∨
        (∃ e : Finset (Fin N), e.card = 2 ∧ e' = e.image Fin.castSucc) := by
      intro e' he'_card
      by_cases hp : Fin.last N ∈ e'
      · left
        have hcard1 : (e'.erase (Fin.last N)).card = 1 := by
          rw [Finset.card_erase_of_mem hp]; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have hx_ne : x ≠ Fin.last N :=
          Finset.ne_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
        revert hx hx_ne
        refine Fin.lastCases ?_ ?_ x
        · intro _ hx_ne
          exact False.elim (hx_ne rfl)
        · intro u hx _
          refine ⟨u, ?_⟩
          calc e' = insert (Fin.last N) (e'.erase (Fin.last N)) := (Finset.insert_erase hp).symm
            _ = {Fin.last N, Fin.castSucc u} := by rw [hx]
      · right
        let e : Finset (Fin N) := Finset.univ.filter (fun i => Fin.castSucc i ∈ e')
        have hImg : e.image Fin.castSucc = e' := by
          ext y
          refine Fin.lastCases ?_ ?_ y
          · exact iff_of_false (hLastNotMem e) hp
          · intro i
            simp only [hInj.mem_finset_image, e, Finset.mem_filter, Finset.mem_univ, true_and]
        have he_card : e.card = 2 := by
          rw [← Finset.card_image_of_injective e hInj, hImg, he'_card]
        exact ⟨e, he_card, hImg.symm⟩
    have hEdgeIffPos : ∀ (M : ℕ) (L : List (Finset (Fin M))) (x : Finset (Fin M)),
        x.card = 2 →
        (x ∈ surf2Edges M L ↔ 0 < (L.filter (fun f => decide (x ⊆ f))).length) := by
      intro M L x hx_card
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, hx_card,
        List.length_pos_iff_exists_mem, List.mem_filter, decide_eq_true_eq]
    
    let E_orig_1 : Finset (Finset (Fin (N + 1))) :=
      (surf2Edges N trisC').image (fun e => e.image Fin.castSucc)
    let E_spoke : Finset (Finset (Fin (N + 1))) := V_p.image e_sp
    have hEdges_eq : surf2Edges (N + 1) D_cap = E_orig_1 ∪ E_spoke := by
      ext e'
      simp only [Finset.mem_union, E_orig_1, E_spoke, Finset.mem_image]
      constructor
      · intro he'
        have he'_card : e'.card = 2 := (Finset.mem_filter.mp he').2.1
        have hpos : 0 < (D_cap.filter (fun f => decide (e' ⊆ f))).length :=
          (hEdgeIffPos (N + 1) D_cap e' he'_card).mp he'
        rcases hCard2Exhaust e' he'_card with ⟨u, rfl⟩ | ⟨e, he_card, rfl⟩
        · right
          rw [hMultSpoke u] at hpos
          have hu_Vp : u ∈ V_p := by by_contra h; simp [h] at hpos
          exact ⟨u, hu_Vp, rfl⟩
        · left
          rw [hMultLift e he_card] at hpos
          by_cases he_Ep : e ∈ E_p
          · exact ⟨e, (hEp_mult1 e he_Ep).1, rfl⟩
          · simp only [he_Ep, ↓reduceIte, add_zero] at hpos
            exact ⟨e, (hEdgeIffPos N trisC' e he_card).mpr hpos, rfl⟩
      · rintro (⟨e, he, rfl⟩ | ⟨u, hu_Vp, rfl⟩)
        · have he_card : e.card = 2 := (Finset.mem_filter.mp he).2.1
          have hcard' : (e.image Fin.castSucc).card = 2 := by
            rw [Finset.card_image_of_injective e hInj, he_card]
          rw [hEdgeIffPos (N + 1) D_cap (e.image Fin.castSucc) hcard', hMultLift e he_card]
          have hpos : 0 < (trisC'.filter (fun f₀ => decide (e ⊆ f₀))).length :=
            (hEdgeIffPos N trisC' e he_card).mp he
          omega
        · rw [hEdgeIffPos (N + 1) D_cap (e_sp u) (he_sp_card u), hMultSpoke u]
          simp [hu_Vp]
    have hD_mult : ∀ e' ∈ surf2Edges (N + 1) D_cap,
        (D_cap.filter (fun f => decide (e' ⊆ f))).length = 1 ∨
        (D_cap.filter (fun f => decide (e' ⊆ f))).length = 2 := by
      intro e' he'
      rw [hEdges_eq] at he'
      rcases Finset.mem_union.mp he' with he_orig | he_sp
      · rcases Finset.mem_image.mp he_orig with ⟨e, he, rfl⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he).2.1
        rw [hMultLift e he_card]
        by_cases he_Ep : e ∈ E_p
        · right
          rw [(hEp_mult1 e he_Ep).2]
          simp [he_Ep]
        · simp only [he_Ep, ↓reduceIte, add_zero]
          exact hEdgeMult_tris e he
      · rcases Finset.mem_image.mp he_sp with ⟨u, hu_Vp, rfl⟩
        right
        rw [hMultSpoke u]
        simp [hu_Vp]
    have hD_bdry : surf2BdryEdges (N + 1) D_cap = E_m.image (fun e => e.image Fin.castSucc) := by
      ext e'
      simp only [surf2BdryEdges, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨he'_edge, hlen1⟩
        rw [hEdges_eq] at he'_edge
        rcases Finset.mem_union.mp he'_edge with he_orig | he_sp
        · rcases Finset.mem_image.mp he_orig with ⟨e, he, rfl⟩
          have he_card : e.card = 2 := (Finset.mem_filter.mp he).2.1
          rw [hMultLift e he_card] at hlen1
          have he_not_Ep : e ∉ E_p := by
            intro he_Ep
            rw [(hEp_mult1 e he_Ep).2] at hlen1
            simp [he_Ep] at hlen1
          simp only [he_not_Ep, ↓reduceIte, add_zero] at hlen1
          have he_bdry : e ∈ surf2BdryEdges N trisC' :=
            Finset.mem_filter.mpr ⟨he, hlen1⟩
          rw [hBdry_union] at he_bdry
          exact ⟨e, (Finset.mem_union.mp he_bdry).resolve_right he_not_Ep, rfl⟩
        · rcases Finset.mem_image.mp he_sp with ⟨u, hu_Vp, rfl⟩
          rw [hMultSpoke u] at hlen1
          simp [hu_Vp] at hlen1
      · rintro ⟨e, he_Em, rfl⟩
        have he_bdry : e ∈ surf2BdryEdges N trisC' := (Finset.mem_filter.mp he_Em).1
        rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
        have he_not_Ep : e ∉ E_p := Finset.disjoint_left.mp hDisj_EmEp he_Em
        refine ⟨?_, ?_⟩
        · rw [hEdges_eq]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he_edge)
        · rw [hMultLift e he_card]
          simp [he_not_Ep, hlen1]
    have hD_bdry_ne : (surf2BdryEdges (N + 1) D_cap).Nonempty := by
      rw [hD_bdry]
      exact hEm_ne.image _
    have hDisj_edges : Disjoint E_orig_1 E_spoke := by
      rw [Finset.disjoint_left]
      intro e' he_orig he_sp
      rcases Finset.mem_image.mp he_orig with ⟨e, _, rfl⟩
      rcases Finset.mem_image.mp he_sp with ⟨u, _, hEq⟩
      have hp : Fin.last N ∈ e.image Fin.castSucc := hEq ▸ Finset.mem_insert_self _ _
      exact hLastNotMem e hp
    have hInj_esp : Function.Injective e_sp := by
      intro u₁ u₂ hEq
      have hErase := congrArg (fun t => t.erase (Fin.last N)) hEq
      dsimp only [e_sp] at hErase
      have hnot1 : Fin.last N ∉ ({Fin.castSucc u₁} : Finset (Fin (N + 1))) :=
        Finset.notMem_singleton.mpr (Fin.castSucc_ne_last u₁).symm
      have hnot2 : Fin.last N ∉ ({Fin.castSucc u₂} : Finset (Fin (N + 1))) :=
        Finset.notMem_singleton.mpr (Fin.castSucc_ne_last u₂).symm
      rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at hErase
      have hι : Fin.castSucc u₁ = Fin.castSucc u₂ :=
        Finset.mem_singleton.mp (hErase ▸ Finset.mem_singleton_self (Fin.castSucc u₁))
      exact hInj hι
    have hCard_verts : (surf2Verts (N + 1) D_cap).card = C'.card + 1 := by
      rw [hD_verts, Finset.card_insert_of_notMem (hLastNotMem C'),
        Finset.card_image_of_injective C' hInj]
    have hCard_edges :
        (surf2Edges (N + 1) D_cap).card = (surf2Edges N trisC').card + C_p.length := by
      rw [hEdges_eq, Finset.card_union_of_disjoint hDisj_edges,
        Finset.card_image_of_injective _ (Finset.image_injective hInj),
        Finset.card_image_of_injective V_p hInj_esp, hVp_card]
    have hLen_D : D_cap.length = trisC'.length + C_p.length := by
      simp [D_cap, tris_orig, cone_p]
    have hEuler1 :
        ((surf2Verts (N + 1) D_cap).card : ℤ) - ((surf2Edges (N + 1) D_cap).card : ℤ) +
          (D_cap.length : ℤ) = 1 := by
      rw [hCard_verts, hCard_edges, hLen_D]
      push_cast
      omega
    exact ⟨hD_ne, hD_nodup, hD_card3, hD_verts, hD_mult, hD_bdry, hD_bdry_ne, hEuler1⟩

  rcases hSkelBdryEuler with
    ⟨hD_ne, hD_nodup, hD_card3, hD_verts, hD_mult, hD_bdry, hD_bdry_ne, hD_euler1⟩

  
  have hLinksConnWalk :
      (∀ v ∈ surf2Verts (N + 1) D_cap,
        let lkEdges := (D_cap.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      IsSimpleGraphConn (surf2Verts (N + 1) D_cap) D_cap ∧
      (∀ u : Fin (N + 1), (∃ e ∈ surf2BdryEdges (N + 1) D_cap, u ∈ e) →
        ∀ v : Fin (N + 1), (∃ e ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e) →
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ surf2BdryEdges (N + 1) D_cap, a ∈ e ∧ b ∈ e) u v) ∧
      IsBdryCycleWalk2 (N + 1) D_cap cyc_m_1 := by
    have hPushConn : ∀ (V₀ : Finset (Fin N)) (L₀ : List (Finset (Fin N)))
        (L₁ : List (Finset (Fin (N + 1)))),
        (∀ s ∈ L₀, s.image Fin.castSucc ∈ L₁) →
        IsSimpleGraphConn V₀ L₀ →
        IsSimpleGraphConn (V₀.image Fin.castSucc) L₁ := by
      intro V₀ L₀ L₁ hSub hConn₀
      refine ⟨hConn₀.1.image Fin.castSucc, ?_⟩
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have hWalk_uv := hConn₀.2 u hu v hv
      clear hx hy hu hv
      induction hWalk_uv with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, ha, hb⟩
        exact ih.tail ⟨c.image Fin.castSucc, hSub c hc,
          Finset.mem_image_of_mem Fin.castSucc ha, Finset.mem_image_of_mem Fin.castSucc hb⟩
    have hApexBridge : ∀ (W : Finset (Fin (N + 1))) (L₁ : List (Finset (Fin (N + 1)))),
        IsSimpleGraphConn W L₁ →
        (∃ w₀ ∈ W, ∃ c₀ ∈ L₁, Fin.last N ∈ c₀ ∧ w₀ ∈ c₀) →
        IsSimpleGraphConn (insert (Fin.last N) W) L₁ := by
      intro W L₁ hConnW ⟨w₀, hw₀_W, c₀, hc₀, hp_c₀, hw₀_c₀⟩
      let R := fun a b : Fin (N + 1) => ∃ c ∈ L₁, a ∈ c ∧ b ∈ c
      have hSymmR : ∀ {a b : Fin (N + 1)},
          Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨c, hc, hm, hb⟩
          exact Relation.ReflTransGen.head ⟨c, hc, hb, hm⟩ ih
      have hToApex : ∀ w ∈ W, Relation.ReflTransGen R w (Fin.last N) :=
        fun w hw => (hConnW.2 w hw w₀ hw₀_W).tail ⟨c₀, hc₀, hw₀_c₀, hp_c₀⟩
      refine ⟨⟨Fin.last N, Finset.mem_insert_self _ _⟩, ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx_W
      · rcases Finset.mem_insert.mp hy with rfl | hy_W
        · exact .refl
        · exact hSymmR (hToApex y hy_W)
      · rcases Finset.mem_insert.mp hy with rfl | hy_W
        · exact hToApex x hx_W
        · exact hConnW.2 x hx_W y hy_W
    
    have hSkelConn : IsSimpleGraphConn (surf2Verts (N + 1) D_cap) D_cap := by
      rw [hD_verts]
      have hBase := hPushConn C' trisC' D_cap
        (fun f hf => List.mem_append_left _ (List.mem_map_of_mem hf)) hConn_tris
      obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil C_p hCp_ne
      obtain ⟨u₀, hu₀_s₀⟩ := Finset.card_pos.mp (by rw [(hCp_cardSub s₀ hs₀).1]; decide)
      have hu₀_C' : u₀ ∈ C' := hSub_p ((hCp_cardSub s₀ hs₀).2 hu₀_s₀)
      refine hApexBridge (C'.image Fin.castSucc) D_cap hBase
        ⟨Fin.castSucc u₀, Finset.mem_image_of_mem Fin.castSucc hu₀_C',
          insert (Fin.last N) (s₀.image Fin.castSucc),
          List.mem_append_right _ (List.mem_map_of_mem hs₀),
          Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.castSucc hu₀_s₀)⟩
    
    have hBdryVertIff : ∀ v : Fin (N + 1),
        (∃ e' ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e') ↔ v ∈ cyc_m_1 := by
      intro v
      rw [hD_bdry]
      refine Fin.lastCases ?_ ?_ v
      · constructor
        · rintro ⟨e', he', hp_e'⟩
          rcases Finset.mem_image.mp he' with ⟨e, _, rfl⟩
          exact False.elim (hLastNotMem e hp_e')
        · intro hp_cyc
          rcases List.mem_map.mp hp_cyc with ⟨u, _, hu⟩
          exact False.elim (Fin.castSucc_ne_last u hu)
      · intro u
        simp only [Finset.mem_image, cyc_m_1, List.mem_map_of_injective hInj]
        constructor
        · rintro ⟨_, ⟨e, he_Em, rfl⟩, hu_e⟩
          exact (hMem_m u).mpr ⟨e, he_Em, hInj.mem_finset_image.mp hu_e⟩
        · intro hu_cyc
          obtain ⟨e, he_Em, hu_e⟩ := (hMem_m u).mp hu_cyc
          exact ⟨e.image Fin.castSucc, ⟨e, he_Em, rfl⟩,
            Finset.mem_image_of_mem Fin.castSucc hu_e⟩
    
    have hBdryConn : ∀ u : Fin (N + 1), (∃ e ∈ surf2BdryEdges (N + 1) D_cap, u ∈ e) →
        ∀ v : Fin (N + 1), (∃ e ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e) →
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ surf2BdryEdges (N + 1) D_cap, a ∈ e ∧ b ∈ e) u v := by
      intro u hu v hv
      rcases List.mem_map.mp ((hBdryVertIff u).mp hu) with ⟨u₀, hu₀, rfl⟩
      rcases List.mem_map.mp ((hBdryVertIff v).mp hv) with ⟨v₀, hv₀, rfl⟩
      have hWalk_uv := hCm_conn.2 u₀ (List.mem_toFinset.mpr hu₀) v₀ (List.mem_toFinset.mpr hv₀)
      clear hu hv hu₀ hv₀
      induction hWalk_uv with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hs_Cm, ha, hb⟩
        have hs_Em : s ∈ E_m := hCm_toFinset ▸ List.mem_toFinset.mpr hs_Cm
        have hs_bdry : s.image Fin.castSucc ∈ surf2BdryEdges (N + 1) D_cap := by
          rw [hD_bdry]
          exact Finset.mem_image_of_mem _ hs_Em
        exact ih.tail ⟨s.image Fin.castSucc, hs_bdry,
          Finset.mem_image_of_mem Fin.castSucc ha, Finset.mem_image_of_mem Fin.castSucc hb⟩
    
    have hWalk2 : IsBdryCycleWalk2 (N + 1) D_cap cyc_m_1 := by
      refine ⟨?_, hNodup_m.map hInj, fun v => (hBdryVertIff v).symm, ?_⟩
      · dsimp only [cyc_m_1]; rw [List.length_map]; exact hLen_m
      · intro k
        have hk : k.val < cyc_m.length := by
          dsimp only [cyc_m_1] at k
          simpa only [List.length_map] using k.isLt
        let k₀ : Fin cyc_m.length := ⟨k.val, hk⟩
        have hElem1 : cyc_m_1[k.val]'k.isLt = Fin.castSucc (cyc_m[k₀.val]'k₀.isLt) := by
          simp [cyc_m_1, k₀]
        have hElem2 :
            cyc_m_1[(k.val + 1) % cyc_m_1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              Fin.castSucc (cyc_m[(k₀.val + 1) % cyc_m.length]'
                (Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))) := by
          simp [cyc_m_1, k₀]
        rw [hElem1, hElem2, hD_bdry]
        have hPairImg :
            ({Fin.castSucc (cyc_m[k₀.val]'k₀.isLt),
              Fin.castSucc (cyc_m[(k₀.val + 1) % cyc_m.length]'
                (Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt)))} :
                Finset (Fin (N + 1))) =
            ({cyc_m[k₀.val]'k₀.isLt,
              cyc_m[(k₀.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))} :
                Finset (Fin N)).image Fin.castSucc := by
          simp only [Finset.image_insert, Finset.image_singleton]
        rw [hPairImg]
        exact Finset.mem_image_of_mem _ (hCycEdge_m k₀)
    
    have hVertLinks : ∀ v ∈ surf2Verts (N + 1) D_cap,
        let lkEdges := (D_cap.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv_D lkEdges lkVerts
      have hLkDegEq : ∀ u : Fin (N + 1), u ≠ v →
          (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (D_cap.filter (fun f => decide (({v, u} : Finset (Fin (N + 1))) ⊆ f))).length := by
        intro u huv
        dsimp only [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr (fun f _ => ?_)
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_singleton,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, huv⟩, h.1⟩⟩
      have hMemLkVerts : ∀ u : Fin (N + 1),
          u ∈ lkVerts ↔
            u ≠ v ∧ ({v, u} : Finset (Fin (N + 1))) ∈ surf2Edges (N + 1) D_cap := by
        intro u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs_lk, hu_s⟩
          rcases List.mem_map.mp hs_lk with ⟨f, hf_filt, rfl⟩
          rcases List.mem_filter.mp hf_filt with ⟨hf_D, hv_f⟩
          rcases Finset.mem_sdiff.mp hu_s with ⟨hu_f, huv_s⟩
          have huv : u ≠ v := Finset.notMem_singleton.mp huv_s
          refine ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm,
            f, hf_D, ?_⟩⟩
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨of_decide_eq_true hv_f, hu_f⟩
        · rintro ⟨huv, he_edge⟩
          rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_D, hvu_f⟩
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hvu_f
          refine ⟨f \ {v}, List.mem_map_of_mem
            (List.mem_filter.mpr ⟨hf_D, decide_eq_true hvu_f.1⟩), ?_⟩
          exact Finset.mem_sdiff.mpr ⟨hvu_f.2, Finset.notMem_singleton.mpr huv⟩
      have hDeg12 : ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases (hMemLkVerts u).mp hu with ⟨huv, he_edge⟩
        rw [hLkDegEq u huv]
        exact hD_mult {v, u} he_edge
      have hDeg1Iff : ∀ u : Fin (N + 1),
          u ∈ lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) ↔
            ({v, u} : Finset (Fin (N + 1))) ∈ surf2BdryEdges (N + 1) D_cap := by
        intro u
        simp only [Finset.mem_filter, surf2BdryEdges]
        constructor
        · rintro ⟨hu_lk, hdeg1⟩
          rcases (hMemLkVerts u).mp hu_lk with ⟨huv, he_edge⟩
          rw [hLkDegEq u huv] at hdeg1
          exact ⟨he_edge, hdeg1⟩
        · rintro ⟨he_edge, hlen1⟩
          have hcard2 : ({v, u} : Finset (Fin (N + 1))).card = 2 :=
            (Finset.mem_filter.mp he_edge).2.1
          have huv : u ≠ v := by
            rintro rfl
            simp at hcard2
          exact ⟨(hMemLkVerts u).mpr ⟨huv, he_edge⟩, (hLkDegEq u huv).trans hlen1⟩
      
      have hIntDeg : (¬ ∃ e ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro hNotBdry u hu_lk
        rcases hDeg12 u hu_lk with h1 | h2
        · exfalso
          have hbdry : ({v, u} : Finset (Fin (N + 1))) ∈ surf2BdryEdges (N + 1) D_cap :=
            (hDeg1Iff u).mp (Finset.mem_filter.mpr ⟨hu_lk, h1⟩)
          exact hNotBdry ⟨{v, u}, hbdry, Finset.mem_insert_self _ _⟩
        · exact h2
      
      have hBdryDeg : (∃ e ∈ surf2BdryEdges (N + 1) D_cap, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro hBdry
        refine ⟨?_, hDeg12⟩
        rcases List.mem_map.mp ((hBdryVertIff v).mp hBdry) with ⟨v₀, hv₀_m, rfl⟩
        have hv₀_fin : v₀ ∈ cyc_m.toFinset := List.mem_toFinset.mpr hv₀_m
        have hLen2 : (C_m.filter (fun s => decide (v₀ ∈ s))).length = 2 :=
          hCm_deg2 v₀ hv₀_fin
        have hNodupFilt : (C_m.filter (fun s => decide (v₀ ∈ s))).Nodup := hCm_nodup.filter _
        obtain ⟨s₁, s₂, hFilt2⟩ := List.length_eq_two.mp hLen2
        rw [hFilt2] at hNodupFilt
        have hs12_ne : s₁ ≠ s₂ :=
          fun hEq => (List.nodup_cons.mp hNodupFilt).1 (List.mem_singleton.mpr hEq)
        have hs1_mem : s₁ ∈ C_m.filter (fun s => decide (v₀ ∈ s)) := by
          rw [hFilt2]; exact List.mem_cons_self
        have hs2_mem : s₂ ∈ C_m.filter (fun s => decide (v₀ ∈ s)) := by
          rw [hFilt2]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
        rcases List.mem_filter.mp hs1_mem with ⟨hs1_Cm, hv₀_s1_b⟩
        rcases List.mem_filter.mp hs2_mem with ⟨hs2_Cm, hv₀_s2_b⟩
        have hv₀_s1 : v₀ ∈ s₁ := of_decide_eq_true hv₀_s1_b
        have hv₀_s2 : v₀ ∈ s₂ := of_decide_eq_true hv₀_s2_b
        obtain ⟨w₁, hw₁_er⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hv₀_s1, (hCm_cardSub s₁ hs1_Cm).1])
        obtain ⟨w₂, hw₂_er⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hv₀_s2, (hCm_cardSub s₂ hs2_Cm).1])
        have hw₁_ne : w₁ ≠ v₀ :=
          Finset.ne_of_mem_erase (hw₁_er ▸ Finset.mem_singleton_self w₁)
        have hw₂_ne : w₂ ≠ v₀ :=
          Finset.ne_of_mem_erase (hw₂_er ▸ Finset.mem_singleton_self w₂)
        have hs1_eq : s₁ = {v₀, w₁} := by
          calc s₁ = insert v₀ (s₁.erase v₀) := (Finset.insert_erase hv₀_s1).symm
            _ = {v₀, w₁} := by rw [hw₁_er]
        have hs2_eq : s₂ = {v₀, w₂} := by
          calc s₂ = insert v₀ (s₂.erase v₀) := (Finset.insert_erase hv₀_s2).symm
            _ = {v₀, w₂} := by rw [hw₂_er]
        have hw12_ne : w₁ ≠ w₂ := fun hEq => hs12_ne (by rw [hs1_eq, hs2_eq, hEq])
        have hSetEq :
            lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              ({Fin.castSucc w₁, Fin.castSucc w₂} : Finset (Fin (N + 1))) := by
          ext u
          rw [hDeg1Iff u, hD_bdry]
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨e, he_Em, hImgEq⟩
            have he_Cm : e ∈ C_m := List.mem_toFinset.mp (hCm_toFinset.symm ▸ he_Em)
            have hv₀_e : v₀ ∈ e :=
              hInj.mem_finset_image.mp (hImgEq ▸ Finset.mem_insert_self _ _)
            have he_filt : e ∈ C_m.filter (fun s => decide (v₀ ∈ s)) :=
              List.mem_filter.mpr ⟨he_Cm, decide_eq_true hv₀_e⟩
            rw [hFilt2] at he_filt
            have hu_ne : u ≠ Fin.castSucc v₀ := by
              rintro rfl
              have hc : (e.image Fin.castSucc).card = 2 := by
                rw [Finset.card_image_of_injective e hInj, (hCm_cardSub e he_Cm).1]
              rw [hImgEq] at hc
              simp at hc
            rcases List.mem_cons.mp he_filt with rfl | he_s2
            · left
              rw [hs1_eq, Finset.image_insert, Finset.image_singleton] at hImgEq
              have hErase := congrArg (fun t => t.erase (Fin.castSucc v₀)) hImgEq
              rw [Finset.erase_insert (Finset.notMem_singleton.mpr (hInj.ne hw₁_ne).symm),
                Finset.erase_insert (Finset.notMem_singleton.mpr hu_ne.symm)] at hErase
              exact (Finset.mem_singleton.mp
                (hErase ▸ Finset.mem_singleton_self (Fin.castSucc w₁))).symm
            · right
              have he2 : e = s₂ := List.mem_singleton.mp he_s2
              rw [he2, hs2_eq, Finset.image_insert, Finset.image_singleton] at hImgEq
              have hErase := congrArg (fun t => t.erase (Fin.castSucc v₀)) hImgEq
              rw [Finset.erase_insert (Finset.notMem_singleton.mpr (hInj.ne hw₂_ne).symm),
                Finset.erase_insert (Finset.notMem_singleton.mpr hu_ne.symm)] at hErase
              exact (Finset.mem_singleton.mp
                (hErase ▸ Finset.mem_singleton_self (Fin.castSucc w₂))).symm
          · rintro (rfl | rfl)
            · refine ⟨s₁, hCm_toFinset ▸ List.mem_toFinset.mpr hs1_Cm, ?_⟩
              rw [hs1_eq, Finset.image_insert, Finset.image_singleton]
            · refine ⟨s₂, hCm_toFinset ▸ List.mem_toFinset.mpr hs2_Cm, ?_⟩
              rw [hs2_eq, Finset.image_insert, Finset.image_singleton]
        rw [hSetEq]
        exact Finset.card_pair (hInj.ne hw12_ne)
      
      have hLkConn : IsSimpleGraphConn lkVerts lkEdges := by
        rw [hD_verts] at hv_D
        rcases Finset.mem_insert.mp hv_D with rfl | hv_C'
        · 
          have hOrigNil : tris_orig.filter (fun f => decide (Fin.last N ∈ f)) = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro f hf
            rcases List.mem_filter.mp hf with ⟨hf_orig, hp_f⟩
            rcases List.mem_map.mp hf_orig with ⟨f₀, _, rfl⟩
            exact hLastNotMem f₀ (of_decide_eq_true hp_f)
          have hConeAll : cone_p.filter (fun f => decide (Fin.last N ∈ f)) = cone_p := by
            rw [List.filter_eq_self]
            intro f hf
            rcases List.mem_map.mp hf with ⟨s, _, rfl⟩
            exact decide_eq_true (Finset.mem_insert_self _ _)
          have hLkEdgesApex : lkEdges = C_p.map (fun s => s.image Fin.castSucc) := by
            dsimp only [lkEdges, D_cap]
            rw [List.filter_append, hOrigNil, hConeAll, List.nil_append]
            dsimp only [cone_p]
            rw [List.map_map]
            refine List.map_congr_left (fun s _ => ?_)
            simp only [Function.comp_apply, Finset.sdiff_singleton_eq_erase,
              Finset.erase_insert (hLastNotMem s)]
          have hLkVertsApex : lkVerts = V_p.image Fin.castSucc := by
            ext u
            simp only [lkVerts, hLkEdgesApex, Finset.mem_filter, Finset.mem_univ, true_and]
            refine Fin.lastCases ?_ ?_ u
            · constructor
              · rintro ⟨s', hs', hp_s'⟩
                rcases List.mem_map.mp hs' with ⟨s, _, rfl⟩
                exact False.elim (hLastNotMem s hp_s')
              · intro hp_Vp
                exact False.elim (hLastNotMem V_p hp_Vp)
            · intro w
              rw [hInj.mem_finset_image]
              simp only [List.mem_map]
              constructor
              · rintro ⟨_, ⟨s, hs_Cp, rfl⟩, hw_s⟩
                exact (hCp_cardSub s hs_Cp).2 (hInj.mem_finset_image.mp hw_s)
              · intro hw_Vp
                obtain ⟨s, hs_Cp, hw_s⟩ := hVp_mem_Cp w hw_Vp
                exact ⟨s.image Fin.castSucc, ⟨s, hs_Cp, rfl⟩,
                  Finset.mem_image_of_mem Fin.castSucc hw_s⟩
          rw [hLkVertsApex]
          exact hPushConn V_p C_p lkEdges
            (fun s hs => hLkEdgesApex ▸ List.mem_map_of_mem hs) hCp_conn
        · 
          rcases Finset.mem_image.mp hv_C' with ⟨v₀, hv₀_C', rfl⟩
          let lkEdges₀ := (trisC'.filter (fun f₀ => decide (v₀ ∈ f₀))).map (fun f₀ => f₀ \ {v₀})
          let lkVerts₀ : Finset (Fin N) := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)
          have hLk₀ : IsSimpleGraphConn lkVerts₀ lkEdges₀ := hVertLk_tris v₀ hv₀_C'
          let lkEdges_cone :=
            (cone_p.filter (fun f => decide (Fin.castSucc v₀ ∈ f))).map
              (fun f => f \ {Fin.castSucc v₀})
          have hOrigLk :
              (tris_orig.filter (fun f => decide (Fin.castSucc v₀ ∈ f))).map
                  (fun f => f \ {Fin.castSucc v₀}) =
                lkEdges₀.map (fun s₀ => s₀.image Fin.castSucc) := by
            dsimp only [tris_orig, lkEdges₀]
            rw [List.filter_map, List.map_map, List.map_map]
            have hFilt :
                trisC'.filter ((fun f => decide (Fin.castSucc v₀ ∈ f)) ∘
                    (fun f₀ => f₀.image Fin.castSucc)) =
                  trisC'.filter (fun f₀ => decide (v₀ ∈ f₀)) := by
              refine List.filter_congr (fun f₀ _ => ?_)
              rw [Bool.eq_iff_iff]
              simp only [Function.comp_apply, decide_eq_true_eq, hInj.mem_finset_image]
            rw [hFilt]
            refine List.map_congr_left (fun f₀ _ => ?_)
            simp only [Function.comp_apply, ← Finset.image_singleton,
              ← Finset.image_sdiff f₀ {v₀} hInj]
          have hLkEdgesDecomp :
              lkEdges = lkEdges₀.map (fun s₀ => s₀.image Fin.castSucc) ++ lkEdges_cone := by
            dsimp only [lkEdges, D_cap]
            rw [List.filter_append, List.map_append, hOrigLk]
          by_cases hvp : v₀ ∈ V_p
          · 
            have hConeVertsSub : ∀ c ∈ lkEdges_cone, ∀ u ∈ c,
                u = Fin.last N ∨ u ∈ lkVerts₀.image Fin.castSucc := by
              intro c hc u hu
              rcases List.mem_map.mp hc with ⟨f, hf_filt, rfl⟩
              rcases List.mem_filter.mp hf_filt with ⟨hf_cone, hv₀_f⟩
              rcases List.mem_map.mp hf_cone with ⟨s, hs_Cp, rfl⟩
              have hv₀_s : v₀ ∈ s := hInj.mem_finset_image.mp
                ((Finset.mem_insert.mp (of_decide_eq_true hv₀_f)).resolve_left
                  (Fin.castSucc_ne_last v₀))
              rcases Finset.mem_sdiff.mp hu with ⟨hu_ins, hu_ne⟩
              rcases Finset.mem_insert.mp hu_ins with rfl | hu_img
              · exact Or.inl rfl
              · right
                rcases Finset.mem_image.mp hu_img with ⟨w, hw_s, rfl⟩
                have hw_ne : w ≠ v₀ := fun hEq =>
                  Finset.notMem_singleton.mp hu_ne (congrArg Fin.castSucc hEq)
                obtain ⟨f_s, hf_s, hs_sub⟩ := hCp_in_tris s hs_Cp
                have hw_lk₀ : w ∈ lkVerts₀ := by
                  simp only [lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨f_s \ {v₀},
                    List.mem_map_of_mem
                      (List.mem_filter.mpr ⟨hf_s, decide_eq_true (hs_sub hv₀_s)⟩),
                    Finset.mem_sdiff.mpr ⟨hs_sub hw_s, Finset.notMem_singleton.mpr hw_ne⟩⟩
                exact Finset.mem_image_of_mem Fin.castSucc hw_lk₀
            obtain ⟨s₀, hs₀_Cp, hv₀_s₀⟩ := hVp_mem_Cp v₀ hvp
            obtain ⟨w₀, hw₀_er⟩ := Finset.card_eq_one.mp (by
              rw [Finset.card_erase_of_mem hv₀_s₀, (hCp_cardSub s₀ hs₀_Cp).1])
            have hw₀_s₀ : w₀ ∈ s₀ :=
              Finset.mem_of_mem_erase (hw₀_er ▸ Finset.mem_singleton_self w₀)
            have hw₀_ne : w₀ ≠ v₀ :=
              Finset.ne_of_mem_erase (hw₀_er ▸ Finset.mem_singleton_self w₀)
            let c₀ : Finset (Fin (N + 1)) :=
              (insert (Fin.last N) (s₀.image Fin.castSucc)) \ {Fin.castSucc v₀}
            have hc₀_cone : c₀ ∈ lkEdges_cone := by
              refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_map_of_mem hs₀_Cp, ?_⟩)
              exact decide_eq_true
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.castSucc hv₀_s₀))
            have hc₀_lk : c₀ ∈ lkEdges :=
              hLkEdgesDecomp ▸ List.mem_append_right _ hc₀_cone
            have hp_c₀ : Fin.last N ∈ c₀ :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
                Finset.notMem_singleton.mpr (Fin.castSucc_ne_last v₀).symm⟩
            have hw₀_c₀ : Fin.castSucc w₀ ∈ c₀ :=
              Finset.mem_sdiff.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.castSucc hw₀_s₀),
                  Finset.notMem_singleton.mpr (hInj.ne hw₀_ne)⟩
            have hw₀_img : Fin.castSucc w₀ ∈ lkVerts₀.image Fin.castSucc :=
              (hConeVertsSub c₀ hc₀_cone (Fin.castSucc w₀) hw₀_c₀).resolve_left
                (Fin.castSucc_ne_last w₀)
            have hLkVertsEq : lkVerts = insert (Fin.last N) (lkVerts₀.image Fin.castSucc) := by
              ext u
              simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨c, hc_lk, hu_c⟩
                rw [hLkEdgesDecomp] at hc_lk
                rcases List.mem_append.mp hc_lk with hc_orig | hc_cone
                · right
                  rcases List.mem_map.mp hc_orig with ⟨s₀', hs₀'_lk, rfl⟩
                  rcases Finset.mem_image.mp hu_c with ⟨w, hw_s₀', rfl⟩
                  refine Finset.mem_image_of_mem Fin.castSucc ?_
                  simp only [lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨s₀', hs₀'_lk, hw_s₀'⟩
                · exact hConeVertsSub c hc_cone u hu_c
              · rintro (rfl | hu_img)
                · exact ⟨c₀, hc₀_lk, hp_c₀⟩
                · rcases Finset.mem_image.mp hu_img with ⟨w, hw_lk₀, rfl⟩
                  rcases (Finset.mem_filter.mp hw_lk₀).2 with ⟨s₀', hs₀'_lk, hw_s₀'⟩
                  exact ⟨s₀'.image Fin.castSucc,
                    hLkEdgesDecomp ▸ List.mem_append_left _ (List.mem_map_of_mem hs₀'_lk),
                    Finset.mem_image_of_mem Fin.castSucc hw_s₀'⟩
            rw [hLkVertsEq]
            have hBaseLk := hPushConn lkVerts₀ lkEdges₀ lkEdges
              (fun s₀' hs₀' =>
                hLkEdgesDecomp ▸ List.mem_append_left _ (List.mem_map_of_mem hs₀')) hLk₀
            exact hApexBridge (lkVerts₀.image Fin.castSucc) lkEdges hBaseLk
              ⟨Fin.castSucc w₀, hw₀_img, c₀, hc₀_lk, hp_c₀, hw₀_c₀⟩
          · 
            have hConeNil : lkEdges_cone = [] := by
              dsimp only [lkEdges_cone]
              rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
              intro f hf
              rcases List.mem_filter.mp hf with ⟨hf_cone, hv₀_f⟩
              rcases List.mem_map.mp hf_cone with ⟨s, hs_Cp, rfl⟩
              have hv₀_s : v₀ ∈ s := hInj.mem_finset_image.mp
                ((Finset.mem_insert.mp (of_decide_eq_true hv₀_f)).resolve_left
                  (Fin.castSucc_ne_last v₀))
              exact hvp ((hCp_cardSub s hs_Cp).2 hv₀_s)
            have hLkEdgesEq : lkEdges = lkEdges₀.map (fun s₀ => s₀.image Fin.castSucc) := by
              rw [hLkEdgesDecomp, hConeNil, List.append_nil]
            have hLkVertsEq : lkVerts = lkVerts₀.image Fin.castSucc := by
              ext u
              simp only [lkVerts, hLkEdgesEq, Finset.mem_filter, Finset.mem_univ, true_and]
              refine Fin.lastCases ?_ ?_ u
              · constructor
                · rintro ⟨s', hs', hp_s'⟩
                  rcases List.mem_map.mp hs' with ⟨s₀, _, rfl⟩
                  exact False.elim (hLastNotMem s₀ hp_s')
                · intro hp_lk₀
                  exact False.elim (hLastNotMem lkVerts₀ hp_lk₀)
              · intro w
                rw [hInj.mem_finset_image]
                simp only [List.mem_map, lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨_, ⟨s₀, hs₀, rfl⟩, hw_s₀⟩
                  exact ⟨s₀, hs₀, hInj.mem_finset_image.mp hw_s₀⟩
                · rintro ⟨s₀, hs₀, hw_s₀⟩
                  exact ⟨s₀.image Fin.castSucc, ⟨s₀, hs₀, rfl⟩,
                    Finset.mem_image_of_mem Fin.castSucc hw_s₀⟩
            rw [hLkVertsEq]
            exact hPushConn lkVerts₀ lkEdges₀ lkEdges
              (fun s₀ hs₀ => hLkEdgesEq ▸ List.mem_map_of_mem hs₀) hLk₀
      exact ⟨hLkConn, hBdryDeg, hIntDeg⟩
    exact ⟨hVertLinks, hSkelConn, hBdryConn, hWalk2⟩

  rcases hLinksConnWalk with ⟨hD_lk, hD_conn, hD_bdry_conn, hWalk2⟩

  
  have hRetract :
      a_plus ∈ surf2Carrier (N + 1) D_cap ∧
      a_plus ∉ surf2BdryCarrier (N + 1) D_cap ∧
      Continuous lift_C ∧
      ContinuousOn r_cone (surf2Carrier (N + 1) D_cap \ {a_plus}) ∧
      (∀ w ∈ surf2Carrier N trisC',
        lift_C w ∈ surf2Carrier (N + 1) D_cap \ {a_plus} ∧ r_cone (lift_C w) = w) ∧
      Set.MapsTo r_cone (surf2Carrier (N + 1) D_cap \ {a_plus}) (surf2Carrier N trisC') ∧
      Set.MapsTo r_cone (surf2BdryCarrier (N + 1) D_cap)
        {w : Fin N → ℝ | ∃ e ∈ E_m, w ∈ simplexCarrier N e} := by
    have ha_in : a_plus ∈ surf2Carrier (N + 1) D_cap := by
      obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil C_p hCp_ne
      refine ⟨insert (Fin.last N) (s₀.image Fin.castSucc),
        List.mem_append_right _ (List.mem_map_of_mem hs₀), ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = Fin.last N
        · subst hj; simp [a_plus]
        · simp [a_plus, Pi.single_eq_of_ne hj]
      · rw [Finset.sum_eq_single (Fin.last N)
          (fun j _ hj => by simp [a_plus, Pi.single_eq_of_ne hj])
          (fun h => absurd (Finset.mem_univ (Fin.last N)) h)]
        simp [a_plus]
      · intro j hj
        have hne : j ≠ Fin.last N := by
          rintro rfl
          exact hj (Finset.mem_insert_self _ _)
        simp [a_plus, Pi.single_eq_of_ne hne]
    have ha_not_bdry : a_plus ∉ surf2BdryCarrier (N + 1) D_cap := by
      rintro ⟨e', he'_bdry, _, _, ha_supp⟩
      rw [hD_bdry] at he'_bdry
      rcases Finset.mem_image.mp he'_bdry with ⟨e, _, rfl⟩
      have h0 : a_plus (Fin.last N) = 0 := ha_supp (Fin.last N) (hLastNotMem e)
      have h1 : a_plus (Fin.last N) = 1 := by simp [a_plus]
      linarith
    have hCont_lift : Continuous lift_C := by
      refine continuous_pi (fun j => ?_)
      refine Fin.lastCases ?_ ?_ j
      · simp only [lift_C, Fin.lastCases_last]; exact continuous_const
      · intro i; simp only [lift_C, Fin.lastCases_castSucc]; exact continuous_apply i
    have hDenomPos : ∀ z ∈ surf2Carrier (N + 1) D_cap \ {a_plus},
        0 < 1 - z (Fin.last N) ∧ (∑ i : Fin N, z (Fin.castSucc i)) = 1 - z (Fin.last N) := by
      rintro z ⟨⟨f, _, hz_nonneg, hz_sum, _⟩, hz_ne⟩
      have hSumSplit : (∑ i : Fin N, z (Fin.castSucc i)) + z (Fin.last N) = 1 := by
        have h := Fin.sum_univ_castSucc z
        linarith
      have hSumEq : (∑ i : Fin N, z (Fin.castSucc i)) = 1 - z (Fin.last N) := by linarith
      have hNonnegSum : 0 ≤ ∑ i : Fin N, z (Fin.castSucc i) :=
        Finset.sum_nonneg (fun i _ => hz_nonneg (Fin.castSucc i))
      have hDenomNe : 1 - z (Fin.last N) ≠ 0 := by
        intro hZero
        have hzp1 : z (Fin.last N) = 1 := by linarith
        have hSum0 : ∑ i : Fin N, z (Fin.castSucc i) = 0 := by linarith
        have hAll0 : ∀ i : Fin N, z (Fin.castSucc i) = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hz_nonneg (Fin.castSucc j))).mp hSum0 i
            (Finset.mem_univ i)
        apply hz_ne
        rw [Set.mem_singleton_iff]
        funext j
        refine Fin.lastCases ?_ ?_ j
        · dsimp only [a_plus]
          rw [hzp1, Pi.single_eq_same]
        · intro i
          dsimp only [a_plus]
          rw [hAll0 i, Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
      exact ⟨lt_of_le_of_ne (by linarith) hDenomNe.symm, hSumEq⟩
    have hCont_r : ContinuousOn r_cone (surf2Carrier (N + 1) D_cap \ {a_plus}) := by
      rw [continuousOn_pi]
      intro i
      exact ContinuousOn.div
        (continuous_apply (Fin.castSucc i)).continuousOn
        (continuousOn_const.sub (continuous_apply (Fin.last N)).continuousOn)
        (fun z hz => ne_of_gt (hDenomPos z hz).1)
    have hSec : ∀ w ∈ surf2Carrier N trisC',
        lift_C w ∈ surf2Carrier (N + 1) D_cap \ {a_plus} ∧ r_cone (lift_C w) = w := by
      rintro w ⟨f₀, hf₀, hw_nonneg, hw_sum, hw_supp⟩
      refine ⟨⟨⟨f₀.image Fin.castSucc, List.mem_append_left _ (List.mem_map_of_mem hf₀),
        ?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [lift_C]
        · intro i; simp only [lift_C, Fin.lastCases_castSucc]; exact hw_nonneg i
      · rw [Fin.sum_univ_castSucc]
        simp only [lift_C, Fin.lastCases_castSucc, Fin.lastCases_last, add_zero]
        exact hw_sum
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · intro _; simp [lift_C]
        · intro i hj
          simp only [lift_C, Fin.lastCases_castSucc]
          exact hw_supp i (fun hi => hj (Finset.mem_image_of_mem Fin.castSucc hi))
      · intro hEq
        have h1 := congrFun (Set.mem_singleton_iff.mp hEq) (Fin.last N)
        simp only [lift_C, a_plus, Fin.lastCases_last, Pi.single_eq_same] at h1
        norm_num at h1
      · funext i
        simp only [r_cone, lift_C, Fin.lastCases_castSucc, Fin.lastCases_last,
          sub_zero, div_one]
    have hMaps_r :
        Set.MapsTo r_cone (surf2Carrier (N + 1) D_cap \ {a_plus}) (surf2Carrier N trisC') := by
      intro z hz
      obtain ⟨hDenom, hSumCast⟩ := hDenomPos z hz
      rcases hz.1 with ⟨f, hf_D, hz_nonneg, _, hz_supp⟩
      have hrc_nonneg : ∀ i : Fin N, 0 ≤ r_cone z i :=
        fun i => div_nonneg (hz_nonneg (Fin.castSucc i)) (le_of_lt hDenom)
      have hrc_sum : ∑ i : Fin N, r_cone z i = 1 := by
        dsimp only [r_cone]
        rw [← Finset.sum_div, hSumCast, div_self (ne_of_gt hDenom)]
      rcases List.mem_append.mp hf_D with hf_orig | hf_cone
      · rcases List.mem_map.mp hf_orig with ⟨f₀, hf₀, rfl⟩
        refine ⟨f₀, hf₀, hrc_nonneg, hrc_sum, ?_⟩
        intro i hi
        dsimp only [r_cone]
        rw [hz_supp (Fin.castSucc i) (fun hi' => hi (hInj.mem_finset_image.mp hi')), zero_div]
      · rcases List.mem_map.mp hf_cone with ⟨s, hs_Cp, rfl⟩
        obtain ⟨f_s, hf_s, hs_sub⟩ := hCp_in_tris s hs_Cp
        refine ⟨f_s, hf_s, hrc_nonneg, hrc_sum, ?_⟩
        intro i hi
        have hi_not_ins : Fin.castSucc i ∉ insert (Fin.last N) (s.image Fin.castSucc) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with h_last | h_img
          · exact Fin.castSucc_ne_last i h_last
          · exact hi (hs_sub (hInj.mem_finset_image.mp h_img))
        dsimp only [r_cone]
        rw [hz_supp (Fin.castSucc i) hi_not_ins, zero_div]
    have hMaps_r_bdry :
        Set.MapsTo r_cone (surf2BdryCarrier (N + 1) D_cap)
          {w : Fin N → ℝ | ∃ e ∈ E_m, w ∈ simplexCarrier N e} := by
      rintro z ⟨e', he'_bdry, hz_nonneg, hz_sum, hz_supp⟩
      rw [hD_bdry] at he'_bdry
      rcases Finset.mem_image.mp he'_bdry with ⟨e, he_Em, rfl⟩
      have hzp0 : z (Fin.last N) = 0 := hz_supp (Fin.last N) (hLastNotMem e)
      have hrc_eq : ∀ i : Fin N, r_cone z i = z (Fin.castSucc i) := by
        intro i
        simp only [r_cone, hzp0, sub_zero, div_one]
      refine ⟨e, he_Em, ?_, ?_, ?_⟩
      · intro i; rw [hrc_eq i]; exact hz_nonneg (Fin.castSucc i)
      · simp_rw [hrc_eq]
        have h := Fin.sum_univ_castSucc z
        linarith
      · intro i hi
        rw [hrc_eq i]
        exact hz_supp (Fin.castSucc i) (fun hi' => hi (hInj.mem_finset_image.mp hi'))
    exact ⟨ha_in, ha_not_bdry, hCont_lift, hCont_r, hSec, hMaps_r, hMaps_r_bdry⟩

  rcases hRetract with
    ⟨ha_in, ha_not_bdry, hCont_lift, hCont_r, hSec, hMaps_r, hMaps_r_bdry⟩
  refine ⟨N + 1, D_cap, cyc_m_1, a_plus, lift_C, r_cone,
    ⟨hD_ne, hD_nodup, hD_card3, hD_mult, hD_lk, hD_conn, hD_bdry_ne, hD_bdry_conn, hD_euler1⟩,
    hWalk2, ha_in, ha_not_bdry, hCont_lift, hCont_r, hSec, hMaps_r, hMaps_r_bdry⟩


theorem cut2sh_punctured_comb_disk2_bdry_loop_homotopy : CombDisk2SquareParamProp →
    ∀ (M : ℕ) (D_tris : List (Finset (Fin M))) (cyc : List (Fin M))
      (a_plus : Fin M → ℝ) (γ_lift : ℝ → (Fin M → ℝ)),
      IsCombDisk2 M D_tris →
      IsBdryCycleWalk2 M D_tris cyc →
      a_plus ∈ surf2Carrier M D_tris →
      a_plus ∉ surf2BdryCarrier M D_tris →
      ContinuousOn γ_lift (Set.Icc (0 : ℝ) 1) →
      γ_lift 0 = γ_lift 1 →
      Set.MapsTo γ_lift (Set.Icc (0 : ℝ) 1) (surf2Carrier M D_tris \ {a_plus}) →
      ∃ H_D : ℝ × ℝ → (Fin M → ℝ),
        ContinuousOn H_D (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          H_D (s, t) ∈ surf2Carrier M D_tris \ {a_plus}) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, H_D (s, 0) = H_D (s, 1)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H_D (0, t) = γ_lift t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H_D (1, t) ∈ surf2BdryCarrier M D_tris) :=
by
  classical
  intro hDiskParam M D_tris cyc a_plus γ_lift
    hDisk hWalk ha_in ha_not_bdry hCont_γ hClosed_γ hMaps_γ
  obtain ⟨_, Φ, _, _, hCont_Φ, hInj_Φ, hImg_Φ, _, hBdry_Φ, _⟩ :=
    hDiskParam M D_tris cyc hDisk hWalk
  have hSq_eq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp [closedSquare2, abs_le]
    tauto
  have hComp_sq : IsCompact (closedSquare2 1) := by
    rw [hSq_eq]
    exact isCompact_Icc.prod isCompact_Icc
  have : CompactSpace ↥(closedSquare2 1) := isCompact_iff_compactSpace.mp hComp_sq
  let e_sq : ↥(closedSquare2 1) ≃ ↥(surf2Carrier M D_tris) :=
    Equiv.ofBijective
      (fun q => ⟨Φ q.1, hImg_Φ ▸ Set.mem_image_of_mem Φ q.2⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hInj_Φ q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨z, hz⟩ => by
         rw [← hImg_Φ] at hz
         rcases hz with ⟨q, hq, rfl⟩
         exact ⟨⟨q, hq⟩, rfl⟩⟩
  have hCont_esq_symm : Continuous ⇑e_sq.symm :=
    (((continuousOn_iff_continuous_domRestrict.mp hCont_Φ).subtype_mk _) :
      Continuous ⇑e_sq).continuous_symm_of_equiv_compact_to_t2
  let Φ_inv : (Fin M → ℝ) → ℝ × ℝ := fun z =>
    if hz : z ∈ surf2Carrier M D_tris then (e_sq.symm ⟨z, hz⟩).1 else (0, 0)
  have hCont_Φinv : ContinuousOn Φ_inv (surf2Carrier M D_tris) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : (surf2Carrier M D_tris).domRestrict Φ_inv =
        fun z : ↥(surf2Carrier M D_tris) => (e_sq.symm z).1 := by
      funext ⟨z, hz⟩
      dsimp only [Set.domRestrict, Φ_inv]
      simp only [hz, ↓reduceDIte]
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_esq_symm
  have hMaps_Φinv : Set.MapsTo Φ_inv (surf2Carrier M D_tris) (closedSquare2 1) := by
    intro z hz
    dsimp only [Φ_inv]
    simp only [hz, ↓reduceDIte]
    exact (e_sq.symm ⟨z, hz⟩).2
  have hRight_Φinv : ∀ z ∈ surf2Carrier M D_tris, Φ (Φ_inv z) = z := by
    intro z hz
    dsimp only [Φ_inv]
    simp only [hz, ↓reduceDIte]
    exact Subtype.ext_iff.mp (e_sq.apply_symm_apply ⟨z, hz⟩)
  let p_star : ℝ × ℝ := Φ_inv a_plus
  have hp_star_sq : p_star ∈ closedSquare2 1 := hMaps_Φinv ha_in
  have hΦ_pstar : Φ p_star = a_plus := hRight_Φinv a_plus ha_in
  have hp_max_ne : max (|p_star.1|) (|p_star.2|) ≠ 1 := by
    intro hEq
    have hBdry : Φ p_star ∈ surf2BdryCarrier M D_tris := (hBdry_Φ p_star hp_star_sq).mpr hEq
    rw [hΦ_pstar] at hBdry
    exact ha_not_bdry hBdry
  have hp_max_lt : max (|p_star.1|) (|p_star.2|) < 1 :=
    lt_of_le_of_ne (max_le hp_star_sq.1 hp_star_sq.2) hp_max_ne
  have hp1_abs : |p_star.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hp_max_lt
  have hp2_abs : |p_star.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hp_max_lt
  rcases abs_lt.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
  rcases abs_lt.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
  have hd_E : 0 < 1 - p_star.1 := by linarith
  have hd_W : 0 < 1 + p_star.1 := by linarith
  have hd_N : 0 < 1 - p_star.2 := by linarith
  have hd_S : 0 < 1 + p_star.2 := by linarith
  let g : ℝ × ℝ → ℝ := fun v =>
    max (max (v.1 / (1 - p_star.1)) ((-v.1) / (1 + p_star.1)))
        (max (v.2 / (1 - p_star.2)) ((-v.2) / (1 + p_star.2)))
  let r_sq : ℝ × ℝ → ℝ × ℝ := fun q =>
    p_star + (g (q - p_star))⁻¹ • (q - p_star)
  let H_sq : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun s q =>
    (1 - s) • q + s • r_sq q
  have hCont_g : Continuous g :=
    ((continuous_fst.div_const (1 - p_star.1)).max
      (continuous_fst.neg.div_const (1 + p_star.1))).max
    ((continuous_snd.div_const (1 - p_star.2)).max
      (continuous_snd.neg.div_const (1 + p_star.2)))
  have hPos_g : ∀ q : ℝ × ℝ, q ≠ p_star → 0 < g (q - p_star) := by
    intro q hq_ne
    have hne : q.1 ≠ p_star.1 ∨ q.2 ≠ p_star.2 := by
      by_cases h1 : q.1 = p_star.1
      · exact Or.inr (fun h2 => hq_ne (Prod.ext h1 h2))
      · exact Or.inl h1
    rcases hne with h1 | h2
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hpos : 0 < (-(q.1 - p_star.1)) / (1 + p_star.1) :=
          div_pos (by linarith) hd_W
        exact lt_of_lt_of_le hpos (le_trans (le_max_right _ _) (le_max_left _ _))
      · have hpos : 0 < (q.1 - p_star.1) / (1 - p_star.1) :=
          div_pos (by linarith) hd_E
        exact lt_of_lt_of_le hpos (le_trans (le_max_left _ _) (le_max_left _ _))
    · rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have hpos : 0 < (-(q.2 - p_star.2)) / (1 + p_star.2) :=
          div_pos (by linarith) hd_S
        exact lt_of_lt_of_le hpos (le_trans (le_max_right _ _) (le_max_right _ _))
      · have hpos : 0 < (q.2 - p_star.2) / (1 - p_star.2) :=
          div_pos (by linarith) hd_N
        exact lt_of_lt_of_le hpos (le_trans (le_max_left _ _) (le_max_right _ _))
  have hLe1_g : ∀ q ∈ closedSquare2 1, g (q - p_star) ≤ 1 := by
    intro q hq
    rcases abs_le.mp hq.1 with ⟨hq1_lo, hq1_hi⟩
    rcases abs_le.mp hq.2 with ⟨hq2_lo, hq2_hi⟩
    dsimp only [g, Prod.fst_sub, Prod.snd_sub]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact (div_le_one hd_E).mpr (by linarith)
    · exact (div_le_one hd_W).mpr (by linarith)
    · exact (div_le_one hd_N).mpr (by linarith)
    · exact (div_le_one hd_S).mpr (by linarith)
  have hPerim_rsq : ∀ q : ℝ × ℝ, q ≠ p_star →
      r_sq q ∈ closedSquare2 1 ∧ max (|(r_sq q).1|) (|(r_sq q).2|) = 1 := by
    intro q hq_ne
    set τ : ℝ := g (q - p_star)
    have hτ_pos : 0 < τ := hPos_g q hq_ne
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
    have hτ_inv_nn : 0 ≤ τ⁻¹ := inv_nonneg.mpr (le_of_lt hτ_pos)
    have hr1_eq : (r_sq q).1 = p_star.1 + τ⁻¹ * (q.1 - p_star.1) := rfl
    have hr2_eq : (r_sq q).2 = p_star.2 + τ⁻¹ * (q.2 - p_star.2) := rfl
    have hE_le : (q.1 - p_star.1) / (1 - p_star.1) ≤ τ :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hW_le : (-(q.1 - p_star.1)) / (1 + p_star.1) ≤ τ :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hN_le : (q.2 - p_star.2) / (1 - p_star.2) ≤ τ :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hS_le : (-(q.2 - p_star.2)) / (1 + p_star.2) ≤ τ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hr1_hi : (r_sq q).1 ≤ 1 := by
      have h1 : q.1 - p_star.1 ≤ τ * (1 - p_star.1) := (div_le_iff₀ hd_E).mp hE_le
      have h2 : τ⁻¹ * (q.1 - p_star.1) ≤ τ⁻¹ * (τ * (1 - p_star.1)) :=
        mul_le_mul_of_nonneg_left h1 hτ_inv_nn
      have h3 : τ⁻¹ * (τ * (1 - p_star.1)) = 1 - p_star.1 := by
        rw [← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]
      rw [hr1_eq]
      linarith
    have hr1_lo : -1 ≤ (r_sq q).1 := by
      have h1 : -(q.1 - p_star.1) ≤ τ * (1 + p_star.1) := (div_le_iff₀ hd_W).mp hW_le
      have h2 : τ⁻¹ * (-(q.1 - p_star.1)) ≤ τ⁻¹ * (τ * (1 + p_star.1)) :=
        mul_le_mul_of_nonneg_left h1 hτ_inv_nn
      have h3 : τ⁻¹ * (τ * (1 + p_star.1)) = 1 + p_star.1 := by
        rw [← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]
      rw [hr1_eq]
      linarith
    have hr2_hi : (r_sq q).2 ≤ 1 := by
      have h1 : q.2 - p_star.2 ≤ τ * (1 - p_star.2) := (div_le_iff₀ hd_N).mp hN_le
      have h2 : τ⁻¹ * (q.2 - p_star.2) ≤ τ⁻¹ * (τ * (1 - p_star.2)) :=
        mul_le_mul_of_nonneg_left h1 hτ_inv_nn
      have h3 : τ⁻¹ * (τ * (1 - p_star.2)) = 1 - p_star.2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]
      rw [hr2_eq]
      linarith
    have hr2_lo : -1 ≤ (r_sq q).2 := by
      have h1 : -(q.2 - p_star.2) ≤ τ * (1 + p_star.2) := (div_le_iff₀ hd_S).mp hS_le
      have h2 : τ⁻¹ * (-(q.2 - p_star.2)) ≤ τ⁻¹ * (τ * (1 + p_star.2)) :=
        mul_le_mul_of_nonneg_left h1 hτ_inv_nn
      have h3 : τ⁻¹ * (τ * (1 + p_star.2)) = 1 + p_star.2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]
      rw [hr2_eq]
      linarith
    have hr_sq_mem : r_sq q ∈ closedSquare2 1 :=
      ⟨abs_le.mpr ⟨hr1_lo, hr1_hi⟩, abs_le.mpr ⟨hr2_lo, hr2_hi⟩⟩
    refine ⟨hr_sq_mem, le_antisymm (max_le hr_sq_mem.1 hr_sq_mem.2) ?_⟩
    have hτ_def : τ = max (max ((q.1 - p_star.1) / (1 - p_star.1)) ((-(q.1 - p_star.1)) / (1 + p_star.1)))
                          (max ((q.2 - p_star.2) / (1 - p_star.2)) ((-(q.2 - p_star.2)) / (1 + p_star.2))) := rfl
    rcases max_choice
      (max ((q.1 - p_star.1) / (1 - p_star.1)) ((-(q.1 - p_star.1)) / (1 + p_star.1)))
      (max ((q.2 - p_star.2) / (1 - p_star.2)) ((-(q.2 - p_star.2)) / (1 + p_star.2))) with h12 | h34
    · rcases max_choice ((q.1 - p_star.1) / (1 - p_star.1)) ((-(q.1 - p_star.1)) / (1 + p_star.1)) with h1 | h2
      · have hτ_eq : τ = (q.1 - p_star.1) / (1 - p_star.1) := by rw [hτ_def, h12, h1]
        have hq1_eq : q.1 - p_star.1 = τ * (1 - p_star.1) := by
          rw [hτ_eq, div_mul_cancel₀ _ (ne_of_gt hd_E)]
        have hr1_val : (r_sq q).1 = 1 := by
          rw [hr1_eq, hq1_eq, ← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]; ring
        have habs : |(r_sq q).1| = 1 := by rw [hr1_val]; norm_num
        linarith [le_max_left (|(r_sq q).1|) (|(r_sq q).2|)]
      · have hτ_eq : τ = (-(q.1 - p_star.1)) / (1 + p_star.1) := by rw [hτ_def, h12, h2]
        have hq1_eq : q.1 - p_star.1 = -(τ * (1 + p_star.1)) := by
          have : -(q.1 - p_star.1) = τ * (1 + p_star.1) := by
            rw [hτ_eq, div_mul_cancel₀ _ (ne_of_gt hd_W)]
          linarith
        have hr1_val : (r_sq q).1 = -1 := by
          rw [hr1_eq, hq1_eq, mul_neg, ← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]; ring
        have habs : |(r_sq q).1| = 1 := by rw [hr1_val]; norm_num
        linarith [le_max_left (|(r_sq q).1|) (|(r_sq q).2|)]
    · rcases max_choice ((q.2 - p_star.2) / (1 - p_star.2)) ((-(q.2 - p_star.2)) / (1 + p_star.2)) with h3 | h4
      · have hτ_eq : τ = (q.2 - p_star.2) / (1 - p_star.2) := by rw [hτ_def, h34, h3]
        have hq2_eq : q.2 - p_star.2 = τ * (1 - p_star.2) := by
          rw [hτ_eq, div_mul_cancel₀ _ (ne_of_gt hd_N)]
        have hr2_val : (r_sq q).2 = 1 := by
          rw [hr2_eq, hq2_eq, ← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]; ring
        have habs : |(r_sq q).2| = 1 := by rw [hr2_val]; norm_num
        linarith [le_max_right (|(r_sq q).1|) (|(r_sq q).2|)]
      · have hτ_eq : τ = (-(q.2 - p_star.2)) / (1 + p_star.2) := by rw [hτ_def, h34, h4]
        have hq2_eq : q.2 - p_star.2 = -(τ * (1 + p_star.2)) := by
          have : -(q.2 - p_star.2) = τ * (1 + p_star.2) := by
            rw [hτ_eq, div_mul_cancel₀ _ (ne_of_gt hd_S)]
          linarith
        have hr2_val : (r_sq q).2 = -1 := by
          rw [hr2_eq, hq2_eq, mul_neg, ← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]; ring
        have habs : |(r_sq q).2| = 1 := by rw [hr2_val]; norm_num
        linarith [le_max_right (|(r_sq q).1|) (|(r_sq q).2|)]
  have hInv_Hsq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ closedSquare2 1, q ≠ p_star →
      H_sq s q ∈ closedSquare2 1 ∧ H_sq s q ≠ p_star := by
    intro s hs q hq hq_ne
    rcases hs with ⟨hs0, hs1⟩
    have h1s0 : 0 ≤ 1 - s := by linarith
    have hr_mem : r_sq q ∈ closedSquare2 1 := (hPerim_rsq q hq_ne).1
    rcases abs_le.mp hq.1 with ⟨hq1_lo, hq1_hi⟩
    rcases abs_le.mp hq.2 with ⟨hq2_lo, hq2_hi⟩
    rcases abs_le.mp hr_mem.1 with ⟨hr1_lo, hr1_hi⟩
    rcases abs_le.mp hr_mem.2 with ⟨hr2_lo, hr2_hi⟩
    have hH_mem : H_sq s q ∈ closedSquare2 1 := by
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
      · change -1 ≤ (1 - s) * q.1 + s * (r_sq q).1; nlinarith
      · change (1 - s) * q.1 + s * (r_sq q).1 ≤ 1; nlinarith
      · change -1 ≤ (1 - s) * q.2 + s * (r_sq q).2; nlinarith
      · change (1 - s) * q.2 + s * (r_sq q).2 ≤ 1; nlinarith
    refine ⟨hH_mem, ?_⟩
    set τ : ℝ := g (q - p_star)
    have hτ_pos : 0 < τ := hPos_g q hq_ne
    have hτ_le1 : τ ≤ 1 := hLe1_g q hq
    have h1_le_inv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ_pos).mpr hτ_le1
    have hs_le : s * 1 ≤ s * τ⁻¹ := mul_le_mul_of_nonneg_left h1_le_inv hs0
    have hScale_pos : 0 < 1 - s + s * τ⁻¹ := by linarith
    have hScale_ne : 1 - s + s * τ⁻¹ ≠ 0 := ne_of_gt hScale_pos
    have hRad : H_sq s q - p_star = (1 - s + s * τ⁻¹) • (q - p_star) := by
      apply Prod.ext
      · change (1 - s) * q.1 + s * (p_star.1 + τ⁻¹ * (q.1 - p_star.1)) - p_star.1 =
          (1 - s + s * τ⁻¹) * (q.1 - p_star.1)
        ring
      · change (1 - s) * q.2 + s * (p_star.2 + τ⁻¹ * (q.2 - p_star.2)) - p_star.2 =
          (1 - s + s * τ⁻¹) * (q.2 - p_star.2)
        ring
    intro hEq
    have hZero : (1 - s + s * τ⁻¹) • (q - p_star) = 0 := by
      rw [← hRad, hEq, sub_self]
    rcases smul_eq_zero.mp hZero with hSc0 | hDiff0
    · exact hScale_ne hSc0
    · exact hq_ne (sub_eq_zero.mp hDiff0)
  let α : ℝ → ℝ × ℝ := fun t => Φ_inv (γ_lift t)
  let K_box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let H_D : ℝ × ℝ → (Fin M → ℝ) := fun p => Φ (H_sq p.1 (α p.2))
  have hCont_α : ContinuousOn α (Set.Icc (0 : ℝ) 1) :=
    hCont_Φinv.comp hCont_γ (fun _ ht => (hMaps_γ ht).1)
  have hα_per : α 0 = α 1 := congrArg Φ_inv hClosed_γ
  have hα_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ closedSquare2 1 :=
    fun _ ht => hMaps_Φinv (hMaps_γ ht).1
  have hΦ_α : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (α t) = γ_lift t :=
    fun t ht => hRight_Φinv (γ_lift t) (hMaps_γ ht).1
  have hα_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ≠ p_star := by
    intro t ht hEq
    have hγ_eq : γ_lift t = a_plus := by
      rw [← hΦ_α t ht, hEq, hΦ_pstar]
    exact (hMaps_γ ht).2 (Set.mem_singleton_iff.mpr hγ_eq)
  refine ⟨H_D, ?_, ?_, ?_, ?_, ?_⟩
  · have hCont_α2 : ContinuousOn (fun p : ℝ × ℝ => α p.2) K_box :=
      hCont_α.comp continuousOn_snd (fun _ hp => hp.2)
    have hCont_diff : ContinuousOn (fun p : ℝ × ℝ => α p.2 - p_star) K_box :=
      hCont_α2.sub continuousOn_const
    have hCont_tau : ContinuousOn (fun p : ℝ × ℝ => g (α p.2 - p_star)) K_box :=
      hCont_g.comp_continuousOn hCont_diff
    have hCont_inv : ContinuousOn (fun p : ℝ × ℝ => (g (α p.2 - p_star))⁻¹) K_box :=
      hCont_tau.inv₀ (fun p hp => ne_of_gt (hPos_g (α p.2) (hα_ne p.2 hp.2)))
    have hCont_rsq : ContinuousOn (fun p : ℝ × ℝ => r_sq (α p.2)) K_box :=
      continuousOn_const.add (hCont_inv.smul hCont_diff)
    have hCont_Hsq : ContinuousOn (fun p : ℝ × ℝ => H_sq p.1 (α p.2)) K_box :=
      ((continuousOn_const.sub continuousOn_fst).smul hCont_α2).add
        (continuousOn_fst.smul hCont_rsq)
    exact hCont_Φ.comp hCont_Hsq
      (fun p hp => (hInv_Hsq p.1 hp.1 (α p.2) (hα_sq p.2 hp.2) (hα_ne p.2 hp.2)).1)
  · intro s hs t ht
    obtain ⟨hq_st, hne_st⟩ := hInv_Hsq s hs (α t) (hα_sq t ht) (hα_ne t ht)
    refine ⟨hImg_Φ ▸ Set.mem_image_of_mem Φ hq_st, fun hMem => ?_⟩
    have hEq : Φ (H_sq s (α t)) = Φ p_star := by
      rw [hΦ_pstar]
      exact Set.mem_singleton_iff.mp hMem
    exact hne_st (hInj_Φ hq_st hp_star_sq hEq)
  · intro s _
    dsimp only [H_D]
    rw [hα_per]
  · intro t ht
    have h0 : H_sq 0 (α t) = α t := by
      simp [H_sq]
    dsimp only [H_D]
    rw [h0]
    exact hΦ_α t ht
  · intro t ht
    have h1 : H_sq 1 (α t) = r_sq (α t) := by
      simp [H_sq]
    obtain ⟨hr_mem, hr_max⟩ := hPerim_rsq (α t) (hα_ne t ht)
    dsimp only [H_D]
    rw [h1]
    exact (hBdry_Φ (r_sq (α t)) hr_mem).mpr hr_max


theorem cut2sh_peripheral_circle_retract_nullhomotopy : ∀ (N : ℕ) (B S K_carr : Set (Fin N → ℝ))
      (y₂ : (Fin N → ℝ) → AddCircle (1 : ℝ))
      (γ : ℝ → (Fin N → ℝ))
      (H₁ : ℝ × ℝ → (Fin N → ℝ)),
      B ⊆ S →
      S ⊆ K_carr →
      IsCompact B →
      ContinuousOn y₂ K_carr →
      Set.BijOn y₂ B Set.univ →
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S →
      IsZHNullhomotopicLoopIn K_carr γ →
      ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (s, t) ∈ S) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H₁ (s, 0) = H₁ (s, 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (0, t) = γ t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (1, t) ∈ B) →
      IsZHNullhomotopicLoopIn S γ :=
by
  intro N B S K_carr y₂ γ H₁ hBS hSK hCompB hCont_y₂ hBij
    _hCont_γ _hClosed_γ _hMaps_γ hNullK hCont_H₁ hMaps_H₁ hPer_H₁ hH₁_0 hH₁_1
  classical
  have : CompactSpace ↥B := isCompact_iff_compactSpace.mp hCompB
  rcases hBij with ⟨_, hInj_y₂, hSurj_y₂⟩
  have hBij_dom : Function.Bijective (B.domRestrict y₂) := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hEq
      exact Subtype.ext (hInj_y₂ x₁.2 x₂.2 hEq)
    · intro q
      rcases hSurj_y₂ (Set.mem_univ q) with ⟨w, hw, hw_eq⟩
      exact ⟨⟨w, hw⟩, hw_eq⟩
  let e_B : ↥B ≃ AddCircle (1 : ℝ) := Equiv.ofBijective (B.domRestrict y₂) hBij_dom
  have hCont_dom : Continuous (B.domRestrict y₂) :=
    (hCont_y₂.mono (hBS.trans hSK)).domRestrict
  have hCont_eB : Continuous ⇑e_B := by
    have heq : (⇑e_B : ↥B → AddCircle (1 : ℝ)) = B.domRestrict y₂ := by
      funext x
      exact Equiv.ofBijective_apply (B.domRestrict y₂) hBij_dom x
    rwa [heq]
  have hCont_symm : Continuous ⇑e_B.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 hCont_eB
  let y₂_inv : AddCircle (1 : ℝ) → (Fin N → ℝ) := fun q => (e_B.symm q).1
  let r : (Fin N → ℝ) → (Fin N → ℝ) := fun w => y₂_inv (y₂ w)
  have hCont_y₂inv : Continuous y₂_inv := continuous_subtype_val.comp hCont_symm
  have hCont_r : ContinuousOn r K_carr := hCont_y₂inv.comp_continuousOn hCont_y₂
  have hr_mem : ∀ w : Fin N → ℝ, r w ∈ B := fun w => (e_B.symm (y₂ w)).2
  have hr_id : ∀ w ∈ B, r w = w := by
    intro w hw
    have heq : y₂ w = e_B ⟨w, hw⟩ :=
      (Equiv.ofBijective_apply (B.domRestrict y₂) hBij_dom ⟨w, hw⟩).symm
    change (e_B.symm (y₂ w)).1 = w
    rw [heq, Equiv.symm_apply_apply]
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hTrans : ∀ {X : Set (Fin N → ℝ)} {α₀ α₁ : ℝ → (Fin N → ℝ)}
      (F : ℝ × ℝ → (Fin N → ℝ)),
      ContinuousOn F (I ×ˢ I) →
      (∀ s ∈ I, ∀ t ∈ I, F (s, t) ∈ X) →
      (∀ s ∈ I, F (s, 0) = F (s, 1)) →
      (∀ t ∈ I, F (0, t) = α₀ t) →
      (∀ t ∈ I, F (1, t) = α₁ t) →
      IsZHNullhomotopicLoopIn X α₁ →
      IsZHNullhomotopicLoopIn X α₀ := by
    intro X α₀ α₁ F hContF hMapsF hPerF hF0 hF1 hNull₁
    rcases hNull₁ with ⟨G, p₀, hp₀, hContG, hMapsG, hPerG, hEndsG⟩
    let H_cat : ℝ × ℝ → (Fin N → ℝ) := fun p =>
      if p.1 ≤ (1 / 2 : ℝ) then F (2 * p.1, p.2) else G (2 * p.1 - 1, p.2)
    refine ⟨H_cat, p₀, hp₀, ?_, ?_, ?_, ?_⟩
    · let Q₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ I
      let Q₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ I
      have hClosed₁ : IsClosed Q₁ := isClosed_Icc.prod isClosed_Icc
      have hClosed₂ : IsClosed Q₂ := isClosed_Icc.prod isClosed_Icc
      have hUnion : Q₁ ∪ Q₂ = I ×ˢ I := by
        ext ⟨s, t⟩
        simp only [Q₁, Q₂, I, Set.mem_union, Set.mem_prod, Set.mem_Icc]
        constructor
        · rintro (⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs1⟩, ht⟩)
          · exact ⟨⟨hs0, by linarith⟩, ht⟩
          · exact ⟨⟨by linarith, hs1⟩, ht⟩
        · rintro ⟨⟨hs0, hs1⟩, ht⟩
          rcases le_total s (1 / 2) with hs | hs
          · exact Or.inl ⟨⟨hs0, hs⟩, ht⟩
          · exact Or.inr ⟨⟨hs, hs1⟩, ht⟩
      let φ₁ : ℝ × ℝ → ℝ × ℝ := fun p => (2 * p.1, p.2)
      let φ₂ : ℝ × ℝ → ℝ × ℝ := fun p => (2 * p.1 - 1, p.2)
      have hCont_φ₁ : Continuous φ₁ :=
        (continuous_const.mul continuous_fst).prodMk continuous_snd
      have hCont_φ₂ : Continuous φ₂ :=
        ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
      have hMaps_φ₁ : Set.MapsTo φ₁ Q₁ (I ×ˢ I) := by
        rintro ⟨s, t⟩ ⟨⟨hs0, hs12⟩, ht⟩
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
      have hMaps_φ₂ : Set.MapsTo φ₂ Q₂ (I ×ˢ I) := by
        rintro ⟨s, t⟩ ⟨⟨hs12, hs1⟩, ht⟩
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
      have hCont_Q₁ : ContinuousOn H_cat Q₁ := by
        refine (hContF.comp hCont_φ₁.continuousOn hMaps_φ₁).congr ?_
        rintro ⟨s, t⟩ ⟨⟨_, hs12⟩, _⟩
        dsimp only [H_cat, φ₁, Function.comp_apply]
        simp only [hs12, ↓reduceIte]
      have hCont_Q₂ : ContinuousOn H_cat Q₂ := by
        refine (hContG.comp hCont_φ₂.continuousOn hMaps_φ₂).congr ?_
        rintro ⟨s, t⟩ ⟨⟨hs12, _⟩, ht⟩
        dsimp only [H_cat, φ₂, Function.comp_apply]
        by_cases hs : s ≤ (1 / 2 : ℝ)
        · simp only [hs, ↓reduceIte]
          have h2s : 2 * s = 1 := by linarith
          have h2s1 : 2 * s - 1 = 0 := by linarith
          rw [h2s1, h2s, hF1 t ht, (hEndsG t ht).1]
        · simp only [hs, ↓reduceIte]
      change ContinuousOn H_cat (I ×ˢ I)
      rw [← hUnion]
      exact hCont_Q₁.union_of_isClosed hCont_Q₂ hClosed₁ hClosed₂
    · intro s hs t ht
      dsimp only [H_cat]
      by_cases hle : s ≤ (1 / 2 : ℝ)
      · simp only [hle, ↓reduceIte]
        exact hMapsF (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ht
      · simp only [hle, ↓reduceIte]
        exact hMapsG (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
    · intro s hs
      dsimp only [H_cat]
      by_cases hle : s ≤ (1 / 2 : ℝ)
      · simp only [hle, ↓reduceIte]
        exact hPerF (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · simp only [hle, ↓reduceIte]
        exact hPerG (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
    · intro t ht
      dsimp only [H_cat]
      have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have h1_not_le : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      have h20 : (2 : ℝ) * 0 = 0 := by norm_num
      have h21 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
      simp only [h0_le, h1_not_le, ↓reduceIte, h20, h21]
      exact ⟨hF0 t ht, (hEndsG t ht).2⟩
  let γ₁ : ℝ → (Fin N → ℝ) := fun t => H₁ (1, t)
  let F_rev : ℝ × ℝ → (Fin N → ℝ) := fun p => H₁ (1 - p.1, p.2)
  have hCont_rev_map : Continuous (fun p : ℝ × ℝ => (1 - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hMaps_rev_map : Set.MapsTo (fun p : ℝ × ℝ => (1 - p.1, p.2)) (I ×ˢ I) (I ×ˢ I) := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    exact ⟨⟨by linarith, by linarith⟩, ht⟩
  have hCont_Frev : ContinuousOn F_rev (I ×ˢ I) :=
    hCont_H₁.comp hCont_rev_map.continuousOn hMaps_rev_map
  have hNullK_γ₁ : IsZHNullhomotopicLoopIn K_carr γ₁ := by
    refine hTrans F_rev hCont_Frev ?_ ?_ ?_ ?_ hNullK
    · intro s hs t ht
      exact hSK (hMaps_H₁ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht)
    · intro s hs
      exact hPer_H₁ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · intro t _ht
      dsimp only [F_rev, γ₁]
      have h10 : (1 : ℝ) - 0 = 1 := by norm_num
      rw [h10]
    · intro t ht
      dsimp only [F_rev]
      have h11 : (1 : ℝ) - 1 = 0 := by norm_num
      rw [h11]
      exact hH₁_0 t ht
  rcases hNullK_γ₁ with ⟨G_K, p₀, _hp₀, hCont_GK, hMaps_GK, hPer_GK, hEnds_GK⟩
  have hNullS_γ₁ : IsZHNullhomotopicLoopIn S γ₁ := by
    refine ⟨fun p => r (G_K p), r p₀, hBS (hr_mem p₀), ?_, ?_, ?_, ?_⟩
    · exact hCont_r.comp hCont_GK (fun p hp => hMaps_GK p.1 hp.1 p.2 hp.2)
    · intro s _hs t _ht
      exact hBS (hr_mem (G_K (s, t)))
    · intro s hs
      exact congrArg r (hPer_GK s hs)
    · intro t ht
      refine ⟨?_, congrArg r (hEnds_GK t ht).2⟩
      dsimp only
      rw [(hEnds_GK t ht).1]
      exact hr_id (γ₁ t) (hH₁_1 t ht)
  exact hTrans H₁ hCont_H₁ hMaps_H₁ hPer_H₁ hH₁_0 (fun _ _ => rfl) hNullS_γ₁


theorem cut2sh_rn_two_bdry_cap_annulus_incompressible : (∀ (S : PBTCCombSurf2), IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) →
    CombDisk2SquareParamProp →
    ∀ (K : ZHCombMan3)
      (T_K_m T_K_p : Set (Fin K.n → ℝ))
      (X₀ C' : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (c₁ : ℝ)
      (cyc_m cyc_p : List (Fin K.n))
      (oriTris : List (Fin K.n × Fin K.n × Fin K.n))
      (δ_y₂ : Fin K.n → Fin K.n → ℝ),
      Cut2SHCoOrientAndBdrySpec K T_K_m T_K_p X₀ ψ_K y₂_K c₁ cyc_m cyc_p oriTris δ_y₂ →
      C' ∈ fc1SurfComps K X₀ →
      let trisC' := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C'))
      let chiC' : ℤ := (C'.card : ℤ) - ((surf2Edges K.n trisC').card : ℤ) + (trisC'.length : ℤ)
      (surf2BdryEdges K.n trisC').Nonempty →
      (-chiC').toNat = 0 →
      ∀ γ : ℝ → (Fin K.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n trisC') →
        IsZHNullhomotopicLoopIn K.carrier γ →
        IsZHNullhomotopicLoopIn (surf2Carrier K.n trisC') γ :=
by
  intro hEulerLe2 hDiskParam K T_K_m T_K_p X₀ C' ψ_K y₂_K c₁ cyc_m cyc_p oriTris δ_y₂
    hSpec hC' trisC' chiC' hBdryNe hChiToNat0 γ hCont_γ hClosed_γ hMaps_γ hNullK_γ
  let trisX := fc1SurfTris K X₀
  let B_m := surf2BdryCarrier K.n trisX ∩ T_K_m
  let E_m_X := (surf2BdryEdges K.n trisX).filter (fun e => e ⊆ cyc_m.toFinset)
  let E_p_X := (surf2BdryEdges K.n trisX).filter (fun e => e ⊆ cyc_p.toFinset)
  rcases hSpec with ⟨_, hCont_y₂, hSurfSubK, _, _, hComp_Bm, hBm_eq, hBij_y₂,
    hLen_m, hNodup_m, hLen_p, hNodup_p, hDisj_mp, hBdryX_eq, hMem_m, hMem_p,
    hCycEdge_m, hCycEdge_p, hCard_Em, hCard_Ep, hNodupX, hOriMap, hNoDupDir,
    hIntDir, hOri_m, hOri_p, _, _, _, hEdgeMultX, hVertLkX, hCompsX⟩
  obtain ⟨_, hC'_sub, htrisC'_ne, hVertsC', hConnC', hTrapC', hBdryDich⟩ := hCompsX C' hC'
  have hBdryC'_info :
      surf2BdryEdges K.n trisC' = E_m_X ∪ E_p_X ∧
      cyc_m.toFinset ⊆ C' ∧
      cyc_p.toFinset ⊆ C' := by
    rcases hBdryDich with hEmpty | hTwo
    · exact False.elim (Finset.nonempty_iff_ne_empty.mp hBdryNe hEmpty)
    · exact hTwo
  rcases hBdryC'_info with ⟨hBdryC'_eq, hCycm_sub, hCycp_sub⟩
  have hBdryEq : surf2BdryEdges K.n trisC' = surf2BdryEdges K.n trisX :=
    hBdryC'_eq.trans hBdryX_eq.symm
  let oriC' := oriTris.filter (fun τ => decide (pbtcTriFinset τ ⊆ C'))
  have hMap : oriC'.map pbtcTriFinset = trisC' := by
    dsimp only [oriC', trisC', trisX]
    rw [← hOriMap, List.filter_map]
    rfl
  have horiC'_ne : oriC' ≠ [] := by
    intro hNil
    apply htrisC'_ne
    change trisC' = []
    rw [← hMap, hNil]
    rfl
  have hCardSub : ∀ τ ∈ oriC', (pbtcTriFinset τ).card = 3 ∧ pbtcTriFinset τ ⊆ C' := by
    intro τ hτ
    rcases List.mem_filter.mp hτ with ⟨hτ_ori, hτ_sub⟩
    have hf_in : pbtcTriFinset τ ∈ fc1SurfTris K X₀ := by
      rw [← hOriMap]
      exact List.mem_map_of_mem hτ_ori
    unfold fc1SurfTris at hf_in
    rcases List.mem_filter.mp hf_in with ⟨hf_pow, _⟩
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)).2,
      of_decide_eq_true hτ_sub⟩
  have hFilterEq : ∀ (P : Finset (Fin K.n) → Bool),
      (∀ f ∈ trisX, P f = true → (f ∩ C').Nonempty) →
      trisC'.filter P = trisX.filter P := by
    intro P hP
    dsimp only [trisC', trisX]
    rw [List.filter_filter]
    refine List.filter_congr (fun f hf => ?_)
    cases hPf : P f
    · simp
    · have hSub : f ⊆ C' := hTrapC' f hf (hP f hf hPf)
      simp [hSub]
  have hDirMem1 : ∀ {τ : Fin K.n × Fin K.n × Fin K.n} {a b : Fin K.n},
      pbtcTriHasDirEdge τ a b = true → a ∈ pbtcTriFinset τ := by
    intro τ a b hDir
    unfold pbtcTriHasDirEdge at hDir
    rcases of_decide_eq_true hDir with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [pbtcTriFinset]
  have hOriTrap : ∀ {τ : Fin K.n × Fin K.n × Fin K.n} {a b : Fin K.n},
      τ ∈ oriTris → pbtcTriHasDirEdge τ a b = true → a ∈ C' → τ ∈ oriC' := by
    intro τ a b hτ hDir ha_C'
    have ha_τ : a ∈ pbtcTriFinset τ := hDirMem1 hDir
    have hf_X : pbtcTriFinset τ ∈ trisX := by
      dsimp only [trisX]
      rw [← hOriMap]
      exact List.mem_map_of_mem hτ
    have hf_sub : pbtcTriFinset τ ⊆ C' :=
      hTrapC' (pbtcTriFinset τ) hf_X ⟨a, Finset.mem_inter.mpr ⟨ha_τ, ha_C'⟩⟩
    exact List.mem_filter.mpr ⟨hτ, decide_eq_true hf_sub⟩
  have hEm_eq' : (surf2BdryEdges K.n trisC').filter (fun e => e ⊆ cyc_m.toFinset) = E_m_X := by
    dsimp only [E_m_X]
    rw [hBdryEq]
  have hEp_eq' : (surf2BdryEdges K.n trisC').filter (fun e => e ⊆ cyc_p.toFinset) = E_p_X := by
    dsimp only [E_p_X]
    rw [hBdryEq]
  have hSpecC' : Cut2SHTwoBdryCompSpec K.n C' oriC' cyc_m cyc_p := by
    dsimp only [Cut2SHTwoBdryCompSpec]
    rw [hMap, hEm_eq', hEp_eq']
    refine ⟨horiC'_ne, hNodupX.filter _, hCardSub, hVertsC', hConnC',
      hLen_m, hNodup_m, hLen_p, hNodup_p, hDisj_mp, hCycm_sub, hCycp_sub,
      hBdryC'_eq, hMem_m, hMem_p, hCycEdge_m, hCycEdge_p, hCard_Em, hCard_Ep,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨_, he_card, f₀, hf₀, he_f₀⟩
      have hf₀_X : f₀ ∈ trisX := (List.mem_filter.mp hf₀).1
      have hf₀_sub : f₀ ⊆ C' := of_decide_eq_true (List.mem_filter.mp hf₀).2
      have he_X : e ∈ surf2Edges K.n trisX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_X, he_f₀⟩
      have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
      have hFEq : trisC'.filter (fun f => decide (e ⊆ f)) =
          trisX.filter (fun f => decide (e ⊆ f)) := by
        refine hFilterEq _ (fun f _ hf_dec => ?_)
        exact he_ne.mono (Finset.subset_inter (of_decide_eq_true hf_dec)
          (Finset.Subset.trans he_f₀ hf₀_sub))
      rw [hFEq]
      exact hEdgeMultX e he_X
    · intro τ₁ hτ₁ τ₂ hτ₂ hne a b
      exact hNoDupDir τ₁ (List.mem_filter.mp hτ₁).1 τ₂ (List.mem_filter.mp hτ₂).1 hne a b
    · intro e he he_not_bdry a ha b hb hab
      rcases Finset.mem_filter.mp he with ⟨_, he_card, f₀, hf₀, he_f₀⟩
      have hf₀_X : f₀ ∈ trisX := (List.mem_filter.mp hf₀).1
      have hf₀_sub : f₀ ⊆ C' := of_decide_eq_true (List.mem_filter.mp hf₀).2
      have he_X : e ∈ surf2Edges K.n trisX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_X, he_f₀⟩
      have he_not_bdryX : e ∉ surf2BdryEdges K.n trisX := by
        rwa [← hBdryEq]
      obtain ⟨τ, hτ_ori, hDir⟩ := hIntDir e he_X he_not_bdryX a ha b hb hab
      exact ⟨τ, hOriTrap hτ_ori hDir (hf₀_sub (he_f₀ ha)), hDir⟩
    · rcases hOri_m with hFwd | hRev
      · left
        intro k
        obtain ⟨τ, hτ_ori, hDir⟩ := hFwd k
        have ha_C' : cyc_m[k.val]'k.isLt ∈ C' :=
          hCycm_sub (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
        exact ⟨τ, hOriTrap hτ_ori hDir ha_C', hDir⟩
      · right
        intro k
        obtain ⟨τ, hτ_ori, hDir⟩ := hRev k
        have ha_C' : cyc_m[(k.val + 1) % cyc_m.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ C' :=
          hCycm_sub (List.mem_toFinset.mpr
            (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))
        exact ⟨τ, hOriTrap hτ_ori hDir ha_C', hDir⟩
    · rcases hOri_p with hFwd | hRev
      · left
        intro k
        obtain ⟨τ, hτ_ori, hDir⟩ := hFwd k
        have ha_C' : cyc_p[k.val]'k.isLt ∈ C' :=
          hCycp_sub (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
        exact ⟨τ, hOriTrap hτ_ori hDir ha_C', hDir⟩
      · right
        intro k
        obtain ⟨τ, hτ_ori, hDir⟩ := hRev k
        have ha_C' : cyc_p[(k.val + 1) % cyc_p.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ C' :=
          hCycp_sub (List.mem_toFinset.mpr
            (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))
        exact ⟨τ, hOriTrap hτ_ori hDir ha_C', hDir⟩
    · intro v hv
      have hFEq_v : trisC'.filter (fun f => decide (v ∈ f)) =
          trisX.filter (fun f => decide (v ∈ f)) := by
        refine hFilterEq _ (fun f _ hf_dec => ?_)
        exact ⟨v, Finset.mem_inter.mpr ⟨of_decide_eq_true hf_dec, hv⟩⟩
      rw [hFEq_v]
      exact (hVertLkX v (hC'_sub hv)).1
  have hChiLe0_ori :=
    cut2sh_two_bdry_double_cone_euler_nonpos hEulerLe2 K.n C' oriC' cyc_m cyc_p hSpecC'
  dsimp only at hChiLe0_ori
  rw [hMap] at hChiLe0_ori
  have hChiLe0 : chiC' ≤ 0 := hChiLe0_ori
  have hNegChiLe0 : -chiC' ≤ 0 := Int.toNat_eq_zero.mp hChiToNat0
  have hChi0 : chiC' = 0 := by omega
  have hChi0_ori :
      (C'.card : ℤ) - ((surf2Edges K.n (oriC'.map pbtcTriFinset)).card : ℤ) +
        ((oriC'.map pbtcTriFinset).length : ℤ) = 0 := by
    rw [hMap]
    exact hChi0
  obtain ⟨M, D_cap, cyc_m_1, a_plus, lift_C, r_cone,
      hDisk, hBdryWalk, ha_in, ha_not_bdry, hCont_lift, hCont_r,
      hSec, hMaps_r, hMaps_r_bdry⟩ :=
    cut2sh_two_bdry_single_cone_comb_disk2 K.n C' oriC' cyc_m cyc_p hSpecC' hChi0_ori
  rw [hMap] at hSec hMaps_r hMaps_r_bdry
  rw [hEm_eq'] at hMaps_r_bdry
  let γ_lift : ℝ → (Fin M → ℝ) := fun t => lift_C (γ t)
  have hCont_γlift : ContinuousOn γ_lift (Set.Icc (0 : ℝ) 1) :=
    hCont_lift.comp_continuousOn hCont_γ
  have hClosed_γlift : γ_lift 0 = γ_lift 1 := congrArg lift_C hClosed_γ
  have hMaps_γlift :
      Set.MapsTo γ_lift (Set.Icc (0 : ℝ) 1) (surf2Carrier M D_cap \ {a_plus}) :=
    fun t ht => (hSec (γ t) (hMaps_γ ht)).1
  obtain ⟨H_D, hCont_HD, hMaps_HD, hPer_HD, hHD_0, hHD_1⟩ :=
    cut2sh_punctured_comb_disk2_bdry_loop_homotopy hDiskParam M D_cap cyc_m_1 a_plus γ_lift
      hDisk hBdryWalk ha_in ha_not_bdry hCont_γlift hClosed_γlift hMaps_γlift
  let H₁ : ℝ × ℝ → (Fin K.n → ℝ) := fun p => r_cone (H_D p)
  have hBm_sub_S : B_m ⊆ surf2Carrier K.n trisC' := by
    intro w hw
    dsimp only [B_m, trisX] at hw
    rw [hBm_eq] at hw
    rcases hw with ⟨e, he_Em, hw_e⟩
    have he_bdryX : e ∈ surf2BdryEdges K.n trisX := (Finset.mem_filter.mp he_Em).1
    have he_bdryC' : e ∈ surf2BdryEdges K.n trisC' := by rwa [hBdryEq]
    have he_edgesC' : e ∈ surf2Edges K.n trisC' := (Finset.mem_filter.mp he_bdryC').1
    rcases Finset.mem_filter.mp he_edgesC' with ⟨_, _, f, hf_C', he_f⟩
    exact ⟨f, hf_C', hw_e.1, hw_e.2.1, fun i hi => hw_e.2.2 i (fun hie => hi (he_f hie))⟩
  have hS_sub_K : surf2Carrier K.n trisC' ⊆ K.carrier := by
    intro w hw
    apply hSurfSubK
    rcases hw with ⟨f, hf_C', hw_f⟩
    exact ⟨f, (List.mem_filter.mp hf_C').1, hw_f⟩
  have hCont_H₁ : ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hCont_r.comp' hCont_HD (fun p hp => hMaps_HD p.1 hp.1 p.2 hp.2)
  have hMaps_H₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      H₁ (s, t) ∈ surf2Carrier K.n trisC' :=
    fun s hs t ht => hMaps_r (hMaps_HD s hs t ht)
  have hPer_H₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, H₁ (s, 0) = H₁ (s, 1) :=
    fun s hs => congrArg r_cone (hPer_HD s hs)
  have hH₁_0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (0, t) = γ t := by
    intro t ht
    dsimp only [H₁]
    rw [hHD_0 t ht]
    exact (hSec (γ t) (hMaps_γ ht)).2
  have hH₁_1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (1, t) ∈ B_m := by
    intro t ht
    dsimp only [B_m, trisX]
    rw [hBm_eq]
    exact hMaps_r_bdry (hHD_1 t ht)
  exact cut2sh_peripheral_circle_retract_nullhomotopy K.n B_m (surf2Carrier K.n trisC') K.carrier
    y₂_K γ H₁ hBm_sub_S hS_sub_K hComp_Bm hCont_y₂ hBij_y₂
    hCont_γ hClosed_γ hMaps_γ hNullK_γ hCont_H₁ hMaps_H₁ hPer_H₁ hH₁_0 hH₁_1


theorem cut2sh_q_rank_nullity_and_weight_pos_characterization : PECSPunctured2SphereContractibleProp →
    (∀ (S : PBTCCombSurf2), IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) →
    CombDisk2SquareParamProp →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      Set.InjOn ι₁_ext M₁_ext.carrier →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      Disjoint T'_minus T'_plus →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
        (v_r2_K v_r3_K : Fin 4 → Fin K.n)
        (X₀ : Finset (Fin K.n))
        (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
        0 < cut2CompMeasure K X₀ →
        (∃ (C₀ : Finset (Fin K.n)) (γ_init : ℝ → (Fin K.n → ℝ)),
          C₀ ∈ fc1SurfComps K X₀ ∧
          0 < cut2CompWeight K X₀ C₀ ∧
          ContinuousOn γ_init (Set.Icc (0 : ℝ) 1) ∧
          γ_init 0 = γ_init 1 ∧
          Set.MapsTo γ_init (Set.Icc (0 : ℝ) 1)
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀)))) ∧
          IsZHNullhomotopicLoopIn K.carrier γ_init ∧
          ¬ IsZHNullhomotopicLoopIn
              (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀))))
              γ_init) ∧
        (∀ (C' : Finset (Fin K.n)) (γ : ℝ → (Fin K.n → ℝ)),
          C' ∈ fc1SurfComps K X₀ →
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C')))) →
          IsZHNullhomotopicLoopIn K.carrier γ →
          ¬ IsZHNullhomotopicLoopIn
              (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C'))))
              γ →
          0 < cut2CompWeight K X₀ C') :=
by
  intro hPuncSphere hEulerLe2 hDiskParam
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
    P₁
    hInj_ι1 hInter_X1_M1 hDisj_T'm_T'p
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice hpos
  obtain ⟨cyc_m, cyc_p, oriTris, δ_y₂, hSpec⟩ :=
    cut2sh_rn_co_orient_and_two_bdry_cycles pecs_two_regular_graph_cycle_walk
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
      hInj_ι1 hInter_X1_M1 hDisj_T'm_T'p
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
  refine ⟨?_, ?_⟩
  · have hSumNe : ∑ C ∈ fc1SurfComps K X₀, cut2CompWeight K X₀ C ≠ 0 := by
      unfold cut2CompMeasure cut2SurfComps at hpos
      omega
    obtain ⟨C₀, hC₀, hW₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNe
    have hW₀ : 0 < cut2CompWeight K X₀ C₀ := Nat.pos_of_ne_zero hW₀_ne
    obtain ⟨γ_init, hCont₀, hClosed₀, hMaps₀, hNullK₀, hNotNullS₀⟩ :=
      cut2sh_rn_q_cycle_and_cocycle_loop
        K T_K_m T_K_p X₀ C₀ ψ_K y₂_K c₁ cyc_m cyc_p oriTris δ_y₂ hSpec hC₀ hW₀
    exact ⟨C₀, γ_init, hC₀, hW₀, hCont₀, hClosed₀, hMaps₀, hNullK₀, hNotNullS₀⟩
  · intro C' γ hC' hCont hClosed hMaps hNullK hNotNullS
    by_contra hNotPos
    have hWeight0 : cut2CompWeight K X₀ C' = 0 := Nat.eq_zero_of_not_pos hNotPos
    let trisX := fc1SurfTris K X₀
    let trisC' := trisX.filter (fun f => decide (f ⊆ C'))
    let chiC' : ℤ := (C'.card : ℤ) - ((surf2Edges K.n trisC').card : ℤ) + (trisC'.length : ℤ)
    by_cases hBdry : (surf2BdryEdges K.n trisC').Nonempty
    · have hToNat0 : (-chiC').toNat = 0 := by
        change @ite _ (surf2BdryEdges K.n trisC').Nonempty (Classical.propDecidable _)
          (-chiC').toNat (1 - chiC').toNat = 0 at hWeight0
        simpa only [hBdry, ↓reduceIte] using hWeight0
      exact hNotNullS (cut2sh_rn_two_bdry_cap_annulus_incompressible
        hEulerLe2 hDiskParam K T_K_m T_K_p X₀ C' ψ_K y₂_K c₁ cyc_m cyc_p oriTris δ_y₂
        hSpec hC' hBdry hToNat0 γ hCont hClosed hMaps hNullK)
    · have hToNat0 : (1 - chiC').toNat = 0 := by
        change @ite _ (surf2BdryEdges K.n trisC').Nonempty (Classical.propDecidable _)
          (-chiC').toNat (1 - chiC').toNat = 0 at hWeight0
        simpa only [hBdry, ↓reduceIte] using hWeight0
      rcases hSpec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hNodupX, hOriMap, hNoDupDir, _, _, _, _, _, _, hEdgeMultX, hVertLkX, hCompsX⟩
      obtain ⟨_, hC'_sub, htrisC'_ne, hVertsC', hConnC', hTrapC', _⟩ := hCompsX C' hC'
      let oriC' := oriTris.filter (fun τ => decide (pbtcTriFinset τ ⊆ C'))
      have hMap : oriC'.map pbtcTriFinset = trisC' := by
        dsimp only [oriC', trisC', trisX]
        rw [← hOriMap, List.filter_map]
        rfl
      have horiC'_ne : oriC' ≠ [] := by
        intro hNil
        apply htrisC'_ne
        change trisC' = []
        rw [← hMap, hNil]
        rfl
      have hNodupC' : (oriC'.map pbtcTriFinset).Nodup := by
        rw [hMap]
        exact hNodupX.filter _
      have hCardSub : ∀ τ ∈ oriC', (pbtcTriFinset τ).card = 3 ∧ pbtcTriFinset τ ⊆ C' := by
        intro τ hτ
        rcases List.mem_filter.mp hτ with ⟨hτ_ori, hτ_sub⟩
        have hf_in : pbtcTriFinset τ ∈ fc1SurfTris K X₀ := by
          rw [← hOriMap]
          exact List.mem_map_of_mem hτ_ori
        unfold fc1SurfTris at hf_in
        rcases List.mem_filter.mp hf_in with ⟨hf_pow, _⟩
        exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)).2,
          of_decide_eq_true hτ_sub⟩
      have hFilterEq : ∀ (P : Finset (Fin K.n) → Bool),
          (∀ f ∈ trisX, P f = true → (f ∩ C').Nonempty) →
          trisC'.filter P = trisX.filter P := by
        intro P hP
        dsimp only [trisC']
        rw [List.filter_filter]
        refine List.filter_congr (fun f hf => ?_)
        cases hPf : P f
        · simp
        · have hSub : f ⊆ C' := hTrapC' f hf (hP f hf hPf)
          simp [hSub]
      have hEdgeMultC' : ∀ e ∈ surf2Edges K.n (oriC'.map pbtcTriFinset),
          ((oriC'.map pbtcTriFinset).filter (fun f => decide (e ⊆ f))).length = 2 := by
        rw [hMap]
        intro e he
        rcases Finset.mem_filter.mp he with ⟨_, he_card, f₀, hf₀, he_f₀⟩
        have hf₀_X : f₀ ∈ trisX := (List.mem_filter.mp hf₀).1
        have hf₀_sub : f₀ ⊆ C' := of_decide_eq_true (List.mem_filter.mp hf₀).2
        have he_X : e ∈ surf2Edges K.n trisX :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_X, he_f₀⟩
        have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
        have hFEq : trisC'.filter (fun f => decide (e ⊆ f)) =
            trisX.filter (fun f => decide (e ⊆ f)) := by
          refine hFilterEq _ (fun f _ hf_dec => ?_)
          have he_f : e ⊆ f := of_decide_eq_true hf_dec
          exact he_ne.mono (Finset.subset_inter he_f (Finset.Subset.trans he_f₀ hf₀_sub))
        rw [hFEq]
        rcases hEdgeMultX e he_X with h1 | h2
        · exfalso
          apply hBdry
          refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
          rw [hFEq]
          exact h1
        · exact h2
      have hNoDupDirC' : ∀ τ₁ ∈ oriC', ∀ τ₂ ∈ oriC', τ₁ ≠ τ₂ → ∀ a b : Fin K.n,
          ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true) := by
        intro τ₁ hτ₁ τ₂ hτ₂ hne a b
        exact hNoDupDir τ₁ (List.mem_filter.mp hτ₁).1 τ₂ (List.mem_filter.mp hτ₂).1 hne a b
      have hVertLkC' : ∀ v ∈ C',
          let lkEdges := ((oriC'.map pbtcTriFinset).filter (fun f => decide (v ∈ f))).map
            (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        rw [hMap]
        intro v hv
        have hv_X₀ : v ∈ X₀ := hC'_sub hv
        have hFEq_v : trisC'.filter (fun f => decide (v ∈ f)) =
            trisX.filter (fun f => decide (v ∈ f)) := by
          refine hFilterEq _ (fun f _ hf_dec => ?_)
          exact ⟨v, Finset.mem_inter.mpr ⟨of_decide_eq_true hf_dec, hv⟩⟩
        have hNotBdry_v : ¬ ∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e := by
          rintro ⟨e, he_bdryX, hv_e⟩
          rcases Finset.mem_filter.mp he_bdryX with ⟨he_edgesX, he_len1⟩
          rcases Finset.mem_filter.mp he_edgesX with ⟨_, he_card, f₁, hf₁_X, he_f₁⟩
          have hf₁_sub : f₁ ⊆ C' :=
            hTrapC' f₁ hf₁_X ⟨v, Finset.mem_inter.mpr ⟨he_f₁ hv_e, hv⟩⟩
          have hf₁_C' : f₁ ∈ trisC' :=
            List.mem_filter.mpr ⟨hf₁_X, decide_eq_true hf₁_sub⟩
          have he_edgesC' : e ∈ surf2Edges K.n trisC' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₁, hf₁_C', he_f₁⟩
          have he_ne : e.Nonempty := ⟨v, hv_e⟩
          have hFEq_e : trisC'.filter (fun f => decide (e ⊆ f)) =
              trisX.filter (fun f => decide (e ⊆ f)) := by
            refine hFilterEq _ (fun f _ hf_dec => ?_)
            exact he_ne.mono (Finset.subset_inter (of_decide_eq_true hf_dec)
              (Finset.Subset.trans he_f₁ hf₁_sub))
          apply hBdry
          refine ⟨e, Finset.mem_filter.mpr ⟨he_edgesC', ?_⟩⟩
          rw [hFEq_e]
          exact he_len1
        obtain ⟨hLkConn, _, hLkInt⟩ := hVertLkX v hv_X₀
        dsimp only
        rw [hFEq_v]
        exact ⟨hLkConn, hLkInt hNotBdry_v⟩
      have hVertsC'_ori : surf2Verts K.n (oriC'.map pbtcTriFinset) = C' := by
        rwa [hMap]
      have hConnC'_ori : IsSimpleGraphConn C' (oriC'.map pbtcTriFinset) := by
        rwa [hMap]
      have hToNat0_ori :
          (1 - ((C'.card : ℤ) - ((surf2Edges K.n (oriC'.map pbtcTriFinset)).card : ℤ) +
            ((oriC'.map pbtcTriFinset).length : ℤ))).toNat = 0 := by
        rw [hMap]
        exact hToNat0
      have hMaps_ori : Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K.n (oriC'.map pbtcTriFinset)) := by
        rwa [hMap]
      have hNullS_ori : IsZHNullhomotopicLoopIn
          (surf2Carrier K.n (oriC'.map pbtcTriFinset)) γ :=
        cut2sh_rn_closed_orient_surf_even_euler_and_sphere
          hPuncSphere hEulerLe2 pecs_two_regular_graph_cycle_walk
          K.n C' oriC' horiC'_ne hNodupC' hCardSub hVertsC'_ori hConnC'_ori
          hEdgeMultC' hNoDupDirC' hVertLkC' hToNat0_ori γ hCont hClosed hMaps_ori
      rw [hMap] at hNullS_ori
      exact hNotNullS hNullS_ori

