import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_surf2_sd1_invariants : ∀ (N m : ℕ) (tris : List (Finset (Fin N))) (bOf : Finset (Fin N) → Fin m)
      (tris_sd : List (Finset (Fin m))),
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      Set.InjOn bOf {s : Finset (Fin N) | s.Nonempty ∧ ∃ f ∈ tris, s ⊆ f} →
      tris_sd.Nodup →
      (∀ F : Finset (Fin m),
        F ∈ tris_sd ↔
          ∃ f ∈ tris, ∃ x₀ x₁ x₂ : Fin N,
            x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
            f = {x₀, x₁, x₂} ∧
            F = {bOf {x₀}, bOf {x₀, x₁}, bOf f}) →
      ((IsClosedCombSurf2 N tris ∧
        IsSimpleGraphConn (surf2Verts N tris) tris ∧
        ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 2) →
        IsClosedCombSurf2 m tris_sd ∧
        IsSimpleGraphConn (surf2Verts m tris_sd) tris_sd ∧
        ((surf2Verts m tris_sd).card : ℤ) - ((surf2Edges m tris_sd).card : ℤ) +
          (tris_sd.length : ℤ) = 2) ∧
      (IsCombDisk2 N tris →
        IsCombDisk2 m tris_sd ∧
        ∀ E' : Finset (Fin m),
          E' ∈ surf2BdryEdges m tris_sd ↔
            ∃ e ∈ surf2BdryEdges N tris, ∃ v ∈ e, E' = {bOf {v}, bOf e}) ∧
      (((∀ e ∈ surf2Edges N tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ v ∈ surf2Verts N tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2))) →
        (∀ E' ∈ surf2Edges m tris_sd,
          (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 1 ∨
          (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 2) ∧
        (∀ E' : Finset (Fin m),
          E' ∈ surf2BdryEdges m tris_sd ↔
            ∃ e ∈ surf2BdryEdges N tris, ∃ v ∈ e, E' = {bOf {v}, bOf e}) ∧
        (∀ q ∈ surf2Verts m tris_sd,
          let lkEdges := (tris_sd.filter (fun F => decide (q ∈ F))).map (fun F => F \ {q})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ E' ∈ surf2BdryEdges m tris_sd, q ∈ E') →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ E' ∈ surf2BdryEdges m tris_sd, q ∈ E') →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2))) :=
by
  intro N m tris bOf tris_sd hNodup hCard3 hInj hNodup_sd hMem_sd
  let D : Set (Finset (Fin N)) := {s : Finset (Fin N) | s.Nonempty ∧ ∃ f ∈ tris, s ⊆ f}

  
  have hReflTransSymm : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ {x y : α}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R hSym x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hSym _ _ hbc) ih

  have hPairErase : ∀ {α : Type} [DecidableEq α] {a b c : α},
      a ≠ b → a ≠ c → ({a, b} : Finset α) = {a, c} → b = c := by
    intro α _ a b c hab hac hEq
    have h1 : (({a, b} : Finset α).erase a) = (({a, c} : Finset α).erase a) :=
      congrArg (fun s => s.erase a) hEq
    rw [Finset.erase_insert (fun h => hab (Finset.mem_singleton.mp h)),
        Finset.erase_insert (fun h => hac (Finset.mem_singleton.mp h))] at h1
    exact Finset.singleton_injective h1

  have hSub2Of3 : ∀ {α : Type} [DecidableEq α] {a b c : α},
      a ≠ b → a ≠ c → b ≠ c → ∀ {E' : Finset α}, E'.card = 2 → E' ⊆ {a, b, c} →
      E' = {a, b} ∨ E' = {a, c} ∨ E' = {b, c} := by
    intro α _ a b c hab hac hbc E' hcard hsub
    by_cases ha : a ∈ E'
    · by_cases hb : b ∈ E'
      · left
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
        · rw [hcard, Finset.card_pair hab]
      · right; left
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          have hz3 := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
          rcases hz3 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz hb
          · exact Or.inr rfl
        · rw [Finset.card_pair hac, hcard]
    · right; right
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        have hz3 := hsub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
        rcases hz3 with rfl | rfl | rfl
        · exact absurd hz ha
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [Finset.card_pair hbc, hcard]

  have hSecondOfEdge : ∀ {e : Finset (Fin N)} {v : Fin N},
      e.card = 2 → v ∈ e → ∃ w : Fin N, v ≠ w ∧ e = {v, w} := by
    intro e v hcard hv
    have hc1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hcard]
    rcases Finset.card_eq_one.mp hc1 with ⟨w, hw_eq⟩
    have hw_mem : w ∈ e.erase v := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hvw : v ≠ w := (Finset.mem_erase.mp hw_mem).1.symm
    have he_eq : e = {v, w} := by
      calc e = insert v (e.erase v) := (Finset.insert_erase hv).symm
        _ = {v, w} := by rw [hw_eq]
    exact ⟨w, hvw, he_eq⟩

  have hOtherInTri : ∀ {f : Finset (Fin N)} {v : Fin N},
      f ∈ tris → v ∈ f → ∃ w ∈ f, v ≠ w := by
    intro f v hf hv
    have hc2 : (f.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hCard3 f hf]
    rcases Finset.card_pos.mp (by omega : 0 < (f.erase v).card) with ⟨w, hw⟩
    exact ⟨w, Finset.mem_of_mem_erase hw, (Finset.mem_erase.mp hw).1.symm⟩

  have hD_tri : ∀ {f : Finset (Fin N)}, f ∈ tris → f ∈ D := by
    intro f hf
    have hpos : 0 < f.card := by rw [hCard3 f hf]; omega
    exact ⟨Finset.card_pos.mp hpos, f, hf, Finset.Subset.rfl⟩

  have hD_vert : ∀ {v : Fin N}, v ∈ surf2Verts N tris → ({v} : Finset (Fin N)) ∈ D := by
    intro v hv
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨f, hf, hvf⟩
    exact ⟨Finset.singleton_nonempty v, f, hf, Finset.singleton_subset_iff.mpr hvf⟩

  have hD_in_tri : ∀ {f : Finset (Fin N)} {v : Fin N},
      f ∈ tris → v ∈ f → ({v} : Finset (Fin N)) ∈ D := by
    intro f v hf hvf
    exact ⟨Finset.singleton_nonempty v, f, hf, Finset.singleton_subset_iff.mpr hvf⟩

  have hD_pair_in_tri : ∀ {f : Finset (Fin N)} {x₀ x₁ : Fin N},
      f ∈ tris → x₀ ∈ f → x₁ ∈ f → ({x₀, x₁} : Finset (Fin N)) ∈ D := by
    intro f x₀ x₁ hf hx₀ hx₁
    exact ⟨⟨x₀, Finset.mem_insert_self x₀ {x₁}⟩, f, hf,
      Finset.insert_subset_iff.mpr ⟨hx₀, Finset.singleton_subset_iff.mpr hx₁⟩⟩

  have hD_edge : ∀ {e : Finset (Fin N)}, e ∈ surf2Edges N tris → e ∈ D ∧ e.card = 2 := by
    intro e he
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hcard, f, hf, hsub⟩
    exact ⟨⟨Finset.card_pos.mp (by omega), f, hf, hsub⟩, hcard⟩

  have hFlagOffDiag : ∀ F : Finset (Fin m),
      F ∈ tris_sd ↔
        ∃ f ∈ tris, ∃ p ∈ f.offDiag, F = {bOf {p.1}, bOf {p.1, p.2}, bOf f} := by
    intro F
    rw [hMem_sd F]
    constructor
    · rintro ⟨f, hf, x₀, x₁, x₂, h01, _, _, hf_eq, hF_eq⟩
      refine ⟨f, hf, (x₀, x₁), Finset.mem_offDiag.mpr ?_, hF_eq⟩
      rw [hf_eq]
      exact ⟨by simp only [Finset.mem_insert, true_or],
        by simp only [Finset.mem_insert, true_or, or_true], h01⟩
    · rintro ⟨f, hf, ⟨x₀, x₁⟩, hp, hF_eq⟩
      rcases Finset.mem_offDiag.mp hp with ⟨hx₀, hx₁, h01⟩
      have hx₁_er : x₁ ∈ f.erase x₀ := Finset.mem_erase.mpr ⟨h01.symm, hx₁⟩
      have hc1 : ((f.erase x₀).erase x₁).card = 1 := by
        rw [Finset.card_erase_of_mem hx₁_er, Finset.card_erase_of_mem hx₀, hCard3 f hf]
      rcases Finset.card_eq_one.mp hc1 with ⟨x₂, hx₂_eq⟩
      have hx₂_mem : x₂ ∈ (f.erase x₀).erase x₁ := by
        rw [hx₂_eq]; exact Finset.mem_singleton_self x₂
      have hx₂_ne1 : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_mem).1
      have hx₂_er0 : x₂ ∈ f.erase x₀ := (Finset.mem_erase.mp hx₂_mem).2
      have hx₂_ne0 : x₂ ≠ x₀ := (Finset.mem_erase.mp hx₂_er0).1
      have hf_eq : f = {x₀, x₁, x₂} := by
        calc f = insert x₀ (f.erase x₀) := (Finset.insert_erase hx₀).symm
          _ = insert x₀ (insert x₁ ((f.erase x₀).erase x₁)) := by rw [Finset.insert_erase hx₁_er]
          _ = {x₀, x₁, x₂} := by rw [hx₂_eq]
      exact ⟨f, hf, x₀, x₁, x₂, h01, hx₂_ne0.symm, hx₂_ne1.symm, hf_eq, hF_eq⟩

  
  have hPin1 : ∀ {f : Finset (Fin N)} {x₀ x₁ : Fin N} {s : Finset (Fin N)},
      f ∈ tris → (x₀, x₁) ∈ f.offDiag → s ∈ D → s.card = 1 →
      (bOf s ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) ↔ s = {x₀}) := by
    intro f x₀ x₁ s hf hp hsD hs1
    rcases Finset.mem_offDiag.mp hp with ⟨hx₀, hx₁, h01⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact hInj hsD (hD_in_tri hf hx₀) h
      · have hEq := hInj hsD (hD_pair_in_tri hf hx₀ hx₁) h
        have hc := congrArg Finset.card hEq
        rw [hs1, Finset.card_pair h01] at hc; omega
      · have hEq := hInj hsD (hD_tri hf) h
        have hc := congrArg Finset.card hEq
        rw [hs1, hCard3 f hf] at hc; omega
    · rintro rfl; exact Or.inl rfl

  have hPin2 : ∀ {f : Finset (Fin N)} {x₀ x₁ : Fin N} {s : Finset (Fin N)},
      f ∈ tris → (x₀, x₁) ∈ f.offDiag → s ∈ D → s.card = 2 →
      (bOf s ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) ↔ s = {x₀, x₁}) := by
    intro f x₀ x₁ s hf hp hsD hs2
    rcases Finset.mem_offDiag.mp hp with ⟨hx₀, hx₁, h01⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · have hEq := hInj hsD (hD_in_tri hf hx₀) h
        have hc := congrArg Finset.card hEq
        rw [hs2, Finset.card_singleton] at hc; omega
      · exact hInj hsD (hD_pair_in_tri hf hx₀ hx₁) h
      · have hEq := hInj hsD (hD_tri hf) h
        have hc := congrArg Finset.card hEq
        rw [hs2, hCard3 f hf] at hc; omega
    · rintro rfl; exact Or.inr (Or.inl rfl)

  have hPin3 : ∀ {f : Finset (Fin N)} {x₀ x₁ : Fin N} {s : Finset (Fin N)},
      f ∈ tris → (x₀, x₁) ∈ f.offDiag → s ∈ D → s.card = 3 →
      (bOf s ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) ↔ s = f) := by
    intro f x₀ x₁ s hf hp hsD hs3
    rcases Finset.mem_offDiag.mp hp with ⟨hx₀, hx₁, h01⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · have hEq := hInj hsD (hD_in_tri hf hx₀) h
        have hc := congrArg Finset.card hEq
        rw [hs3, Finset.card_singleton] at hc; omega
      · have hEq := hInj hsD (hD_pair_in_tri hf hx₀ hx₁) h
        have hc := congrArg Finset.card hEq
        rw [hs3, Finset.card_pair h01] at hc; omega
      · exact hInj hsD (hD_tri hf) h
    · rintro rfl; exact Or.inr (Or.inr rfl)

  have hPairInj : ∀ {s₁ s₂ t₁ t₂ : Finset (Fin N)},
      s₁ ∈ D → s₂ ∈ D → t₁ ∈ D → t₂ ∈ D →
      s₁.card < s₂.card → t₁.card < t₂.card →
      ({bOf s₁, bOf s₂} : Finset (Fin m)) = {bOf t₁, bOf t₂} →
      s₁ = t₁ ∧ s₂ = t₂ := by
    intro s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ hlt_s hlt_t hEq
    have hm_s1 : bOf s₁ ∈ ({bOf t₁, bOf t₂} : Finset (Fin m)) := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    have hm_s2 : bOf s₂ ∈ ({bOf t₁, bOf t₂} : Finset (Fin m)) := by
      rw [← hEq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    have hm_t1 : bOf t₁ ∈ ({bOf s₁, bOf s₂} : Finset (Fin m)) := by
      rw [hEq]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_s1 hm_s2 hm_t1
    have hs1_or : s₁ = t₁ ∨ s₁ = t₂ := hm_s1.imp (hInj hs₁ ht₁) (hInj hs₁ ht₂)
    have hs2_or : s₂ = t₁ ∨ s₂ = t₂ := hm_s2.imp (hInj hs₂ ht₁) (hInj hs₂ ht₂)
    have ht1_or : t₁ = s₁ ∨ t₁ = s₂ := hm_t1.imp (hInj ht₁ hs₁) (hInj ht₁ hs₂)
    rcases hs1_or with rfl | rfl
    · rcases hs2_or with rfl | rfl
      · omega
      · exact ⟨rfl, rfl⟩
    · rcases ht1_or with rfl | rfl <;> omega

  
  have hFilterLenToCard : ∀ {α : Type} [DecidableEq α] (L : List α) (hNd : L.Nodup)
      (P : α → Prop) [DecidablePred P],
      (L.filter (fun x => decide (P x))).length = (L.toFinset.filter P).card := by
    intro α _ L hNd P _
    rw [← List.toFinset_card_of_nodup (hNd.filter _)]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]

  
  let S₁ : Finset (Finset (Fin N)) := (surf2Verts N tris).image (fun v => ({v} : Finset (Fin N)))
  let S₂ : Finset (Finset (Fin N)) := surf2Edges N tris
  let S₃ : Finset (Finset (Fin N)) := tris.toFinset

  have hS₁_props : ∀ s ∈ S₁, s ∈ D ∧ s.card = 1 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨v, hv, rfl⟩
    exact ⟨hD_vert hv, Finset.card_singleton v⟩

  have hS₂_props : ∀ s ∈ S₂, s ∈ D ∧ s.card = 2 := fun s hs => hD_edge hs

  have hS₃_props : ∀ s ∈ S₃, s ∈ D ∧ s.card = 3 := by
    intro s hs
    have hm : s ∈ tris := List.mem_toFinset.mp hs
    exact ⟨hD_tri hm, hCard3 s hm⟩

  have hNe_sd : tris ≠ [] → tris_sd ≠ [] := by
    intro hNe
    rcases List.exists_mem_of_ne_nil tris hNe with ⟨f, hf⟩
    rcases Finset.card_eq_three.mp (hCard3 f hf) with ⟨x₀, x₁, x₂, h01, h02, h12, hf_eq⟩
    exact List.ne_nil_of_mem ((hMem_sd _).mpr ⟨f, hf, x₀, x₁, x₂, h01, h02, h12, hf_eq, rfl⟩)

  have hCard3_sd : ∀ F ∈ tris_sd, F.card = 3 := by
    intro F hF
    rcases (hFlagOffDiag F).mp hF with ⟨f, hf, ⟨x₀, x₁⟩, hp, rfl⟩
    rcases Finset.mem_offDiag.mp hp with ⟨hx₀, hx₁, h01⟩
    have hne12 : bOf {x₀} ≠ bOf {x₀, x₁} := by
      intro h
      have hc := congrArg Finset.card (hInj (hD_in_tri hf hx₀) (hD_pair_in_tri hf hx₀ hx₁) h)
      rw [Finset.card_singleton, Finset.card_pair h01] at hc; omega
    have hne13 : bOf {x₀} ≠ bOf f := by
      intro h
      have hc := congrArg Finset.card (hInj (hD_in_tri hf hx₀) (hD_tri hf) h)
      rw [Finset.card_singleton, hCard3 f hf] at hc; omega
    have hne23 : bOf {x₀, x₁} ≠ bOf f := by
      intro h
      have hc := congrArg Finset.card (hInj (hD_pair_in_tri hf hx₀ hx₁) (hD_tri hf) h)
      rw [Finset.card_pair h01, hCard3 f hf] at hc; omega
    have hnot1 : bOf {x₀} ∉ ({bOf {x₀, x₁}, bOf f} : Finset (Fin m)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne12, hne13⟩
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hne23]

  have hVertsEq_sd : surf2Verts m tris_sd = (S₁ ∪ S₂ ∪ S₃).image bOf := by
    ext q
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_union]
    constructor
    · rintro ⟨F, hF, hqF⟩
      rcases (hFlagOffDiag F).mp hF with ⟨f, hf, ⟨x₀, x₁⟩, hp, rfl⟩
      rcases Finset.mem_offDiag.mp hp with ⟨hx₀, hx₁, h01⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqF
      rcases hqF with rfl | rfl | rfl
      · refine ⟨{x₀}, Or.inl (Or.inl ?_), rfl⟩
        exact Finset.mem_image.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hx₀⟩, rfl⟩
      · refine ⟨{x₀, x₁}, Or.inl (Or.inr ?_), rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h01, f, hf,
          Finset.insert_subset_iff.mpr ⟨hx₀, Finset.singleton_subset_iff.mpr hx₁⟩⟩
      · exact ⟨f, Or.inr (List.mem_toFinset.mpr hf), rfl⟩
    · rintro ⟨s, (hs1 | hs2) | hs3, rfl⟩
      · rcases Finset.mem_image.mp hs1 with ⟨v, hv, rfl⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨f, hf, hvf⟩
        rcases hOtherInTri hf hvf with ⟨w, hwf, hvw⟩
        exact ⟨{bOf {v}, bOf {v, w}, bOf f},
          (hFlagOffDiag _).mpr ⟨f, hf, (v, w), Finset.mem_offDiag.mpr ⟨hvf, hwf, hvw⟩, rfl⟩,
          by simp only [Finset.mem_insert, true_or]⟩
      · simp only [S₂, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hs2
        rcases hs2 with ⟨hcard2, f, hf, hsub⟩
        rcases Finset.card_eq_two.mp hcard2 with ⟨x₀, x₁, h01, rfl⟩
        have hx₀ : x₀ ∈ f := hsub (Finset.mem_insert_self x₀ {x₁})
        have hx₁ : x₁ ∈ f := hsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x₁)))
        exact ⟨{bOf {x₀}, bOf {x₀, x₁}, bOf f},
          (hFlagOffDiag _).mpr ⟨f, hf, (x₀, x₁), Finset.mem_offDiag.mpr ⟨hx₀, hx₁, h01⟩, rfl⟩,
          by simp only [Finset.mem_insert, true_or, or_true]⟩
      · have hf : s ∈ tris := List.mem_toFinset.mp hs3
        rcases Finset.card_eq_three.mp (hCard3 s hf) with ⟨x₀, x₁, x₂, h01, h02, h12, hs_eq⟩
        exact ⟨{bOf {x₀}, bOf {x₀, x₁}, bOf s},
          (hMem_sd _).mpr ⟨s, hf, x₀, x₁, x₂, h01, h02, h12, hs_eq, rfl⟩,
          by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩

  have hVertsIff_sd : ∀ q : Fin m,
      q ∈ surf2Verts m tris_sd ↔
        (∃ v ∈ surf2Verts N tris, q = bOf {v}) ∨
        (∃ e ∈ surf2Edges N tris, q = bOf e) ∨
        (∃ f ∈ tris, q = bOf f) := by
    intro q
    rw [hVertsEq_sd, Finset.mem_image]
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨s, (hs1 | hs2) | hs3, rfl⟩
      · rcases Finset.mem_image.mp hs1 with ⟨v, hv, rfl⟩
        exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr (Or.inl ⟨s, hs2, rfl⟩)
      · exact Or.inr (Or.inr ⟨s, List.mem_toFinset.mp hs3, rfl⟩)
    · rintro (⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩ | ⟨f, hf, rfl⟩)
      · exact ⟨{v}, Or.inl (Or.inl (Finset.mem_image_of_mem _ hv)), rfl⟩
      · exact ⟨e, Or.inl (Or.inr he), rfl⟩
      · exact ⟨f, Or.inr (List.mem_toFinset.mpr hf), rfl⟩

  have hVertsCard_sd :
      (surf2Verts m tris_sd).card =
        (surf2Verts N tris).card + (surf2Edges N tris).card + tris.length := by
    have hDisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have hc1 := (hS₁_props s hs1).2
      have hc2 := (hS₂_props s hs2).2
      omega
    have hDisj13 : Disjoint S₁ S₃ := by
      rw [Finset.disjoint_left]
      intro s hs1 hs3
      have hc1 := (hS₁_props s hs1).2
      have hc3 := (hS₃_props s hs3).2
      omega
    have hDisj23 : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro s hs2 hs3
      have hc2 := (hS₂_props s hs2).2
      have hc3 := (hS₃_props s hs3).2
      omega
    have hInjS : Set.InjOn bOf ↑(S₁ ∪ S₂ ∪ S₃) := by
      refine hInj.mono (fun s hs => ?_)
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hs) with hs12 | hs3
      · rcases Finset.mem_union.mp hs12 with hs1 | hs2
        · exact (hS₁_props s hs1).1
        · exact (hS₂_props s hs2).1
      · exact (hS₃_props s hs3).1
    rw [hVertsEq_sd, Finset.card_image_of_injOn hInjS,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisj13, hDisj23⟩),
      Finset.card_union_of_disjoint hDisj12,
      Finset.card_image_of_injective _ Finset.singleton_injective,
      List.toFinset_card_of_nodup hNodup]

  have hTrisLen_sd : tris_sd.length = 6 * tris.length := by
    let flagOf : Finset (Fin N) → Fin N × Fin N → Finset (Fin m) :=
      fun f p => {bOf {p.1}, bOf {p.1, p.2}, bOf f}
    have hToFinEq : tris_sd.toFinset = S₃.biUnion (fun f => f.offDiag.image (flagOf f)) := by
      ext F
      simp only [List.mem_toFinset, hFlagOffDiag F, Finset.mem_biUnion, Finset.mem_image, S₃]
      constructor
      · rintro ⟨f, hf, p, hp, rfl⟩
        exact ⟨f, hf, p, hp, rfl⟩
      · rintro ⟨f, hf, p, hp, rfl⟩
        exact ⟨f, hf, p, hp, rfl⟩
    have hPW : (↑S₃ : Set (Finset (Fin N))).PairwiseDisjoint
        (fun f => f.offDiag.image (flagOf f)) := by
      intro f₁ hf₁ f₂ hf₂ hne
      refine Finset.disjoint_left.mpr (fun F hF₁ hF₂ => ?_)
      rcases Finset.mem_image.mp hF₁ with ⟨⟨x₀, x₁⟩, hp₁, rfl⟩
      rcases Finset.mem_image.mp hF₂ with ⟨⟨y₀, y₁⟩, hp₂, hEq⟩
      have hf₁_t : f₁ ∈ tris := List.mem_toFinset.mp (Finset.mem_coe.mp hf₁)
      have hf₂_t : f₂ ∈ tris := List.mem_toFinset.mp (Finset.mem_coe.mp hf₂)
      have hm3 : bOf f₁ ∈ flagOf f₂ (y₀, y₁) := by
        rw [hEq]; simp only [flagOf, Finset.mem_insert, Finset.mem_singleton, or_true]
      exact hne ((hPin3 hf₂_t hp₂ (hD_tri hf₁_t) (hCard3 f₁ hf₁_t)).mp hm3)
    have hCardEach : ∀ f ∈ S₃, (f.offDiag.image (flagOf f)).card = 6 := by
      intro f hf_S3
      have hf : f ∈ tris := List.mem_toFinset.mp hf_S3
      have hInjOff : Set.InjOn (flagOf f) ↑f.offDiag := by
        rintro ⟨x₀, x₁⟩ hp₁ ⟨y₀, y₁⟩ hp₂ hEq
        have hp₁' : (x₀, x₁) ∈ f.offDiag := Finset.mem_coe.mp hp₁
        have hp₂' : (y₀, y₁) ∈ f.offDiag := Finset.mem_coe.mp hp₂
        rcases Finset.mem_offDiag.mp hp₁' with ⟨hx₀, hx₁, h01⟩
        rcases Finset.mem_offDiag.mp hp₂' with ⟨hy₀, hy₁, h01'⟩
        have hm1 : bOf {x₀} ∈ flagOf f (y₀, y₁) := by
          rw [← hEq]; simp only [flagOf, Finset.mem_insert, true_or]
        have hm2 : bOf {x₀, x₁} ∈ flagOf f (y₀, y₁) := by
          rw [← hEq]; simp only [flagOf, Finset.mem_insert, true_or, or_true]
        have hEq1 : ({x₀} : Finset (Fin N)) = {y₀} :=
          (hPin1 hf hp₂' (hD_in_tri hf hx₀) (Finset.card_singleton x₀)).mp hm1
        have hx₀y₀ : x₀ = y₀ := Finset.singleton_injective hEq1
        subst hx₀y₀
        have hEq2 : ({x₀, x₁} : Finset (Fin N)) = {x₀, y₁} :=
          (hPin2 hf hp₂' (hD_pair_in_tri hf hx₀ hx₁) (Finset.card_pair h01)).mp hm2
        exact Prod.ext rfl (hPairErase h01 h01' hEq2)
      rw [Finset.card_image_of_injOn hInjOff, Finset.offDiag_card, hCard3 f hf]
    rw [← List.toFinset_card_of_nodup hNodup_sd, hToFinEq,
      Finset.card_biUnion hPW, Finset.sum_const_nat hCardEach,
      List.toFinset_card_of_nodup hNodup, Nat.mul_comm]

  
  let E₁₂ : Finset (Finset (Fin m)) :=
    S₂.biUnion (fun e => e.image (fun v => ({bOf {v}, bOf e} : Finset (Fin m))))
  let E₁₃ : Finset (Finset (Fin m)) :=
    S₃.biUnion (fun f => f.image (fun v => ({bOf {v}, bOf f} : Finset (Fin m))))
  let E₂₃ : Finset (Finset (Fin m)) :=
    S₃.biUnion (fun f => (f.powersetCard 2).image (fun e => ({bOf e, bOf f} : Finset (Fin m))))

  have hE₁₂_form : ∀ E' ∈ E₁₂, ∃ s₁ ∈ D, ∃ s₂ ∈ D, s₁.card = 1 ∧ s₂.card = 2 ∧ E' = {bOf s₁, bOf s₂} := by
    intro E' hE'
    rcases Finset.mem_biUnion.mp hE' with ⟨e, he, hE'_img⟩
    rcases Finset.mem_image.mp hE'_img with ⟨v, hve, rfl⟩
    obtain ⟨heD, he2⟩ := hD_edge he
    rcases heD with ⟨hne, f, hf, hef⟩
    exact ⟨{v}, hD_in_tri hf (hef hve), e, ⟨hne, f, hf, hef⟩, Finset.card_singleton v, he2, rfl⟩

  have hE₁₃_form : ∀ E' ∈ E₁₃, ∃ s₁ ∈ D, ∃ s₂ ∈ D, s₁.card = 1 ∧ s₂.card = 3 ∧ E' = {bOf s₁, bOf s₂} := by
    intro E' hE'
    rcases Finset.mem_biUnion.mp hE' with ⟨f, hfS, hE'_img⟩
    rcases Finset.mem_image.mp hE'_img with ⟨v, hvf, rfl⟩
    have hf : f ∈ tris := List.mem_toFinset.mp hfS
    exact ⟨{v}, hD_in_tri hf hvf, f, hD_tri hf, Finset.card_singleton v, hCard3 f hf, rfl⟩

  have hE₂₃_form : ∀ E' ∈ E₂₃, ∃ s₁ ∈ D, ∃ s₂ ∈ D, s₁.card = 2 ∧ s₂.card = 3 ∧ E' = {bOf s₁, bOf s₂} := by
    intro E' hE'
    rcases Finset.mem_biUnion.mp hE' with ⟨f, hfS, hE'_img⟩
    rcases Finset.mem_image.mp hE'_img with ⟨e, hep, rfl⟩
    have hf : f ∈ tris := List.mem_toFinset.mp hfS
    rcases Finset.mem_powersetCard.mp hep with ⟨hef, he2⟩
    exact ⟨e, ⟨Finset.card_pos.mp (by omega), f, hf, hef⟩, f, hD_tri hf, he2, hCard3 f hf, rfl⟩

  have hEdgesEq_sd : surf2Edges m tris_sd = E₁₂ ∪ E₁₃ ∪ E₂₃ := by
    ext E'
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hcard2, F, hF, hsub⟩
      rcases (hFlagOffDiag F).mp hF with ⟨f, hf, ⟨x₀, x₁⟩, hp, rfl⟩
      rcases Finset.mem_offDiag.mp hp with ⟨hx₀, hx₁, h01⟩
      have hne12 : bOf {x₀} ≠ bOf {x₀, x₁} := by
        intro h
        have hc := congrArg Finset.card (hInj (hD_in_tri hf hx₀) (hD_pair_in_tri hf hx₀ hx₁) h)
        rw [Finset.card_singleton, Finset.card_pair h01] at hc; omega
      have hne13 : bOf {x₀} ≠ bOf f := by
        intro h
        have hc := congrArg Finset.card (hInj (hD_in_tri hf hx₀) (hD_tri hf) h)
        rw [Finset.card_singleton, hCard3 f hf] at hc; omega
      have hne23 : bOf {x₀, x₁} ≠ bOf f := by
        intro h
        have hc := congrArg Finset.card (hInj (hD_pair_in_tri hf hx₀ hx₁) (hD_tri hf) h)
        rw [Finset.card_pair h01, hCard3 f hf] at hc; omega
      rcases hSub2Of3 hne12 hne13 hne23 hcard2 hsub with rfl | rfl | rfl
      · left; left
        have he_S2 : ({x₀, x₁} : Finset (Fin N)) ∈ S₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h01, f, hf,
            Finset.insert_subset_iff.mpr ⟨hx₀, Finset.singleton_subset_iff.mpr hx₁⟩⟩
        exact Finset.mem_biUnion.mpr ⟨{x₀, x₁}, he_S2,
          Finset.mem_image.mpr ⟨x₀, Finset.mem_insert_self x₀ {x₁}, rfl⟩⟩
      · left; right
        exact Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf,
          Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩⟩
      · right
        have hep : ({x₀, x₁} : Finset (Fin N)) ∈ f.powersetCard 2 :=
          Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset_iff.mpr ⟨hx₀, Finset.singleton_subset_iff.mpr hx₁⟩,
              Finset.card_pair h01⟩
        exact Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf,
          Finset.mem_image.mpr ⟨{x₀, x₁}, hep, rfl⟩⟩
    · rintro ((h12 | h13) | h23)
      · rcases Finset.mem_biUnion.mp h12 with ⟨e, he, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨v, hve, rfl⟩
        simp only [S₂, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨he2, f, hf, hef⟩
        rcases hSecondOfEdge he2 hve with ⟨w, hvw, rfl⟩
        have hvf : v ∈ f := hef (Finset.mem_insert_self v {w})
        have hwf : w ∈ f := hef (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self w)))
        have hne : bOf {v} ≠ bOf {v, w} := by
          intro h
          have hc := congrArg Finset.card (hInj (hD_in_tri hf hvf) (hD_pair_in_tri hf hvf hwf) h)
          rw [Finset.card_singleton, Finset.card_pair hvw] at hc; omega
        refine ⟨Finset.card_pair hne, {bOf {v}, bOf {v, w}, bOf f},
          (hFlagOffDiag _).mpr ⟨f, hf, (v, w), Finset.mem_offDiag.mpr ⟨hvf, hwf, hvw⟩, rfl⟩, ?_⟩
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_biUnion.mp h13 with ⟨f, hfS, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨v, hvf, rfl⟩
        have hf : f ∈ tris := List.mem_toFinset.mp hfS
        rcases hOtherInTri hf hvf with ⟨w, hwf, hvw⟩
        have hne : bOf {v} ≠ bOf f := by
          intro h
          have hc := congrArg Finset.card (hInj (hD_in_tri hf hvf) (hD_tri hf) h)
          rw [Finset.card_singleton, hCard3 f hf] at hc; omega
        refine ⟨Finset.card_pair hne, {bOf {v}, bOf {v, w}, bOf f},
          (hFlagOffDiag _).mpr ⟨f, hf, (v, w), Finset.mem_offDiag.mpr ⟨hvf, hwf, hvw⟩, rfl⟩, ?_⟩
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · rcases Finset.mem_biUnion.mp h23 with ⟨f, hfS, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨e, hep, rfl⟩
        have hf : f ∈ tris := List.mem_toFinset.mp hfS
        rcases Finset.mem_powersetCard.mp hep with ⟨hef, he2⟩
        rcases Finset.card_eq_two.mp he2 with ⟨x₀, x₁, h01, rfl⟩
        have hx₀ : x₀ ∈ f := hef (Finset.mem_insert_self x₀ {x₁})
        have hx₁ : x₁ ∈ f := hef (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x₁)))
        have hne : bOf {x₀, x₁} ≠ bOf f := by
          intro h
          have hc := congrArg Finset.card (hInj (hD_pair_in_tri hf hx₀ hx₁) (hD_tri hf) h)
          rw [Finset.card_pair h01, hCard3 f hf] at hc; omega
        refine ⟨Finset.card_pair hne, {bOf {x₀}, bOf {x₀, x₁}, bOf f},
          (hFlagOffDiag _).mpr ⟨f, hf, (x₀, x₁), Finset.mem_offDiag.mpr ⟨hx₀, hx₁, h01⟩, rfl⟩, ?_⟩
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

  have hEdgesCard_sd : (surf2Edges m tris_sd).card = 2 * (surf2Edges N tris).card + 6 * tris.length := by
    have hDisj12_13 : Disjoint E₁₂ E₁₃ := by
      rw [Finset.disjoint_left]
      intro E' h12 h13
      rcases hE₁₂_form E' h12 with ⟨s₁, hs₁, s₂, hs₂, hc1, hc2, rfl⟩
      rcases hE₁₃_form _ h13 with ⟨t₁, ht₁, t₂, ht₂, hd1, hd2, hEq⟩
      have h := (hPairInj hs₁ hs₂ ht₁ ht₂ (by omega) (by omega) hEq).2
      rw [h, hd2] at hc2; omega
    have hDisj12_23 : Disjoint E₁₂ E₂₃ := by
      rw [Finset.disjoint_left]
      intro E' h12 h23
      rcases hE₁₂_form E' h12 with ⟨s₁, hs₁, s₂, hs₂, hc1, hc2, rfl⟩
      rcases hE₂₃_form _ h23 with ⟨t₁, ht₁, t₂, ht₂, hd1, hd2, hEq⟩
      have h := (hPairInj hs₁ hs₂ ht₁ ht₂ (by omega) (by omega) hEq).1
      rw [h, hd1] at hc1; omega
    have hDisj13_23 : Disjoint E₁₃ E₂₃ := by
      rw [Finset.disjoint_left]
      intro E' h13 h23
      rcases hE₁₃_form E' h13 with ⟨s₁, hs₁, s₂, hs₂, hc1, hc2, rfl⟩
      rcases hE₂₃_form _ h23 with ⟨t₁, ht₁, t₂, ht₂, hd1, hd2, hEq⟩
      have h := (hPairInj hs₁ hs₂ ht₁ ht₂ (by omega) (by omega) hEq).1
      rw [h, hd1] at hc1; omega
    have hCard12 : E₁₂.card = 2 * (surf2Edges N tris).card := by
      have hPW : (↑S₂ : Set (Finset (Fin N))).PairwiseDisjoint
          (fun e => e.image (fun v => ({bOf {v}, bOf e} : Finset (Fin m)))) := by
        intro e₁ he₁ e₂ he₂ hne
        refine Finset.disjoint_left.mpr (fun E' h₁ h₂ => ?_)
        rcases Finset.mem_image.mp h₁ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨v₂, hv₂, hEq⟩
        obtain ⟨he₁D, he₁2⟩ := hD_edge (Finset.mem_coe.mp he₁)
        obtain ⟨he₂D, he₂2⟩ := hD_edge (Finset.mem_coe.mp he₂)
        rcases he₁D with ⟨hne₁, f₁, hf₁, hsub₁⟩
        rcases he₂D with ⟨hne₂, f₂, hf₂, hsub₂⟩
        exact hne (hPairInj (hD_in_tri hf₁ (hsub₁ hv₁)) ⟨hne₁, f₁, hf₁, hsub₁⟩
          (hD_in_tri hf₂ (hsub₂ hv₂)) ⟨hne₂, f₂, hf₂, hsub₂⟩
          (by rw [Finset.card_singleton, he₁2]; omega)
          (by rw [Finset.card_singleton, he₂2]; omega) hEq.symm).2
      have hEach : ∀ e ∈ S₂, (e.image (fun v => ({bOf {v}, bOf e} : Finset (Fin m)))).card = 2 := by
        intro e he
        obtain ⟨heD, he2⟩ := hD_edge he
        rcases heD with ⟨hne_e, f, hf, hsub⟩
        have hInjE : Set.InjOn (fun v => ({bOf {v}, bOf e} : Finset (Fin m))) ↑e := by
          intro v₁ hv₁ v₂ hv₂ hEq
          have h1 := (hPairInj (hD_in_tri hf (hsub (Finset.mem_coe.mp hv₁))) ⟨hne_e, f, hf, hsub⟩
            (hD_in_tri hf (hsub (Finset.mem_coe.mp hv₂))) ⟨hne_e, f, hf, hsub⟩
            (by rw [Finset.card_singleton, he2]; omega)
            (by rw [Finset.card_singleton, he2]; omega) hEq).1
          exact Finset.singleton_injective h1
        rw [Finset.card_image_of_injOn hInjE, he2]
      rw [Finset.card_biUnion hPW, Finset.sum_const_nat hEach, Nat.mul_comm]
    have hCard13 : E₁₃.card = 3 * tris.length := by
      have hPW : (↑S₃ : Set (Finset (Fin N))).PairwiseDisjoint
          (fun f => f.image (fun v => ({bOf {v}, bOf f} : Finset (Fin m)))) := by
        intro f₁ hf₁ f₂ hf₂ hne
        refine Finset.disjoint_left.mpr (fun E' h₁ h₂ => ?_)
        rcases Finset.mem_image.mp h₁ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨v₂, hv₂, hEq⟩
        have hf₁_t : f₁ ∈ tris := List.mem_toFinset.mp (Finset.mem_coe.mp hf₁)
        have hf₂_t : f₂ ∈ tris := List.mem_toFinset.mp (Finset.mem_coe.mp hf₂)
        exact hne (hPairInj (hD_in_tri hf₁_t hv₁) (hD_tri hf₁_t)
          (hD_in_tri hf₂_t hv₂) (hD_tri hf₂_t)
          (by rw [Finset.card_singleton, hCard3 f₁ hf₁_t]; omega)
          (by rw [Finset.card_singleton, hCard3 f₂ hf₂_t]; omega) hEq.symm).2
      have hEach : ∀ f ∈ S₃, (f.image (fun v => ({bOf {v}, bOf f} : Finset (Fin m)))).card = 3 := by
        intro f hfS
        have hf : f ∈ tris := List.mem_toFinset.mp hfS
        have hInjF : Set.InjOn (fun v => ({bOf {v}, bOf f} : Finset (Fin m))) ↑f := by
          intro v₁ hv₁ v₂ hv₂ hEq
          have h1 := (hPairInj (hD_in_tri hf (Finset.mem_coe.mp hv₁)) (hD_tri hf)
            (hD_in_tri hf (Finset.mem_coe.mp hv₂)) (hD_tri hf)
            (by rw [Finset.card_singleton, hCard3 f hf]; omega)
            (by rw [Finset.card_singleton, hCard3 f hf]; omega) hEq).1
          exact Finset.singleton_injective h1
        rw [Finset.card_image_of_injOn hInjF, hCard3 f hf]
      rw [Finset.card_biUnion hPW, Finset.sum_const_nat hEach,
        List.toFinset_card_of_nodup hNodup, Nat.mul_comm]
    have hCard23 : E₂₃.card = 3 * tris.length := by
      have hPW : (↑S₃ : Set (Finset (Fin N))).PairwiseDisjoint
          (fun f => (f.powersetCard 2).image (fun e => ({bOf e, bOf f} : Finset (Fin m)))) := by
        intro f₁ hf₁ f₂ hf₂ hne
        refine Finset.disjoint_left.mpr (fun E' h₁ h₂ => ?_)
        rcases Finset.mem_image.mp h₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨e₂, he₂, hEq⟩
        have hf₁_t : f₁ ∈ tris := List.mem_toFinset.mp (Finset.mem_coe.mp hf₁)
        have hf₂_t : f₂ ∈ tris := List.mem_toFinset.mp (Finset.mem_coe.mp hf₂)
        rcases Finset.mem_powersetCard.mp he₁ with ⟨hef₁, he₁2⟩
        rcases Finset.mem_powersetCard.mp he₂ with ⟨hef₂, he₂2⟩
        exact hne (hPairInj ⟨Finset.card_pos.mp (by omega), f₁, hf₁_t, hef₁⟩ (hD_tri hf₁_t)
          ⟨Finset.card_pos.mp (by omega), f₂, hf₂_t, hef₂⟩ (hD_tri hf₂_t)
          (by rw [he₁2, hCard3 f₁ hf₁_t]; omega)
          (by rw [he₂2, hCard3 f₂ hf₂_t]; omega) hEq.symm).2
      have hEach : ∀ f ∈ S₃,
          ((f.powersetCard 2).image (fun e => ({bOf e, bOf f} : Finset (Fin m)))).card = 3 := by
        intro f hfS
        have hf : f ∈ tris := List.mem_toFinset.mp hfS
        have hInjP : Set.InjOn (fun e => ({bOf e, bOf f} : Finset (Fin m))) ↑(f.powersetCard 2) := by
          intro e₁ he₁ e₂ he₂ hEq
          rcases Finset.mem_powersetCard.mp (Finset.mem_coe.mp he₁) with ⟨hef₁, he₁2⟩
          rcases Finset.mem_powersetCard.mp (Finset.mem_coe.mp he₂) with ⟨hef₂, he₂2⟩
          exact (hPairInj ⟨Finset.card_pos.mp (by omega), f, hf, hef₁⟩ (hD_tri hf)
            ⟨Finset.card_pos.mp (by omega), f, hf, hef₂⟩ (hD_tri hf)
            (by rw [he₁2, hCard3 f hf]; omega)
            (by rw [he₂2, hCard3 f hf]; omega) hEq).1
        rw [Finset.card_image_of_injOn hInjP, Finset.card_powersetCard, hCard3 f hf]
        rfl
      rw [Finset.card_biUnion hPW, Finset.sum_const_nat hEach,
        List.toFinset_card_of_nodup hNodup, Nat.mul_comm]
    rw [hEdgesEq_sd,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisj12_23, hDisj13_23⟩),
      Finset.card_union_of_disjoint hDisj12_13, hCard12, hCard13, hCard23]
    omega

  have hEuler_eq :
      ((surf2Verts m tris_sd).card : ℤ) - ((surf2Edges m tris_sd).card : ℤ) + (tris_sd.length : ℤ) =
        ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) := by
    rw [hVertsCard_sd, hEdgesCard_sd, hTrisLen_sd]
    push_cast
    ring

  
  have hMult_E₁₂ : ∀ e ∈ S₂, ∀ v ∈ e,
      (tris_sd.filter (fun F => decide (({bOf {v}, bOf e} : Finset (Fin m)) ⊆ F))).length =
        (tris.filter (fun f => decide (e ⊆ f))).length := by
    intro e he v hve
    obtain ⟨heD, he2⟩ := hD_edge he
    rcases heD with ⟨hne_e, f₀, hf₀, hef₀⟩
    have hvD : ({v} : Finset (Fin N)) ∈ D := hD_in_tri hf₀ (hef₀ hve)
    have heD' : e ∈ D := ⟨hne_e, f₀, hf₀, hef₀⟩
    rcases hSecondOfEdge he2 hve with ⟨w, hvw, he_vw⟩
    rw [hFilterLenToCard tris_sd hNodup_sd, hFilterLenToCard tris hNodup]
    have hSetEq : tris_sd.toFinset.filter (fun F => ({bOf {v}, bOf e} : Finset (Fin m)) ⊆ F) =
        (S₃.filter (fun f => e ⊆ f)).image (fun f => ({bOf {v}, bOf e, bOf f} : Finset (Fin m))) := by
      ext F
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, S₃]
      constructor
      · rintro ⟨hF, hsub⟩
        rcases (hFlagOffDiag F).mp hF with ⟨f, hf, ⟨x₀, x₁⟩, hp, rfl⟩
        have hm1 : bOf {v} ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) :=
          hsub (Finset.mem_insert_self _ _)
        have hm2 : bOf e ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) :=
          hsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        have hv_eq : ({v} : Finset (Fin N)) = {x₀} :=
          (hPin1 hf hp hvD (Finset.card_singleton v)).mp hm1
        have he_eq : e = {x₀, x₁} := (hPin2 hf hp heD' he2).mp hm2
        rcases Finset.mem_offDiag.mp hp with ⟨hx₀, hx₁, _⟩
        refine ⟨f, ⟨hf, ?_⟩, ?_⟩
        · rw [he_eq]
          exact Finset.insert_subset_iff.mpr ⟨hx₀, Finset.singleton_subset_iff.mpr hx₁⟩
        · rw [hv_eq, he_eq]
      · rintro ⟨f, ⟨hf, hef⟩, rfl⟩
        have hvf : v ∈ f := hef hve
        have hwf : w ∈ f := hef (by rw [he_vw]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self w)))
        refine ⟨(hFlagOffDiag _).mpr ⟨f, hf, (v, w), Finset.mem_offDiag.mpr ⟨hvf, hwf, hvw⟩, ?_⟩, ?_⟩
        · rw [he_vw]
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
    have hInjImg : Set.InjOn (fun f => ({bOf {v}, bOf e, bOf f} : Finset (Fin m)))
        ↑(S₃.filter (fun f => e ⊆ f)) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      dsimp only at hEq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hf₁) with ⟨hf₁S, hef₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hf₂) with ⟨hf₂S, hef₂⟩
      have hf₁_t : f₁ ∈ tris := List.mem_toFinset.mp hf₁S
      have hf₂_t : f₂ ∈ tris := List.mem_toFinset.mp hf₂S
      have hvf₂ : v ∈ f₂ := hef₂ hve
      have hwf₂ : w ∈ f₂ := hef₂ (by rw [he_vw]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self w)))
      have hp₂ : (v, w) ∈ f₂.offDiag := Finset.mem_offDiag.mpr ⟨hvf₂, hwf₂, hvw⟩
      have hm3 : bOf f₁ ∈ ({bOf {v}, bOf {v, w}, bOf f₂} : Finset (Fin m)) := by
        rw [← he_vw, ← hEq]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
      exact (hPin3 hf₂_t hp₂ (hD_tri hf₁_t) (hCard3 f₁ hf₁_t)).mp hm3
    rw [hSetEq, Finset.card_image_of_injOn hInjImg]

  have hMult_E₁₃ : ∀ E' ∈ E₁₃, (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 2 := by
    intro E' hE'
    rcases Finset.mem_biUnion.mp hE' with ⟨f₀, hf₀S, hImg⟩
    rcases Finset.mem_image.mp hImg with ⟨v, hvf₀, rfl⟩
    have hf₀ : f₀ ∈ tris := List.mem_toFinset.mp hf₀S
    rw [hFilterLenToCard tris_sd hNodup_sd]
    have hSetEq : tris_sd.toFinset.filter (fun F => ({bOf {v}, bOf f₀} : Finset (Fin m)) ⊆ F) =
        (f₀.erase v).image (fun w => ({bOf {v}, bOf {v, w}, bOf f₀} : Finset (Fin m))) := by
      ext F
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hF, hsub⟩
        rcases (hFlagOffDiag F).mp hF with ⟨f, hf, ⟨x₀, x₁⟩, hp, rfl⟩
        have hm1 : bOf {v} ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) :=
          hsub (Finset.mem_insert_self _ _)
        have hm3 : bOf f₀ ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) :=
          hsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        have hv_eq : ({v} : Finset (Fin N)) = {x₀} :=
          (hPin1 hf hp (hD_in_tri hf₀ hvf₀) (Finset.card_singleton v)).mp hm1
        have vx₀ : v = x₀ := Finset.singleton_injective hv_eq
        have hf_eq : f₀ = f := (hPin3 hf hp (hD_tri hf₀) (hCard3 f₀ hf₀)).mp hm3
        subst vx₀; subst hf_eq
        rcases Finset.mem_offDiag.mp hp with ⟨_, hx₁, h01⟩
        exact ⟨x₁, ⟨h01.symm, hx₁⟩, rfl⟩
      · rintro ⟨w, ⟨hwv, hwf₀⟩, rfl⟩
        refine ⟨(hFlagOffDiag _).mpr ⟨f₀, hf₀, (v, w), Finset.mem_offDiag.mpr ⟨hvf₀, hwf₀, hwv.symm⟩, rfl⟩, ?_⟩
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    have hInjW : Set.InjOn (fun w => ({bOf {v}, bOf {v, w}, bOf f₀} : Finset (Fin m)))
        ↑(f₀.erase v) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      dsimp only at hEq
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hw₁) with ⟨hw₁v, hw₁f⟩
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hw₂) with ⟨hw₂v, hw₂f⟩
      have hp₂ : (v, w₂) ∈ f₀.offDiag := Finset.mem_offDiag.mpr ⟨hvf₀, hw₂f, hw₂v.symm⟩
      have hm2 : bOf {v, w₁} ∈ ({bOf {v}, bOf {v, w₂}, bOf f₀} : Finset (Fin m)) := by
        rw [← hEq]; simp only [Finset.mem_insert, true_or, or_true]
      have hPairEq : ({v, w₁} : Finset (Fin N)) = {v, w₂} :=
        (hPin2 hf₀ hp₂ (hD_pair_in_tri hf₀ hvf₀ hw₁f) (Finset.card_pair hw₁v.symm)).mp hm2
      exact hPairErase hw₁v.symm hw₂v.symm hPairEq
    rw [hSetEq, Finset.card_image_of_injOn hInjW, Finset.card_erase_of_mem hvf₀, hCard3 f₀ hf₀]

  have hMult_E₂₃ : ∀ E' ∈ E₂₃, (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 2 := by
    intro E' hE'
    rcases Finset.mem_biUnion.mp hE' with ⟨f₀, hf₀S, hImg⟩
    rcases Finset.mem_image.mp hImg with ⟨e, hep, rfl⟩
    have hf₀ : f₀ ∈ tris := List.mem_toFinset.mp hf₀S
    rcases Finset.mem_powersetCard.mp hep with ⟨hef₀, he2⟩
    have heD : e ∈ D := ⟨Finset.card_pos.mp (by omega), f₀, hf₀, hef₀⟩
    rw [hFilterLenToCard tris_sd hNodup_sd]
    have hSetEq : tris_sd.toFinset.filter (fun F => ({bOf e, bOf f₀} : Finset (Fin m)) ⊆ F) =
        e.image (fun u => ({bOf {u}, bOf e, bOf f₀} : Finset (Fin m))) := by
      ext F
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨hF, hsub⟩
        rcases (hFlagOffDiag F).mp hF with ⟨f, hf, ⟨x₀, x₁⟩, hp, rfl⟩
        have hm2 : bOf e ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) :=
          hsub (Finset.mem_insert_self _ _)
        have hm3 : bOf f₀ ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin m)) :=
          hsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        have he_eq : e = {x₀, x₁} := (hPin2 hf hp heD he2).mp hm2
        have hf_eq : f₀ = f := (hPin3 hf hp (hD_tri hf₀) (hCard3 f₀ hf₀)).mp hm3
        subst hf_eq
        refine ⟨x₀, ?_, by rw [he_eq]⟩
        rw [he_eq]; exact Finset.mem_insert_self x₀ {x₁}
      · rintro ⟨u, hue, rfl⟩
        rcases hSecondOfEdge he2 hue with ⟨w, huw, he_uw⟩
        have huf₀ : u ∈ f₀ := hef₀ hue
        have hwf₀ : w ∈ f₀ := hef₀ (by rw [he_uw]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self w)))
        refine ⟨(hFlagOffDiag _).mpr ⟨f₀, hf₀, (u, w), Finset.mem_offDiag.mpr ⟨huf₀, hwf₀, huw⟩, ?_⟩, ?_⟩
        · rw [he_uw]
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    have hInjU : Set.InjOn (fun u => ({bOf {u}, bOf e, bOf f₀} : Finset (Fin m))) ↑e := by
      intro u₁ hu₁ u₂ hu₂ hEq
      dsimp only at hEq
      have hu₁e : u₁ ∈ e := Finset.mem_coe.mp hu₁
      have hu₂e : u₂ ∈ e := Finset.mem_coe.mp hu₂
      rcases hSecondOfEdge he2 hu₂e with ⟨w₂, hu₂w₂, he_eq⟩
      have hu₂f₀ : u₂ ∈ f₀ := hef₀ hu₂e
      have hw₂f₀ : w₂ ∈ f₀ := hef₀ (by rw [he_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self w₂)))
      have hp₂ : (u₂, w₂) ∈ f₀.offDiag := Finset.mem_offDiag.mpr ⟨hu₂f₀, hw₂f₀, hu₂w₂⟩
      have hm1 : bOf {u₁} ∈ ({bOf {u₂}, bOf {u₂, w₂}, bOf f₀} : Finset (Fin m)) := by
        rw [← he_eq, ← hEq]; simp only [Finset.mem_insert, true_or]
      exact Finset.singleton_injective
        ((hPin1 hf₀ hp₂ (hD_in_tri hf₀ (hef₀ hu₁e)) (Finset.card_singleton u₁)).mp hm1)
    rw [hSetEq, Finset.card_image_of_injOn hInjU, he2]

  have hMult2_sd :
      (∀ e ∈ surf2Edges N tris, (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
      ∀ E' ∈ surf2Edges m tris_sd, (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 2 := by
    intro hAll2 E' hE'
    rw [hEdgesEq_sd] at hE'
    rcases Finset.mem_union.mp hE' with h1213 | h23
    · rcases Finset.mem_union.mp h1213 with h12 | h13
      · rcases Finset.mem_biUnion.mp h12 with ⟨e, he, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨v, hve, rfl⟩
        rw [hMult_E₁₂ e he v hve]
        exact hAll2 e he
      · exact hMult_E₁₃ E' h13
    · exact hMult_E₂₃ E' h23

  have hMult12_sd :
      (∀ e ∈ surf2Edges N tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
      ∀ E' ∈ surf2Edges m tris_sd,
        (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 1 ∨
        (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 2 := by
    intro hAll12 E' hE'
    rw [hEdgesEq_sd] at hE'
    rcases Finset.mem_union.mp hE' with h1213 | h23
    · rcases Finset.mem_union.mp h1213 with h12 | h13
      · rcases Finset.mem_biUnion.mp h12 with ⟨e, he, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨v, hve, rfl⟩
        rw [hMult_E₁₂ e he v hve]
        exact hAll12 e he
      · exact Or.inr (hMult_E₁₃ E' h13)
    · exact Or.inr (hMult_E₂₃ E' h23)

  have hBdry_sd : ∀ E' : Finset (Fin m),
      E' ∈ surf2BdryEdges m tris_sd ↔
        ∃ e ∈ surf2BdryEdges N tris, ∃ v ∈ e, E' = {bOf {v}, bOf e} := by
    intro E'
    simp only [surf2BdryEdges, Finset.mem_filter]
    constructor
    · rintro ⟨hE'_ed, hlen1⟩
      rw [hEdgesEq_sd] at hE'_ed
      rcases Finset.mem_union.mp hE'_ed with h1213 | h23
      · rcases Finset.mem_union.mp h1213 with h12 | h13
        · rcases Finset.mem_biUnion.mp h12 with ⟨e, he, hImg⟩
          rcases Finset.mem_image.mp hImg with ⟨v, hve, rfl⟩
          rw [hMult_E₁₂ e he v hve] at hlen1
          exact ⟨e, ⟨he, hlen1⟩, v, hve, rfl⟩
        · rw [hMult_E₁₃ E' h13] at hlen1; omega
      · rw [hMult_E₂₃ E' h23] at hlen1; omega
    · rintro ⟨e, ⟨he, hlen1⟩, v, hve, rfl⟩
      have h12 : ({bOf {v}, bOf e} : Finset (Fin m)) ∈ E₁₂ :=
        Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr ⟨v, hve, rfl⟩⟩
      refine ⟨?_, ?_⟩
      · rw [hEdgesEq_sd]; exact Finset.mem_union_left _ (Finset.mem_union_left _ h12)
      · rw [hMult_E₁₂ e he v hve]; exact hlen1

  have hBdryNe_sd : (surf2BdryEdges N tris).Nonempty → (surf2BdryEdges m tris_sd).Nonempty := by
    rintro ⟨e, he⟩
    have he2 : e.card = 2 := (hD_edge (Finset.mem_filter.mp he).1).2
    rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨v, hve⟩
    exact ⟨{bOf {v}, bOf e}, (hBdry_sd _).mpr ⟨e, he, v, hve, rfl⟩⟩

  have hConn_sd : IsSimpleGraphConn (surf2Verts N tris) tris →
      IsSimpleGraphConn (surf2Verts m tris_sd) tris_sd := by
    rintro ⟨⟨v₀, hv₀⟩, hWalk⟩
    let R_N : Fin N → Fin N → Prop := fun a b => ∃ f ∈ tris, a ∈ f ∧ b ∈ f
    let R_sd : Fin m → Fin m → Prop := fun a' b' => ∃ F ∈ tris_sd, a' ∈ F ∧ b' ∈ F
    have hSym_sd : ∀ a' b', R_sd a' b' → R_sd b' a' :=
      fun _ _ ⟨F, hF, ha, hb⟩ => ⟨F, hF, hb, ha⟩
    have hLiftStep : ∀ a b : Fin N, R_N a b → Relation.ReflTransGen R_sd (bOf {a}) (bOf {b}) := by
      rintro a b ⟨f, hf, ha, hb⟩
      by_cases hab : a = b
      · subst hab; exact Relation.ReflTransGen.refl
      · have hF₁ : ({bOf {a}, bOf {a, b}, bOf f} : Finset (Fin m)) ∈ tris_sd :=
          (hFlagOffDiag _).mpr ⟨f, hf, (a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
        have hF₂ : ({bOf {b}, bOf {b, a}, bOf f} : Finset (Fin m)) ∈ tris_sd :=
          (hFlagOffDiag _).mpr ⟨f, hf, (b, a), Finset.mem_offDiag.mpr ⟨hb, ha, Ne.symm hab⟩, rfl⟩
        have hStep1 : R_sd (bOf {a}) (bOf f) :=
          ⟨_, hF₁, by simp only [Finset.mem_insert, true_or],
            by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩
        have hStep2 : R_sd (bOf f) (bOf {b}) :=
          ⟨_, hF₂, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
            by simp only [Finset.mem_insert, true_or]⟩
        exact Relation.ReflTransGen.head hStep1 (Relation.ReflTransGen.single hStep2)
    have hLiftWalk : ∀ a b : Fin N, Relation.ReflTransGen R_N a b →
        Relation.ReflTransGen R_sd (bOf {a}) (bOf {b}) := by
      intro a b hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hstep _ ih => exact Relation.ReflTransGen.trans (hLiftStep _ _ hstep) ih
    have hSnap : ∀ q ∈ surf2Verts m tris_sd,
        ∃ x ∈ surf2Verts N tris, Relation.ReflTransGen R_sd q (bOf {x}) := by
      intro q hq
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨F, hF, hqF⟩
      rcases (hFlagOffDiag F).mp hF with ⟨f, hf, ⟨x₀, x₁⟩, hp, rfl⟩
      rcases Finset.mem_offDiag.mp hp with ⟨hx₀, _, _⟩
      refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hx₀⟩, ?_⟩
      exact Relation.ReflTransGen.single ⟨_, hF, hqF, by simp only [Finset.mem_insert, true_or]⟩
    refine ⟨⟨bOf {v₀}, (hVertsIff_sd _).mpr (Or.inl ⟨v₀, hv₀, rfl⟩)⟩, ?_⟩
    intro q₁ hq₁ q₂ hq₂
    rcases hSnap q₁ hq₁ with ⟨x₁, hx₁, hw₁⟩
    rcases hSnap q₂ hq₂ with ⟨x₂, hx₂, hw₂⟩
    exact Relation.ReflTransGen.trans hw₁
      (Relation.ReflTransGen.trans (hLiftWalk x₁ x₂ (hWalk x₁ hx₁ x₂ hx₂))
        (hReflTransSymm hSym_sd hw₂))

  have hBdryConn_sd :
      (∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v) →
      ∀ u' : Fin m, (∃ E' ∈ surf2BdryEdges m tris_sd, u' ∈ E') →
        ∀ v' : Fin m, (∃ E' ∈ surf2BdryEdges m tris_sd, v' ∈ E') →
          Relation.ReflTransGen (fun a b => ∃ E' ∈ surf2BdryEdges m tris_sd, a ∈ E' ∧ b ∈ E') u' v' := by
    intro hBWalk u' hu' v' hv'
    let B_N : Fin N → Fin N → Prop := fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e
    let B_sd : Fin m → Fin m → Prop := fun a' b' => ∃ E' ∈ surf2BdryEdges m tris_sd, a' ∈ E' ∧ b' ∈ E'
    have hSymB : ∀ a' b', B_sd a' b' → B_sd b' a' :=
      fun _ _ ⟨E', hE', ha, hb⟩ => ⟨E', hE', hb, ha⟩
    have hLiftStep : ∀ a b : Fin N, B_N a b → Relation.ReflTransGen B_sd (bOf {a}) (bOf {b}) := by
      rintro a b ⟨e, heb, ha, hb⟩
      have hEa : ({bOf {a}, bOf e} : Finset (Fin m)) ∈ surf2BdryEdges m tris_sd :=
        (hBdry_sd _).mpr ⟨e, heb, a, ha, rfl⟩
      have hEb : ({bOf {b}, bOf e} : Finset (Fin m)) ∈ surf2BdryEdges m tris_sd :=
        (hBdry_sd _).mpr ⟨e, heb, b, hb, rfl⟩
      have hStep1 : B_sd (bOf {a}) (bOf e) :=
        ⟨_, hEa, by simp only [Finset.mem_insert, true_or],
          by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩
      have hStep2 : B_sd (bOf e) (bOf {b}) :=
        ⟨_, hEb, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
          by simp only [Finset.mem_insert, true_or]⟩
      exact Relation.ReflTransGen.head hStep1 (Relation.ReflTransGen.single hStep2)
    have hLiftWalk : ∀ a b : Fin N, Relation.ReflTransGen B_N a b →
        Relation.ReflTransGen B_sd (bOf {a}) (bOf {b}) := by
      intro a b hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hstep _ ih => exact Relation.ReflTransGen.trans (hLiftStep _ _ hstep) ih
    rcases hu' with ⟨E'₁, hE'₁, hu'₁⟩
    rcases (hBdry_sd E'₁).mp hE'₁ with ⟨e₁, he₁, w₁, hw₁, rfl⟩
    rcases hv' with ⟨E'₂, hE'₂, hv'₂⟩
    rcases (hBdry_sd E'₂).mp hE'₂ with ⟨e₂, he₂, w₂, hw₂, rfl⟩
    have hSnap₁ : Relation.ReflTransGen B_sd u' (bOf {w₁}) :=
      Relation.ReflTransGen.single ⟨_, hE'₁, hu'₁, by simp only [Finset.mem_insert, true_or]⟩
    have hSnap₂ : Relation.ReflTransGen B_sd v' (bOf {w₂}) :=
      Relation.ReflTransGen.single ⟨_, hE'₂, hv'₂, by simp only [Finset.mem_insert, true_or]⟩
    exact Relation.ReflTransGen.trans hSnap₁
      (Relation.ReflTransGen.trans
        (hLiftWalk w₁ w₂ (hBWalk w₁ ⟨e₁, he₁, hw₁⟩ w₂ ⟨e₂, he₂, hw₂⟩))
        (hReflTransSymm hSymB hSnap₂))

  
  have hUnivLkVert : ∀ (K_n : ℕ) (L : List (Finset (Fin K_n))) (q u : Fin K_n),
      let lkEdges := (L.filter (fun F => decide (q ∈ F))).map (fun F => F \ {q})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      u ∈ lkVerts ↔ ({q, u} : Finset (Fin K_n)) ∈ surf2Edges K_n L := by
    intro K_n L q u lkEdges lkVerts
    simp only [lkVerts, lkEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨F, ⟨hF, hqF⟩, rfl⟩, hu_sd⟩
      rcases Finset.mem_sdiff.mp hu_sd with ⟨huF, hu_not⟩
      have hqu : q ≠ u := fun h => hu_not (Finset.mem_singleton.mpr h.symm)
      exact ⟨Finset.card_pair hqu, F, hF,
        Finset.insert_subset_iff.mpr ⟨hqF, Finset.singleton_subset_iff.mpr huF⟩⟩
    · rintro ⟨hcard2, F, hF, hsub⟩
      have hqu : q ≠ u := by
        intro h; subst h
        simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hcard2
        omega
      have hqF : q ∈ F := hsub (Finset.mem_insert_self q {u})
      have huF : u ∈ F := hsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self u)))
      exact ⟨F \ {q}, ⟨F, ⟨hF, hqF⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨huF, fun h => hqu (Finset.mem_singleton.mp h).symm⟩⟩

  have hUnivLkDeg : ∀ (K_n : ℕ) (L : List (Finset (Fin K_n))) (q u : Fin K_n),
      u ≠ q →
      let lkEdges := (L.filter (fun F => decide (q ∈ F))).map (fun F => F \ {q})
      (lkEdges.filter (fun s => decide (u ∈ s))).length =
        (L.filter (fun F => decide (({q, u} : Finset (Fin K_n)) ⊆ F))).length := by
    intro K_n L q u huq lkEdges
    dsimp only [lkEdges]
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    refine List.filter_congr (fun F _ => ?_)
    refine Bool.eq_iff_iff.mpr ?_
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, huq⟩, h.1⟩⟩

  have hUnivLkDeg1Set : ∀ (K_n : ℕ) (L : List (Finset (Fin K_n))) (q : Fin K_n),
      let lkEdges := (L.filter (fun F => decide (q ∈ F))).map (fun F => F \ {q})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
        Finset.univ.filter (fun u => ({q, u} : Finset (Fin K_n)) ∈ surf2BdryEdges K_n L) := by
    intro K_n L q lkEdges lkVerts
    ext u
    have hV : u ∈ lkVerts ↔ ({q, u} : Finset (Fin K_n)) ∈ surf2Edges K_n L :=
      hUnivLkVert K_n L q u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, surf2BdryEdges]
    rw [hV]
    constructor
    · rintro ⟨hed, hlen1⟩
      have hcard2 : ({q, u} : Finset (Fin K_n)).card = 2 := (Finset.mem_filter.mp hed).2.1
      have huq : u ≠ q := by
        intro h; subst h
        simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hcard2
        omega
      rw [hUnivLkDeg K_n L q u huq] at hlen1
      exact ⟨hed, hlen1⟩
    · rintro ⟨hed, hlen1⟩
      have hcard2 : ({q, u} : Finset (Fin K_n)).card = 2 := (Finset.mem_filter.mp hed).2.1
      have huq : u ≠ q := by
        intro h; subst h
        simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hcard2
        omega
      rw [← hUnivLkDeg K_n L q u huq] at hlen1
      exact ⟨hed, hlen1⟩

  have hConj3 :
      ((∀ e ∈ surf2Edges N tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ v ∈ surf2Verts N tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2))) →
        (∀ E' ∈ surf2Edges m tris_sd,
          (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 1 ∨
          (tris_sd.filter (fun F => decide (E' ⊆ F))).length = 2) ∧
        (∀ E' : Finset (Fin m),
          E' ∈ surf2BdryEdges m tris_sd ↔
            ∃ e ∈ surf2BdryEdges N tris, ∃ v ∈ e, E' = {bOf {v}, bOf e}) ∧
        (∀ q ∈ surf2Verts m tris_sd,
          let lkEdges := (tris_sd.filter (fun F => decide (q ∈ F))).map (fun F => F \ {q})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ E' ∈ surf2BdryEdges m tris_sd, q ∈ E') →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ E' ∈ surf2BdryEdges m tris_sd, q ∈ E') →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) := by
    rintro ⟨hMult12_N, hLk_N⟩
    have hMult12 := hMult12_sd hMult12_N
    refine ⟨hMult12, hBdry_sd, ?_⟩
    intro q hq lkEdges lkVerts
    
    have hDeg12_q : ∀ u' ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u' ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u' ∈ s))).length = 2 := by
      intro u' hu'
      have hed : ({q, u'} : Finset (Fin m)) ∈ surf2Edges m tris_sd :=
        (hUnivLkVert m tris_sd q u').mp hu'
      have hcard2 : ({q, u'} : Finset (Fin m)).card = 2 := (Finset.mem_filter.mp hed).2.1
      have hu'q : u' ≠ q := by
        intro h; subst h
        simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hcard2
        omega
      rw [hUnivLkDeg m tris_sd q u' hu'q]
      exact hMult12 {q, u'} hed
    have hInt2_q : (¬ ∃ E' ∈ surf2BdryEdges m tris_sd, q ∈ E') →
        ∀ u' ∈ lkVerts, (lkEdges.filter (fun s => decide (u' ∈ s))).length = 2 := by
      intro hNotBdry u' hu'
      rcases hDeg12_q u' hu' with h1 | h2
      · exfalso
        have hmem1 : u' ∈ lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1) :=
          Finset.mem_filter.mpr ⟨hu', h1⟩
        rw [hUnivLkDeg1Set m tris_sd q] at hmem1
        have hbdry : ({q, u'} : Finset (Fin m)) ∈ surf2BdryEdges m tris_sd :=
          (Finset.mem_filter.mp hmem1).2
        exact hNotBdry ⟨{q, u'}, hbdry, Finset.mem_insert_self q {u'}⟩
      · exact h2
    
    let lkAdj : Fin m → Fin m → Prop := fun a' b' => ∃ s ∈ lkEdges, a' ∈ s ∧ b' ∈ s
    have hSymLk : ∀ a' b', lkAdj a' b' → lkAdj b' a' :=
      fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
    have hMkVert : ∀ a' : Fin m, a' ≠ q → (∃ F ∈ tris_sd, q ∈ F ∧ a' ∈ F) → a' ∈ lkVerts := by
      rintro a' ha'q ⟨F, hF, hqF, ha'F⟩
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨F \ {q}, ⟨F, ⟨hF, hqF⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨ha'F, fun h => ha'q (Finset.mem_singleton.mp h)⟩⟩
    have hUnpackVert : ∀ u' ∈ lkVerts, u' ≠ q ∧ ∃ F ∈ tris_sd, q ∈ F ∧ u' ∈ F := by
      intro u' hu'
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hu'
      rcases hu' with ⟨_, ⟨F, ⟨hF, hqF⟩, rfl⟩, hu'_sd⟩
      rcases Finset.mem_sdiff.mp hu'_sd with ⟨hu'F, hu'_not⟩
      exact ⟨fun h => hu'_not (Finset.mem_singleton.mpr h), F, hF, hqF, hu'F⟩
    have hMkStep : ∀ a' b' : Fin m, a' ≠ q → b' ≠ q →
        (∃ F ∈ tris_sd, q ∈ F ∧ a' ∈ F ∧ b' ∈ F) → lkAdj a' b' := by
      rintro a' b' ha'q hb'q ⟨F, hF, hqF, ha'F, hb'F⟩
      dsimp only [lkAdj, lkEdges]
      refine ⟨F \ {q}, List.mem_map.mpr ⟨F, List.mem_filter.mpr ⟨hF, decide_eq_true hqF⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨ha'F, fun h => ha'q (Finset.mem_singleton.mp h)⟩,
        Finset.mem_sdiff.mpr ⟨hb'F, fun h => hb'q (Finset.mem_singleton.mp h)⟩⟩

    
    rcases (hVertsIff_sd q).mp hq with ⟨v₀, hv₀, rfl⟩ | ⟨e₀, he₀, rfl⟩ | ⟨f₀, hf₀, rfl⟩
    · 
      have hv₀D : ({v₀} : Finset (Fin N)) ∈ D := hD_vert hv₀
      let lkEdges_N := (tris.filter (fun f => decide (v₀ ∈ f))).map (fun f => f \ {v₀})
      let lkVerts_N := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_N, u ∈ s)
      obtain ⟨⟨⟨u₀, hu₀⟩, hWalk_N⟩, hBdry_N, _⟩ := hLk_N v₀ hv₀
      have hConn1 : IsSimpleGraphConn lkVerts lkEdges := by
        have hEdge2Ne1 : ∀ {g : Finset (Fin N)} {u : Fin N},
            g ∈ tris → v₀ ∈ g → u ∈ g → v₀ ≠ u → bOf {v₀, u} ≠ bOf {v₀} := by
          intro g u hg hv₀g hug hvu hEq
          have hc := congrArg Finset.card (hInj (hD_pair_in_tri hg hv₀g hug) hv₀D hEq)
          rw [Finset.card_pair hvu, Finset.card_singleton] at hc; omega
        have hTri3Ne1 : ∀ {g : Finset (Fin N)}, g ∈ tris → bOf g ≠ bOf {v₀} := by
          intro g hg hEq
          have hc := congrArg Finset.card (hInj (hD_tri hg) hv₀D hEq)
          rw [hCard3 g hg, Finset.card_singleton] at hc; omega
        have hu₀_ed : ({v₀, u₀} : Finset (Fin N)) ∈ surf2Edges N tris :=
          (hUnivLkVert N tris v₀ u₀).mp hu₀
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀_ed
        rcases hu₀_ed with ⟨hc_u₀, g₀, hg₀, hsub_u₀⟩
        have hv₀u₀ : v₀ ≠ u₀ := by
          intro h; subst h
          simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hc_u₀
          omega
        have hv₀_g₀ : v₀ ∈ g₀ := hsub_u₀ (Finset.mem_insert_self v₀ {u₀})
        have hu₀_g₀ : u₀ ∈ g₀ := hsub_u₀ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self u₀)))
        have hHubMem : bOf {v₀, u₀} ∈ lkVerts :=
          hMkVert (bOf {v₀, u₀}) (hEdge2Ne1 hg₀ hv₀_g₀ hu₀_g₀ hv₀u₀)
            ⟨{bOf {v₀}, bOf {v₀, u₀}, bOf g₀},
              (hFlagOffDiag _).mpr ⟨g₀, hg₀, (v₀, u₀), Finset.mem_offDiag.mpr ⟨hv₀_g₀, hu₀_g₀, hv₀u₀⟩, rfl⟩,
              by simp only [Finset.mem_insert, true_or],
              by simp only [Finset.mem_insert, true_or, or_true]⟩
        have hLiftStep1 : ∀ a b : Fin N,
            (∃ s ∈ lkEdges_N, a ∈ s ∧ b ∈ s) →
            Relation.ReflTransGen lkAdj (bOf {v₀, a}) (bOf {v₀, b}) := by
          rintro a b ⟨s, hs, ha_s, hb_s⟩
          simp only [lkEdges_N, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs
          rcases hs with ⟨g, ⟨hg, hv₀g⟩, rfl⟩
          rcases Finset.mem_sdiff.mp ha_s with ⟨hag, ha_not⟩
          rcases Finset.mem_sdiff.mp hb_s with ⟨hbg, hb_not⟩
          have hva : v₀ ≠ a := fun h => ha_not (Finset.mem_singleton.mpr h.symm)
          have hvb : v₀ ≠ b := fun h => hb_not (Finset.mem_singleton.mpr h.symm)
          have hFa : ({bOf {v₀}, bOf {v₀, a}, bOf g} : Finset (Fin m)) ∈ tris_sd :=
            (hFlagOffDiag _).mpr ⟨g, hg, (v₀, a), Finset.mem_offDiag.mpr ⟨hv₀g, hag, hva⟩, rfl⟩
          have hFb : ({bOf {v₀}, bOf {v₀, b}, bOf g} : Finset (Fin m)) ∈ tris_sd :=
            (hFlagOffDiag _).mpr ⟨g, hg, (v₀, b), Finset.mem_offDiag.mpr ⟨hv₀g, hbg, hvb⟩, rfl⟩
          exact Relation.ReflTransGen.head
            (hMkStep (bOf {v₀, a}) (bOf g) (hEdge2Ne1 hg hv₀g hag hva) (hTri3Ne1 hg)
              ⟨_, hFa, by simp only [Finset.mem_insert, true_or],
                by simp only [Finset.mem_insert, true_or, or_true],
                by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩)
            (Relation.ReflTransGen.single
              (hMkStep (bOf g) (bOf {v₀, b}) (hTri3Ne1 hg) (hEdge2Ne1 hg hv₀g hbg hvb)
                ⟨_, hFb, by simp only [Finset.mem_insert, true_or],
                  by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
                  by simp only [Finset.mem_insert, true_or, or_true]⟩))
        have hLiftWalk1 : ∀ a b : Fin N,
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_N, x ∈ s ∧ y ∈ s) a b →
            Relation.ReflTransGen lkAdj (bOf {v₀, a}) (bOf {v₀, b}) := by
          intro a b hw
          induction hw using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | head hstep _ ih => exact Relation.ReflTransGen.trans (hLiftStep1 _ _ hstep) ih
        have hToHub1 : ∀ u' ∈ lkVerts, Relation.ReflTransGen lkAdj u' (bOf {v₀, u₀}) := by
          intro u' hu'
          rcases hUnpackVert u' hu' with ⟨hu'q, F, hF, hqF, hu'F⟩
          rcases (hFlagOffDiag F).mp hF with ⟨g, hg, ⟨y₀, y₁⟩, hp, rfl⟩
          have hv₀y₀ : v₀ = y₀ :=
            Finset.singleton_injective ((hPin1 hg hp hv₀D (Finset.card_singleton v₀)).mp hqF)
          subst hv₀y₀
          rcases Finset.mem_offDiag.mp hp with ⟨hv₀g, hy₁g, hvy₁⟩
          have hy₁_lk : y₁ ∈ lkVerts_N := by
            simp only [lkVerts_N, lkEdges_N, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨g \ {v₀}, ⟨g, ⟨hg, hv₀g⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hy₁g, fun h => hvy₁ (Finset.mem_singleton.mp h).symm⟩⟩
          have hw_y₁ : Relation.ReflTransGen lkAdj (bOf {v₀, y₁}) (bOf {v₀, u₀}) :=
            hLiftWalk1 y₁ u₀ (hWalk_N y₁ hy₁_lk u₀ hu₀)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'F
          rcases hu'F with rfl | rfl | rfl
          · exact absurd rfl hu'q
          · exact hw_y₁
          · exact Relation.ReflTransGen.head
              (hMkStep (bOf g) (bOf {v₀, y₁}) (hTri3Ne1 hg) (hEdge2Ne1 hg hv₀g hy₁g hvy₁)
                ⟨_, hF, by simp only [Finset.mem_insert, true_or],
                  by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
                  by simp only [Finset.mem_insert, true_or, or_true]⟩)
              hw_y₁
        refine ⟨⟨bOf {v₀, u₀}, hHubMem⟩, fun a' ha' b' hb' => ?_⟩
        exact Relation.ReflTransGen.trans (hToHub1 a' ha') (hReflTransSymm hSymLk (hToHub1 b' hb'))

      refine ⟨hConn1, fun hOnBdry => ⟨?_, hDeg12_q⟩, hInt2_q⟩
      
      rcases hOnBdry with ⟨E'b, hE'b, hqE'b⟩
      rcases (hBdry_sd E'b).mp hE'b with ⟨eb, heb, vb, hvb, rfl⟩
      obtain ⟨hebD, heb2⟩ := hD_edge (Finset.mem_filter.mp heb).1
      rcases hebD with ⟨hneb, fb, hfb, hefb⟩
      have hv₀_vb : v₀ = vb := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqE'b
        rcases hqE'b with h | h
        · exact Finset.singleton_injective (hInj hv₀D (hD_in_tri hfb (hefb hvb)) h)
        · have hc := congrArg Finset.card (hInj hv₀D ⟨hneb, fb, hfb, hefb⟩ h)
          rw [Finset.card_singleton, heb2] at hc; omega
      subst hv₀_vb
      have hCardBN : (Finset.univ.filter (fun u : Fin N =>
          ({v₀, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris)).card = 2 := by
        rw [← hUnivLkDeg1Set N tris v₀]
        exact (hBdry_N ⟨eb, heb, hvb⟩).1
      rw [hUnivLkDeg1Set m tris_sd (bOf {v₀})]
      let B_N := Finset.univ.filter (fun u : Fin N => ({v₀, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris)
      have hBSetEq : Finset.univ.filter (fun u' : Fin m =>
          ({bOf {v₀}, u'} : Finset (Fin m)) ∈ surf2BdryEdges m tris_sd) =
          B_N.image (fun u => bOf {v₀, u}) := by
        ext u'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, B_N]
        constructor
        · intro hbdry_sd
          have hcard2_sd : ({bOf {v₀}, u'} : Finset (Fin m)).card = 2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hbdry_sd).1).2.1
          have hu'_ne : u' ≠ bOf {v₀} := by
            intro h; subst h
            simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hcard2_sd
            omega
          rcases (hBdry_sd {bOf {v₀}, u'}).mp hbdry_sd with ⟨e, heb, v, hve, hEqPair⟩
          obtain ⟨heD, he2⟩ := hD_edge (Finset.mem_filter.mp heb).1
          rcases heD with ⟨hne_e, f_e, hf_e, hef_e⟩
          have hm_v0 : bOf {v₀} ∈ ({bOf {v}, bOf e} : Finset (Fin m)) := by
            rw [← hEqPair]; exact Finset.mem_insert_self _ _
          have hv₀_v : v₀ = v := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm_v0
            rcases hm_v0 with h | h
            · exact Finset.singleton_injective (hInj hv₀D (hD_in_tri hf_e (hef_e hve)) h)
            · have hc := congrArg Finset.card (hInj hv₀D ⟨hne_e, f_e, hf_e, hef_e⟩ h)
              rw [Finset.card_singleton, he2] at hc; omega
          subst hv₀_v
          have hm_u' : u' ∈ ({bOf {v₀}, bOf e} : Finset (Fin m)) := by
            rw [← hEqPair]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_u'
          rcases hm_u' with rfl | rfl
          · exact absurd rfl hu'_ne
          · rcases hSecondOfEdge he2 hve with ⟨u, _, rfl⟩
            exact ⟨u, heb, rfl⟩
        · rintro ⟨u, hub, rfl⟩
          exact (hBdry_sd _).mpr ⟨{v₀, u}, hub, v₀, Finset.mem_insert_self v₀ {u}, rfl⟩
      have hInjBN : Set.InjOn (fun u => bOf {v₀, u}) ↑B_N := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have hb₁ : ({v₀, u₁} : Finset (Fin N)) ∈ surf2BdryEdges N tris :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
        have hb₂ : ({v₀, u₂} : Finset (Fin N)) ∈ surf2BdryEdges N tris :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
        obtain ⟨hd₁, hc₁⟩ := hD_edge (Finset.mem_filter.mp hb₁).1
        obtain ⟨hd₂, hc₂⟩ := hD_edge (Finset.mem_filter.mp hb₂).1
        have hvu₁ : v₀ ≠ u₁ := by
          intro h; subst h
          simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hc₁
          omega
        have hvu₂ : v₀ ≠ u₂ := by
          intro h; subst h
          simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hc₂
          omega
        exact hPairErase hvu₁ hvu₂ (hInj hd₁ hd₂ hEq)
      rw [hBSetEq, Finset.card_image_of_injOn hInjBN, hCardBN]

    · 
      obtain ⟨he₀D, he₀2⟩ := hD_edge he₀
      have hConn2 : IsSimpleGraphConn lkVerts lkEdges := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he₀
        rcases he₀ with ⟨_, g₀, hg₀, heg₀⟩
        rcases Finset.card_eq_two.mp he₀2 with ⟨v₀, v₁, hv₀₁, he₀_eq⟩
        have hv₀_e : v₀ ∈ e₀ := by rw [he₀_eq]; exact Finset.mem_insert_self v₀ {v₁}
        have hv₁_e : v₁ ∈ e₀ := by rw [he₀_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v₁))
        have hv₀_g₀ : v₀ ∈ g₀ := heg₀ hv₀_e
        have hv₁_g₀ : v₁ ∈ g₀ := heg₀ hv₁_e
        have h1Ne2 : ∀ {y : Fin N}, y ∈ e₀ → bOf {y} ≠ bOf e₀ := by
          intro y hye hEq
          have hc := congrArg Finset.card (hInj (hD_in_tri hg₀ (heg₀ hye)) he₀D hEq)
          rw [Finset.card_singleton, he₀2] at hc; omega
        have h3Ne2 : ∀ {g : Finset (Fin N)}, g ∈ tris → bOf g ≠ bOf e₀ := by
          intro g hg hEq
          have hc := congrArg Finset.card (hInj (hD_tri hg) he₀D hEq)
          rw [hCard3 g hg, he₀2] at hc; omega
        have hF₀ : ({bOf {v₀}, bOf e₀, bOf g₀} : Finset (Fin m)) ∈ tris_sd :=
          (hFlagOffDiag _).mpr ⟨g₀, hg₀, (v₀, v₁), Finset.mem_offDiag.mpr ⟨hv₀_g₀, hv₁_g₀, hv₀₁⟩,
            by rw [he₀_eq]⟩
        have hF₁ : ({bOf {v₁}, bOf e₀, bOf g₀} : Finset (Fin m)) ∈ tris_sd :=
          (hFlagOffDiag _).mpr ⟨g₀, hg₀, (v₁, v₀), Finset.mem_offDiag.mpr ⟨hv₁_g₀, hv₀_g₀, hv₀₁.symm⟩,
            by rw [Finset.pair_comm v₁ v₀, he₀_eq]⟩
        have hHubMem : bOf {v₀} ∈ lkVerts :=
          hMkVert (bOf {v₀}) (h1Ne2 hv₀_e)
            ⟨_, hF₀, by simp only [Finset.mem_insert, true_or, or_true],
              by simp only [Finset.mem_insert, true_or]⟩
        have hv₁_to_v₀ : Relation.ReflTransGen lkAdj (bOf {v₁}) (bOf {v₀}) :=
          Relation.ReflTransGen.head
            (hMkStep (bOf {v₁}) (bOf g₀) (h1Ne2 hv₁_e) (h3Ne2 hg₀)
              ⟨_, hF₁, by simp only [Finset.mem_insert, true_or, or_true],
                by simp only [Finset.mem_insert, true_or],
                by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩)
            (Relation.ReflTransGen.single
              (hMkStep (bOf g₀) (bOf {v₀}) (h3Ne2 hg₀) (h1Ne2 hv₀_e)
                ⟨_, hF₀, by simp only [Finset.mem_insert, true_or, or_true],
                  by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
                  by simp only [Finset.mem_insert, true_or]⟩))
        have hToHub2 : ∀ u' ∈ lkVerts, Relation.ReflTransGen lkAdj u' (bOf {v₀}) := by
          intro u' hu'
          rcases hUnpackVert u' hu' with ⟨hu'q, F, hF, hqF, hu'F⟩
          rcases (hFlagOffDiag F).mp hF with ⟨g, hg, ⟨y₀, y₁⟩, hp, rfl⟩
          have he₀_y : e₀ = {y₀, y₁} := (hPin2 hg hp he₀D he₀2).mp hqF
          rcases Finset.mem_offDiag.mp hp with ⟨hy₀g, hy₁g, _⟩
          have heg : e₀ ⊆ g := by
            rw [he₀_y]
            exact Finset.insert_subset_iff.mpr ⟨hy₀g, Finset.singleton_subset_iff.mpr hy₁g⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'F
          rcases hu'F with rfl | h_mid | rfl
          · have hy₀_e : y₀ ∈ e₀ := by rw [he₀_y]; exact Finset.mem_insert_self y₀ {y₁}
            rw [he₀_eq] at hy₀_e
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy₀_e
            rcases hy₀_e with rfl | rfl
            · exact Relation.ReflTransGen.refl
            · exact hv₁_to_v₀
          · rw [← he₀_y] at h_mid; exact absurd h_mid hu'q
          · have hFg : ({bOf {v₀}, bOf e₀, bOf g} : Finset (Fin m)) ∈ tris_sd :=
              (hFlagOffDiag _).mpr ⟨g, hg, (v₀, v₁),
                Finset.mem_offDiag.mpr ⟨heg hv₀_e, heg hv₁_e, hv₀₁⟩, by rw [he₀_eq]⟩
            exact Relation.ReflTransGen.single
              (hMkStep (bOf g) (bOf {v₀}) (h3Ne2 hg) (h1Ne2 hv₀_e)
                ⟨_, hFg, by simp only [Finset.mem_insert, true_or, or_true],
                  by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
                  by simp only [Finset.mem_insert, true_or]⟩)
        refine ⟨⟨bOf {v₀}, hHubMem⟩, fun a' ha' b' hb' => ?_⟩
        exact Relation.ReflTransGen.trans (hToHub2 a' ha') (hReflTransSymm hSymLk (hToHub2 b' hb'))

      refine ⟨hConn2, fun hOnBdry => ⟨?_, hDeg12_q⟩, hInt2_q⟩
      
      rcases hOnBdry with ⟨E'b, hE'b, hqE'b⟩
      rcases (hBdry_sd E'b).mp hE'b with ⟨eb, heb, vb, hvb, rfl⟩
      obtain ⟨hebD, _⟩ := hD_edge (Finset.mem_filter.mp heb).1
      rcases hebD with ⟨hneb, fb, hfb, hefb⟩
      have he₀_eb : e₀ = eb := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqE'b
        rcases hqE'b with h | h
        · have hc := congrArg Finset.card (hInj he₀D (hD_in_tri hfb (hefb hvb)) h)
          rw [he₀2, Finset.card_singleton] at hc; omega
        · exact hInj he₀D ⟨hneb, fb, hfb, hefb⟩ h
      subst he₀_eb
      rw [hUnivLkDeg1Set m tris_sd (bOf e₀)]
      have hBSetEq : Finset.univ.filter (fun u' : Fin m =>
          ({bOf e₀, u'} : Finset (Fin m)) ∈ surf2BdryEdges m tris_sd) =
          e₀.image (fun v => bOf {v}) := by
        ext u'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hbdry_sd
          have hcard2_sd : ({bOf e₀, u'} : Finset (Fin m)).card = 2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hbdry_sd).1).2.1
          have hu'_ne : u' ≠ bOf e₀ := by
            intro h; subst h
            simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hcard2_sd
            omega
          rcases (hBdry_sd {bOf e₀, u'}).mp hbdry_sd with ⟨e, heb', v, hve, hEqPair⟩
          obtain ⟨heD, _⟩ := hD_edge (Finset.mem_filter.mp heb').1
          rcases heD with ⟨hne_e, f_e, hf_e, hef_e⟩
          have hm_e0 : bOf e₀ ∈ ({bOf {v}, bOf e} : Finset (Fin m)) := by
            rw [← hEqPair]; exact Finset.mem_insert_self _ _
          have he₀_e : e₀ = e := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm_e0
            rcases hm_e0 with h | h
            · have hc := congrArg Finset.card (hInj he₀D (hD_in_tri hf_e (hef_e hve)) h)
              rw [he₀2, Finset.card_singleton] at hc; omega
            · exact hInj he₀D ⟨hne_e, f_e, hf_e, hef_e⟩ h
          subst he₀_e
          have hm_u' : u' ∈ ({bOf {v}, bOf e₀} : Finset (Fin m)) := by
            rw [← hEqPair]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_u'
          rcases hm_u' with rfl | rfl
          · exact ⟨v, hve, rfl⟩
          · exact absurd rfl hu'_ne
        · rintro ⟨v, hve, rfl⟩
          rw [Finset.pair_comm]
          exact (hBdry_sd _).mpr ⟨e₀, heb, v, hve, rfl⟩
      have hInjE0 : Set.InjOn (fun v => bOf {v}) ↑e₀ := by
        intro v₁ hv₁ v₂ hv₂ hEq
        exact Finset.singleton_injective
          (hInj (hD_in_tri hfb (hefb (Finset.mem_coe.mp hv₁)))
                (hD_in_tri hfb (hefb (Finset.mem_coe.mp hv₂))) hEq)
      rw [hBSetEq, Finset.card_image_of_injOn hInjE0, he₀2]

    · 
      have hf₀D : f₀ ∈ D := hD_tri hf₀
      have hConn3 : IsSimpleGraphConn lkVerts lkEdges := by
        rcases Finset.card_eq_three.mp (hCard3 f₀ hf₀) with ⟨x₀, x₁, x₂, h01, _, _, hf₀_eq⟩
        have hx₀_f : x₀ ∈ f₀ := by rw [hf₀_eq]; simp only [Finset.mem_insert, true_or]
        have hx₁_f : x₁ ∈ f₀ := by rw [hf₀_eq]; simp only [Finset.mem_insert, true_or, or_true]
        have h1Ne3 : ∀ {y : Fin N}, y ∈ f₀ → bOf {y} ≠ bOf f₀ := by
          intro y hyf hEq
          have hc := congrArg Finset.card (hInj (hD_in_tri hf₀ hyf) hf₀D hEq)
          rw [Finset.card_singleton, hCard3 f₀ hf₀] at hc; omega
        have h2Ne3 : ∀ {y₀ y₁ : Fin N}, y₀ ∈ f₀ → y₁ ∈ f₀ → y₀ ≠ y₁ → bOf {y₀, y₁} ≠ bOf f₀ := by
          intro y₀ y₁ hy₀ hy₁ hy₀₁ hEq
          have hc := congrArg Finset.card (hInj (hD_pair_in_tri hf₀ hy₀ hy₁) hf₀D hEq)
          rw [Finset.card_pair hy₀₁, hCard3 f₀ hf₀] at hc; omega
        have hF₀ : ({bOf {x₀}, bOf {x₀, x₁}, bOf f₀} : Finset (Fin m)) ∈ tris_sd :=
          (hFlagOffDiag _).mpr ⟨f₀, hf₀, (x₀, x₁), Finset.mem_offDiag.mpr ⟨hx₀_f, hx₁_f, h01⟩, rfl⟩
        have hHubMem : bOf {x₀} ∈ lkVerts :=
          hMkVert (bOf {x₀}) (h1Ne3 hx₀_f)
            ⟨_, hF₀, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
              by simp only [Finset.mem_insert, true_or]⟩
        have hVertToHub : ∀ {y : Fin N}, y ∈ f₀ → Relation.ReflTransGen lkAdj (bOf {y}) (bOf {x₀}) := by
          intro y hyf
          by_cases hyx : y = x₀
          · subst hyx; exact Relation.ReflTransGen.refl
          · have hFy : ({bOf {y}, bOf {x₀, y}, bOf f₀} : Finset (Fin m)) ∈ tris_sd :=
              (hFlagOffDiag _).mpr ⟨f₀, hf₀, (y, x₀), Finset.mem_offDiag.mpr ⟨hyf, hx₀_f, hyx⟩,
                by rw [Finset.pair_comm y x₀]⟩
            have hFx : ({bOf {x₀}, bOf {x₀, y}, bOf f₀} : Finset (Fin m)) ∈ tris_sd :=
              (hFlagOffDiag _).mpr ⟨f₀, hf₀, (x₀, y), Finset.mem_offDiag.mpr ⟨hx₀_f, hyf, Ne.symm hyx⟩, rfl⟩
            exact Relation.ReflTransGen.head
              (hMkStep (bOf {y}) (bOf {x₀, y}) (h1Ne3 hyf) (h2Ne3 hx₀_f hyf (Ne.symm hyx))
                ⟨_, hFy, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
                  by simp only [Finset.mem_insert, true_or],
                  by simp only [Finset.mem_insert, true_or, or_true]⟩)
              (Relation.ReflTransGen.single
                (hMkStep (bOf {x₀, y}) (bOf {x₀}) (h2Ne3 hx₀_f hyf (Ne.symm hyx)) (h1Ne3 hx₀_f)
                  ⟨_, hFx, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
                    by simp only [Finset.mem_insert, true_or, or_true],
                    by simp only [Finset.mem_insert, true_or]⟩))
        have hToHub3 : ∀ u' ∈ lkVerts, Relation.ReflTransGen lkAdj u' (bOf {x₀}) := by
          intro u' hu'
          rcases hUnpackVert u' hu' with ⟨hu'q, F, hF, hqF, hu'F⟩
          rcases (hFlagOffDiag F).mp hF with ⟨g, hg, ⟨y₀, y₁⟩, hp, rfl⟩
          have hf₀_g : f₀ = g := (hPin3 hg hp hf₀D (hCard3 f₀ hf₀)).mp hqF
          subst hf₀_g
          rcases Finset.mem_offDiag.mp hp with ⟨hy₀f, hy₁f, hy₀₁⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'F
          rcases hu'F with rfl | rfl | rfl
          · exact hVertToHub hy₀f
          · exact Relation.ReflTransGen.head
              (hMkStep (bOf {y₀, y₁}) (bOf {y₀}) (h2Ne3 hy₀f hy₁f hy₀₁) (h1Ne3 hy₀f)
                ⟨_, hF, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
                  by simp only [Finset.mem_insert, true_or, or_true],
                  by simp only [Finset.mem_insert, true_or]⟩)
              (hVertToHub hy₀f)
          · exact absurd rfl hu'q
        refine ⟨⟨bOf {x₀}, hHubMem⟩, fun a' ha' b' hb' => ?_⟩
        exact Relation.ReflTransGen.trans (hToHub3 a' ha') (hReflTransSymm hSymLk (hToHub3 b' hb'))

      refine ⟨hConn3, fun hOnBdry => False.elim ?_, hInt2_q⟩
      rcases hOnBdry with ⟨E'b, hE'b, hqE'b⟩
      rcases (hBdry_sd E'b).mp hE'b with ⟨eb, heb, vb, hvb, rfl⟩
      obtain ⟨hebD, heb2⟩ := hD_edge (Finset.mem_filter.mp heb).1
      rcases hebD with ⟨hneb, fb, hfb, hefb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqE'b
      rcases hqE'b with h | h
      · have hc := congrArg Finset.card (hInj hf₀D (hD_in_tri hfb (hefb hvb)) h)
        rw [hCard3 f₀ hf₀, Finset.card_singleton] at hc; omega
      · have hc := congrArg Finset.card (hInj hf₀D ⟨hneb, fb, hfb, hefb⟩ h)
        rw [hCard3 f₀ hf₀, heb2] at hc; omega

  
  refine ⟨?_, ?_, hConj3⟩
  · 
    rintro ⟨⟨hNe_N, _, _, hMult2_N, hLkClosed_N⟩, hConn_N, hChi2_N⟩
    have hNoBdry_N : ∀ e : Finset (Fin N), e ∉ surf2BdryEdges N tris := by
      intro e heb
      rcases Finset.mem_filter.mp heb with ⟨hed, hlen1⟩
      rw [hMult2_N e hed] at hlen1; omega
    have hNoBdry_sd : ∀ E' : Finset (Fin m), E' ∉ surf2BdryEdges m tris_sd := by
      intro E' hE'b
      rcases (hBdry_sd E').mp hE'b with ⟨e, heb, _⟩
      exact hNoBdry_N e heb
    have hLk_sd_full := (hConj3 ⟨fun e he => Or.inr (hMult2_N e he),
      fun v hv => ⟨(hLkClosed_N v hv).1,
        fun ⟨e, heb, _⟩ => False.elim (hNoBdry_N e heb),
        fun _ => (hLkClosed_N v hv).2⟩⟩).2.2
    refine ⟨⟨hNe_sd hNe_N, hNodup_sd, hCard3_sd, hMult2_sd hMult2_N, ?_⟩,
      hConn_sd hConn_N, hEuler_eq.trans hChi2_N⟩
    intro q hq
    obtain ⟨hC, _, hI⟩ := hLk_sd_full q hq
    exact ⟨hC, hI (fun ⟨E', hE'b, _⟩ => hNoBdry_sd E' hE'b)⟩
  · 
    rintro ⟨hNe_N, _, _, hMult12_N, hLk_N, hConn_N, hBdryNe_N, hBdryConn_N, hChi1_N⟩
    obtain ⟨hMult12, _, hLk_sd⟩ := hConj3 ⟨hMult12_N, hLk_N⟩
    exact ⟨⟨hNe_sd hNe_N, hNodup_sd, hCard3_sd, hMult12, hLk_sd,
      hConn_sd hConn_N, hBdryNe_sd hBdryNe_N, hBdryConn_sd hBdryConn_N,
      hEuler_eq.trans hChi1_N⟩, hBdry_sd⟩


theorem cut2sh_sd1_surf2_cone_and_path_susp : (∀ (m : ℕ) (p_a : Fin m) (C : List (Finset (Fin m))),
      C ≠ [] →
      C.Nodup →
      (∀ s ∈ C, s.card = 2 ∧ p_a ∉ s) →
      let V_C := Finset.univ.filter (fun u : Fin m => ∃ s ∈ C, u ∈ s)
      let tris_cone := C.map (fun s => insert p_a s)
      IsSimpleGraphConn V_C C →
      (∀ u ∈ V_C, (C.filter (fun s => decide (u ∈ s))).length = 2) →
      IsCombDisk2 m tris_cone) ∧
    (∀ (m : ℕ) (p_a p_b : Fin m) (P : List (Finset (Fin m))),
      p_a ≠ p_b →
      P ≠ [] →
      P.Nodup →
      (∀ s ∈ P, s.card = 2 ∧ p_a ∉ s ∧ p_b ∉ s) →
      let V_P := Finset.univ.filter (fun u : Fin m => ∃ s ∈ P, u ∈ s)
      let tris_susp := P.flatMap (fun s => [insert p_a s, insert p_b s])
      IsSimpleGraphConn V_P P →
      (V_P.filter (fun u => (P.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
      (∀ u ∈ V_P,
        (P.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (P.filter (fun s => decide (u ∈ s))).length = 2) →
      IsCombDisk2 m tris_susp) :=
by
  have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ {x y : α}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R hSymm x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (hSymm _ _ hbc) ih

  have hEraseCard2 : ∀ {m : ℕ} (s : Finset (Fin m)) (v : Fin m),
      s.card = 2 → v ∈ s → ∃ w : Fin m, w ∈ s ∧ w ≠ v ∧ s = {v, w} := by
    intro m s v hcard hv
    have h1 : (s.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hv, hcard]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
    have hw_mem_e : w ∈ s.erase v := by rw [hw_eq]; simp
    obtain ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp hw_mem_e
    have hs_eq : s = {v, w} := by
      calc s = insert v (s.erase v) := (Finset.insert_erase hv).symm
        _ = {v, w} := by rw [hw_eq]
    exact ⟨w, hw_mem, hw_ne, hs_eq⟩

  have hInsertSdiffPair : ∀ {m : ℕ} (p v w : Fin m),
      p ≠ v → w ≠ v → (insert p ({v, w} : Finset (Fin m))) \ {v} = {p, w} := by
    intro m p v w hpv hwv
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2 | h3, hzv⟩
      · exact Or.inl h1
      · exact False.elim (hzv h2)
      · exact Or.inr h3
    · rintro (h1 | h2)
      · rw [h1]; exact ⟨Or.inl rfl, hpv⟩
      · rw [h2]; exact ⟨Or.inr (Or.inr rfl), hwv⟩

  have hListFilterCongr : ∀ {α : Type} (L : List α) (p q : α → Bool),
      (∀ x ∈ L, p x = q x) → L.filter p = L.filter q := by
    intro α L p q hEq
    induction L with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, hEq a List.mem_cons_self,
        ih (fun x hx => hEq x (List.mem_cons_of_mem a hx))]

  have hListFilterAll : ∀ {α : Type} (L : List α) (p : α → Bool),
      (∀ x ∈ L, p x = true) → L.filter p = L := by
    intro α L p hAll
    induction L with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, hAll a List.mem_cons_self, ↓reduceIte,
        ih (fun x hx => hAll x (List.mem_cons_of_mem a hx))]

  have hListFilterNone : ∀ {α : Type} (L : List α) (p : α → Bool),
      (∀ x ∈ L, p x = false) → L.filter p = [] := by
    intro α L p hNone
    induction L with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, hNone a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
        ih (fun x hx => hNone x (List.mem_cons_of_mem a hx))]

  have hFilterUnique : ∀ {α : Type} [DecidableEq α] (L : List α) (x : α) (p : α → Bool),
      L.Nodup → x ∈ L → (∀ y ∈ L, p y = true ↔ y = x) → (L.filter p).length = 1 := by
    intro α _ L x p hnd hx hp
    induction L with
    | nil => cases hx
    | cons a tl ih =>
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with hxa | hx_tl
      · have hpa : p a = true := (hp a List.mem_cons_self).mpr hxa.symm
        have htl_none : tl.filter p = [] := by
          refine hListFilterNone tl p (fun y hy => ?_)
          cases hpy : p y with
          | false => rfl
          | true =>
            have hyx : y = x := (hp y (List.mem_cons_of_mem a hy)).mp hpy
            exact False.elim (ha_not ((hyx.trans hxa) ▸ hy))
        simp only [List.filter_cons, hpa, ↓reduceIte, htl_none, List.length_singleton]
      · have hax : a ≠ x := fun hEq => ha_not (hEq ▸ hx_tl)
        have hpa : p a = false := by
          cases h : p a with
          | false => rfl
          | true => exact False.elim (hax ((hp a List.mem_cons_self).mp h))
        simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
        exact ih htl_nd hx_tl (fun y hy => hp y (List.mem_cons_of_mem a hy))

  have hTransferLink : ∀ {m : ℕ} (G L : List (Finset (Fin m))),
      L = G →
      let V_G := Finset.univ.filter (fun u : Fin m => ∃ s ∈ G, u ∈ s)
      let V_L := Finset.univ.filter (fun u : Fin m => ∃ s ∈ L, u ∈ s)
      (IsSimpleGraphConn V_G G → IsSimpleGraphConn V_L L) ∧
      ((V_G.filter (fun u => (G.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
        (V_L.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1)).card = 2) ∧
      ((∀ u ∈ V_G,
          (G.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (G.filter (fun s => decide (u ∈ s))).length = 2) →
        ∀ u ∈ V_L,
          (L.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (L.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((∀ u ∈ V_G, (G.filter (fun s => decide (u ∈ s))).length = 2) →
        ∀ u ∈ V_L, (L.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro m G L hLG
    subst hLG
    exact ⟨id, id, id, id⟩

  have hPath2Link : ∀ {m : ℕ} (c a b : Fin m) (L : List (Finset (Fin m))),
      c ≠ a → c ≠ b → a ≠ b →
      L = [{c, a}, {c, b}] →
      let V := Finset.univ.filter (fun u : Fin m => ∃ s ∈ L, u ∈ s)
      IsSimpleGraphConn V L ∧
      (V.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      (∀ u ∈ V,
        (L.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (L.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro m c a b L hca hcb hab hL
    subst hL
    intro V
    have hV_eq : V = ({c, a, b} : Finset (Fin m)) := by
      ext u
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hDeg_c : (([{c, a}, {c, b}] : List (Finset (Fin m))).filter
        (fun s => decide (c ∈ s))).length = 2 := by
      simp
    have hDeg_a : (([{c, a}, {c, b}] : List (Finset (Fin m))).filter
        (fun s => decide (a ∈ s))).length = 1 := by
      simp [hca.symm, hab]
    have hDeg_b : (([{c, a}, {c, b}] : List (Finset (Fin m))).filter
        (fun s => decide (b ∈ s))).length = 1 := by
      simp [hcb.symm, hab.symm]
    have hToC : ∀ x ∈ V,
        Relation.ReflTransGen (fun x₁ x₂ => ∃ s ∈ ([{c, a}, {c, b}] : List (Finset (Fin m))),
          x₁ ∈ s ∧ x₂ ∈ s) x c := by
      intro x hx
      rw [hV_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hEq | hEq | hEq
      · rw [hEq]
      · rw [hEq]; exact .single ⟨{c, a}, by simp, by simp, by simp⟩
      · rw [hEq]; exact .single ⟨{c, b}, by simp, by simp, by simp⟩
    have hConn : IsSimpleGraphConn V [{c, a}, {c, b}] := by
      refine ⟨⟨c, by rw [hV_eq]; simp⟩, fun u hu v hv => ?_⟩
      refine (hToC u hu).trans (hSymmRTG ?_ (hToC v hv))
      rintro x y ⟨s, hs, hxs, hys⟩
      exact ⟨s, hs, hys, hxs⟩
    have hFilt1 : V.filter (fun u =>
        (([{c, a}, {c, b}] : List (Finset (Fin m))).filter
          (fun s => decide (u ∈ s))).length = 1) = ({a, b} : Finset (Fin m)) := by
      ext u
      simp only [Finset.mem_filter, hV_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hEq | hEq | hEq, hdeg⟩
        · rw [hEq, hDeg_c] at hdeg; omega
        · exact Or.inl hEq
        · exact Or.inr hEq
      · rintro (hEq | hEq)
        · rw [hEq]; exact ⟨Or.inr (Or.inl rfl), hDeg_a⟩
        · rw [hEq]; exact ⟨Or.inr (Or.inr rfl), hDeg_b⟩
    refine ⟨hConn, ?_, ?_⟩
    · rw [hFilt1]
      exact Finset.card_pair hab
    · intro u hu
      rw [hV_eq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hEq | hEq | hEq
      · rw [hEq]; exact Or.inr hDeg_c
      · rw [hEq]; exact Or.inl hDeg_a
      · rw [hEq]; exact Or.inl hDeg_b

  have hCycle4Link : ∀ {m : ℕ} (p_a p_b w₁ w₂ : Fin m) (L : List (Finset (Fin m))),
      p_a ≠ p_b → p_a ≠ w₁ → p_a ≠ w₂ → p_b ≠ w₁ → p_b ≠ w₂ → w₁ ≠ w₂ →
      L = [{p_a, w₁}, {p_b, w₁}, {p_a, w₂}, {p_b, w₂}] →
      let V := Finset.univ.filter (fun u : Fin m => ∃ s ∈ L, u ∈ s)
      IsSimpleGraphConn V L ∧
      ∀ u ∈ V, (L.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro m p_a p_b w₁ w₂ L hp_ab hpa_w1 hpa_w2 hpb_w1 hpb_w2 hw1_w2 hL
    subst hL
    intro V
    let cyc4 : List (Finset (Fin m)) := [{p_a, w₁}, {p_b, w₁}, {p_a, w₂}, {p_b, w₂}]
    have hV_eq : V = ({p_a, p_b, w₁, w₂} : Finset (Fin m)) := by
      ext u
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hToPa : ∀ x ∈ V,
        Relation.ReflTransGen (fun x₁ x₂ => ∃ s ∈ cyc4, x₁ ∈ s ∧ x₂ ∈ s) x p_a := by
      intro x hx
      rw [hV_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hEq | hEq | hEq | hEq
      · rw [hEq]
      · rw [hEq]
        have hStep1 : Relation.ReflTransGen (fun x₁ x₂ => ∃ s ∈ cyc4, x₁ ∈ s ∧ x₂ ∈ s) p_b w₁ :=
          .single ⟨{p_b, w₁}, by simp [cyc4], by simp, by simp⟩
        have hStep2 : Relation.ReflTransGen (fun x₁ x₂ => ∃ s ∈ cyc4, x₁ ∈ s ∧ x₂ ∈ s) w₁ p_a :=
          .single ⟨{p_a, w₁}, by simp [cyc4], by simp, by simp⟩
        exact hStep1.trans hStep2
      · rw [hEq]; exact .single ⟨{p_a, w₁}, by simp [cyc4], by simp, by simp⟩
      · rw [hEq]; exact .single ⟨{p_a, w₂}, by simp [cyc4], by simp, by simp⟩
    refine ⟨⟨⟨p_a, by rw [hV_eq]; simp⟩, fun u hu v hv => ?_⟩, ?_⟩
    · refine (hToPa u hu).trans (hSymmRTG ?_ (hToPa v hv))
      rintro x y ⟨s, hs, hxs, hys⟩
      exact ⟨s, hs, hys, hxs⟩
    · intro u hu
      rw [hV_eq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hEq | hEq | hEq | hEq
      · rw [hEq]; simp [hp_ab, hpa_w1, hpa_w2]
      · rw [hEq]; simp [hp_ab.symm, hpb_w1, hpb_w2]
      · rw [hEq]; simp [hpa_w1.symm, hpb_w1.symm, hw1_w2]
      · rw [hEq]; simp [hpa_w2.symm, hpb_w2.symm, hw1_w2.symm]

  constructor
  · 
    
    
    intro m p_a C hC_ne hC_nd hC_s V_C tris_cone hConn_C hDeg2_C
    obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil C hC_ne
    have hVC_ne_pa : ∀ u ∈ V_C, u ≠ p_a := by
      intro u hu
      obtain ⟨_, s, hs, hus⟩ := Finset.mem_filter.mp hu
      exact fun hEq => (hC_s s hs).2 (hEq ▸ hus)
    have hpa_not_VC : p_a ∉ V_C := fun h => hVC_ne_pa p_a h rfl

    have hD1 : tris_cone ≠ [] := by
      simp [tris_cone, hC_ne]

    have hD2 : tris_cone.Nodup := by
      refine hC_nd.map_on ?_
      intro s₁ hs₁ s₂ hs₂ hEq
      calc s₁ = (insert p_a s₁).erase p_a := (Finset.erase_insert (hC_s s₁ hs₁).2).symm
        _ = (insert p_a s₂).erase p_a := by rw [hEq]
        _ = s₂ := Finset.erase_insert (hC_s s₂ hs₂).2

    have hD3 : ∀ f ∈ tris_cone, f.card = 3 := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨s, hs, rfl⟩
      rw [Finset.card_insert_of_notMem (hC_s s hs).2, (hC_s s hs).1]

    have hVerts_cone : surf2Verts m tris_cone = insert p_a V_C := by
      ext v
      simp only [surf2Verts, V_C, tris_cone, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_insert]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hvs⟩
        rcases Finset.mem_insert.mp hvs with hEq | hvs'
        · exact Or.inl hEq
        · exact Or.inr ⟨s, hs, hvs'⟩
      · rintro (hEq | ⟨s, hs, hvs⟩)
        · rw [hEq]; exact ⟨insert p_a s₀, ⟨s₀, hs₀, rfl⟩, Finset.mem_insert_self p_a s₀⟩
        · exact ⟨insert p_a s, ⟨s, hs, rfl⟩, Finset.mem_insert_of_mem hvs⟩

    have hD6 : IsSimpleGraphConn (surf2Verts m tris_cone) tris_cone := by
      have hToPa : ∀ w ∈ surf2Verts m tris_cone,
          Relation.ReflTransGen (fun a b => ∃ f ∈ tris_cone, a ∈ f ∧ b ∈ f) w p_a := by
        intro w hw
        rw [hVerts_cone] at hw
        rcases Finset.mem_insert.mp hw with hEq | hwC
        · rw [hEq]
        · obtain ⟨_, s, hs, hws⟩ := Finset.mem_filter.mp hwC
          exact .single ⟨insert p_a s, List.mem_map.mpr ⟨s, hs, rfl⟩,
            Finset.mem_insert_of_mem hws, Finset.mem_insert_self p_a s⟩
      refine ⟨⟨p_a, by rw [hVerts_cone]; exact Finset.mem_insert_self p_a V_C⟩, fun u hu v hv => ?_⟩
      refine (hToPa u hu).trans (hSymmRTG ?_ (hToPa v hv))
      rintro x y ⟨f, hf, hxf, hyf⟩
      exact ⟨f, hf, hyf, hxf⟩

    let E_rim : Finset (Finset (Fin m)) := C.toFinset
    let E_spokes : Finset (Finset (Fin m)) := V_C.image (fun u => ({p_a, u} : Finset (Fin m)))

    have hMult_rim : ∀ e ∈ C, (tris_cone.filter (fun f => decide (e ⊆ f))).length = 1 := by
      intro e he
      have ⟨he_card, hpa_e⟩ := hC_s e he
      dsimp only [tris_cone]
      rw [List.filter_map, List.length_map]
      refine hFilterUnique C e (fun s => decide (e ⊆ insert p_a s)) hC_nd he ?_
      intro s hs
      simp only [decide_eq_true_eq]
      constructor
      · intro hsub
        have hsub_s : e ⊆ s := by
          intro x hxe
          rcases Finset.mem_insert.mp (hsub hxe) with hEq | hxs
          · exact False.elim (hpa_e (hEq ▸ hxe))
          · exact hxs
        exact (Finset.eq_of_subset_of_card_le hsub_s (by rw [(hC_s s hs).1, he_card])).symm
      · intro hEq
        rw [hEq]
        exact Finset.subset_insert p_a e

    have hMult_spoke : ∀ u ∈ V_C,
        (tris_cone.filter (fun f => decide (({p_a, u} : Finset (Fin m)) ⊆ f))).length = 2 := by
      intro u hu
      have hu_ne : u ≠ p_a := hVC_ne_pa u hu
      dsimp only [tris_cone]
      rw [List.filter_map, List.length_map]
      have hCongr : C.filter ((fun f => decide (({p_a, u} : Finset (Fin m)) ⊆ f)) ∘
            (fun s => insert p_a s)) = C.filter (fun s => decide (u ∈ s)) := by
        refine hListFilterCongr C _ _ (fun s _ => ?_)
        simp only [Function.comp_apply, decide_eq_decide]
        constructor
        · intro hsub
          have hu_in : u ∈ insert p_a s := hsub (by simp : u ∈ ({p_a, u} : Finset (Fin m)))
          rcases Finset.mem_insert.mp hu_in with hEq | hus
          · exact False.elim (hu_ne hEq)
          · exact hus
        · intro hus x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hEq | hEq
          · rw [hEq]; exact Finset.mem_insert_self p_a s
          · rw [hEq]; exact Finset.mem_insert_of_mem hus
      rw [hCongr]
      exact hDeg2_C u hu

    have hEdges_cone : surf2Edges m tris_cone = E_rim ∪ E_spokes := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, E_rim, E_spokes, List.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨he_card, f, hf, hsub⟩
        rcases List.mem_map.mp hf with ⟨s, hs, rfl⟩
        by_cases hpa : p_a ∈ e
        · right
          obtain ⟨u, hue, hu_ne, he_eq⟩ := hEraseCard2 e p_a he_card hpa
          have hus : u ∈ s := by
            rcases Finset.mem_insert.mp (hsub hue) with hEq | hus
            · exact False.elim (hu_ne hEq)
            · exact hus
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hus⟩, he_eq.symm⟩
        · left
          have hsub_s : e ⊆ s := by
            intro x hxe
            rcases Finset.mem_insert.mp (hsub hxe) with hEq | hxs
            · exact False.elim (hpa (hEq ▸ hxe))
            · exact hxs
          have he_eq : e = s :=
            Finset.eq_of_subset_of_card_le hsub_s (by rw [(hC_s s hs).1, he_card])
          exact he_eq ▸ hs
      · rintro (he_C | ⟨u, hu, rfl⟩)
        · exact ⟨(hC_s e he_C).1, insert p_a e, List.mem_map.mpr ⟨e, he_C, rfl⟩,
            Finset.subset_insert p_a e⟩
        · obtain ⟨_, s, hs, hus⟩ := Finset.mem_filter.mp hu
          refine ⟨Finset.card_pair (hVC_ne_pa u hu).symm,
            insert p_a s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hEq | hEq
          · rw [hEq]; exact Finset.mem_insert_self p_a s
          · rw [hEq]; exact Finset.mem_insert_of_mem hus

    have hD4 : ∀ e ∈ surf2Edges m tris_cone,
        (tris_cone.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris_cone.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rw [hEdges_cone] at he
      rcases Finset.mem_union.mp he with he_rim | he_sp
      · exact Or.inl (hMult_rim e (List.mem_toFinset.mp he_rim))
      · rcases Finset.mem_image.mp he_sp with ⟨u, hu, rfl⟩
        exact Or.inr (hMult_spoke u hu)

    have hBdry_cone : ∀ e : Finset (Fin m), e ∈ surf2BdryEdges m tris_cone ↔ e ∈ C := by
      intro e
      simp only [surf2BdryEdges, Finset.mem_filter]
      constructor
      · rintro ⟨he_ed, hlen1⟩
        rw [hEdges_cone] at he_ed
        rcases Finset.mem_union.mp he_ed with he_rim | he_sp
        · exact List.mem_toFinset.mp he_rim
        · rcases Finset.mem_image.mp he_sp with ⟨u, hu, rfl⟩
          rw [hMult_spoke u hu] at hlen1
          omega
      · intro he_C
        refine ⟨?_, hMult_rim e he_C⟩
        rw [hEdges_cone]
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr he_C)

    have hD7 : (surf2BdryEdges m tris_cone).Nonempty :=
      ⟨s₀, (hBdry_cone s₀).mpr hs₀⟩

    have hD8 : ∀ u : Fin m, (∃ e ∈ surf2BdryEdges m tris_cone, u ∈ e) →
        ∀ v : Fin m, (∃ e ∈ surf2BdryEdges m tris_cone, v ∈ e) →
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ surf2BdryEdges m tris_cone, a ∈ e ∧ b ∈ e) u v := by
      intro u ⟨e₁, he₁, hue₁⟩ v ⟨e₂, he₂, hve₂⟩
      have huC : u ∈ V_C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, e₁, (hBdry_cone e₁).mp he₁, hue₁⟩
      have hvC : v ∈ V_C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, e₂, (hBdry_cone e₂).mp he₂, hve₂⟩
      have hRelEq : (fun a b : Fin m => ∃ e ∈ surf2BdryEdges m tris_cone, a ∈ e ∧ b ∈ e) =
          (fun a b : Fin m => ∃ s ∈ C, a ∈ s ∧ b ∈ s) := by
        funext a b
        exact propext ⟨fun ⟨e, he, ha, hb⟩ => ⟨e, (hBdry_cone e).mp he, ha, hb⟩,
          fun ⟨s, hs, ha, hb⟩ => ⟨s, (hBdry_cone s).mpr hs, ha, hb⟩⟩
      rw [hRelEq]
      exact hConn_C.2 u huC v hvC

    have hD9 : ((surf2Verts m tris_cone).card : ℤ) -
        ((surf2Edges m tris_cone).card : ℤ) + (tris_cone.length : ℤ) = 1 := by
      have hDisj : Disjoint E_rim E_spokes := by
        rw [Finset.disjoint_left]
        intro e he_rim he_sp
        rcases Finset.mem_image.mp he_sp with ⟨u, _, rfl⟩
        exact (hC_s _ (List.mem_toFinset.mp he_rim)).2 (by simp)
      have hCard_rim : E_rim.card = C.length := List.toFinset_card_of_nodup hC_nd
      have hCard_sp : E_spokes.card = V_C.card := by
        refine Finset.card_image_of_injOn (fun u₁ hu₁ u₂ _ hEq => ?_)
        have hm1 : u₁ ∈ ({p_a, u₂} : Finset (Fin m)) := hEq ▸ (by simp)
        rcases Finset.mem_insert.mp hm1 with hEq1 | h12
        · exact False.elim (hVC_ne_pa _ hu₁ hEq1)
        · exact Finset.mem_singleton.mp h12
      have hCard_V : (surf2Verts m tris_cone).card = V_C.card + 1 := by
        rw [hVerts_cone, Finset.card_insert_of_notMem hpa_not_VC]
      have hCard_E : (surf2Edges m tris_cone).card = C.length + V_C.card := by
        rw [hEdges_cone, Finset.card_union_of_disjoint hDisj, hCard_rim, hCard_sp]
      have hCard_F : tris_cone.length = C.length := List.length_map _
      rw [hCard_V, hCard_E, hCard_F]
      omega

    have hD5 : ∀ v ∈ surf2Verts m tris_cone,
        let lkEdges := (tris_cone.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges m tris_cone, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges m tris_cone, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv lkEdges lkVerts
      rw [hVerts_cone] at hv
      rcases Finset.mem_insert.mp hv with hv_eq | hvC
      · 
        have hNotBdry : ¬ ∃ e ∈ surf2BdryEdges m tris_cone, v ∈ e := by
          rw [hv_eq]
          rintro ⟨e, he, hpa_e⟩
          exact (hC_s e ((hBdry_cone e).mp he)).2 hpa_e
        have hlk : lkEdges = C := by
          dsimp only [lkEdges, tris_cone]
          rw [hv_eq]
          have hFiltAll : (C.map (fun s => insert p_a s)).filter (fun f => decide (p_a ∈ f)) =
              C.map (fun s => insert p_a s) := by
            refine hListFilterAll _ _ (fun f hf => ?_)
            rcases List.mem_map.mp hf with ⟨s, _, rfl⟩
            simp
          rw [hFiltAll, List.map_map]
          calc C.map ((fun f => f \ {p_a}) ∘ fun s => insert p_a s)
              = C.map id := by
                refine List.map_congr_left (fun s hs => ?_)
                simp only [Function.comp_apply, id_eq, Finset.sdiff_singleton_eq_erase]
                exact Finset.erase_insert (hC_s s hs).2
            _ = C := List.map_id C
        obtain ⟨trConn, _, _, trDeg2⟩ := hTransferLink C lkEdges hlk
        exact ⟨trConn hConn_C, fun hB => False.elim (hNotBdry hB), fun _ => trDeg2 hDeg2_C⟩
      · 
        have hv_ne_pa : v ≠ p_a := hVC_ne_pa v hvC
        have hIsBdry : ∃ e ∈ surf2BdryEdges m tris_cone, v ∈ e := by
          obtain ⟨_, s, hs, hvs⟩ := Finset.mem_filter.mp hvC
          exact ⟨s, (hBdry_cone s).mpr hs, hvs⟩
        have hFiltC_len : (C.filter (fun s => decide (v ∈ s))).length = 2 := hDeg2_C v hvC
        obtain ⟨s₁, s₂, hFiltC⟩ := List.length_eq_two.mp hFiltC_len
        have hNd12 : ([s₁, s₂] : List (Finset (Fin m))).Nodup := hFiltC ▸ hC_nd.filter _
        have hs12_ne : s₁ ≠ s₂ := by simpa using hNd12
        have hs₁_f : s₁ ∈ C.filter (fun s => decide (v ∈ s)) := by rw [hFiltC]; simp
        have hs₂_f : s₂ ∈ C.filter (fun s => decide (v ∈ s)) := by rw [hFiltC]; simp
        have hs₁_C : s₁ ∈ C := (List.mem_filter.mp hs₁_f).1
        have hv_s₁ : v ∈ s₁ := of_decide_eq_true (List.mem_filter.mp hs₁_f).2
        have hs₂_C : s₂ ∈ C := (List.mem_filter.mp hs₂_f).1
        have hv_s₂ : v ∈ s₂ := of_decide_eq_true (List.mem_filter.mp hs₂_f).2
        obtain ⟨w₁, hw₁_mem, hw₁_ne_v, hs₁_eq⟩ := hEraseCard2 s₁ v (hC_s s₁ hs₁_C).1 hv_s₁
        obtain ⟨w₂, hw₂_mem, hw₂_ne_v, hs₂_eq⟩ := hEraseCard2 s₂ v (hC_s s₂ hs₂_C).1 hv_s₂
        have hpa_ne_w1 : p_a ≠ w₁ := fun h => (hC_s s₁ hs₁_C).2 (h ▸ hw₁_mem)
        have hpa_ne_w2 : p_a ≠ w₂ := fun h => (hC_s s₂ hs₂_C).2 (h ▸ hw₂_mem)
        have hw1_ne_w2 : w₁ ≠ w₂ := fun h => hs12_ne (by rw [hs₁_eq, hs₂_eq, h])
        have hlk : lkEdges = [{p_a, w₁}, {p_a, w₂}] := by
          dsimp only [lkEdges, tris_cone]
          rw [List.filter_map]
          have hCongr : C.filter ((fun f => decide (v ∈ f)) ∘ fun s => insert p_a s) =
              C.filter (fun s => decide (v ∈ s)) := by
            refine hListFilterCongr C _ _ (fun s _ => ?_)
            simp [hv_ne_pa]
          rw [hCongr, hFiltC]
          simp only [List.map_cons, List.map_nil, hs₁_eq, hs₂_eq,
            hInsertSdiffPair p_a v w₁ hv_ne_pa.symm hw₁_ne_v,
            hInsertSdiffPair p_a v w₂ hv_ne_pa.symm hw₂_ne_v]
        obtain ⟨hLkConn, hLkCard1, hLkDeg12⟩ :=
          hPath2Link p_a w₁ w₂ lkEdges hpa_ne_w1 hpa_ne_w2 hw1_ne_w2 hlk
        exact ⟨hLkConn, fun _ => ⟨hLkCard1, hLkDeg12⟩, fun hNot => False.elim (hNot hIsBdry)⟩

    exact ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9⟩

  · 
    
    
    intro m p_a p_b P hp_ab hP_ne hP_nd hP_s V_P tris_susp hConn_P hDeg1_card hDeg12_P
    obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil P hP_ne
    obtain ⟨u₀, hu₀_s₀⟩ := Finset.card_pos.mp (by rw [(hP_s s₀ hs₀).1]; omega)
    have hVP_ne_poles : ∀ u ∈ V_P, u ≠ p_a ∧ u ≠ p_b := by
      intro u hu
      obtain ⟨_, s, hs, hus⟩ := Finset.mem_filter.mp hu
      exact ⟨fun h => (hP_s s hs).2.1 (h ▸ hus), fun h => (hP_s s hs).2.2 (h ▸ hus)⟩
    have hpa_not_VP : p_a ∉ V_P := fun h => (hVP_ne_poles p_a h).1 rfl
    have hpb_not_VP : p_b ∉ V_P := fun h => (hVP_ne_poles p_b h).2 rfl

    
    let V₁ : Finset (Fin m) :=
      V_P.filter (fun u => (P.filter (fun s => decide (u ∈ s))).length = 1)
    have hV₁_card : V₁.card = 2 := hDeg1_card
    obtain ⟨c₁, c₂, hc12_ne, hV₁_eq⟩ := Finset.card_eq_two.mp hV₁_card
    have hc₁_mem1 : c₁ ∈ V₁ := by rw [hV₁_eq]; simp
    have hc₂_mem1 : c₂ ∈ V₁ := by rw [hV₁_eq]; simp
    have hc₁_VP : c₁ ∈ V_P := (Finset.mem_filter.mp hc₁_mem1).1
    have hc₂_VP : c₂ ∈ V_P := (Finset.mem_filter.mp hc₂_mem1).1
    have hc₁_deg1 : (P.filter (fun s => decide (c₁ ∈ s))).length = 1 :=
      (Finset.mem_filter.mp hc₁_mem1).2
    have hc₂_deg1 : (P.filter (fun s => decide (c₂ ∈ s))).length = 1 :=
      (Finset.mem_filter.mp hc₂_mem1).2

    have hSumInc : ∀ L : List (Finset (Fin m)),
        (∀ s ∈ L, s.card = 2 ∧ s ⊆ V_P) →
        ∑ u ∈ V_P, (L.filter (fun s => decide (u ∈ s))).length = 2 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons s tl ih =>
        have hs : s.card = 2 ∧ s ⊆ V_P := hL s List.mem_cons_self
        have htl : ∀ t ∈ tl, t.card = 2 ∧ t ⊆ V_P :=
          fun t ht => hL t (List.mem_cons_of_mem s ht)
        have hPoint : ∀ u ∈ V_P,
            ((s :: tl).filter (fun t => decide (u ∈ t))).length =
              (if u ∈ s then 1 else 0) + (tl.filter (fun t => decide (u ∈ t))).length := by
          intro u _
          by_cases hus : u ∈ s
          · simp [hus]
            omega
          · simp [hus]
        rw [Finset.sum_congr rfl hPoint, Finset.sum_add_distrib, ih htl]
        have hBoole : (∑ u ∈ V_P, if u ∈ s then (1 : ℕ) else 0) = 2 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hFiltS : V_P.filter (fun u => u ∈ s) = s := by
            ext u
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hs.2 h, h⟩⟩
          rw [hFiltS, hs.1]
        rw [hBoole, List.length_cons]
        omega

    have hVP_card : V_P.card = P.length + 1 := by
      have hSumP : ∑ u ∈ V_P, (P.filter (fun s => decide (u ∈ s))).length = 2 * P.length := by
        refine hSumInc P (fun s hs => ⟨(hP_s s hs).1, fun u hus => ?_⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hus⟩
      have hV₁_sub : V₁ ⊆ V_P := Finset.filter_subset _ V_P
      have hSplitSum := Finset.sum_sdiff hV₁_sub (f := fun u =>
        (P.filter (fun s => decide (u ∈ s))).length)
      have hSumV₁ : ∑ u ∈ V₁, (P.filter (fun s => decide (u ∈ s))).length = 2 := by
        calc ∑ u ∈ V₁, (P.filter (fun s => decide (u ∈ s))).length
            = ∑ _u ∈ V₁, 1 := Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
          _ = V₁.card := by simp
          _ = 2 := hV₁_card
      have hSumRest : ∑ u ∈ V_P \ V₁, (P.filter (fun s => decide (u ∈ s))).length =
          2 * (V_P \ V₁).card := by
        calc ∑ u ∈ V_P \ V₁, (P.filter (fun s => decide (u ∈ s))).length
            = ∑ _u ∈ V_P \ V₁, 2 := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              obtain ⟨huP, huNot1⟩ := Finset.mem_sdiff.mp hu
              rcases hDeg12_P u huP with h1 | h2
              · exact False.elim (huNot1 (Finset.mem_filter.mpr ⟨huP, h1⟩))
              · exact h2
          _ = (V_P \ V₁).card * 2 := by simp
          _ = 2 * (V_P \ V₁).card := Nat.mul_comm _ _
      have hCardSplit : (V_P \ V₁).card + 2 = V_P.card := by
        calc (V_P \ V₁).card + 2 = (V_P \ V₁).card + V₁.card := by rw [hV₁_card]
          _ = V_P.card := Finset.card_sdiff_add_card_eq_card hV₁_sub
      omega

    
    let emit : Finset (Fin m) → List (Finset (Fin m)) :=
      fun s => [insert p_a s, insert p_b s]
    have hEm : ∀ s : Finset (Fin m), emit s = [insert p_a s, insert p_b s] := fun _ => rfl
    have hTris_eq : tris_susp = P.flatMap emit := rfl

    have hD1 : tris_susp ≠ [] := by
      intro hNil
      have hMem : insert p_a s₀ ∈ tris_susp := by
        rw [hTris_eq, List.mem_flatMap]
        exact ⟨s₀, hs₀, by simp [hEm]⟩
      rw [hNil] at hMem
      cases hMem

    have hLen_susp : tris_susp.length = 2 * P.length := by
      rw [hTris_eq]
      have hAux : ∀ L : List (Finset (Fin m)), (L.flatMap emit).length = 2 * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons s tl ih =>
          rw [List.flatMap_cons, hEm s, List.cons_append, List.cons_append, List.nil_append,
            List.length_cons, List.length_cons, List.length_cons, ih]
          omega
      exact hAux P

    have hD3 : ∀ f ∈ tris_susp, f.card = 3 := by
      intro f hf
      rw [hTris_eq, List.mem_flatMap] at hf
      rcases hf with ⟨s, hs, hf_em⟩
      rw [hEm s] at hf_em
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_em
      rcases hf_em with rfl | rfl
      · rw [Finset.card_insert_of_notMem (hP_s s hs).2.1, (hP_s s hs).1]
      · rw [Finset.card_insert_of_notMem (hP_s s hs).2.2, (hP_s s hs).1]

    have hD2 : tris_susp.Nodup := by
      rw [hTris_eq]
      have hAux : ∀ L : List (Finset (Fin m)),
          L.Nodup → (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) → (L.flatMap emit).Nodup := by
        intro L hnd hAvoid
        induction L with
        | nil => simp
        | cons s tl ih =>
          obtain ⟨hs_not_tl, htl_nd⟩ := List.nodup_cons.mp hnd
          have hs_av : p_a ∉ s ∧ p_b ∉ s := hAvoid s List.mem_cons_self
          have htl_av : ∀ t ∈ tl, p_a ∉ t ∧ p_b ∉ t :=
            fun t ht => hAvoid t (List.mem_cons_of_mem s ht)
          rw [List.flatMap_cons, hEm s, List.cons_append, List.cons_append, List.nil_append,
            List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, ih htl_nd htl_av⟩
          · intro hMem
            rcases List.mem_cons.mp hMem with hEq | hMemTl
            · have hpa_in : p_a ∈ insert p_b s := hEq ▸ Finset.mem_insert_self p_a s
              rcases Finset.mem_insert.mp hpa_in with h1 | h2
              · exact hp_ab h1
              · exact hs_av.1 h2
            · obtain ⟨t, ht, hMemEm⟩ := List.mem_flatMap.mp hMemTl
              rw [hEm t] at hMemEm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemEm
              rcases hMemEm with hEq | hEq
              · have hst : s = t := by
                  calc s = (insert p_a s).erase p_a := (Finset.erase_insert hs_av.1).symm
                    _ = (insert p_a t).erase p_a := by rw [hEq]
                    _ = t := Finset.erase_insert (htl_av t ht).1
                exact hs_not_tl (hst ▸ ht)
              · have hpa_in : p_a ∈ insert p_b t := hEq ▸ Finset.mem_insert_self p_a s
                rcases Finset.mem_insert.mp hpa_in with h1 | h2
                · exact hp_ab h1
                · exact (htl_av t ht).1 h2
          · intro hMemTl
            obtain ⟨t, ht, hMemEm⟩ := List.mem_flatMap.mp hMemTl
            rw [hEm t] at hMemEm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemEm
            rcases hMemEm with hEq | hEq
            · have hpb_in : p_b ∈ insert p_a t := hEq ▸ Finset.mem_insert_self p_b s
              rcases Finset.mem_insert.mp hpb_in with h1 | h2
              · exact hp_ab h1.symm
              · exact (htl_av t ht).2 h2
            · have hst : s = t := by
                calc s = (insert p_b s).erase p_b := (Finset.erase_insert hs_av.2).symm
                  _ = (insert p_b t).erase p_b := by rw [hEq]
                  _ = t := Finset.erase_insert (htl_av t ht).2
              exact hs_not_tl (hst ▸ ht)
      exact hAux P hP_nd (fun s hs => (hP_s s hs).2)

    have hVerts_susp : surf2Verts m tris_susp = insert p_a (insert p_b V_P) := by
      ext v
      simp only [surf2Verts, V_P, hTris_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_flatMap, Finset.mem_insert]
      constructor
      · rintro ⟨f, ⟨s, hs, hf_em⟩, hvf⟩
        rw [hEm s] at hf_em
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_em
        rcases hf_em with rfl | rfl
        · rcases Finset.mem_insert.mp hvf with hEq | hvs
          · exact Or.inl hEq
          · exact Or.inr (Or.inr ⟨s, hs, hvs⟩)
        · rcases Finset.mem_insert.mp hvf with hEq | hvs
          · exact Or.inr (Or.inl hEq)
          · exact Or.inr (Or.inr ⟨s, hs, hvs⟩)
      · rintro (hEq | hEq | ⟨s, hs, hvs⟩)
        · rw [hEq]; exact ⟨insert p_a s₀, ⟨s₀, hs₀, by simp [hEm]⟩, Finset.mem_insert_self p_a s₀⟩
        · rw [hEq]; exact ⟨insert p_b s₀, ⟨s₀, hs₀, by simp [hEm]⟩, Finset.mem_insert_self p_b s₀⟩
        · exact ⟨insert p_a s, ⟨s, hs, by simp [hEm]⟩, Finset.mem_insert_of_mem hvs⟩

    have hD6 : IsSimpleGraphConn (surf2Verts m tris_susp) tris_susp := by
      have hMemA : ∀ s ∈ P, insert p_a s ∈ tris_susp := fun s hs => by
        rw [hTris_eq, List.mem_flatMap]; exact ⟨s, hs, by simp [hEm]⟩
      have hMemB : ∀ s ∈ P, insert p_b s ∈ tris_susp := fun s hs => by
        rw [hTris_eq, List.mem_flatMap]; exact ⟨s, hs, by simp [hEm]⟩
      have hToPa : ∀ w ∈ surf2Verts m tris_susp,
          Relation.ReflTransGen (fun a b => ∃ f ∈ tris_susp, a ∈ f ∧ b ∈ f) w p_a := by
        intro w hw
        rw [hVerts_susp] at hw
        simp only [Finset.mem_insert] at hw
        rcases hw with hEq | hEq | hwP
        · rw [hEq]
        · rw [hEq]
          exact (Relation.ReflTransGen.single ⟨insert p_b s₀, hMemB s₀ hs₀,
            Finset.mem_insert_self p_b s₀, Finset.mem_insert_of_mem hu₀_s₀⟩).trans
            (.single ⟨insert p_a s₀, hMemA s₀ hs₀,
              Finset.mem_insert_of_mem hu₀_s₀, Finset.mem_insert_self p_a s₀⟩)
        · obtain ⟨_, s, hs, hws⟩ := Finset.mem_filter.mp hwP
          exact .single ⟨insert p_a s, hMemA s hs,
            Finset.mem_insert_of_mem hws, Finset.mem_insert_self p_a s⟩
      refine ⟨⟨p_a, by rw [hVerts_susp]; simp⟩, fun u hu v hv => ?_⟩
      refine (hToPa u hu).trans (hSymmRTG ?_ (hToPa v hv))
      rintro x y ⟨f, hf, hxf, hyf⟩
      exact ⟨f, hf, hyf, hxf⟩

    
    let E_eq : Finset (Finset (Fin m)) := P.toFinset
    let E_a : Finset (Finset (Fin m)) := V_P.image (fun u => ({p_a, u} : Finset (Fin m)))
    let E_b : Finset (Finset (Fin m)) := V_P.image (fun u => ({p_b, u} : Finset (Fin m)))

    have hMult_eq : ∀ e ∈ P, (tris_susp.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      have ⟨he_card, hpa_e, hpb_e⟩ := hP_s e he
      have hSubIff : ∀ (p : Fin m) (s : Finset (Fin m)),
          p ∉ e → s.card = 2 → (e ⊆ insert p s ↔ s = e) := by
        intro p s hp_e hs_card
        constructor
        · intro hsub
          have hsub_s : e ⊆ s := by
            intro x hxe
            rcases Finset.mem_insert.mp (hsub hxe) with hEq | hxs
            · exact False.elim (hp_e (hEq ▸ hxe))
            · exact hxs
          exact (Finset.eq_of_subset_of_card_le hsub_s (by rw [hs_card, he_card])).symm
        · intro hEq
          rw [hEq]
          exact Finset.subset_insert p e
      have hNoneL : ∀ L : List (Finset (Fin m)),
          (∀ s ∈ L, s.card = 2) → e ∉ L →
          ((L.flatMap emit).filter (fun f => decide (e ⊆ f))).length = 0 := by
        intro L hL_c he_not
        induction L with
        | nil => simp
        | cons s tl ih =>
          have hse : s ≠ e := fun h => he_not (h ▸ List.mem_cons_self)
          have hna : ¬ (e ⊆ insert p_a s) :=
            fun h => hse ((hSubIff p_a s hpa_e (hL_c s List.mem_cons_self)).mp h)
          have hnb : ¬ (e ⊆ insert p_b s) :=
            fun h => hse ((hSubIff p_b s hpb_e (hL_c s List.mem_cons_self)).mp h)
          simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append, List.filter_cons,
            decide_eq_false hna, decide_eq_false hnb, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun t ht => hL_c t (List.mem_cons_of_mem s ht))
            (fun h => he_not (List.mem_cons_of_mem s h))
      have hMemL : ∀ L : List (Finset (Fin m)),
          L.Nodup → (∀ s ∈ L, s.card = 2) → e ∈ L →
          ((L.flatMap emit).filter (fun f => decide (e ⊆ f))).length = 2 := by
        intro L hnd hL_c he_in
        induction L with
        | nil => cases he_in
        | cons s tl ih =>
          obtain ⟨hs_not_tl, htl_nd⟩ := List.nodup_cons.mp hnd
          rcases List.mem_cons.mp he_in with he_eq_s | he_tl
          · have hNone0 : ((tl.flatMap emit).filter (fun f => decide (e ⊆ f))).length = 0 :=
              hNoneL tl (fun t ht => hL_c t (List.mem_cons_of_mem s ht))
                (he_eq_s.symm ▸ hs_not_tl)
            have hya : e ⊆ insert p_a s := he_eq_s ▸ Finset.subset_insert p_a s
            have hyb : e ⊆ insert p_b s := he_eq_s ▸ Finset.subset_insert p_b s
            simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append, List.filter_cons,
              decide_eq_true hya, decide_eq_true hyb, ↓reduceIte, List.length_cons, hNone0]
          · have hse : s ≠ e := fun h => hs_not_tl (h ▸ he_tl)
            have hna : ¬ (e ⊆ insert p_a s) :=
              fun h => hse ((hSubIff p_a s hpa_e (hL_c s List.mem_cons_self)).mp h)
            have hnb : ¬ (e ⊆ insert p_b s) :=
              fun h => hse ((hSubIff p_b s hpb_e (hL_c s List.mem_cons_self)).mp h)
            simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append, List.filter_cons,
              decide_eq_false hna, decide_eq_false hnb, Bool.false_eq_true, ↓reduceIte]
            exact ih htl_nd (fun t ht => hL_c t (List.mem_cons_of_mem s ht)) he_tl
      rw [hTris_eq]
      exact hMemL P hP_nd (fun s hs => (hP_s s hs).1) he

    have hMult_pole : ∀ (p : Fin m), (p = p_a ∨ p = p_b) → ∀ u ∈ V_P,
        (tris_susp.filter (fun f => decide (({p, u} : Finset (Fin m)) ⊆ f))).length =
          (P.filter (fun s => decide (u ∈ s))).length := by
      intro p hp u hu
      have ⟨hu_pa, hu_pb⟩ := hVP_ne_poles u hu
      have hSubSame : ∀ (q : Fin m) (s : Finset (Fin m)),
          u ≠ q → (({q, u} : Finset (Fin m)) ⊆ insert q s ↔ u ∈ s) := by
        intro q s hu_q
        constructor
        · intro hsub
          have hu_in : u ∈ insert q s := hsub (by simp : u ∈ ({q, u} : Finset (Fin m)))
          rcases Finset.mem_insert.mp hu_in with hEq | hus
          · exact False.elim (hu_q hEq)
          · exact hus
        · intro hus x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hEq | hEq
          · rw [hEq]; exact Finset.mem_insert_self q s
          · rw [hEq]; exact Finset.mem_insert_of_mem hus
      have hSubDiff : ∀ (q₁ q₂ : Fin m) (s : Finset (Fin m)),
          q₁ ≠ q₂ → q₁ ∉ s → ¬ (({q₁, u} : Finset (Fin m)) ⊆ insert q₂ s) := by
        intro q₁ q₂ s hq12 hq1_s hsub
        have hq1_in : q₁ ∈ insert q₂ s := hsub (by simp : q₁ ∈ ({q₁, u} : Finset (Fin m)))
        rcases Finset.mem_insert.mp hq1_in with hEq | hmem
        · exact hq12 hEq
        · exact hq1_s hmem
      have hAux : ∀ L : List (Finset (Fin m)),
          (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
          ((L.flatMap emit).filter (fun f => decide (({p, u} : Finset (Fin m)) ⊆ f))).length =
            (L.filter (fun s => decide (u ∈ s))).length := by
        intro L hAv
        induction L with
        | nil => simp
        | cons s tl ih =>
          have hs_av : p_a ∉ s ∧ p_b ∉ s := hAv s List.mem_cons_self
          have htl_av : ∀ t ∈ tl, p_a ∉ t ∧ p_b ∉ t :=
            fun t ht => hAv t (List.mem_cons_of_mem s ht)
          rcases hp with hp_eq | hp_eq
          · rw [hp_eq]
            have ih' : ((tl.flatMap emit).filter
                (fun f => decide (({p_a, u} : Finset (Fin m)) ⊆ f))).length =
                (tl.filter (fun s => decide (u ∈ s))).length := by
              rw [← hp_eq]; exact ih htl_av
            have hnb : ¬ (({p_a, u} : Finset (Fin m)) ⊆ insert p_b s) :=
              hSubDiff p_a p_b s hp_ab hs_av.1
            by_cases hus : u ∈ s
            · have hya : ({p_a, u} : Finset (Fin m)) ⊆ insert p_a s :=
                (hSubSame p_a s hu_pa).mpr hus
              simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append,
                List.filter_cons, decide_eq_true hya, decide_eq_false hnb, decide_eq_true hus,
                Bool.false_eq_true, ↓reduceIte, List.length_cons]
              rw [ih']
            · have hna : ¬ (({p_a, u} : Finset (Fin m)) ⊆ insert p_a s) :=
                fun h => hus ((hSubSame p_a s hu_pa).mp h)
              simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append,
                List.filter_cons, decide_eq_false hna, decide_eq_false hnb, decide_eq_false hus,
                Bool.false_eq_true, ↓reduceIte]
              exact ih'
          · rw [hp_eq]
            have ih' : ((tl.flatMap emit).filter
                (fun f => decide (({p_b, u} : Finset (Fin m)) ⊆ f))).length =
                (tl.filter (fun s => decide (u ∈ s))).length := by
              rw [← hp_eq]; exact ih htl_av
            have hna : ¬ (({p_b, u} : Finset (Fin m)) ⊆ insert p_a s) :=
              hSubDiff p_b p_a s hp_ab.symm hs_av.2
            by_cases hus : u ∈ s
            · have hyb : ({p_b, u} : Finset (Fin m)) ⊆ insert p_b s :=
                (hSubSame p_b s hu_pb).mpr hus
              simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append,
                List.filter_cons, decide_eq_false hna, decide_eq_true hyb, decide_eq_true hus,
                Bool.false_eq_true, ↓reduceIte, List.length_cons]
              rw [ih']
            · have hnb : ¬ (({p_b, u} : Finset (Fin m)) ⊆ insert p_b s) :=
                fun h => hus ((hSubSame p_b s hu_pb).mp h)
              simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append,
                List.filter_cons, decide_eq_false hna, decide_eq_false hnb, decide_eq_false hus,
                Bool.false_eq_true, ↓reduceIte]
              exact ih'
      rw [hTris_eq]
      exact hAux P (fun s hs => (hP_s s hs).2)

    have hEdges_susp : surf2Edges m tris_susp = (E_eq ∪ E_a) ∪ E_b := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, E_eq, E_a, E_b, List.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨he_card, f, hf, hsub⟩
        rw [hTris_eq, List.mem_flatMap] at hf
        rcases hf with ⟨s, hs, hf_em⟩
        have ⟨hs_card, hpa_s, hpb_s⟩ := hP_s s hs
        rw [hEm s] at hf_em
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_em
        by_cases hpa : p_a ∈ e
        · left; right
          obtain ⟨u, hue, hu_ne, he_eq⟩ := hEraseCard2 e p_a he_card hpa
          rcases hf_em with rfl | rfl
          · have hus : u ∈ s := by
              rcases Finset.mem_insert.mp (hsub hue) with hEq | hus
              · exact False.elim (hu_ne hEq)
              · exact hus
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hus⟩, he_eq.symm⟩
          · exfalso
            rcases Finset.mem_insert.mp (hsub hpa) with h1 | h2
            · exact hp_ab h1
            · exact hpa_s h2
        · by_cases hpb : p_b ∈ e
          · right
            obtain ⟨u, hue, hu_ne, he_eq⟩ := hEraseCard2 e p_b he_card hpb
            rcases hf_em with rfl | rfl
            · exfalso
              rcases Finset.mem_insert.mp (hsub hpb) with h1 | h2
              · exact hp_ab h1.symm
              · exact hpb_s h2
            · have hus : u ∈ s := by
                rcases Finset.mem_insert.mp (hsub hue) with hEq | hus
                · exact False.elim (hu_ne hEq)
                · exact hus
              exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs, hus⟩, he_eq.symm⟩
          · left; left
            have hsub_s : e ⊆ s := by
              intro x hxe
              rcases hf_em with rfl | rfl
              · rcases Finset.mem_insert.mp (hsub hxe) with hEq | hxs
                · exact False.elim (hpa (hEq ▸ hxe))
                · exact hxs
              · rcases Finset.mem_insert.mp (hsub hxe) with hEq | hxs
                · exact False.elim (hpb (hEq ▸ hxe))
                · exact hxs
            have he_eq : e = s :=
              Finset.eq_of_subset_of_card_le hsub_s (by rw [hs_card, he_card])
            exact he_eq ▸ hs
      · rintro ((he_P | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
        · refine ⟨(hP_s e he_P).1, insert p_a e, ?_, Finset.subset_insert p_a e⟩
          rw [hTris_eq, List.mem_flatMap]
          exact ⟨e, he_P, by simp [hEm]⟩
        · obtain ⟨_, s, hs, hus⟩ := Finset.mem_filter.mp hu
          refine ⟨Finset.card_pair (hVP_ne_poles u hu).1.symm, insert p_a s, ?_, ?_⟩
          · rw [hTris_eq, List.mem_flatMap]
            exact ⟨s, hs, by simp [hEm]⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hEq | hEq
            · rw [hEq]; exact Finset.mem_insert_self p_a s
            · rw [hEq]; exact Finset.mem_insert_of_mem hus
        · obtain ⟨_, s, hs, hus⟩ := Finset.mem_filter.mp hu
          refine ⟨Finset.card_pair (hVP_ne_poles u hu).2.symm, insert p_b s, ?_, ?_⟩
          · rw [hTris_eq, List.mem_flatMap]
            exact ⟨s, hs, by simp [hEm]⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hEq | hEq
            · rw [hEq]; exact Finset.mem_insert_self p_b s
            · rw [hEq]; exact Finset.mem_insert_of_mem hus

    have hD4 : ∀ e ∈ surf2Edges m tris_susp,
        (tris_susp.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris_susp.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rw [hEdges_susp] at he
      simp only [Finset.mem_union] at he
      rcases he with (he_eq | he_a) | he_b
      · exact Or.inr (hMult_eq e (List.mem_toFinset.mp he_eq))
      · rcases Finset.mem_image.mp he_a with ⟨u, hu, rfl⟩
        rw [hMult_pole p_a (Or.inl rfl) u hu]
        exact hDeg12_P u hu
      · rcases Finset.mem_image.mp he_b with ⟨u, hu, rfl⟩
        rw [hMult_pole p_b (Or.inr rfl) u hu]
        exact hDeg12_P u hu

    have hBdry_susp : surf2BdryEdges m tris_susp =
        ({{p_a, c₁}, {p_a, c₂}, {p_b, c₁}, {p_b, c₂}} : Finset (Finset (Fin m))) := by
      ext e
      simp only [surf2BdryEdges, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he_ed, hlen1⟩
        rw [hEdges_susp] at he_ed
        simp only [Finset.mem_union] at he_ed
        rcases he_ed with (he_eq | he_a) | he_b
        · rw [hMult_eq e (List.mem_toFinset.mp he_eq)] at hlen1
          omega
        · rcases Finset.mem_image.mp he_a with ⟨u, hu, rfl⟩
          rw [hMult_pole p_a (Or.inl rfl) u hu] at hlen1
          have hu1 : u ∈ V₁ := Finset.mem_filter.mpr ⟨hu, hlen1⟩
          rw [hV₁_eq] at hu1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
          rcases hu1 with hu_eq | hu_eq
          · rw [hu_eq]; exact Or.inl rfl
          · rw [hu_eq]; exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_image.mp he_b with ⟨u, hu, rfl⟩
          rw [hMult_pole p_b (Or.inr rfl) u hu] at hlen1
          have hu1 : u ∈ V₁ := Finset.mem_filter.mpr ⟨hu, hlen1⟩
          rw [hV₁_eq] at hu1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
          rcases hu1 with hu_eq | hu_eq
          · rw [hu_eq]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [hu_eq]; exact Or.inr (Or.inr (Or.inr rfl))
      · have hMemEa : ∀ c ∈ V_P, ({p_a, c} : Finset (Fin m)) ∈ surf2Edges m tris_susp := by
          intro c hc
          rw [hEdges_susp]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
        have hMemEb : ∀ c ∈ V_P, ({p_b, c} : Finset (Fin m)) ∈ surf2Edges m tris_susp := by
          intro c hc
          rw [hEdges_susp]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)
        rintro (he_eq | he_eq | he_eq | he_eq)
        · rw [he_eq]; exact ⟨hMemEa c₁ hc₁_VP, (hMult_pole p_a (Or.inl rfl) c₁ hc₁_VP).trans hc₁_deg1⟩
        · rw [he_eq]; exact ⟨hMemEa c₂ hc₂_VP, (hMult_pole p_a (Or.inl rfl) c₂ hc₂_VP).trans hc₂_deg1⟩
        · rw [he_eq]; exact ⟨hMemEb c₁ hc₁_VP, (hMult_pole p_b (Or.inr rfl) c₁ hc₁_VP).trans hc₁_deg1⟩
        · rw [he_eq]; exact ⟨hMemEb c₂ hc₂_VP, (hMult_pole p_b (Or.inr rfl) c₂ hc₂_VP).trans hc₂_deg1⟩

    have hD7 : (surf2BdryEdges m tris_susp).Nonempty :=
      ⟨{p_a, c₁}, by rw [hBdry_susp]; simp⟩

    have hD8 : ∀ u : Fin m, (∃ e ∈ surf2BdryEdges m tris_susp, u ∈ e) →
        ∀ v : Fin m, (∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e) →
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ surf2BdryEdges m tris_susp, a ∈ e ∧ b ∈ e) u v := by
      have hBdryVertIff : ∀ x : Fin m,
          (∃ e ∈ surf2BdryEdges m tris_susp, x ∈ e) ↔ (x = p_a ∨ x = p_b ∨ x = c₁ ∨ x = c₂) := by
        intro x
        rw [hBdry_susp]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨e, he1 | he2 | he3 | he4, hx⟩
          · rw [he1] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
          · rw [he2] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
          · rw [he3] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
          · rw [he4] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
        · rintro (hx_eq | hx_eq | hx_eq | hx_eq)
          · rw [hx_eq]; exact ⟨{p_a, c₁}, Or.inl rfl, by simp⟩
          · rw [hx_eq]; exact ⟨{p_b, c₁}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
          · rw [hx_eq]; exact ⟨{p_a, c₁}, Or.inl rfl, by simp⟩
          · rw [hx_eq]; exact ⟨{p_a, c₂}, Or.inr (Or.inl rfl), by simp⟩
      have hToPaB : ∀ x : Fin m, (x = p_a ∨ x = p_b ∨ x = c₁ ∨ x = c₂) →
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ surf2BdryEdges m tris_susp, a ∈ e ∧ b ∈ e) x p_a := by
        rintro x (hx_eq | hx_eq | hx_eq | hx_eq)
        · rw [hx_eq]
        · rw [hx_eq]
          have hStep1 : Relation.ReflTransGen
              (fun a b => ∃ e ∈ surf2BdryEdges m tris_susp, a ∈ e ∧ b ∈ e) p_b c₁ :=
            .single ⟨{p_b, c₁}, by rw [hBdry_susp]; simp, by simp, by simp⟩
          have hStep2 : Relation.ReflTransGen
              (fun a b => ∃ e ∈ surf2BdryEdges m tris_susp, a ∈ e ∧ b ∈ e) c₁ p_a :=
            .single ⟨{p_a, c₁}, by rw [hBdry_susp]; simp, by simp, by simp⟩
          exact hStep1.trans hStep2
        · rw [hx_eq]; exact .single ⟨{p_a, c₁}, by rw [hBdry_susp]; simp, by simp, by simp⟩
        · rw [hx_eq]; exact .single ⟨{p_a, c₂}, by rw [hBdry_susp]; simp, by simp, by simp⟩
      intro u hu v hv
      refine (hToPaB u ((hBdryVertIff u).mp hu)).trans
        (hSymmRTG ?_ (hToPaB v ((hBdryVertIff v).mp hv)))
      rintro x y ⟨e, he, hxe, hye⟩
      exact ⟨e, he, hye, hxe⟩

    have hD9 : ((surf2Verts m tris_susp).card : ℤ) -
        ((surf2Edges m tris_susp).card : ℤ) + (tris_susp.length : ℤ) = 1 := by
      have hDisj_eq_a : Disjoint E_eq E_a := by
        rw [Finset.disjoint_left]
        intro e he_eq he_a
        rcases Finset.mem_image.mp he_a with ⟨u, _, rfl⟩
        exact (hP_s _ (List.mem_toFinset.mp he_eq)).2.1 (by simp)
      have hDisj_eqa_b : Disjoint (E_eq ∪ E_a) E_b := by
        rw [Finset.disjoint_left]
        intro e he_eqa he_b
        rcases Finset.mem_image.mp he_b with ⟨u, _, rfl⟩
        rcases Finset.mem_union.mp he_eqa with he_eq | he_a
        · exact (hP_s _ (List.mem_toFinset.mp he_eq)).2.2 (by simp)
        · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp he_a
          have hpb_in : p_b ∈ ({p_a, w} : Finset (Fin m)) := hw_eq ▸ (by simp)
          rcases Finset.mem_insert.mp hpb_in with h1 | h2
          · exact hp_ab h1.symm
          · exact (hVP_ne_poles w hw).2 (Finset.mem_singleton.mp h2).symm
      have hCard_eq : E_eq.card = P.length := List.toFinset_card_of_nodup hP_nd
      have hCard_a : E_a.card = V_P.card := by
        refine Finset.card_image_of_injOn (fun u₁ hu₁ u₂ _ hEq => ?_)
        have hm1 : u₁ ∈ ({p_a, u₂} : Finset (Fin m)) := hEq ▸ (by simp)
        rcases Finset.mem_insert.mp hm1 with hEq1 | h12
        · exact False.elim ((hVP_ne_poles _ hu₁).1 hEq1)
        · exact Finset.mem_singleton.mp h12
      have hCard_b : E_b.card = V_P.card := by
        refine Finset.card_image_of_injOn (fun u₁ hu₁ u₂ _ hEq => ?_)
        have hm1 : u₁ ∈ ({p_b, u₂} : Finset (Fin m)) := hEq ▸ (by simp)
        rcases Finset.mem_insert.mp hm1 with hEq1 | h12
        · exact False.elim ((hVP_ne_poles _ hu₁).2 hEq1)
        · exact Finset.mem_singleton.mp h12
      have hpa_not_bVP : p_a ∉ insert p_b V_P := by
        simp [hp_ab, hpa_not_VP]
      have hCard_V : (surf2Verts m tris_susp).card = P.length + 3 := by
        rw [hVerts_susp, Finset.card_insert_of_notMem hpa_not_bVP,
          Finset.card_insert_of_notMem hpb_not_VP, hVP_card]
      have hCard_E : (surf2Edges m tris_susp).card = 3 * P.length + 2 := by
        rw [hEdges_susp, Finset.card_union_of_disjoint hDisj_eqa_b,
          Finset.card_union_of_disjoint hDisj_eq_a, hCard_eq, hCard_a, hCard_b, hVP_card]
        omega
      rw [hCard_V, hCard_E, hLen_susp]
      omega

    
    have hD5 : ∀ v ∈ surf2Verts m tris_susp,
        let lkEdges := (tris_susp.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      have hPoleLk : ∀ (p : Fin m), (p = p_a ∨ p = p_b) →
          ((tris_susp.filter (fun f => decide (p ∈ f))).map (fun f => f \ {p})) = P := by
        intro p hp
        rw [hTris_eq]
        have hAux : ∀ L : List (Finset (Fin m)),
            (∀ s ∈ L, p_a ∉ s ∧ p_b ∉ s) →
            (((L.flatMap emit).filter (fun f => decide (p ∈ f))).map (fun f => f \ {p})) = L := by
          intro L hAv
          induction L with
          | nil => simp
          | cons s tl ih =>
            have hs_av : p_a ∉ s ∧ p_b ∉ s := hAv s List.mem_cons_self
            have htl_av : ∀ t ∈ tl, p_a ∉ t ∧ p_b ∉ t :=
              fun t ht => hAv t (List.mem_cons_of_mem s ht)
            rcases hp with hp_eq | hp_eq
            · rw [hp_eq]
              have ih' : (((tl.flatMap emit).filter (fun f => decide (p_a ∈ f))).map
                  (fun f => f \ {p_a})) = tl := by
                rw [← hp_eq]; exact ih htl_av
              have hnb : p_a ∉ insert p_b s := by simp [hp_ab, hs_av.1]
              have hSd : (insert p_a s) \ {p_a} = s := by
                rw [Finset.sdiff_singleton_eq_erase]
                exact Finset.erase_insert hs_av.1
              simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append,
                List.filter_cons, Finset.mem_insert_self, decide_true, decide_eq_false hnb,
                Bool.false_eq_true, ↓reduceIte, List.map_cons, hSd]
              rw [ih']
            · rw [hp_eq]
              have ih' : (((tl.flatMap emit).filter (fun f => decide (p_b ∈ f))).map
                  (fun f => f \ {p_b})) = tl := by
                rw [← hp_eq]; exact ih htl_av
              have hna : p_b ∉ insert p_a s := by simp [hp_ab.symm, hs_av.2]
              have hSd : (insert p_b s) \ {p_b} = s := by
                rw [Finset.sdiff_singleton_eq_erase]
                exact Finset.erase_insert hs_av.2
              simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append,
                List.filter_cons, decide_eq_false hna, Finset.mem_insert_self, decide_true,
                Bool.false_eq_true, ↓reduceIte, List.map_cons, hSd]
              rw [ih']
        exact hAux P (fun s hs => (hP_s s hs).2)

      have hEqFilt : ∀ v : Fin m, v ≠ p_a → v ≠ p_b →
          tris_susp.filter (fun f => decide (v ∈ f)) =
            (P.filter (fun s => decide (v ∈ s))).flatMap emit := by
        intro v hva hvb
        rw [hTris_eq]
        have hAux : ∀ L : List (Finset (Fin m)),
            (L.flatMap emit).filter (fun f => decide (v ∈ f)) =
              (L.filter (fun s => decide (v ∈ s))).flatMap emit := by
          intro L
          induction L with
          | nil => simp
          | cons s tl ih =>
            by_cases hvs : v ∈ s
            · have hya : v ∈ insert p_a s := Finset.mem_insert_of_mem hvs
              have hyb : v ∈ insert p_b s := Finset.mem_insert_of_mem hvs
              simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append,
                List.filter_cons, decide_eq_true hya, decide_eq_true hyb, decide_eq_true hvs,
                ↓reduceIte]
              rw [ih]
            · have hna : v ∉ insert p_a s := by simp [hva, hvs]
              have hnb : v ∉ insert p_b s := by simp [hvb, hvs]
              simp only [List.flatMap_cons, hEm s, List.cons_append, List.nil_append,
                List.filter_cons, decide_eq_false hna, decide_eq_false hnb, decide_eq_false hvs,
                Bool.false_eq_true, ↓reduceIte]
              exact ih
        exact hAux P

      intro v hv lkEdges lkVerts
      rw [hVerts_susp] at hv
      simp only [Finset.mem_insert] at hv
      rcases hv with hv_eq | hv_eq | hvP
      · 
        have hIsBdry : ∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e := by
          rw [hv_eq]; exact ⟨{p_a, c₁}, by rw [hBdry_susp]; simp, by simp⟩
        have hlk : lkEdges = P := hPoleLk v (Or.inl hv_eq)
        obtain ⟨trConn, trCard1, trDeg12, _⟩ := hTransferLink P lkEdges hlk
        exact ⟨trConn hConn_P,
          fun _ => ⟨trCard1 hDeg1_card, trDeg12 hDeg12_P⟩,
          fun hNot => False.elim (hNot hIsBdry)⟩
      · 
        have hIsBdry : ∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e := by
          rw [hv_eq]; exact ⟨{p_b, c₁}, by rw [hBdry_susp]; simp, by simp⟩
        have hlk : lkEdges = P := hPoleLk v (Or.inr hv_eq)
        obtain ⟨trConn, trCard1, trDeg12, _⟩ := hTransferLink P lkEdges hlk
        exact ⟨trConn hConn_P,
          fun _ => ⟨trCard1 hDeg1_card, trDeg12 hDeg12_P⟩,
          fun hNot => False.elim (hNot hIsBdry)⟩
      · 
        have ⟨hva, hvb⟩ := hVP_ne_poles v hvP
        rcases hDeg12_P v hvP with hDeg1 | hDeg2
        · 
          have hv_V₁ : v ∈ V₁ := Finset.mem_filter.mpr ⟨hvP, hDeg1⟩
          have hIsBdry : ∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e := by
            rw [hV₁_eq] at hv_V₁
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_V₁
            rcases hv_V₁ with hv_c | hv_c
            · rw [hv_c]; exact ⟨{p_a, c₁}, by rw [hBdry_susp]; simp, by simp⟩
            · rw [hv_c]; exact ⟨{p_a, c₂}, by rw [hBdry_susp]; simp, by simp⟩
          obtain ⟨s₁, hFilt1⟩ := List.length_eq_one_iff.mp hDeg1
          have hs₁_f : s₁ ∈ P.filter (fun s => decide (v ∈ s)) := by rw [hFilt1]; simp
          have hs₁_P : s₁ ∈ P := (List.mem_filter.mp hs₁_f).1
          have hv_s₁ : v ∈ s₁ := of_decide_eq_true (List.mem_filter.mp hs₁_f).2
          obtain ⟨w₀, hw₀_mem, hw₀_ne_v, hs₁_eq⟩ := hEraseCard2 s₁ v (hP_s s₁ hs₁_P).1 hv_s₁
          have hw₀_ne_pa : w₀ ≠ p_a := fun h => (hP_s s₁ hs₁_P).2.1 (h ▸ hw₀_mem)
          have hw₀_ne_pb : w₀ ≠ p_b := fun h => (hP_s s₁ hs₁_P).2.2 (h ▸ hw₀_mem)
          have hlk : lkEdges = [{w₀, p_a}, {w₀, p_b}] := by
            dsimp only [lkEdges]
            rw [hEqFilt v hva hvb, hFilt1]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hEm,
              List.map_cons, List.map_nil, hs₁_eq,
              hInsertSdiffPair p_a v w₀ hva.symm hw₀_ne_v,
              hInsertSdiffPair p_b v w₀ hvb.symm hw₀_ne_v,
              Finset.pair_comm p_a w₀, Finset.pair_comm p_b w₀]
          obtain ⟨hLkConn, hLkCard1, hLkDeg12⟩ :=
            hPath2Link w₀ p_a p_b lkEdges hw₀_ne_pa hw₀_ne_pb hp_ab hlk
          exact ⟨hLkConn, fun _ => ⟨hLkCard1, hLkDeg12⟩, fun hNot => False.elim (hNot hIsBdry)⟩
        · 
          have hNotBdry : ¬ ∃ e ∈ surf2BdryEdges m tris_susp, v ∈ e := by
            rintro ⟨e, he, hve⟩
            rw [hBdry_susp] at he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            have hv4 : v = p_a ∨ v = p_b ∨ v = c₁ ∨ v = c₂ := by
              rcases he with he1 | he2 | he3 | he4
              · rw [he1] at hve; simp only [Finset.mem_insert, Finset.mem_singleton] at hve; tauto
              · rw [he2] at hve; simp only [Finset.mem_insert, Finset.mem_singleton] at hve; tauto
              · rw [he3] at hve; simp only [Finset.mem_insert, Finset.mem_singleton] at hve; tauto
              · rw [he4] at hve; simp only [Finset.mem_insert, Finset.mem_singleton] at hve; tauto
            rcases hv4 with hv_eq | hv_eq | hv_eq | hv_eq
            · exact hva hv_eq
            · exact hvb hv_eq
            · rw [hv_eq] at hDeg2; omega
            · rw [hv_eq] at hDeg2; omega
          obtain ⟨s₁, s₂, hFilt2⟩ := List.length_eq_two.mp hDeg2
          have hNd12 : ([s₁, s₂] : List (Finset (Fin m))).Nodup := hFilt2 ▸ hP_nd.filter _
          have hs12_ne : s₁ ≠ s₂ := by simpa using hNd12
          have hs₁_f : s₁ ∈ P.filter (fun s => decide (v ∈ s)) := by rw [hFilt2]; simp
          have hs₂_f : s₂ ∈ P.filter (fun s => decide (v ∈ s)) := by rw [hFilt2]; simp
          have hs₁_P : s₁ ∈ P := (List.mem_filter.mp hs₁_f).1
          have hv_s₁ : v ∈ s₁ := of_decide_eq_true (List.mem_filter.mp hs₁_f).2
          have hs₂_P : s₂ ∈ P := (List.mem_filter.mp hs₂_f).1
          have hv_s₂ : v ∈ s₂ := of_decide_eq_true (List.mem_filter.mp hs₂_f).2
          obtain ⟨w₁, hw₁_mem, hw₁_ne_v, hs₁_eq⟩ := hEraseCard2 s₁ v (hP_s s₁ hs₁_P).1 hv_s₁
          obtain ⟨w₂, hw₂_mem, hw₂_ne_v, hs₂_eq⟩ := hEraseCard2 s₂ v (hP_s s₂ hs₂_P).1 hv_s₂
          have hpa_w1 : p_a ≠ w₁ := fun h => (hP_s s₁ hs₁_P).2.1 (h ▸ hw₁_mem)
          have hpb_w1 : p_b ≠ w₁ := fun h => (hP_s s₁ hs₁_P).2.2 (h ▸ hw₁_mem)
          have hpa_w2 : p_a ≠ w₂ := fun h => (hP_s s₂ hs₂_P).2.1 (h ▸ hw₂_mem)
          have hpb_w2 : p_b ≠ w₂ := fun h => (hP_s s₂ hs₂_P).2.2 (h ▸ hw₂_mem)
          have hw1_w2 : w₁ ≠ w₂ := fun h => hs12_ne (by rw [hs₁_eq, hs₂_eq, h])
          have hlk : lkEdges = [{p_a, w₁}, {p_b, w₁}, {p_a, w₂}, {p_b, w₂}] := by
            dsimp only [lkEdges]
            rw [hEqFilt v hva hvb, hFilt2]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hEm,
              List.cons_append, List.nil_append, List.map_cons, List.map_nil, hs₁_eq, hs₂_eq,
              hInsertSdiffPair p_a v w₁ hva.symm hw₁_ne_v,
              hInsertSdiffPair p_b v w₁ hvb.symm hw₁_ne_v,
              hInsertSdiffPair p_a v w₂ hva.symm hw₂_ne_v,
              hInsertSdiffPair p_b v w₂ hvb.symm hw₂_ne_v]
          obtain ⟨hLkConn, hLkDeg2⟩ :=
            hCycle4Link p_a p_b w₁ w₂ lkEdges hp_ab hpa_w1 hpa_w2 hpb_w1 hpb_w2 hw1_w2 hlk
          exact ⟨hLkConn, fun hB => False.elim (hNotBdry hB), fun _ => hLkDeg2⟩

    exact ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9⟩


theorem cut2sh_sd1_flags_facets_and_orient : ∀ (K : ZHCombMan3),
      IsFC1CombMan3 K →
      let D_K : CombMan3 := { n := K.n, pos := fun _ => 0, tets := K.tets, oldBdry := [] }
      let K_sd : ZHCombMan3 := { n := sdVertCard D_K, tets := sdTets D_K }
      let sOf : Fin K_sd.n → Finset (Fin K.n) := sdSimplexDef D_K
      (∀ S : Finset (Fin K_sd.n),
        (∃ t_sd ∈ K_sd.tets, S ⊆ zhTetFinset t_sd) ↔
          (∃ t ∈ K.tets,
            (∀ u ∈ S, sOf u ⊆ zhTetFinset t) ∧
            (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u))) ∧
      (∀ F_sd : Finset (Fin K_sd.n),
        K_sd.isBdryFace F_sd ↔
          ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧
            ∃ x₀ x₁ : Fin K.n, x₀ ∈ f_b ∧ x₁ ∈ f_b ∧ x₀ ≠ x₁ ∧
              F_sd.image sOf = {{x₀}, {x₀, x₁}, f_b}) ∧
      K_sd.tets ≠ [] ∧
      (K_sd.tets.map zhTetFinset).Nodup ∧
      (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd).card = 4) ∧
      (∀ u : Fin K_sd.n, ∃ t_sd ∈ K_sd.tets, u ∈ zhTetFinset t_sd) ∧
      (∀ F_sd : Finset (Fin K_sd.n),
        F_sd.card = 3 →
        (∃ t_sd ∈ K_sd.tets, F_sd ⊆ zhTetFinset t_sd) →
        (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 1 ∨
        (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 2) ∧
      (∀ t₁ ∈ K_sd.tets, ∀ t₂ ∈ K_sd.tets, t₁ ≠ t₂ →
        ∀ a b c : Fin K_sd.n,
          ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) :=
by
  intro K hFC1 D_K K_sd sOf
  rcases hFC1 with ⟨hNeK, hNodupK, hCard4K, -, hMultK, hOrientK, -⟩
  have hNodupTets : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodupK
  have hAttachNodup : K.tets.attach.Nodup := List.nodup_attach.mpr hNodupTets
  have hFinsetInj : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets,
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hNodupTets).mp hNodupK

  
  have hInj_sOf : Function.Injective sOf := by
    intro u₁ u₂ hEq
    exact (sdVertEquiv D_K).symm.injective (Subtype.ext hEq)

  have hSOf_props : ∀ u : Fin K_sd.n,
      (sOf u).Nonempty ∧ ∃ t ∈ K.tets, sOf u ⊆ zhTetFinset t := by
    intro u
    have hu_mem : sOf u ∈ sdVertFinset D_K := ((sdVertEquiv D_K).symm u).2
    obtain ⟨_, hs_ne, t, ht, hs_sub⟩ := Finset.mem_filter.mp hu_mem
    exact ⟨hs_ne, t, ht, hs_sub⟩

  have hSOf_mk : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets)
      (s : Finset (Fin K.n)),
      s.Nonempty → s ⊆ zhTetFinset t → sOf (sdMkInTet D_K t ht s) = s := by
    intro t ht s hs_ne hs_sub
    have hs_mem : s ∈ sdVertFinset D_K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht, hs_sub⟩
    change ((sdVertEquiv D_K).symm (sdMkInTet D_K t ht s)).1 = s
    unfold sdMkInTet
    rw [dif_pos hs_mem, Equiv.symm_apply_apply]

  
  let set15 : Fin 15 → Finset (Fin 4) := fun q =>
    (Finset.univ : Finset (Fin 4)).filter (fun i : Fin 4 => ((q.val + 1) / (2 ^ i.val)) % 2 = 1)
  let mask4 : Finset (Fin 4) → ℕ := fun s =>
    (if (0 : Fin 4) ∈ s then 1 else 0) +
    (if (1 : Fin 4) ∈ s then 2 else 0) +
    (if (2 : Fin 4) ∈ s then 4 else 0) +
    (if (3 : Fin 4) ∈ s then 8 else 0)
  let mk15 : Finset (Fin 4) → Fin 15 := fun s =>
    ⟨(mask4 s - 1) % 15, Nat.mod_lt _ (by decide)⟩
  let mem4 {α : Type} [DecidableEq α] (x : α) (t : α × α × α × α) : Bool :=
    (x == t.1) || (x == t.2.1) || (x == t.2.2.1) || (x == t.2.2.2)
  let distinct4 {α : Type} [DecidableEq α] (t : α × α × α × α) : Bool :=
    (t.1 != t.2.1) && (t.1 != t.2.2.1) && (t.1 != t.2.2.2) &&
    (t.2.1 != t.2.2.1) && (t.2.1 != t.2.2.2) && (t.2.2.1 != t.2.2.2)
  let sameSet4 {α : Type} [DecidableEq α] (t₁ t₂ : α × α × α × α) : Bool :=
    mem4 t₁.1 t₂ && mem4 t₁.2.1 t₂ && mem4 t₁.2.2.1 t₂ && mem4 t₁.2.2.2 t₂ &&
    mem4 t₂.1 t₁ && mem4 t₂.2.1 t₁ && mem4 t₂.2.2.1 t₁ && mem4 t₂.2.2.2 t₁
  let sub15 (p q : Fin 15) : Bool :=
    ((p.val + 1) &&& (q.val + 1)) == (p.val + 1)
  let b1 (i₀ : Fin 4) : Fin 15 := ⟨(2 ^ i₀.val - 1) % 15, Nat.mod_lt _ (by decide)⟩
  let b2 (i₀ i₁ : Fin 4) : Fin 15 :=
    ⟨((2 ^ i₀.val ||| 2 ^ i₁.val) - 1) % 15, Nat.mod_lt _ (by decide)⟩
  let b3 (i₀ i₁ i₂ : Fin 4) : Fin 15 :=
    ⟨((2 ^ i₀.val ||| 2 ^ i₁.val ||| 2 ^ i₂.val) - 1) % 15, Nat.mod_lt _ (by decide)⟩
  let b4 (i₀ i₁ i₂ i₃ : Fin 4) : Fin 15 :=
    ⟨((2 ^ i₀.val ||| 2 ^ i₁.val ||| 2 ^ i₂.val ||| 2 ^ i₃.val) - 1) % 15, Nat.mod_lt _ (by decide)⟩
  let ev₄ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 15 × Fin 15 × Fin 15 × Fin 15 :=
    fun x₀ x₁ x₂ x₃ => (b1 x₀, b2 x₀ x₁, b3 x₀ x₁ x₂, b4 x₀ x₁ x₂ x₃)
  let od₄ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 15 × Fin 15 × Fin 15 × Fin 15 :=
    fun x₀ x₁ x₂ x₃ => (b1 x₀, b2 x₀ x₁, b4 x₀ x₁ x₂ x₃, b3 x₀ x₁ x₂)
  let modelEmit24 : List (Fin 15 × Fin 15 × Fin 15 × Fin 15) :=
    [ev₄ 0 1 2 3, ev₄ 0 2 3 1, ev₄ 0 3 1 2,
     ev₄ 1 0 3 2, ev₄ 1 2 0 3, ev₄ 1 3 2 0,
     ev₄ 2 0 1 3, ev₄ 2 1 3 0, ev₄ 2 3 0 1,
     ev₄ 3 0 2 1, ev₄ 3 1 0 2, ev₄ 3 2 1 0,
     od₄ 0 1 3 2, od₄ 0 3 2 1, od₄ 0 2 1 3,
     od₄ 1 0 2 3, od₄ 1 3 0 2, od₄ 1 2 3 0,
     od₄ 2 0 3 1, od₄ 2 3 1 0, od₄ 2 1 0 3,
     od₄ 3 0 1 2, od₄ 3 2 0 1, od₄ 3 1 2 0]
  let qUniv : Fin 15 := ⟨14, by decide⟩
  let all4 : List (Fin 4) := List.finRange 4
  let all15 : List (Fin 15) := List.finRange 15
  let verts4 (τ : Fin 15 × Fin 15 × Fin 15 × Fin 15) : List (Fin 15) :=
    [τ.1, τ.2.1, τ.2.2.1, τ.2.2.2]
  let mapTet4 {α β : Type} (g : α → β) (τ : α × α × α × α) : β × β × β × β :=
    (g τ.1, g τ.2.1, g τ.2.2.1, g τ.2.2.2)

  have hSet15_ne : ∀ q : Fin 15, (set15 q).Nonempty := by decide
  have hSet15_inj : Function.Injective set15 := by decide
  have hSet15_mk15 : ∀ s : Finset (Fin 4), s.Nonempty → set15 (mk15 s) = s := by decide
  have hSub15_iff : ∀ p q : Fin 15, sub15 p q = true ↔ set15 p ⊆ set15 q := by decide
  have hb1_eq : ∀ i₀ : Fin 4, b1 i₀ = mk15 {i₀} := by decide
  have hb2_eq : ∀ i₀ i₁ : Fin 4, b2 i₀ i₁ = mk15 {i₀, i₁} := by decide
  have hb3_eq : ∀ i₀ i₁ i₂ : Fin 4, b3 i₀ i₁ i₂ = mk15 {i₀, i₁, i₂} := by decide
  have hb4_eq : ∀ i₀ i₁ i₂ i₃ : Fin 4, b4 i₀ i₁ i₂ i₃ = mk15 {i₀, i₁, i₂, i₃} := by decide
  have hqUniv_eq : qUniv = mk15 Finset.univ := by decide
  have hCardBounds : ∀ q : Fin 15,
      1 ≤ (set15 q).card ∧ (set15 q).card ≤ 4 ∧
      ((set15 q).card = 4 → q = qUniv) := by decide
  have hqUniv_set : set15 qUniv = Finset.univ := by decide

  have hModelNe : modelEmit24 ≠ [] := by decide

  
  have hMem4_iff : ∀ (q : Fin 15) (τ : Fin 15 × Fin 15 × Fin 15 × Fin 15),
      mem4 q τ = true ↔ q ∈ zhTetFinset τ := by
    intro q τ
    simp [mem4, zhTetFinset, Bool.or_eq_true, beq_iff_eq, or_assoc]

  have hVerts4_iff : ∀ (q : Fin 15) (τ : Fin 15 × Fin 15 × Fin 15 × Fin 15),
      q ∈ verts4 τ ↔ q ∈ zhTetFinset τ := by
    intro q τ
    simp [verts4, zhTetFinset]

  have hDistinct4_card : ∀ (τ : Fin 15 × Fin 15 × Fin 15 × Fin 15),
      distinct4 τ = true → (zhTetFinset τ).card = 4 := by
    intro τ h
    simp only [distinct4, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
    simp [zhTetFinset, h12, h13, h14, h23, h24, h34]

  have hSameSet4_iff : ∀ (τ₁ τ₂ : Fin 15 × Fin 15 × Fin 15 × Fin 15),
      sameSet4 τ₁ τ₂ = true ↔ zhTetFinset τ₁ = zhTetFinset τ₂ := by
    intro τ₁ τ₂
    simp only [sameSet4, Bool.and_eq_true, hMem4_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, g1⟩, g2⟩, g3⟩, g4⟩
      refine Finset.Subset.antisymm ?_ ?_
      · intro q hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption
      · intro q hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption
    · intro hEq
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [← hEq]; simp [zhTetFinset]
      · rw [← hEq]; simp [zhTetFinset]
      · rw [← hEq]; simp [zhTetFinset]
      · rw [← hEq]; simp [zhTetFinset]
      · rw [hEq]; simp [zhTetFinset]
      · rw [hEq]; simp [zhTetFinset]
      · rw [hEq]; simp [zhTetFinset]
      · rw [hEq]; simp [zhTetFinset]

  have hSub3_pred : ∀ (q_a q_b q_c : Fin 15),
      (fun τ : Fin 15 × Fin 15 × Fin 15 × Fin 15 =>
        decide (({q_a, q_b, q_c} : Finset (Fin 15)) ⊆ zhTetFinset τ)) =
      (fun τ => mem4 q_a τ && mem4 q_b τ && mem4 q_c τ) := by
    intro q_a q_b q_c
    funext τ
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, hMem4_iff,
      Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]

  have hNodupOfFilterLe1 : ∀ {α β : Type} [DecidableEq β] (L : List α) (f : α → β),
      (∀ x ∈ L, (L.filter (fun y => decide (f y = f x))).length ≤ 1) →
      (L.map f).Nodup := by
    intro α β _ L f
    induction L with
    | nil =>
        intro _
        exact List.nodup_nil
    | cons x xs ih =>
        intro hle
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (fun z hz => ?_)⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
          have hx1 := hle x List.mem_cons_self
          rw [List.filter_cons_of_pos (by simp)] at hx1
          have hy_f : y ∈ xs.filter (fun w => decide (f w = f x)) :=
            List.mem_filter.mpr ⟨hy, decide_eq_true hfy⟩
          have hpos : 0 < (xs.filter (fun w => decide (f w = f x))).length :=
            List.length_pos_of_mem hy_f
          simp only [List.length_cons] at hx1
          omega
        · have hz1 := hle z (List.mem_cons_of_mem x hz)
          rw [List.filter_cons] at hz1
          split_ifs at hz1
          · simp only [List.length_cons] at hz1
            omega
          · omega

  have hModelCard4 : ∀ τ ∈ modelEmit24, (zhTetFinset τ).card = 4 := by
    have h_b : modelEmit24.all distinct4 = true := by decide
    exact fun τ hτ => hDistinct4_card τ (List.all_eq_true.mp h_b τ hτ)

  have hModelNodup : (modelEmit24.map zhTetFinset).Nodup := by
    have h_b : modelEmit24.all (fun τ₁ =>
        (modelEmit24.filter (fun τ₂ => sameSet4 τ₁ τ₂)).length == 1) = true := by decide
    refine hNodupOfFilterLe1 modelEmit24 zhTetFinset (fun τ₁ hτ₁ => ?_)
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp h_b τ₁ hτ₁)
    have hPredEq : (fun τ₂ => decide (zhTetFinset τ₂ = zhTetFinset τ₁)) =
        (fun τ₂ => sameSet4 τ₁ τ₂) := by
      funext τ₂
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, hSameSet4_iff, eq_comm]
    rw [hPredEq, h1]

  have hModelUniv : ∀ τ ∈ modelEmit24, qUniv ∈ zhTetFinset τ := by
    have h_b : modelEmit24.all (fun τ => mem4 qUniv τ) = true := by decide
    exact fun τ hτ => (hMem4_iff qUniv τ).mp (List.all_eq_true.mp h_b τ hτ)

  have hModelChain : ∀ τ ∈ modelEmit24, ∀ p ∈ zhTetFinset τ, ∀ q ∈ zhTetFinset τ,
      set15 p ⊆ set15 q ∨ set15 q ⊆ set15 p := by
    have h_b : modelEmit24.all (fun τ =>
        (verts4 τ).all (fun p => (verts4 τ).all (fun q => sub15 p q || sub15 q p))) = true := by
      decide
    intro τ hτ p hp q hq
    have h1 := List.all_eq_true.mp h_b τ hτ
    have h2 := List.all_eq_true.mp h1 p ((hVerts4_iff p τ).mpr hp)
    have h3 := List.all_eq_true.mp h2 q ((hVerts4_iff q τ).mpr hq)
    rw [Bool.or_eq_true] at h3
    rcases h3 with hsub | hsub
    · exact Or.inl ((hSub15_iff p q).mp hsub)
    · exact Or.inr ((hSub15_iff q p).mp hsub)

  have hModelChainExt : ∀ q₁ q₂ q₃ : Fin 15,
      (set15 q₁ ⊆ set15 q₂ ∨ set15 q₂ ⊆ set15 q₁) →
      (set15 q₁ ⊆ set15 q₃ ∨ set15 q₃ ⊆ set15 q₁) →
      (set15 q₂ ⊆ set15 q₃ ∨ set15 q₃ ⊆ set15 q₂) →
      ∃ τ ∈ modelEmit24, ({q₁, q₂, q₃} : Finset (Fin 15)) ⊆ zhTetFinset τ := by
    have h_b : all15.all (fun q₁ => all15.all (fun q₂ => all15.all (fun q₃ =>
        !((sub15 q₁ q₂ || sub15 q₂ q₁) &&
          (sub15 q₁ q₃ || sub15 q₃ q₁) &&
          (sub15 q₂ q₃ || sub15 q₃ q₂)) ||
        modelEmit24.any (fun τ => mem4 q₁ τ && mem4 q₂ τ && mem4 q₃ τ)))) = true := by
      decide
    intro q₁ q₂ q₃ h12 h13 h23
    have b12 : (sub15 q₁ q₂ || sub15 q₂ q₁) = true := by
      rw [Bool.or_eq_true]
      exact h12.imp (hSub15_iff _ _).mpr (hSub15_iff _ _).mpr
    have b13 : (sub15 q₁ q₃ || sub15 q₃ q₁) = true := by
      rw [Bool.or_eq_true]
      exact h13.imp (hSub15_iff _ _).mpr (hSub15_iff _ _).mpr
    have b23 : (sub15 q₂ q₃ || sub15 q₃ q₂) = true := by
      rw [Bool.or_eq_true]
      exact h23.imp (hSub15_iff _ _).mpr (hSub15_iff _ _).mpr
    have ha1 := List.all_eq_true.mp h_b q₁ (List.mem_finRange q₁)
    have ha2 := List.all_eq_true.mp ha1 q₂ (List.mem_finRange q₂)
    have ha3 := List.all_eq_true.mp ha2 q₃ (List.mem_finRange q₃)
    rw [b12, b13, b23] at ha3
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at ha3
    obtain ⟨τ, hτ, hmem⟩ := List.any_eq_true.mp ha3
    simp only [Bool.and_eq_true, hMem4_iff] at hmem
    refine ⟨τ, hτ, ?_⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

  have hModelIntMult2 : ∀ τ₀ ∈ modelEmit24, ∀ q₁ ∈ zhTetFinset τ₀, ∀ q₂ ∈ zhTetFinset τ₀,
      q₁ ≠ q₂ → q₁ ≠ qUniv → q₂ ≠ qUniv →
      (modelEmit24.filter (fun τ =>
        decide (({q₁, q₂, qUniv} : Finset (Fin 15)) ⊆ zhTetFinset τ))).length = 2 := by
    have h_b : modelEmit24.all (fun τ₀ =>
        (verts4 τ₀).all (fun q₁ => (verts4 τ₀).all (fun q₂ =>
          !((q₁ != q₂) && (q₁ != qUniv) && (q₂ != qUniv)) ||
          ((modelEmit24.filter (fun τ =>
            mem4 q₁ τ && mem4 q₂ τ && mem4 qUniv τ)).length == 2)))) = true := by
      decide
    intro τ₀ hτ₀ q₁ hq₁ q₂ hq₂ h12 h1u h2u
    have ha1 := List.all_eq_true.mp h_b τ₀ hτ₀
    have ha2 := List.all_eq_true.mp ha1 q₁ ((hVerts4_iff q₁ τ₀).mpr hq₁)
    have ha3 := List.all_eq_true.mp ha2 q₂ ((hVerts4_iff q₂ τ₀).mpr hq₂)
    simp only [bne_iff_ne.mpr h12, bne_iff_ne.mpr h1u, bne_iff_ne.mpr h2u,
      Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at ha3
    rwa [hSub3_pred]

  have hModelExtClass : ∀ τ₀ ∈ modelEmit24,
      ∃ i₀ i₁ i₂ : Fin 4, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
        (zhTetFinset τ₀).erase qUniv = {b1 i₀, b2 i₀ i₁, b3 i₀ i₁ i₂} := by
    have h_b : modelEmit24.all (fun τ₀ =>
        all4.any (fun i₀ => all4.any (fun i₁ => all4.any (fun i₂ =>
          (i₀ != i₁) && (i₀ != i₂) && (i₁ != i₂) &&
          all15.all (fun q =>
            (mem4 q τ₀ && (q != qUniv)) ==
            ((q == b1 i₀) || (q == b2 i₀ i₁) || (q == b3 i₀ i₁ i₂))))))) = true := by
      decide
    intro τ₀ hτ₀
    have ha0 := List.all_eq_true.mp h_b τ₀ hτ₀
    obtain ⟨i₀, _, ha1⟩ := List.any_eq_true.mp ha0
    obtain ⟨i₁, _, ha2⟩ := List.any_eq_true.mp ha1
    obtain ⟨i₂, _, ha3⟩ := List.any_eq_true.mp ha2
    simp only [Bool.and_eq_true, bne_iff_ne] at ha3
    obtain ⟨⟨⟨h01, h02⟩, h12⟩, hall⟩ := ha3
    refine ⟨i₀, i₁, i₂, h01, h02, h12, ?_⟩
    ext q
    have hq_b := beq_iff_eq.mp (List.all_eq_true.mp hall q (List.mem_finRange q))
    have hq_iff : (mem4 q τ₀ && (q != qUniv)) = true ↔
        ((q == b1 i₀) || (q == b2 i₀ i₁) || (q == b3 i₀ i₁ i₂)) = true := by
      rw [hq_b]
    simp only [Bool.and_eq_true, Bool.or_eq_true, hMem4_iff, bne_iff_ne, beq_iff_eq] at hq_iff
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    rw [and_comm, hq_iff, or_assoc]

  have hModelExtMult1 : ∀ i₀ i₁ i₂ : Fin 4, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      (modelEmit24.filter (fun τ =>
        decide (({b1 i₀, b2 i₀ i₁, b3 i₀ i₁ i₂} : Finset (Fin 15)) ⊆ zhTetFinset τ))).length = 1 := by
    have h_b : all4.all (fun i₀ => all4.all (fun i₁ => all4.all (fun i₂ =>
        !((i₀ != i₁) && (i₀ != i₂) && (i₁ != i₂)) ||
        ((modelEmit24.filter (fun τ =>
          mem4 (b1 i₀) τ && mem4 (b2 i₀ i₁) τ && mem4 (b3 i₀ i₁ i₂) τ)).length == 1)))) = true := by
      decide
    intro i₀ i₁ i₂ h01 h02 h12
    have ha1 := List.all_eq_true.mp h_b i₀ (List.mem_finRange i₀)
    have ha2 := List.all_eq_true.mp ha1 i₁ (List.mem_finRange i₁)
    have ha3 := List.all_eq_true.mp ha2 i₂ (List.mem_finRange i₂)
    simp only [bne_iff_ne.mpr h01, bne_iff_ne.mpr h02, bne_iff_ne.mpr h12,
      Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at ha3
    rwa [hSub3_pred]

  have hModelOrientInt : ∀ τ₁ ∈ modelEmit24, ∀ τ₂ ∈ modelEmit24, τ₁ ≠ τ₂ →
      ∀ p ∈ zhTetFinset τ₁, ∀ q ∈ zhTetFinset τ₁, ∀ r ∈ zhTetFinset τ₁,
        ¬ (zhTetHasOrientedFace τ₁ p q r = true ∧ zhTetHasOrientedFace τ₂ p q r = true) := by
    have h_b : modelEmit24.all (fun τ₁ => modelEmit24.all (fun τ₂ =>
        !(τ₁ != τ₂) ||
        (verts4 τ₁).all (fun p => (verts4 τ₁).all (fun q => (verts4 τ₁).all (fun r =>
          !(zhTetHasOrientedFace τ₁ p q r && zhTetHasOrientedFace τ₂ p q r)))))) = true := by
      decide
    intro τ₁ hτ₁ τ₂ hτ₂ hne p hp q hq r hr ⟨ho₁, ho₂⟩
    have ha1 := List.all_eq_true.mp h_b τ₁ hτ₁
    have ha2 := List.all_eq_true.mp ha1 τ₂ hτ₂
    simp only [bne_iff_ne.mpr hne, Bool.not_true, Bool.false_or] at ha2
    have ha3 := List.all_eq_true.mp ha2 p ((hVerts4_iff p τ₁).mpr hp)
    have ha4 := List.all_eq_true.mp ha3 q ((hVerts4_iff q τ₁).mpr hq)
    have ha5 := List.all_eq_true.mp ha4 r ((hVerts4_iff r τ₁).mpr hr)
    rw [ho₁, ho₂] at ha5
    simp only [Bool.and_self, Bool.not_true] at ha5
    exact Bool.noConfusion ha5

  have hModelOrientExt : ∀ i₀ i₁ i₂ : Fin 4, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      let q₁ := b1 i₀; let q₂ := b2 i₀ i₁; let q₃ := b3 i₀ i₁ i₂
      ∀ τ ∈ modelEmit24, ({q₁, q₂, q₃} : Finset (Fin 15)) ⊆ zhTetFinset τ →
      ∀ p ∈ ({q₁, q₂, q₃} : Finset (Fin 15)),
      ∀ q ∈ ({q₁, q₂, q₃} : Finset (Fin 15)),
      ∀ r ∈ ({q₁, q₂, q₃} : Finset (Fin 15)),
        zhTetHasOrientedFace τ p q r = true →
        (zhEvenCycle3 q₁ q₃ q₂ p q r = true ∧
          zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i₀ i₂ i₁ = true) ∨
        (zhEvenCycle3 q₁ q₂ q₃ p q r = true ∧
          zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i₀ i₁ i₂ = true) := by
    have h_b : all4.all (fun i₀ => all4.all (fun i₁ => all4.all (fun i₂ =>
        !((i₀ != i₁) && (i₀ != i₂) && (i₁ != i₂)) ||
        let q₁ := b1 i₀; let q₂ := b2 i₀ i₁; let q₃ := b3 i₀ i₁ i₂
        modelEmit24.all (fun τ =>
          !(mem4 q₁ τ && mem4 q₂ τ && mem4 q₃ τ) ||
          [q₁, q₂, q₃].all (fun p => [q₁, q₂, q₃].all (fun q => [q₁, q₂, q₃].all (fun r =>
            !(zhTetHasOrientedFace τ p q r) ||
            ((zhEvenCycle3 q₁ q₃ q₂ p q r && zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i₀ i₂ i₁) ||
             (zhEvenCycle3 q₁ q₂ q₃ p q r && zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i₀ i₁ i₂))))))))) = true := by
      decide
    intro i₀ i₁ i₂ h01 h02 h12 q₁ q₂ q₃ τ hτ hsub p hp q hq r hr hori
    have ha1 := List.all_eq_true.mp h_b i₀ (List.mem_finRange i₀)
    have ha2 := List.all_eq_true.mp ha1 i₁ (List.mem_finRange i₁)
    have ha3 := List.all_eq_true.mp ha2 i₂ (List.mem_finRange i₂)
    simp only [bne_iff_ne.mpr h01, bne_iff_ne.mpr h02, bne_iff_ne.mpr h12,
      Bool.and_self, Bool.not_true, Bool.false_or] at ha3
    have ha4 := List.all_eq_true.mp ha3 τ hτ
    have hm1 : mem4 q₁ τ = true := (hMem4_iff q₁ τ).mpr (hsub (by simp))
    have hm2 : mem4 q₂ τ = true := (hMem4_iff q₂ τ).mpr (hsub (by simp))
    have hm3 : mem4 q₃ τ = true := (hMem4_iff q₃ τ).mpr (hsub (by simp))
    rw [hm1, hm2, hm3] at ha4
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at ha4
    have hp_l : p ∈ [q₁, q₂, q₃] := by simpa using hp
    have hq_l : q ∈ [q₁, q₂, q₃] := by simpa using hq
    have hr_l : r ∈ [q₁, q₂, q₃] := by simpa using hr
    have ha5 := List.all_eq_true.mp ha4 p hp_l
    have ha6 := List.all_eq_true.mp ha5 q hq_l
    have ha7 := List.all_eq_true.mp ha6 r hr_l
    rw [hori] at ha7
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at ha7
    exact ha7

  
  have hMapFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂) (τ : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (mapTet4 g τ) = (zhTetFinset τ).image g := by
    intro m₁ m₂ g τ
    ext v
    simp [zhTetFinset, mapTet4]

  let φ_t (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (i : Fin 4) : Fin K.n :=
    match i.val with
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2.1
    | _ => t.2.2.2

  have hPhiImg : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      (Finset.univ : Finset (Fin 4)).image (φ_t t) = zhTetFinset t := by
    intro t
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [φ_t]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

  have hInj_phi : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      t ∈ K.tets → Function.Injective (φ_t t) := by
    intro t ht
    have hCardEq : ((Finset.univ : Finset (Fin 4)).image (φ_t t)).card =
        (Finset.univ : Finset (Fin 4)).card := by
      rw [hPhiImg t, hCard4K t ht]; rfl
    have hInjOn := Finset.injOn_of_card_image_eq hCardEq
    exact fun i j hij => hInjOn (Finset.mem_univ i) (Finset.mem_univ j) hij

  let Φ_t (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets) (q : Fin 15) :
      Fin K_sd.n :=
    sdMkInTet D_K t ht ((set15 q).image (φ_t t))

  have hSOf_Phi : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets) (q : Fin 15),
      sOf (Φ_t t ht q) = (set15 q).image (φ_t t) := by
    intro t ht q
    refine hSOf_mk t ht ((set15 q).image (φ_t t)) ((hSet15_ne q).image (φ_t t)) ?_
    rw [← hPhiImg t]
    exact Finset.image_subset_image (Finset.subset_univ _)

  have hInj_Phi : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets),
      Function.Injective (Φ_t t ht) := by
    intro t ht q₁ q₂ hEq
    have h1 := congrArg sOf hEq
    rw [hSOf_Phi t ht q₁, hSOf_Phi t ht q₂] at h1
    exact hSet15_inj (Finset.image_injective (hInj_phi t ht) h1)

  have hEmitEq : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets),
      sdTetEmit D_K t ht = modelEmit24.map (mapTet4 (Φ_t t ht)) := by
    intro t ht
    have hP1 : ∀ i₀ : Fin 4, Φ_t t ht (b1 i₀) = sdMkInTet D_K t ht {φ_t t i₀} := by
      intro i₀
      dsimp only [Φ_t]
      rw [hb1_eq i₀, hSet15_mk15 {i₀} (Finset.singleton_nonempty i₀), Finset.image_singleton]
    have hP2 : ∀ i₀ i₁ : Fin 4,
        Φ_t t ht (b2 i₀ i₁) = sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁} := by
      intro i₀ i₁
      dsimp only [Φ_t]
      rw [hb2_eq i₀ i₁, hSet15_mk15 {i₀, i₁} ⟨i₀, by simp⟩,
        Finset.image_insert, Finset.image_singleton]
    have hP3 : ∀ i₀ i₁ i₂ : Fin 4,
        Φ_t t ht (b3 i₀ i₁ i₂) = sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁, φ_t t i₂} := by
      intro i₀ i₁ i₂
      dsimp only [Φ_t]
      rw [hb3_eq i₀ i₁ i₂, hSet15_mk15 {i₀, i₁, i₂} ⟨i₀, by simp⟩,
        Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    have hP4 : ∀ i₀ i₁ i₂ i₃ : Fin 4,
        Φ_t t ht (b4 i₀ i₁ i₂ i₃) =
          sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁, φ_t t i₂, φ_t t i₃} := by
      intro i₀ i₁ i₂ i₃
      dsimp only [Φ_t]
      rw [hb4_eq i₀ i₁ i₂ i₃, hSet15_mk15 {i₀, i₁, i₂, i₃} ⟨i₀, by simp⟩,
        Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    have hEv : ∀ i₀ i₁ i₂ i₃ : Fin 4,
        mapTet4 (Φ_t t ht) (ev₄ i₀ i₁ i₂ i₃) =
          (sdMkInTet D_K t ht {φ_t t i₀},
           sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁},
           sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁, φ_t t i₂},
           sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁, φ_t t i₂, φ_t t i₃}) := by
      intro i₀ i₁ i₂ i₃
      simp only [mapTet4, ev₄, hP1, hP2, hP3, hP4]
    have hOd : ∀ i₀ i₁ i₂ i₃ : Fin 4,
        mapTet4 (Φ_t t ht) (od₄ i₀ i₁ i₂ i₃) =
          (sdMkInTet D_K t ht {φ_t t i₀},
           sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁},
           sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁, φ_t t i₂, φ_t t i₃},
           sdMkInTet D_K t ht {φ_t t i₀, φ_t t i₁, φ_t t i₂}) := by
      intro i₀ i₁ i₂ i₃
      simp only [mapTet4, od₄, hP1, hP2, hP3, hP4]
    simp only [modelEmit24, List.map_cons, List.map_nil, hEv, hOd]
    rfl

  let pullSet (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets)
      (S : Finset (Fin K_sd.n)) : Finset (Fin 15) :=
    (Finset.univ : Finset (Fin 15)).filter (fun q => Φ_t t ht q ∈ S)

  have hPullImg : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets)
      (S : Finset (Fin K_sd.n)),
      (∀ u ∈ S, sOf u ⊆ zhTetFinset t) →
      (pullSet t ht S).image (Φ_t t ht) = S := by
    intro t ht S hSub
    ext u
    simp only [Finset.mem_image, pullSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hu
      let s₀ : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).filter (fun i => φ_t t i ∈ sOf u)
      have hs₀_img : s₀.image (φ_t t) = sOf u := by
        ext y
        simp only [Finset.mem_image, s₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hy
          have hy_t : y ∈ (Finset.univ : Finset (Fin 4)).image (φ_t t) := by
            rw [hPhiImg t]
            exact hSub u hu hy
          rcases Finset.mem_image.mp hy_t with ⟨i, _, rfl⟩
          exact ⟨i, hy, rfl⟩
      have hs₀_ne : s₀.Nonempty := by
        obtain ⟨y, hy⟩ := (hSOf_props u).1
        rw [← hs₀_img] at hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, _⟩
        exact ⟨i, hi⟩
      have hPhi_mk : Φ_t t ht (mk15 s₀) = u := by
        apply hInj_sOf
        rw [hSOf_Phi t ht (mk15 s₀), hSet15_mk15 s₀ hs₀_ne, hs₀_img]
      exact ⟨mk15 s₀, hPhi_mk.symm ▸ hu, hPhi_mk⟩

  have hPullCard : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets)
      (S : Finset (Fin K_sd.n)),
      (∀ u ∈ S, sOf u ⊆ zhTetFinset t) →
      (pullSet t ht S).card = S.card := by
    intro t ht S hSub
    rw [← Finset.card_image_of_injective (pullSet t ht S) (hInj_Phi t ht), hPullImg t ht S hSub]

  have hPullSubIff : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets)
      (S : Finset (Fin K_sd.n)),
      (∀ u ∈ S, sOf u ⊆ zhTetFinset t) →
      ∀ τ : Fin 15 × Fin 15 × Fin 15 × Fin 15,
        S ⊆ zhTetFinset (mapTet4 (Φ_t t ht) τ) ↔ pullSet t ht S ⊆ zhTetFinset τ := by
    intro t ht S hSub τ
    rw [← hPullImg t ht S hSub, hMapFinset, Finset.image_subset_image_iff (hInj_Phi t ht)]
    rw [hPullImg t ht S hSub]

  have hChildSubParent : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets)
      {t_sd : Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n},
      t_sd ∈ sdTetEmit D_K t ht →
      ∀ u ∈ zhTetFinset t_sd, sOf u ⊆ zhTetFinset t := by
    intro t ht t_sd ht_sd u hu
    rw [hEmitEq t ht] at ht_sd
    rcases List.mem_map.mp ht_sd with ⟨τ, _, rfl⟩
    rw [hMapFinset] at hu
    rcases Finset.mem_image.mp hu with ⟨q, _, rfl⟩
    rw [hSOf_Phi t ht q, ← hPhiImg t]
    exact Finset.image_subset_image (Finset.subset_univ _)

  
  have hNe_sd : K_sd.tets ≠ [] := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K.tets hNeK
    intro hNil
    have hAllNil := List.flatMap_eq_nil_iff.mp hNil ⟨t₀, ht₀⟩ (List.mem_attach _ _)
    dsimp only at hAllNil
    rw [hEmitEq t₀ ht₀, List.map_eq_nil_iff] at hAllNil
    exact hModelNe hAllNil

  have hCard4_sd : ∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd).card = 4 := by
    intro t_sd ht_sd
    rcases List.mem_flatMap.mp ht_sd with ⟨⟨t, ht⟩, _, ht_emit⟩
    dsimp only at ht_emit
    rw [hEmitEq t ht] at ht_emit
    rcases List.mem_map.mp ht_emit with ⟨τ, hτ, rfl⟩
    rw [hMapFinset, Finset.card_image_of_injective _ (hInj_Phi t ht)]
    exact hModelCard4 τ hτ

  have hPairwiseOfNodup : ∀ {α : Type} [DecidableEq α] {L : List α} {R : α → α → Prop},
      L.Nodup → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → R x y) → List.Pairwise R L := by
    intro α _ L R
    induction L with
    | nil =>
        intro _ _
        exact List.Pairwise.nil
    | cons x xs ih =>
        rw [List.nodup_cons, List.pairwise_cons]
        rintro ⟨hx_not, hnd⟩ hR
        refine ⟨fun y hy => hR x List.mem_cons_self y (List.mem_cons_of_mem x hy)
          (fun hEq => hx_not (hEq ▸ hy)),
          ih hnd (fun u hu v hv huv =>
            hR u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) huv)⟩

  have hNodup_sd : (K_sd.tets.map zhTetFinset).Nodup := by
    change ((K.tets.attach.flatMap (fun x => sdTetEmit D_K x.1 x.2)).map zhTetFinset).Nodup
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩ _
      rw [hEmitEq t ht, List.map_map]
      have hComp : (zhTetFinset ∘ mapTet4 (Φ_t t ht)) =
          (Finset.image (Φ_t t ht) ∘ zhTetFinset) := by
        funext τ
        exact hMapFinset (Φ_t t ht) τ
      rw [hComp, ← List.map_map]
      exact List.Nodup.map (Finset.image_injective (hInj_Phi t ht)) hModelNodup
    · refine hPairwiseOfNodup hAttachNodup (fun ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ hx_ne => ?_)
      have ht_ne : t₁ ≠ t₂ := fun hEq => hx_ne (Subtype.ext hEq)
      rw [Function.onFun, List.disjoint_left]
      intro S hS₁ hS₂
      rw [hEmitEq t₁ ht₁] at hS₁
      rcases List.mem_map.mp hS₁ with ⟨_, h₁, rfl⟩
      rcases List.mem_map.mp h₁ with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp hS₂ with ⟨t_sd₂, ht_sd₂, hEqS⟩
      let u₄ : Fin K_sd.n := Φ_t t₁ ht₁ qUniv
      have hu₄_in₁ : u₄ ∈ zhTetFinset (mapTet4 (Φ_t t₁ ht₁) τ₁) := by
        rw [hMapFinset]
        exact Finset.mem_image_of_mem _ (hModelUniv τ₁ hτ₁)
      have hu₄_in₂ : u₄ ∈ zhTetFinset t_sd₂ := hEqS ▸ hu₄_in₁
      have hsOf_u₄ : sOf u₄ = zhTetFinset t₁ := by
        rw [hSOf_Phi t₁ ht₁ qUniv, hqUniv_set, hPhiImg t₁]
      have hSub₂ : zhTetFinset t₁ ⊆ zhTetFinset t₂ := by
        rw [← hsOf_u₄]
        exact hChildSubParent t₂ ht₂ ht_sd₂ u₄ hu₄_in₂
      have hEqT : zhTetFinset t₁ = zhTetFinset t₂ :=
        Finset.eq_of_subset_of_card_le hSub₂ (by rw [hCard4K t₁ ht₁, hCard4K t₂ ht₂])
      exact ht_ne (hFinsetInj t₁ ht₁ t₂ ht₂ hEqT)

  have hChain : ∀ S : Finset (Fin K_sd.n),
      (∃ t_sd ∈ K_sd.tets, S ⊆ zhTetFinset t_sd) ↔
        (∃ t ∈ K.tets,
          (∀ u ∈ S, sOf u ⊆ zhTetFinset t) ∧
          (∀ u ∈ S, ∀ v ∈ S, sOf u ⊆ sOf v ∨ sOf v ⊆ sOf u)) := by
    intro S
    constructor
    · rintro ⟨t_sd, ht_sd, hS_sub⟩
      rcases List.mem_flatMap.mp ht_sd with ⟨⟨t, ht⟩, _, ht_emit⟩
      dsimp only at ht_emit
      refine ⟨t, ht, fun u hu => hChildSubParent t ht ht_emit u (hS_sub hu), ?_⟩
      rw [hEmitEq t ht] at ht_emit
      rcases List.mem_map.mp ht_emit with ⟨τ, hτ, rfl⟩
      intro u hu v hv
      have hu_m := hS_sub hu
      have hv_m := hS_sub hv
      rw [hMapFinset] at hu_m hv_m
      rcases Finset.mem_image.mp hu_m with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hv_m with ⟨q, hq, rfl⟩
      rw [hSOf_Phi t ht p, hSOf_Phi t ht q]
      rcases hModelChain τ hτ p hp q hq with hsub | hsub
      · exact Or.inl (Finset.image_subset_image hsub)
      · exact Or.inr (Finset.image_subset_image hsub)
    · rintro ⟨t, ht, hSub, hComp⟩
      let Q : Finset (Fin 15) := pullSet t ht S
      have hQ_img : Q.image (Φ_t t ht) = S := hPullImg t ht S hSub
      have hQ_comp : ∀ p ∈ Q, ∀ q ∈ Q, set15 p ⊆ set15 q ∨ set15 q ⊆ set15 p := by
        intro p hp q hq
        have hpS : Φ_t t ht p ∈ S := by rw [← hQ_img]; exact Finset.mem_image_of_mem _ hp
        have hqS : Φ_t t ht q ∈ S := by rw [← hQ_img]; exact Finset.mem_image_of_mem _ hq
        have hC := hComp _ hpS _ hqS
        rwa [hSOf_Phi t ht p, hSOf_Phi t ht q,
          Finset.image_subset_image_iff (hInj_phi t ht),
          Finset.image_subset_image_iff (hInj_phi t ht)] at hC
      let Q' : Finset (Fin 15) := Q.erase qUniv
      have hInjCard : Set.InjOn (fun q : Fin 15 => (set15 q).card) ↑Q' := by
        intro p hp q hq hEqC
        have hpQ : p ∈ Q := Finset.mem_of_mem_erase hp
        have hqQ : q ∈ Q := Finset.mem_of_mem_erase hq
        rcases hQ_comp p hpQ q hqQ with hsub | hsub
        · exact hSet15_inj (Finset.eq_of_subset_of_card_le hsub (le_of_eq hEqC.symm))
        · exact hSet15_inj (Finset.eq_of_subset_of_card_le hsub (le_of_eq hEqC)).symm
      have hImgSub123 : Q'.image (fun q => (set15 q).card) ⊆ ({1, 2, 3} : Finset ℕ) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨q, hq, rfl⟩
        obtain ⟨hq_ne, _⟩ := Finset.mem_erase.mp hq
        obtain ⟨hlo, hhi, h4⟩ := hCardBounds q
        have hne4 : (set15 q).card ≠ 4 := fun h => hq_ne (h4 h)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hQ'_le3 : Q'.card ≤ 3 := by
        calc Q'.card
            = (Q'.image (fun q => (set15 q).card)).card := (Finset.card_image_of_injOn hInjCard).symm
          _ ≤ ({1, 2, 3} : Finset ℕ).card := Finset.card_le_card hImgSub123
          _ = 3 := by decide
      have hExModel : ∃ τ ∈ modelEmit24, Q ⊆ zhTetFinset τ := by
        rcases (show Q'.card = 0 ∨ Q'.card = 1 ∨ Q'.card = 2 ∨ Q'.card = 3 by omega) with
          hc0 | hc1 | hc2 | hc3
        · have hQ'_emp : Q' = ∅ := Finset.card_eq_zero.mp hc0
          obtain ⟨τ₀, hτ₀⟩ := List.exists_mem_of_ne_nil modelEmit24 hModelNe
          refine ⟨τ₀, hτ₀, fun q hq => ?_⟩
          by_cases hqu : q = qUniv
          · exact hqu ▸ hModelUniv τ₀ hτ₀
          · have hq' : q ∈ Q' := Finset.mem_erase.mpr ⟨hqu, hq⟩
            rw [hQ'_emp] at hq'
            simp at hq'
        · obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hc1
          have hq₁_Q : q₁ ∈ Q := Finset.mem_of_mem_erase (show q₁ ∈ Q' by rw [hq₁_eq]; simp)
          obtain ⟨τ, hτ, hsub_τ⟩ := hModelChainExt q₁ q₁ q₁
            (Or.inl Finset.Subset.rfl) (Or.inl Finset.Subset.rfl) (Or.inl Finset.Subset.rfl)
          refine ⟨τ, hτ, fun q hq => ?_⟩
          by_cases hqu : q = qUniv
          · exact hqu ▸ hModelUniv τ hτ
          · have hq' : q ∈ Q' := Finset.mem_erase.mpr ⟨hqu, hq⟩
            rw [hq₁_eq, Finset.mem_singleton] at hq'
            exact hsub_τ (by simp [hq'])
        · obtain ⟨q₁, q₂, _, hq₁₂_eq⟩ := Finset.card_eq_two.mp hc2
          have hq₁_Q : q₁ ∈ Q := Finset.mem_of_mem_erase (show q₁ ∈ Q' by rw [hq₁₂_eq]; simp)
          have hq₂_Q : q₂ ∈ Q := Finset.mem_of_mem_erase (show q₂ ∈ Q' by rw [hq₁₂_eq]; simp)
          obtain ⟨τ, hτ, hsub_τ⟩ := hModelChainExt q₁ q₂ q₂
            (hQ_comp q₁ hq₁_Q q₂ hq₂_Q) (hQ_comp q₁ hq₁_Q q₂ hq₂_Q) (Or.inl Finset.Subset.rfl)
          refine ⟨τ, hτ, fun q hq => ?_⟩
          by_cases hqu : q = qUniv
          · exact hqu ▸ hModelUniv τ hτ
          · have hq' : q ∈ Q' := Finset.mem_erase.mpr ⟨hqu, hq⟩
            rw [hq₁₂_eq] at hq'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
            rcases hq' with rfl | rfl <;> exact hsub_τ (by simp)
        · obtain ⟨q₁, q₂, q₃, _, _, _, hq₁₂₃_eq⟩ := Finset.card_eq_three.mp hc3
          have hq₁_Q : q₁ ∈ Q := Finset.mem_of_mem_erase (show q₁ ∈ Q' by rw [hq₁₂₃_eq]; simp)
          have hq₂_Q : q₂ ∈ Q := Finset.mem_of_mem_erase (show q₂ ∈ Q' by rw [hq₁₂₃_eq]; simp)
          have hq₃_Q : q₃ ∈ Q := Finset.mem_of_mem_erase (show q₃ ∈ Q' by rw [hq₁₂₃_eq]; simp)
          obtain ⟨τ, hτ, hsub_τ⟩ := hModelChainExt q₁ q₂ q₃
            (hQ_comp q₁ hq₁_Q q₂ hq₂_Q) (hQ_comp q₁ hq₁_Q q₃ hq₃_Q) (hQ_comp q₂ hq₂_Q q₃ hq₃_Q)
          refine ⟨τ, hτ, fun q hq => ?_⟩
          by_cases hqu : q = qUniv
          · exact hqu ▸ hModelUniv τ hτ
          · have hq' : q ∈ Q' := Finset.mem_erase.mpr ⟨hqu, hq⟩
            rw [hq₁₂₃_eq] at hq'
            exact hsub_τ hq'
      obtain ⟨τ, hτ, hQ_sub⟩ := hExModel
      refine ⟨mapTet4 (Φ_t t ht) τ, ?_, (hPullSubIff t ht S hSub τ).mpr hQ_sub⟩
      refine List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ?_⟩
      dsimp only
      rw [hEmitEq t ht]
      exact List.mem_map_of_mem hτ

  have hCov_sd : ∀ u : Fin K_sd.n, ∃ t_sd ∈ K_sd.tets, u ∈ zhTetFinset t_sd := by
    intro u
    obtain ⟨_, t, ht, hu_sub⟩ := hSOf_props u
    obtain ⟨t_sd, ht_sd, hsub⟩ := (hChain {u}).mpr ⟨t, ht,
      fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hu_sub,
      fun v hv w hw => by
        rw [Finset.mem_singleton.mp hv, Finset.mem_singleton.mp hw]
        exact Or.inl Finset.Subset.rfl⟩
    exact ⟨t_sd, ht_sd, Finset.singleton_subset_iff.mp hsub⟩

  
  have hFilterFlatMapOne : ∀ {α β : Type} (L : List α) (h : α → List β)
      (p' : β → Bool) (q : α → Bool),
      (∀ x ∈ L, ((h x).filter p').length = if q x = true then 1 else 0) →
      ((L.flatMap h).filter p').length = (L.filter q).length := by
    intro α β L h p' q
    induction L with
    | nil =>
        intro _
        rfl
    | cons x xs ih =>
        intro hlen
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          hlen x List.mem_cons_self,
          ih (fun y hy => hlen y (List.mem_cons_of_mem x hy)),
          List.filter_cons]
        (cases q x <;> simp); omega

  have hFilterFlatMapZero : ∀ {α β : Type} (L : List α) (h : α → List β) (p' : β → Bool),
      (∀ x ∈ L, ((h x).filter p').length = 0) →
      ((L.flatMap h).filter p').length = 0 := by
    intro α β L h p'
    induction L with
    | nil =>
        intro _
        rfl
    | cons x xs ih =>
        intro hlen
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          hlen x List.mem_cons_self,
          ih (fun y hy => hlen y (List.mem_cons_of_mem x hy))]

  have hFilterFlatMapUniqueTwo : ∀ {α β : Type} [DecidableEq α] (L : List α) (h : α → List β)
      (p' : β → Bool) (x₀ : α),
      L.Nodup → x₀ ∈ L →
      ((h x₀).filter p').length = 2 →
      (∀ x ∈ L, x ≠ x₀ → ((h x).filter p').length = 0) →
      ((L.flatMap h).filter p').length = 2 := by
    intro α β _ L h p' x₀
    induction L with
    | nil =>
        intro _ hx₀
        exact absurd hx₀ List.not_mem_nil
    | cons x xs ih =>
        rw [List.nodup_cons, List.mem_cons]
        rintro ⟨hx_not, hnd⟩ hx₀ htwo hzero
        rw [List.flatMap_cons, List.filter_append, List.length_append]
        rcases hx₀ with rfl | hx₀_xs
        · have hzero_xs : ((xs.flatMap h).filter p').length = 0 := by
            refine hFilterFlatMapZero xs h p' (fun y hy => ?_)
            exact hzero y (List.mem_cons_of_mem x₀ hy) (fun hEq => hx_not (hEq ▸ hy))
          rw [htwo, hzero_xs]
        · have hx_ne : x ≠ x₀ := fun hEq => hx_not (hEq ▸ hx₀_xs)
          rw [hzero x List.mem_cons_self hx_ne,
            ih hnd hx₀_xs htwo (fun y hy hy_ne => hzero y (List.mem_cons_of_mem x hy) hy_ne)]

  have hLocalFilterZero : ∀ (F_sd : Finset (Fin K_sd.n))
      (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets),
      ¬ (∀ u ∈ F_sd, sOf u ⊆ zhTetFinset t) →
      ((sdTetEmit D_K t ht).filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 0 := by
    intro F_sd t ht hNotSub
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t_sd ht_sd
    simp only [decide_eq_true_eq]
    intro hSub_sd
    exact hNotSub (fun u hu => hChildSubParent t ht ht_sd u (hSub_sd hu))

  have hLocalFilterPull : ∀ (F_sd : Finset (Fin K_sd.n))
      (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht : t ∈ K.tets),
      (∀ u ∈ F_sd, sOf u ⊆ zhTetFinset t) →
      ((sdTetEmit D_K t ht).filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length =
        (modelEmit24.filter (fun τ => decide (pullSet t ht F_sd ⊆ zhTetFinset τ))).length := by
    intro F_sd t ht hSub
    rw [hEmitEq t ht, List.filter_map, List.length_map]
    have hPred : ((fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd)) ∘ mapTet4 (Φ_t t ht)) =
        (fun τ => decide (pullSet t ht F_sd ⊆ zhTetFinset τ)) := by
      funext τ
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, decide_eq_true_eq, hPullSubIff t ht F_sd hSub τ]
    rw [hPred]

  have hIntMult2 : ∀ (F_sd : Finset (Fin K_sd.n)),
      F_sd.card = 3 →
      (∃ t_sd ∈ K_sd.tets, F_sd ⊆ zhTetFinset t_sd) →
      (∃ u₄ ∈ F_sd, (sOf u₄).card = 4) →
      (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 2 := by
    intro F_sd hF3 ⟨t_sd₀, ht_sd₀, hSub₀⟩ ⟨u₄, hu₄_F, hu₄_c4⟩
    rcases List.mem_flatMap.mp ht_sd₀ with ⟨⟨t₀, ht₀⟩, _, ht₀_emit⟩
    dsimp only at ht₀_emit
    have hSub_t₀ : ∀ u ∈ F_sd, sOf u ⊆ zhTetFinset t₀ :=
      fun u hu => hChildSubParent t₀ ht₀ ht₀_emit u (hSub₀ hu)
    rw [hEmitEq t₀ ht₀] at ht₀_emit
    rcases List.mem_map.mp ht₀_emit with ⟨τ₀, hτ₀, rfl⟩
    let F₀ : Finset (Fin 15) := pullSet t₀ ht₀ F_sd
    have hF₀_card : F₀.card = 3 := (hPullCard t₀ ht₀ F_sd hSub_t₀).trans hF3
    have hF₀_sub : F₀ ⊆ zhTetFinset τ₀ := (hPullSubIff t₀ ht₀ F_sd hSub_t₀ τ₀).mp hSub₀
    have hqUniv_F₀ : qUniv ∈ F₀ := by
      have hu₄_img : u₄ ∈ F₀.image (Φ_t t₀ ht₀) := by
        rw [hPullImg t₀ ht₀ F_sd hSub_t₀]; exact hu₄_F
      rcases Finset.mem_image.mp hu₄_img with ⟨q₄, hq₄, hPhi_q₄⟩
      have hc4 : (set15 q₄).card = 4 := by
        have hc_eq : ((set15 q₄).image (φ_t t₀)).card = 4 := by
          rw [← hSOf_Phi t₀ ht₀ q₄, hPhi_q₄, hu₄_c4]
        rwa [Finset.card_image_of_injective _ (hInj_phi t₀ ht₀)] at hc_eq
      exact (hCardBounds q₄).2.2 hc4 ▸ hq₄
    have hEr2 : (F₀.erase qUniv).card = 2 := by
      rw [Finset.card_erase_of_mem hqUniv_F₀, hF₀_card]
    obtain ⟨q₁, q₂, h12, hErEq⟩ := Finset.card_eq_two.mp hEr2
    have hq₁_er : q₁ ∈ F₀.erase qUniv := by rw [hErEq]; simp
    have hq₂_er : q₂ ∈ F₀.erase qUniv := by rw [hErEq]; simp
    have h1u : q₁ ≠ qUniv := (Finset.mem_erase.mp hq₁_er).1
    have h2u : q₂ ≠ qUniv := (Finset.mem_erase.mp hq₂_er).1
    have hq₁_τ₀ : q₁ ∈ zhTetFinset τ₀ := hF₀_sub (Finset.mem_of_mem_erase hq₁_er)
    have hq₂_τ₀ : q₂ ∈ zhTetFinset τ₀ := hF₀_sub (Finset.mem_of_mem_erase hq₂_er)
    have hF₀_eq : F₀ = {q₁, q₂, qUniv} := by
      calc F₀ = insert qUniv (F₀.erase qUniv) := (Finset.insert_erase hqUniv_F₀).symm
        _ = insert qUniv {q₁, q₂} := by rw [hErEq]
        _ = {q₁, q₂, qUniv} := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    change ((K.tets.attach.flatMap (fun x => sdTetEmit D_K x.1 x.2)).filter
      (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 2
    refine hFilterFlatMapUniqueTwo K.tets.attach (fun x => sdTetEmit D_K x.1 x.2)
      (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd)) ⟨t₀, ht₀⟩
      hAttachNodup (List.mem_attach _ _) ?_ ?_
    · rw [hLocalFilterPull F_sd t₀ ht₀ hSub_t₀]
      change (modelEmit24.filter (fun τ => decide (F₀ ⊆ zhTetFinset τ))).length = 2
      rw [hF₀_eq]
      exact hModelIntMult2 τ₀ hτ₀ q₁ hq₁_τ₀ q₂ hq₂_τ₀ h12 h1u h2u
    · rintro ⟨t, ht⟩ _ hx_ne
      have ht_ne : t ≠ t₀ := fun hEq => hx_ne (Subtype.ext hEq)
      refine hLocalFilterZero F_sd t ht (fun hSub_t => ?_)
      have hEq₀ : sOf u₄ = zhTetFinset t₀ :=
        Finset.eq_of_subset_of_card_le (hSub_t₀ u₄ hu₄_F) (by rw [hu₄_c4, hCard4K t₀ ht₀])
      have hEq_t : sOf u₄ = zhTetFinset t :=
        Finset.eq_of_subset_of_card_le (hSub_t u₄ hu₄_F) (by rw [hu₄_c4, hCard4K t ht])
      exact ht_ne (hFinsetInj t ht t₀ ht₀ (hEq_t.symm.trans hEq₀))

  have hExtFlagExtract : ∀ (F_sd : Finset (Fin K_sd.n))
      (t₀ : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ht₀ : t₀ ∈ K.tets)
      (τ₀ : Fin 15 × Fin 15 × Fin 15 × Fin 15),
      τ₀ ∈ modelEmit24 →
      F_sd.card = 3 →
      F_sd ⊆ zhTetFinset (mapTet4 (Φ_t t₀ ht₀) τ₀) →
      (∀ u ∈ F_sd, (sOf u).card < 4) →
      ∃ (x₀ x₁ x₂ : Fin K.n) (u₁ u₂ u₃ : Fin K_sd.n),
        x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        ({x₀, x₁, x₂} : Finset (Fin K.n)) ⊆ zhTetFinset t₀ ∧
        F_sd = {u₁, u₂, u₃} ∧
        sOf u₁ = {x₀} ∧
        sOf u₂ = {x₀, x₁} ∧
        sOf u₃ = {x₀, x₁, x₂} ∧
        F_sd.image sOf = {{x₀}, {x₀, x₁}, {x₀, x₁, x₂}} := by
    intro F_sd t₀ ht₀ τ₀ hτ₀ hF3 hSub₀ hLt4
    have hSub_t₀ : ∀ u ∈ F_sd, sOf u ⊆ zhTetFinset t₀ := by
      intro u hu
      have ht_mem : mapTet4 (Φ_t t₀ ht₀) τ₀ ∈ sdTetEmit D_K t₀ ht₀ := by
        rw [hEmitEq t₀ ht₀]; exact List.mem_map_of_mem hτ₀
      exact hChildSubParent t₀ ht₀ ht_mem u (hSub₀ hu)
    let F₀ : Finset (Fin 15) := pullSet t₀ ht₀ F_sd
    have hF₀_card : F₀.card = 3 := (hPullCard t₀ ht₀ F_sd hSub_t₀).trans hF3
    have hF₀_sub : F₀ ⊆ zhTetFinset τ₀ := (hPullSubIff t₀ ht₀ F_sd hSub_t₀ τ₀).mp hSub₀
    have hNotUniv : qUniv ∉ F₀ := by
      intro hqU
      have huU_F : Φ_t t₀ ht₀ qUniv ∈ F_sd := by
        rw [← hPullImg t₀ ht₀ F_sd hSub_t₀]; exact Finset.mem_image_of_mem _ hqU
      have hc4 : (sOf (Φ_t t₀ ht₀ qUniv)).card = 4 := by
        rw [hSOf_Phi t₀ ht₀ qUniv, hqUniv_set, hPhiImg t₀, hCard4K t₀ ht₀]
      exact absurd hc4 (Nat.ne_of_lt (hLt4 _ huU_F))
    have hSubEr : F₀ ⊆ (zhTetFinset τ₀).erase qUniv :=
      fun q hq => Finset.mem_erase.mpr ⟨fun hEq => hNotUniv (hEq ▸ hq), hF₀_sub hq⟩
    have hErCard3 : ((zhTetFinset τ₀).erase qUniv).card = 3 := by
      rw [Finset.card_erase_of_mem (hModelUniv τ₀ hτ₀), hModelCard4 τ₀ hτ₀]
    have hF₀_er : F₀ = (zhTetFinset τ₀).erase qUniv :=
      Finset.eq_of_subset_of_card_le hSubEr (by rw [hErCard3, hF₀_card])
    obtain ⟨i₀, i₁, i₂, hi01, hi02, hi12, hErModel⟩ := hModelExtClass τ₀ hτ₀
    have hF₀_eq : F₀ = {b1 i₀, b2 i₀ i₁, b3 i₀ i₁ i₂} := hF₀_er.trans hErModel
    let x₀ : Fin K.n := φ_t t₀ i₀
    let x₁ : Fin K.n := φ_t t₀ i₁
    let x₂ : Fin K.n := φ_t t₀ i₂
    have hx01 : x₀ ≠ x₁ := fun h => hi01 (hInj_phi t₀ ht₀ h)
    have hx02 : x₀ ≠ x₂ := fun h => hi02 (hInj_phi t₀ ht₀ h)
    have hx12 : x₁ ≠ x₂ := fun h => hi12 (hInj_phi t₀ ht₀ h)
    let u₁ : Fin K_sd.n := Φ_t t₀ ht₀ (b1 i₀)
    let u₂ : Fin K_sd.n := Φ_t t₀ ht₀ (b2 i₀ i₁)
    let u₃ : Fin K_sd.n := Φ_t t₀ ht₀ (b3 i₀ i₁ i₂)
    have hs1 : sOf u₁ = {x₀} := by
      rw [hSOf_Phi t₀ ht₀ (b1 i₀), hb1_eq i₀,
        hSet15_mk15 {i₀} (Finset.singleton_nonempty i₀), Finset.image_singleton]
    have hs2 : sOf u₂ = {x₀, x₁} := by
      rw [hSOf_Phi t₀ ht₀ (b2 i₀ i₁), hb2_eq i₀ i₁,
        hSet15_mk15 {i₀, i₁} ⟨i₀, by simp⟩, Finset.image_insert, Finset.image_singleton]
    have hs3 : sOf u₃ = {x₀, x₁, x₂} := by
      rw [hSOf_Phi t₀ ht₀ (b3 i₀ i₁ i₂), hb3_eq i₀ i₁ i₂,
        hSet15_mk15 {i₀, i₁, i₂} ⟨i₀, by simp⟩,
        Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    have hc1 : (sOf u₁).card = 1 := by rw [hs1]; simp
    have hc2 : (sOf u₂).card = 2 := by rw [hs2]; simp [hx01]
    have hc3 : (sOf u₃).card = 3 := by rw [hs3]; simp [hx01, hx02, hx12]
    have hu12 : u₁ ≠ u₂ := fun h => by rw [h] at hc1; omega
    have hu13 : u₁ ≠ u₃ := fun h => by rw [h] at hc1; omega
    have hu23 : u₂ ≠ u₃ := fun h => by rw [h] at hc2; omega
    have hF_eq : F_sd = {u₁, u₂, u₃} := by
      calc F_sd = F₀.image (Φ_t t₀ ht₀) := (hPullImg t₀ ht₀ F_sd hSub_t₀).symm
        _ = ({b1 i₀, b2 i₀ i₁, b3 i₀ i₁ i₂} : Finset (Fin 15)).image (Φ_t t₀ ht₀) := by
            rw [hF₀_eq]
        _ = {u₁, u₂, u₃} := by
            simp only [Finset.image_insert, Finset.image_singleton, u₁, u₂, u₃]
    have hf_sub : ({x₀, x₁, x₂} : Finset (Fin K.n)) ⊆ zhTetFinset t₀ := by
      rw [← hPhiImg t₀]
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i₁)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i₂)
    have hImg_eq : F_sd.image sOf = {{x₀}, {x₀, x₁}, {x₀, x₁, x₂}} := by
      rw [hF_eq]
      simp only [Finset.image_insert, Finset.image_singleton, hs1, hs2, hs3]
    exact ⟨x₀, x₁, x₂, u₁, u₂, u₃, hx01, hx02, hx12, hu12, hu13, hu23,
      hf_sub, hF_eq, hs1, hs2, hs3, hImg_eq⟩

  have hExtFiberLen : ∀ (F_sd : Finset (Fin K_sd.n)) (f : Finset (Fin K.n))
      (x₀ x₁ : Fin K.n),
      f.card = 3 → x₀ ∈ f → x₁ ∈ f → x₀ ≠ x₁ →
      F_sd.image sOf = {{x₀}, {x₀, x₁}, f} →
      F_sd.card = 3 ∧
      (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length =
        (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
    intro F_sd f x₀ x₁ hf3 hx₀ hx₁ hx₀₁ hImg
    have hc_s1 : ({x₀} : Finset (Fin K.n)).card = 1 := Finset.card_singleton x₀
    have hc_s2 : ({x₀, x₁} : Finset (Fin K.n)).card = 2 := Finset.card_pair hx₀₁
    have hne_12 : ({x₀} : Finset (Fin K.n)) ≠ {x₀, x₁} :=
      fun h => by have := congrArg Finset.card h; omega
    have hne_13 : ({x₀} : Finset (Fin K.n)) ≠ f :=
      fun h => by have := congrArg Finset.card h; omega
    have hne_23 : ({x₀, x₁} : Finset (Fin K.n)) ≠ f :=
      fun h => by have := congrArg Finset.card h; omega
    have hImgCard3 : (F_sd.image sOf).card = 3 := by
      rw [hImg]
      simp [hne_12, hne_13, hne_23]
    have hF_card3 : F_sd.card = 3 := by
      rw [← Finset.card_image_of_injective F_sd hInj_sOf, hImgCard3]
    have hpair_sub : ({x₀, x₁} : Finset (Fin K.n)) ⊆ f := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hDiff1 : (f \ {x₀, x₁}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, hf3, hc_s2]
    obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hDiff1
    have hx₂_mem : x₂ ∈ f \ {x₀, x₁} := by rw [hx₂_eq]; simp
    have hx₂_not : x₂ ∉ ({x₀, x₁} : Finset (Fin K.n)) := (Finset.mem_sdiff.mp hx₂_mem).2
    have hx₀₂ : x₀ ≠ x₂ := fun h => hx₂_not (by simp [h])
    have hx₁₂ : x₁ ≠ x₂ := fun h => hx₂_not (by simp [h])
    have hf_eq : f = {x₀, x₁, x₂} := by
      calc f = f \ {x₀, x₁} ∪ {x₀, x₁} := (Finset.sdiff_union_of_subset hpair_sub).symm
        _ = {x₂} ∪ {x₀, x₁} := by rw [hx₂_eq]
        _ = {x₀, x₁, x₂} := by
            ext z
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl) <;> simp
    refine ⟨hF_card3, ?_⟩
    have hAttachLen :
        ((K.tets.attach.flatMap (fun x => sdTetEmit D_K x.1 x.2)).filter
          (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length =
        (K.tets.attach.filter (fun x => decide (f ⊆ zhTetFinset x.1))).length := by
      refine hFilterFlatMapOne K.tets.attach (fun x => sdTetEmit D_K x.1 x.2)
        (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))
        (fun x => decide (f ⊆ zhTetFinset x.1)) (fun ⟨t, ht⟩ _ => ?_)
      by_cases hf_sub : f ⊆ zhTetFinset t
      · simp only [decide_eq_true hf_sub, ↓reduceIte]
        have hSub_t : ∀ u ∈ F_sd, sOf u ⊆ zhTetFinset t := by
          intro u hu
          have hs_mem : sOf u ∈ ({{x₀}, {x₀, x₁}, f} : Finset (Finset (Fin K.n))) := by
            rw [← hImg]; exact Finset.mem_image_of_mem sOf hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
          rcases hs_mem with hs | hs | hs
          · rw [hs]; exact (Finset.singleton_subset_iff.mpr hx₀).trans hf_sub
          · rw [hs]; exact hpair_sub.trans hf_sub
          · rw [hs]; exact hf_sub
        rw [hLocalFilterPull F_sd t ht hSub_t]
        have hx₀_img : x₀ ∈ (Finset.univ : Finset (Fin 4)).image (φ_t t) := by
          rw [hPhiImg t]; exact hf_sub hx₀
        have hx₁_img : x₁ ∈ (Finset.univ : Finset (Fin 4)).image (φ_t t) := by
          rw [hPhiImg t]; exact hf_sub hx₁
        have hx₂_img : x₂ ∈ (Finset.univ : Finset (Fin 4)).image (φ_t t) := by
          rw [hPhiImg t]; exact hf_sub (by rw [hf_eq]; simp)
        rcases Finset.mem_image.mp hx₀_img with ⟨i₀, _, hi₀⟩
        rcases Finset.mem_image.mp hx₁_img with ⟨i₁, _, hi₁⟩
        rcases Finset.mem_image.mp hx₂_img with ⟨i₂, _, hi₂⟩
        have hi01 : i₀ ≠ i₁ := fun h => hx₀₁ (hi₀ ▸ hi₁ ▸ congrArg (φ_t t) h)
        have hi02 : i₀ ≠ i₂ := fun h => hx₀₂ (hi₀ ▸ hi₂ ▸ congrArg (φ_t t) h)
        have hi12 : i₁ ≠ i₂ := fun h => hx₁₂ (hi₁ ▸ hi₂ ▸ congrArg (φ_t t) h)
        have hPullEq : pullSet t ht F_sd = {b1 i₀, b2 i₀ i₁, b3 i₀ i₁ i₂} := by
          apply Finset.image_injective (hInj_sOf.comp (hInj_Phi t ht))
          rw [← Finset.image_image, hPullImg t ht F_sd hSub_t, hImg]
          simp only [Finset.image_insert, Finset.image_singleton, Function.comp_apply,
            hSOf_Phi t ht, hb1_eq, hb2_eq, hb3_eq,
            hSet15_mk15 {i₀} (Finset.singleton_nonempty i₀),
            hSet15_mk15 {i₀, i₁} ⟨i₀, by simp⟩,
            hSet15_mk15 {i₀, i₁, i₂} ⟨i₀, by simp⟩,
            hi₀, hi₁, hi₂, hf_eq]
        rw [hPullEq]
        exact hModelExtMult1 i₀ i₁ i₂ hi01 hi02 hi12
      · simp only [decide_eq_false hf_sub, Bool.false_eq_true, ↓reduceIte]
        refine hLocalFilterZero F_sd t ht (fun hSub_t => hf_sub ?_)
        have hf_in_img : f ∈ F_sd.image sOf := by rw [hImg]; simp
        rcases Finset.mem_image.mp hf_in_img with ⟨u₃, hu₃, hs_u₃⟩
        exact hs_u₃ ▸ hSub_t u₃ hu₃
    calc (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length
        = (K.tets.attach.filter (fun x => decide (f ⊆ zhTetFinset x.1))).length := hAttachLen
      _ = (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
          conv_rhs => rw [← List.attach_map_subtype_val K.tets]
          rw [List.filter_map, List.length_map]
          rfl

  have hMult_sd : ∀ F_sd : Finset (Fin K_sd.n),
      F_sd.card = 3 →
      (∃ t_sd ∈ K_sd.tets, F_sd ⊆ zhTetFinset t_sd) →
      (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 1 ∨
      (K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd))).length = 2 := by
    intro F_sd hF3 hEx
    by_cases hHas4 : ∃ u₄ ∈ F_sd, (sOf u₄).card = 4
    · exact Or.inr (hIntMult2 F_sd hF3 hEx hHas4)
    · rcases hEx with ⟨t_sd₀, ht_sd₀, hSub₀⟩
      rcases List.mem_flatMap.mp ht_sd₀ with ⟨⟨t₀, ht₀⟩, _, ht₀_emit⟩
      dsimp only at ht₀_emit
      have hLt4 : ∀ u ∈ F_sd, (sOf u).card < 4 := by
        intro u hu
        have hle4 : (sOf u).card ≤ 4 := by
          rw [← hCard4K t₀ ht₀]
          exact Finset.card_le_card (hChildSubParent t₀ ht₀ ht₀_emit u (hSub₀ hu))
        have hne4 : (sOf u).card ≠ 4 := fun h4 => hHas4 ⟨u, hu, h4⟩
        omega
      rw [hEmitEq t₀ ht₀] at ht₀_emit
      rcases List.mem_map.mp ht₀_emit with ⟨τ₀, hτ₀, rfl⟩
      obtain ⟨x₀, x₁, x₂, _, _, _, hx01, hx02, hx12, _, _, _,
        hf_sub₀, _, _, _, _, hImg_eq⟩ :=
        hExtFlagExtract F_sd t₀ ht₀ τ₀ hτ₀ hF3 hSub₀ hLt4
      let f : Finset (Fin K.n) := {x₀, x₁, x₂}
      have hf3 : f.card = 3 := by simp [f, hx01, hx02, hx12]
      have hLenEq := (hExtFiberLen F_sd f x₀ x₁ hf3 (by simp [f]) (by simp [f]) hx01 hImg_eq).2
      rw [hLenEq]
      exact hMultK f hf3 ⟨t₀, ht₀, hf_sub₀⟩

  have hBdry_iff : ∀ F_sd : Finset (Fin K_sd.n),
      K_sd.isBdryFace F_sd ↔
        ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧
          ∃ x₀ x₁ : Fin K.n, x₀ ∈ f_b ∧ x₁ ∈ f_b ∧ x₀ ≠ x₁ ∧
            F_sd.image sOf = {{x₀}, {x₀, x₁}, f_b} := by
    intro F_sd
    constructor
    · rintro ⟨hF3, hLen1⟩
      have hNeNil : K_sd.tets.filter (fun t_sd => decide (F_sd ⊆ zhTetFinset t_sd)) ≠ [] :=
        List.ne_nil_of_length_pos (by omega)
      obtain ⟨t_sd₀, ht_filt⟩ := List.exists_mem_of_ne_nil _ hNeNil
      rw [List.mem_filter, decide_eq_true_eq] at ht_filt
      obtain ⟨ht_sd₀, hSub₀⟩ := ht_filt
      have hNotHas4 : ¬ (∃ u₄ ∈ F_sd, (sOf u₄).card = 4) := by
        intro hHas4
        have h2 := hIntMult2 F_sd hF3 ⟨t_sd₀, ht_sd₀, hSub₀⟩ hHas4
        omega
      rcases List.mem_flatMap.mp ht_sd₀ with ⟨⟨t₀, ht₀⟩, _, ht₀_emit⟩
      dsimp only at ht₀_emit
      have hLt4 : ∀ u ∈ F_sd, (sOf u).card < 4 := by
        intro u hu
        have hle4 : (sOf u).card ≤ 4 := by
          rw [← hCard4K t₀ ht₀]
          exact Finset.card_le_card (hChildSubParent t₀ ht₀ ht₀_emit u (hSub₀ hu))
        have hne4 : (sOf u).card ≠ 4 := fun h4 => hNotHas4 ⟨u, hu, h4⟩
        omega
      rw [hEmitEq t₀ ht₀] at ht₀_emit
      rcases List.mem_map.mp ht₀_emit with ⟨τ₀, hτ₀, rfl⟩
      obtain ⟨x₀, x₁, x₂, _, _, _, hx01, hx02, hx12, _, _, _,
        _, _, _, _, _, hImg_eq⟩ :=
        hExtFlagExtract F_sd t₀ ht₀ τ₀ hτ₀ hF3 hSub₀ hLt4
      let f_b : Finset (Fin K.n) := {x₀, x₁, x₂}
      have hfb3 : f_b.card = 3 := by simp [f_b, hx01, hx02, hx12]
      have hLenEq := (hExtFiberLen F_sd f_b x₀ x₁ hfb3
        (by simp [f_b]) (by simp [f_b]) hx01 hImg_eq).2
      refine ⟨f_b, ⟨hfb3, hLenEq.symm.trans hLen1⟩, x₀, x₁,
        by simp [f_b], by simp [f_b], hx01, hImg_eq⟩
    · rintro ⟨f_b, ⟨hfb3, hLen1_K⟩, x₀, x₁, hx₀, hx₁, hx₀₁, hImg⟩
      obtain ⟨hF3, hLenEq⟩ := hExtFiberLen F_sd f_b x₀ x₁ hfb3 hx₀ hx₁ hx₀₁ hImg
      exact ⟨hF3, hLenEq.trans hLen1_K⟩

  
  have hEvenInj : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂), Function.Injective g →
      ∀ (u v w x y z : Fin m₁),
        zhEvenCycle3 (g u) (g v) (g w) (g x) (g y) (g z) = zhEvenCycle3 u v w x y z := by
    intro m₁ m₂ g hg u v w x y z
    unfold zhEvenCycle3
    simp only [hg.eq_iff]

  have hMapOri : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂), Function.Injective g →
      ∀ (τ : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (x y z : Fin m₁),
        zhTetHasOrientedFace (mapTet4 g τ) (g x) (g y) (g z) =
          zhTetHasOrientedFace τ x y z := by
    intro m₁ m₂ g hg τ x y z
    unfold zhTetHasOrientedFace
    dsimp only [mapTet4]
    rw [hEvenInj g hg, hEvenInj g hg, hEvenInj g hg, hEvenInj g hg]

  have hEvenSet : ∀ {m : ℕ} (p q r x y z : Fin m),
      zhEvenCycle3 p q r x y z = true → ({x, y, z} : Finset (Fin m)) = {p, q, r} := by
    intro m p q r x y z h
    unfold zhEvenCycle3 at h
    rw [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    · ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

  have hOriSubCard : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (x y z : Fin m),
      (zhTetFinset τ).card = 4 →
      zhTetHasOrientedFace τ x y z = true →
      ({x, y, z} : Finset (Fin m)).card = 3 ∧
      ({x, y, z} : Finset (Fin m)) ⊆ zhTetFinset τ := by
    intro m τ x y z hCard4 hOri
    unfold zhTetHasOrientedFace at hOri
    simp only [Bool.or_eq_true] at hOri
    have hExOpp : ∃ s : Fin m, insert s ({x, y, z} : Finset (Fin m)) = zhTetFinset τ := by
      rcases hOri with ((h1 | h2) | h3) | h4
      · refine ⟨τ.1, ?_⟩
        rw [hEvenSet _ _ _ _ _ _ h1]; rfl
      · refine ⟨τ.2.1, ?_⟩
        rw [hEvenSet _ _ _ _ _ _ h2]
        ext w
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · refine ⟨τ.2.2.1, ?_⟩
        rw [hEvenSet _ _ _ _ _ _ h3]
        ext w
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · refine ⟨τ.2.2.2, ?_⟩
        rw [hEvenSet _ _ _ _ _ _ h4]
        ext w
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    rcases hExOpp with ⟨s, hs⟩
    have hSub : ({x, y, z} : Finset (Fin m)) ⊆ zhTetFinset τ := by
      rw [← hs]; exact Finset.subset_insert s _
    have hLe4 : 4 ≤ ({x, y, z} : Finset (Fin m)).card + 1 := by
      calc 4 = (zhTetFinset τ).card := hCard4.symm
        _ = (insert s ({x, y, z} : Finset (Fin m))).card := by rw [← hs]
        _ ≤ ({x, y, z} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
    have hLe3 : ({x, y, z} : Finset (Fin m)).card ≤ 3 := by
      calc ({x, y, z} : Finset (Fin m)).card
          ≤ ({y, z} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({z} : Finset (Fin m)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    exact ⟨by omega, hSub⟩

  have hLocalExtParity : ∀ (p : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (hp : p ∈ K.tets)
      (τ : Fin 15 × Fin 15 × Fin 15 × Fin 15)
      (x₀ x₁ x₂ : Fin K.n) (u₁ u₂ u₃ a b c : Fin K_sd.n),
      τ ∈ modelEmit24 →
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
      sOf u₁ = {x₀} → sOf u₂ = {x₀, x₁} → sOf u₃ = {x₀, x₁, x₂} →
      ({a, b, c} : Finset (Fin K_sd.n)) = {u₁, u₂, u₃} →
      ({a, b, c} : Finset (Fin K_sd.n)) ⊆ zhTetFinset (mapTet4 (Φ_t p hp) τ) →
      zhTetHasOrientedFace (mapTet4 (Φ_t p hp) τ) a b c = true →
      (zhEvenCycle3 u₁ u₃ u₂ a b c = true ∧ zhTetHasOrientedFace p x₀ x₂ x₁ = true) ∨
      (zhEvenCycle3 u₁ u₂ u₃ a b c = true ∧ zhTetHasOrientedFace p x₀ x₁ x₂ = true) := by
    intro p hp τ x₀ x₁ x₂ u₁ u₂ u₃ a b c hτ hx01 hx02 hx12 hs1 hs2 hs3 habc_eq hSub hOri
    have ht_mem : mapTet4 (Φ_t p hp) τ ∈ sdTetEmit D_K p hp := by
      rw [hEmitEq p hp]; exact List.mem_map_of_mem hτ
    have hu₃_sub : ({x₀, x₁, x₂} : Finset (Fin K.n)) ⊆ zhTetFinset p := by
      rw [← hs3]
      exact hChildSubParent p hp ht_mem u₃ (hSub (by rw [habc_eq]; simp))
    have hx₀_img : x₀ ∈ (Finset.univ : Finset (Fin 4)).image (φ_t p) := by
      rw [hPhiImg p]; exact hu₃_sub (by simp)
    have hx₁_img : x₁ ∈ (Finset.univ : Finset (Fin 4)).image (φ_t p) := by
      rw [hPhiImg p]; exact hu₃_sub (by simp)
    have hx₂_img : x₂ ∈ (Finset.univ : Finset (Fin 4)).image (φ_t p) := by
      rw [hPhiImg p]; exact hu₃_sub (by simp)
    rcases Finset.mem_image.mp hx₀_img with ⟨k₀, _, hk₀⟩
    rcases Finset.mem_image.mp hx₁_img with ⟨k₁, _, hk₁⟩
    rcases Finset.mem_image.mp hx₂_img with ⟨k₂, _, hk₂⟩
    have hk01 : k₀ ≠ k₁ := fun h => hx01 (hk₀ ▸ hk₁ ▸ congrArg (φ_t p) h)
    have hk02 : k₀ ≠ k₂ := fun h => hx02 (hk₀ ▸ hk₂ ▸ congrArg (φ_t p) h)
    have hk12 : k₁ ≠ k₂ := fun h => hx12 (hk₁ ▸ hk₂ ▸ congrArg (φ_t p) h)
    let q₁ : Fin 15 := b1 k₀
    let q₂ : Fin 15 := b2 k₀ k₁
    let q₃ : Fin 15 := b3 k₀ k₁ k₂
    have hPhi_q1 : Φ_t p hp q₁ = u₁ := by
      apply hInj_sOf
      dsimp only [q₁]
      rw [hSOf_Phi p hp (b1 k₀), hb1_eq k₀, hSet15_mk15 {k₀} (Finset.singleton_nonempty k₀),
        Finset.image_singleton, hk₀, hs1]
    have hPhi_q2 : Φ_t p hp q₂ = u₂ := by
      apply hInj_sOf
      dsimp only [q₂]
      rw [hSOf_Phi p hp (b2 k₀ k₁), hb2_eq k₀ k₁, hSet15_mk15 {k₀, k₁} ⟨k₀, by simp⟩,
        Finset.image_insert, Finset.image_singleton, hk₀, hk₁, hs2]
    have hPhi_q3 : Φ_t p hp q₃ = u₃ := by
      apply hInj_sOf
      dsimp only [q₃]
      rw [hSOf_Phi p hp (b3 k₀ k₁ k₂), hb3_eq k₀ k₁ k₂, hSet15_mk15 {k₀, k₁, k₂} ⟨k₀, by simp⟩,
        Finset.image_insert, Finset.image_insert, Finset.image_singleton, hk₀, hk₁, hk₂, hs3]
    have hImgQ : ({q₁, q₂, q₃} : Finset (Fin 15)).image (Φ_t p hp) = {u₁, u₂, u₃} := by
      simp only [Finset.image_insert, Finset.image_singleton, hPhi_q1, hPhi_q2, hPhi_q3]
    have hSub_q : ({q₁, q₂, q₃} : Finset (Fin 15)) ⊆ zhTetFinset τ := by
      rw [← Finset.image_subset_image_iff (hInj_Phi p hp), hImgQ, ← habc_eq, ← hMapFinset]
      exact hSub
    have ha_img : a ∈ ({q₁, q₂, q₃} : Finset (Fin 15)).image (Φ_t p hp) := by
      rw [hImgQ, ← habc_eq]; simp
    have hb_img : b ∈ ({q₁, q₂, q₃} : Finset (Fin 15)).image (Φ_t p hp) := by
      rw [hImgQ, ← habc_eq]; simp
    have hc_img : c ∈ ({q₁, q₂, q₃} : Finset (Fin 15)).image (Φ_t p hp) := by
      rw [hImgQ, ← habc_eq]; simp
    rcases Finset.mem_image.mp ha_img with ⟨a_q, ha_q, rfl⟩
    rcases Finset.mem_image.mp hb_img with ⟨b_q, hb_q, rfl⟩
    rcases Finset.mem_image.mp hc_img with ⟨c_q, hc_q, rfl⟩
    rw [hMapOri (Φ_t p hp) (hInj_Phi p hp)] at hOri
    have hMapStd : mapTet4 (φ_t p) ((0 : Fin 4), 1, 2, 3) = p := rfl
    rcases hModelOrientExt k₀ k₁ k₂ hk01 hk02 hk12 τ hτ hSub_q a_q ha_q b_q hb_q c_q hc_q hOri with
      ⟨hEvC, hBase⟩ | ⟨hEvC, hBase⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [← hPhi_q1, ← hPhi_q2, ← hPhi_q3, hEvenInj (Φ_t p hp) (hInj_Phi p hp)]
        exact hEvC
      · have hBase' : zhTetHasOrientedFace (mapTet4 (φ_t p) ((0 : Fin 4), 1, 2, 3))
            (φ_t p k₀) (φ_t p k₂) (φ_t p k₁) = true := by
          rw [hMapOri (φ_t p) (hInj_phi p hp)]
          exact hBase
        rwa [hMapStd, hk₀, hk₂, hk₁] at hBase'
    · right
      refine ⟨?_, ?_⟩
      · rw [← hPhi_q1, ← hPhi_q2, ← hPhi_q3, hEvenInj (Φ_t p hp) (hInj_Phi p hp)]
        exact hEvC
      · have hBase' : zhTetHasOrientedFace (mapTet4 (φ_t p) ((0 : Fin 4), 1, 2, 3))
            (φ_t p k₀) (φ_t p k₁) (φ_t p k₂) = true := by
          rw [hMapOri (φ_t p) (hInj_phi p hp)]
          exact hBase
        rwa [hMapStd, hk₀, hk₁, hk₂] at hBase'

  have hOrient_sd : ∀ t₁ ∈ K_sd.tets, ∀ t₂ ∈ K_sd.tets, t₁ ≠ t₂ →
      ∀ a b c : Fin K_sd.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂ a b c ⟨hO₁, hO₂⟩
    obtain ⟨habc_card, habc_sub₁⟩ := hOriSubCard t₁ a b c (hCard4_sd t₁ ht₁) hO₁
    obtain ⟨_, habc_sub₂⟩ := hOriSubCard t₂ a b c (hCard4_sd t₂ ht₂) hO₂
    rcases List.mem_flatMap.mp ht₁ with ⟨⟨p₁, hp₁⟩, _, ht₁_emit⟩
    rcases List.mem_flatMap.mp ht₂ with ⟨⟨p₂, hp₂⟩, _, ht₂_emit⟩
    dsimp only at ht₁_emit ht₂_emit
    by_cases hp : p₁ = p₂
    · subst hp
      have hp_eq : hp₁ = hp₂ := Subsingleton.elim _ _
      subst hp_eq
      rw [hEmitEq p₁ hp₁] at ht₁_emit ht₂_emit
      rcases List.mem_map.mp ht₁_emit with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp ht₂_emit with ⟨τ₂, hτ₂, rfl⟩
      have hτ₁₂ : τ₁ ≠ τ₂ := fun hEq => ht₁₂ (congrArg (mapTet4 (Φ_t p₁ hp₁)) hEq)
      rw [hMapFinset] at habc_sub₁
      have ha_m : a ∈ (zhTetFinset τ₁).image (Φ_t p₁ hp₁) := habc_sub₁ (by simp)
      have hb_m : b ∈ (zhTetFinset τ₁).image (Φ_t p₁ hp₁) := habc_sub₁ (by simp)
      have hc_m : c ∈ (zhTetFinset τ₁).image (Φ_t p₁ hp₁) := habc_sub₁ (by simp)
      rcases Finset.mem_image.mp ha_m with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_image.mp hb_m with ⟨b₀, hb₀, rfl⟩
      rcases Finset.mem_image.mp hc_m with ⟨c₀, hc₀, rfl⟩
      rw [hMapOri (Φ_t p₁ hp₁) (hInj_Phi p₁ hp₁)] at hO₁ hO₂
      exact hModelOrientInt τ₁ hτ₁ τ₂ hτ₂ hτ₁₂ a₀ ha₀ b₀ hb₀ c₀ hc₀ ⟨hO₁, hO₂⟩
    · let F_sd : Finset (Fin K_sd.n) := {a, b, c}
      have hLt4 : ∀ u ∈ F_sd, (sOf u).card < 4 := by
        intro u hu
        have hle4 : (sOf u).card ≤ 4 := by
          rw [← hCard4K p₁ hp₁]
          exact Finset.card_le_card (hChildSubParent p₁ hp₁ ht₁_emit u (habc_sub₁ hu))
        have hne4 : (sOf u).card ≠ 4 := by
          intro h4
          have hEq₁ : sOf u = zhTetFinset p₁ :=
            Finset.eq_of_subset_of_card_le
              (hChildSubParent p₁ hp₁ ht₁_emit u (habc_sub₁ hu))
              (by rw [h4, hCard4K p₁ hp₁])
          have hEq₂ : sOf u = zhTetFinset p₂ :=
            Finset.eq_of_subset_of_card_le
              (hChildSubParent p₂ hp₂ ht₂_emit u (habc_sub₂ hu))
              (by rw [h4, hCard4K p₂ hp₂])
          exact hp (hFinsetInj p₁ hp₁ p₂ hp₂ (hEq₁.symm.trans hEq₂))
        omega
      rw [hEmitEq p₁ hp₁] at ht₁_emit
      rw [hEmitEq p₂ hp₂] at ht₂_emit
      rcases List.mem_map.mp ht₁_emit with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp ht₂_emit with ⟨τ₂, hτ₂, rfl⟩
      obtain ⟨x₀, x₁, x₂, u₁, u₂, u₃, hx01, hx02, hx12, hu12, hu13, hu23,
        _, hF_eq, hs1, hs2, hs3, _⟩ :=
        hExtFlagExtract F_sd p₁ hp₁ τ₁ hτ₁ habc_card habc_sub₁ hLt4
      have hPar₁ := hLocalExtParity p₁ hp₁ τ₁ x₀ x₁ x₂ u₁ u₂ u₃ a b c
        hτ₁ hx01 hx02 hx12 hs1 hs2 hs3 hF_eq habc_sub₁ hO₁
      have hPar₂ := hLocalExtParity p₂ hp₂ τ₂ x₀ x₁ x₂ u₁ u₂ u₃ a b c
        hτ₂ hx01 hx02 hx12 hs1 hs2 hs3 hF_eq habc_sub₂ hO₂
      have hExcl : ¬ (zhEvenCycle3 u₁ u₃ u₂ a b c = true ∧
          zhEvenCycle3 u₁ u₂ u₃ a b c = true) := by
        rintro ⟨hc₁, hc₂⟩
        unfold zhEvenCycle3 at hc₁ hc₂
        rw [decide_eq_true_eq] at hc₁ hc₂
        rcases hc₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases hc₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          first
            | exact hu12 h1 | exact hu12 h2 | exact hu12 h3
            | exact hu13 h1 | exact hu13 h2 | exact hu13 h3
            | exact hu23 h1 | exact hu23 h2 | exact hu23 h3
      rcases hPar₁ with ⟨hc₁, ho₁⟩ | ⟨hc₁, ho₁⟩ <;>
        rcases hPar₂ with ⟨hc₂, ho₂⟩ | ⟨hc₂, ho₂⟩
      · exact hOrientK p₁ hp₁ p₂ hp₂ hp x₀ x₂ x₁ ⟨ho₁, ho₂⟩
      · exact hExcl ⟨hc₁, hc₂⟩
      · exact hExcl ⟨hc₂, hc₁⟩
      · exact hOrientK p₁ hp₁ p₂ hp₂ hp x₀ x₁ x₂ ⟨ho₁, ho₂⟩

  exact ⟨hChain, hBdry_iff, hNe_sd, hNodup_sd, hCard4_sd, hCov_sd, hMult_sd, hOrient_sd⟩

