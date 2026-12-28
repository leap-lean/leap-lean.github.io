import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part83
import Submission.ConwayDiagram.OneHandle.Part14

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem sd2_derived_complement_pre_disk2_and_chi : ∀ (N M : ℕ) (D : List (Finset (Fin N))) (V_γ : Finset (Fin N))
      (ι : Finset (Fin N) → Fin M),
      IsCombDisk2 N D →
      V_γ ⊆ surf2Verts N D →
      (∀ T ∈ D, ¬ (T ⊆ V_γ)) →
      (∀ e ∈ surf2Edges N D, e ⊆ V_γ → e ∈ surf2BdryEdges N D) →
      (∀ u ∈ V_γ, ∃ e ∈ surf2BdryEdges N D, u ∈ e) →
      (let S_act : Finset (Finset (Fin N)) :=
         (D.toFinset.biUnion (fun T => T.powerset.erase ∅)).filter (fun s => ¬ (s ⊆ V_γ));
       let rawChains : Finset (Finset (Finset (Fin N))) :=
         (S_act.powerset.erase ∅).filter (fun C => ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a);
       let P_chains : Finset (Finset (Fin M)) :=
         rawChains.image (fun C => C.image ι);
       Set.InjOn ι (↑S_act : Set (Finset (Fin N))) →
       ∃ tris_dc : List (Finset (Fin M)),
         IsSd2CombPreDisk2 M tris_dc ∧
         ((surf2Verts M tris_dc).card : ℤ) - ((surf2Edges M tris_dc).card : ℤ) +
           (tris_dc.length : ℤ) = 1 ∧
         (∑ β ∈ P_chains, (-1 : ℤ) ^ (β.card - 1)) = 1 ∧
         surf2Carrier M tris_dc =
           {w : Fin M → ℝ | ∃ β ∈ P_chains, w ∈ simplexCarrier M β}) :=
by
  intro N M D V_γ ι hDisk hSub hNoTri hNoIntEdge hNoIntVert S_act rawChains P_chains hInj
  rcases hDisk with ⟨hD_ne, hD_nodup, hD_card3, hD_edgeDeg, hD_links, hD_conn, hD_bdryNe, _, hD_chi⟩

  
  have hSymm_rtg : ∀ {α : Type} {r : α → α → Prop},
      (∀ x y, r x y → r y x) → ∀ {x y}, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x := by
    intro α r hsym x y h
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact Relation.ReflTransGen.head (hsym _ _ hab) ih

  have hPairwise_of_nodup : ∀ {α : Type} {l : List α} {R : α → α → Prop},
      l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y) → List.Pairwise R l := by
    intro α l R hl hR
    induction l with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      refine .cons (fun y hy => hR x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
        (fun h => hl.1 (h ▸ hy))) (ih hl.2 (fun y₁ hy₁ y₂ hy₂ hne =>
          hR y₁ (List.mem_cons_of_mem _ hy₁) y₂ (List.mem_cons_of_mem _ hy₂) hne))

  have hFilter_len_eq_card : ∀ {α : Type} [DecidableEq α] (L : List α) (P : α → Prop) [DecidablePred P],
      L.Nodup → (L.filter (fun x => decide (P x))).length = (L.toFinset.filter P).card := by
    intro α _ L P _ hL
    have hnd : (L.filter (fun x => decide (P x))).Nodup := hL.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp

  have hPair_inj : ∀ {α : Type} [DecidableEq α] (v u₁ u₂ : α),
      ({v, u₁} : Finset α) = {v, u₂} → u₁ = u₂ := by
    intro α _ v u₁ u₂ hEq
    by_cases h1 : u₁ = v
    · subst h1
      have hu₂ : u₂ ∈ ({u₁, u₂} : Finset α) := by simp
      rw [← hEq] at hu₂
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hu₂
      exact hu₂.symm
    · have hu₁ : u₁ ∈ ({v, u₁} : Finset α) := by simp
      rw [hEq] at hu₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁
      rcases hu₁ with rfl | rfl
      · exact absurd rfl h1
      · rfl

  
  have hLink_props : ∀ (n : ℕ) (tris : List (Finset (Fin n))) (v : Fin n),
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      (∀ u : Fin n, u ∈ lkVerts ↔ u ≠ v ∧ ({v, u} : Finset (Fin n)) ∈ surf2Edges n tris) ∧
      (∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (tris.filter (fun f => decide (({v, u} : Finset (Fin n)) ⊆ f))).length) ∧
      ((lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card =
        ((surf2BdryEdges n tris).filter (fun e => v ∈ e)).card) := by
    intro n tris v lkEdges lkVerts
    have hMem : ∀ u : Fin n, u ∈ lkVerts ↔ u ≠ v ∧ ({v, u} : Finset (Fin n)) ∈ surf2Edges n tris := by
      intro u
      simp only [lkVerts, lkEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨s, ⟨f, ⟨hf, hvf⟩, rfl⟩, hus⟩
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hus
        refine ⟨hus.2, ?_, f, hf, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [Ne.symm hus.2]), Finset.card_singleton]
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hvf
          · exact hus.1
      · rintro ⟨huv, _, f, hf, hsub⟩
        have hvf : v ∈ f := hsub (by simp)
        have huf : u ∈ f := hsub (by simp)
        refine ⟨f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩, ?_⟩
        simp [huf, huv]
    have hDeg : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (tris.filter (fun f => decide (({v, u} : Finset (Fin n)) ⊆ f))).length := by
      intro u hu
      have huv : u ≠ v := ((hMem u).mp hu).1
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg (fun p => (tris.filter p).length) ?_
      funext f
      simp only [Function.comp_apply]
      have hEqProp : (u ∈ f \ {v} ∧ v ∈ f) ↔ ({v, u} : Finset (Fin n)) ⊆ f := by
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨huf, _⟩, hvf⟩ x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro hsub
          exact ⟨⟨hsub (by simp), huv⟩, hsub (by simp)⟩
      by_cases hsub : ({v, u} : Finset (Fin n)) ⊆ f
      · obtain ⟨h1, h2⟩ := hEqProp.mpr hsub
        simp [hsub, h1, h2]
      · by_cases h2 : v ∈ f
        · have h1 : u ∉ f \ {v} := fun h1 => hsub (hEqProp.mp ⟨h1, h2⟩)
          simp [hsub, h1, h2]
        · simp [hsub, h2]
    refine ⟨hMem, hDeg, ?_⟩
    let V1 := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
    let Bv := (surf2BdryEdges n tris).filter (fun e => v ∈ e)
    have hEqImg : Bv = V1.image (fun u => ({v, u} : Finset (Fin n))) := by
      ext e
      simp only [Bv, V1, surf2BdryEdges, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨he_edge, he_len⟩, hve⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
        have h_er_card : (e.erase v).card = 1 := by
          rw [Finset.card_erase_of_mem hve, he_card]
        rcases Finset.card_eq_one.mp h_er_card with ⟨u, hu_eq⟩
        have hu_mem : u ∈ e.erase v := by rw [hu_eq]; simp
        have huv : u ≠ v := (Finset.mem_erase.mp hu_mem).1
        have he_vu : ({v, u} : Finset (Fin n)) = e := by
          calc ({v, u} : Finset (Fin n)) = insert v {u} := rfl
            _ = insert v (e.erase v) := by rw [← hu_eq]
            _ = e := Finset.insert_erase hve
        have hu_lk : u ∈ lkVerts := (hMem u).mpr ⟨huv, by rwa [he_vu]⟩
        refine ⟨u, ⟨hu_lk, ?_⟩, he_vu⟩
        rw [hDeg u hu_lk, he_vu, he_len]
      · rintro ⟨u, ⟨hu_lk, hu_deg⟩, rfl⟩
        have he_edge : ({v, u} : Finset (Fin n)) ∈ surf2Edges n tris := ((hMem u).mp hu_lk).2
        rw [hDeg u hu_lk] at hu_deg
        exact ⟨⟨he_edge, hu_deg⟩, by simp⟩
    change V1.card = Bv.card
    rw [hEqImg, Finset.card_image_of_injective _ (hPair_inj v)]

  
  let mkTri (T : Finset (Fin N)) (a b : Fin N) : Finset (Fin M) :=
    ({ι {a}, ι {a, b}, ι T} : Finset (Fin M))
  let tris_dc : List (Finset (Fin M)) :=
    D.flatMap (fun T =>
      ((List.finRange N).filter (fun a => decide (a ∈ T ∧ a ∉ V_γ))).flatMap (fun a =>
        ((List.finRange N).filter (fun b => decide (b ∈ T ∧ b ≠ a))).map (fun b =>
          mkTri T a b)))

  
  let ValidTriple (T : Finset (Fin N)) (a b : Fin N) : Prop :=
    T ∈ D ∧ a ∈ T ∧ a ∉ V_γ ∧ b ∈ T ∧ b ≠ a

  have hMem_tris_dc : ∀ f : Finset (Fin M),
      f ∈ tris_dc ↔ ∃ T a b, ValidTriple T a b ∧ f = mkTri T a b := by
    intro f
    simp only [tris_dc, ValidTriple, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨T, hT, a, ⟨haT, haV⟩, b, ⟨hbT, hba⟩, hEq⟩
      exact ⟨T, a, b, ⟨hT, haT, haV, hbT, hba⟩, hEq.symm⟩
    · rintro ⟨T, a, b, ⟨hT, haT, haV, hbT, hba⟩, rfl⟩
      exact ⟨T, hT, a, ⟨haT, haV⟩, b, ⟨hbT, hba⟩, rfl⟩

  have hMem_S_act : ∀ s : Finset (Fin N),
      s ∈ S_act ↔ s.Nonempty ∧ (∃ T ∈ D, s ⊆ T) ∧ ¬ (s ⊆ V_γ) := by
    intro s
    simp only [S_act, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
      Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨⟨T, hT, hs_ne, hsT⟩, hns⟩
      exact ⟨hs_ne, ⟨T, hT, hsT⟩, hns⟩
    · rintro ⟨hs_ne, ⟨T, hT, hsT⟩, hns⟩
      exact ⟨⟨T, hT, hs_ne, hsT⟩, hns⟩

  have hS_act_card : ∀ s ∈ S_act, 1 ≤ s.card ∧ s.card ≤ 3 := by
    intro s hs
    rcases (hMem_S_act s).mp hs with ⟨hs_ne, ⟨T, hT, hsT⟩, _⟩
    exact ⟨Finset.card_pos.mpr hs_ne, le_trans (Finset.card_le_card hsT) (hD_card3 T hT).le⟩

  have hValid_in_S_act : ∀ {T a b}, ValidTriple T a b →
      ({a} : Finset (Fin N)) ∈ S_act ∧
      ({a, b} : Finset (Fin N)) ∈ S_act ∧
      T ∈ S_act ∧
      ({a, b} : Finset (Fin N)).card = 2 := by
    rintro T a b ⟨hT, haT, haV, hbT, hba⟩
    have hab_ne : a ≠ b := Ne.symm hba
    have h1 : ({a} : Finset (Fin N)) ∈ S_act := by
      rw [hMem_S_act]
      refine ⟨Finset.singleton_nonempty a, ⟨T, hT, Finset.singleton_subset_iff.mpr haT⟩, ?_⟩
      intro hsub
      exact haV (hsub (Finset.mem_singleton_self a))
    have h2 : ({a, b} : Finset (Fin N)) ∈ S_act := by
      rw [hMem_S_act]
      refine ⟨⟨a, by simp⟩, ⟨T, hT, ?_⟩, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro hsub
        exact haV (hsub (by simp))
    have h3 : T ∈ S_act := by
      rw [hMem_S_act]
      have hTc : 0 < T.card := by rw [hD_card3 T hT]; decide
      exact ⟨Finset.card_pos.mp hTc, ⟨T, hT, Finset.Subset.rfl⟩, hNoTri T hT⟩
    have h2c : ({a, b} : Finset (Fin N)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton]
    exact ⟨h1, h2, h3, h2c⟩

  have hMkTri_card3 : ∀ {T a b}, ValidTriple T a b → (mkTri T a b).card = 3 := by
    intro T a b hVT
    rcases hValid_in_S_act hVT with ⟨h1, h2, h3, h2c⟩
    have hTc : T.card = 3 := hD_card3 T hVT.1
    have hne12 : ι {a} ≠ ι {a, b} := by
      intro hEq
      have hEqS := hInj h1 h2 hEq
      have hc := congrArg Finset.card hEqS
      simp [h2c] at hc
    have hne13 : ι {a} ≠ ι T := by
      intro hEq
      have hEqS := hInj h1 h3 hEq
      have hc := congrArg Finset.card hEqS
      simp [hTc] at hc
    have hne23 : ι {a, b} ≠ ι T := by
      intro hEq
      have hEqS := hInj h2 h3 hEq
      have hc := congrArg Finset.card hEqS
      omega
    dsimp only [mkTri]
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

  have hParam_rec : ∀ {T₁ a₁ b₁ T₂ a₂ b₂},
      ValidTriple T₁ a₁ b₁ → ValidTriple T₂ a₂ b₂ →
      mkTri T₁ a₁ b₁ = mkTri T₂ a₂ b₂ →
      T₁ = T₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
    intro T₁ a₁ b₁ T₂ a₂ b₂ hV₁ hV₂ hEq
    rcases hValid_in_S_act hV₁ with ⟨h1₁, h2₁, h3₁, h2c₁⟩
    rcases hValid_in_S_act hV₂ with ⟨h1₂, h2₂, h3₂, h2c₂⟩
    have hT₁c : T₁.card = 3 := hD_card3 T₁ hV₁.1
    have hT₂c : T₂.card = 3 := hD_card3 T₂ hV₂.1
    have memT₁ : ι T₁ ∈ mkTri T₂ a₂ b₂ := by rw [← hEq]; simp [mkTri]
    simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at memT₁
    have hT_eq : T₁ = T₂ := by
      rcases memT₁ with h | h | h
      · exfalso; have hc := congrArg Finset.card (hInj h3₁ h1₂ h); simp [hT₁c] at hc
      · exfalso; have hc := congrArg Finset.card (hInj h3₁ h2₂ h); omega
      · exact hInj h3₁ h3₂ h
    have memA₁ : ι {a₁} ∈ mkTri T₂ a₂ b₂ := by rw [← hEq]; simp [mkTri]
    simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at memA₁
    have ha_eq : a₁ = a₂ := by
      rcases memA₁ with h | h | h
      · exact Finset.singleton_inj.mp (hInj h1₁ h1₂ h)
      · exfalso; have hc := congrArg Finset.card (hInj h1₁ h2₂ h); simp [h2c₂] at hc
      · exfalso; have hc := congrArg Finset.card (hInj h1₁ h3₂ h); simp [hT₂c] at hc
    subst hT_eq; subst ha_eq
    have memAB₁ : ι {a₁, b₁} ∈ mkTri T₁ a₁ b₂ := by rw [← hEq]; simp [mkTri]
    simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at memAB₁
    have hab_eq : ({a₁, b₁} : Finset (Fin N)) = {a₁, b₂} := by
      rcases memAB₁ with h | h | h
      · exfalso; have hc := congrArg Finset.card (hInj h2₁ h1₂ h); simp [h2c₁] at hc
      · exact hInj h2₁ h2₂ h
      · exfalso; have hc := congrArg Finset.card (hInj h2₁ h3₂ h); omega
    exact ⟨rfl, rfl, hPair_inj a₁ b₁ b₂ hab_eq⟩

  have hDc_card3 : ∀ f ∈ tris_dc, f.card = 3 := by
    intro f hf
    rcases (hMem_tris_dc f).mp hf with ⟨T, a, b, hVT, rfl⟩
    exact hMkTri_card3 hVT

  have hDc_nodup : tris_dc.Nodup := by
    dsimp only [tris_dc]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro T hT
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
        have hnd_b : ((List.finRange N).filter (fun b => decide (b ∈ T ∧ b ≠ a))).Nodup :=
          (List.nodup_finRange N).filter _
        rw [List.nodup_map_iff_inj_on hnd_b]
        intro b₁ hb₁ b₂ hb₂ hEq
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hb₁ hb₂
        exact (hParam_rec ⟨hT, ha.1, ha.2, hb₁.1, hb₁.2⟩ ⟨hT, ha.1, ha.2, hb₂.1, hb₂.2⟩ hEq).2.2
      · refine hPairwise_of_nodup ((List.nodup_finRange N).filter _) ?_
        intro a₁ ha₁ a₂ ha₂ hne f hf₁ hf₂
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha₁ ha₂
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hf₁ hf₂
        rcases hf₁ with ⟨b₁, hb₁, rfl⟩
        rcases hf₂ with ⟨b₂, hb₂, hEq⟩
        exact hne (hParam_rec ⟨hT, ha₂.1, ha₂.2, hb₂.1, hb₂.2⟩ ⟨hT, ha₁.1, ha₁.2, hb₁.1, hb₁.2⟩ hEq).2.1.symm
    · refine hPairwise_of_nodup hD_nodup ?_
      intro T₁ hT₁ T₂ hT₂ hne f hf₁ hf₂
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq] at hf₁ hf₂
      rcases hf₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases hf₂ with ⟨a₂, ha₂, b₂, hb₂, hEq⟩
      exact hne (hParam_rec ⟨hT₂, ha₂.1, ha₂.2, hb₂.1, hb₂.2⟩ ⟨hT₁, ha₁.1, ha₁.2, hb₁.1, hb₁.2⟩ hEq).1.symm

  have hDc_ne : tris_dc ≠ [] := by
    rcases List.exists_mem_of_ne_nil D hD_ne with ⟨T₀, hT₀⟩
    rcases Finset.not_subset.mp (hNoTri T₀ hT₀) with ⟨a₀, ha₀T, ha₀V⟩
    have hEr_pos : 0 < (T₀.erase a₀).card := by
      rw [Finset.card_erase_of_mem ha₀T, hD_card3 T₀ hT₀]; decide
    rcases Finset.card_pos.mp hEr_pos with ⟨b₀, hb₀⟩
    rw [Finset.mem_erase] at hb₀
    have hmem : mkTri T₀ a₀ b₀ ∈ tris_dc :=
      (hMem_tris_dc _).mpr ⟨T₀, a₀, b₀, ⟨hT₀, ha₀T, ha₀V, hb₀.2, hb₀.1⟩, rfl⟩
    intro hNil
    rw [hNil] at hmem
    exact List.not_mem_nil hmem

  
  have hChain_iff : ∀ β : Finset (Fin M),
      β ∈ P_chains ↔ β.Nonempty ∧ ∃ f ∈ tris_dc, β ⊆ f := by
    intro β
    constructor
    · intro hβ
      simp only [P_chains, rawChains, Finset.mem_image, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_powerset] at hβ
      rcases hβ with ⟨C, ⟨⟨hC_ne0, hC_sub⟩, hC_comp⟩, rfl⟩
      have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC_ne0
      refine ⟨hC_ne.image ι, ?_⟩
      have hCard_sub : ∀ x ∈ C, ∀ y ∈ C, x.card ≤ y.card → x ⊆ y := by
        intro x hx y hy hle
        rcases hC_comp x hx y hy with hxy | hyx
        · exact hxy
        · rw [Finset.eq_of_subset_of_card_le hyx hle]
      obtain ⟨s_min, hs_min, h_min_le⟩ := Finset.exists_min_image C Finset.card hC_ne
      obtain ⟨s_max, hs_max, h_max_ge⟩ := Finset.exists_max_image C Finset.card hC_ne
      have hSub_min : ∀ s ∈ C, s_min ⊆ s := fun s hs => hCard_sub s_min hs_min s hs (h_min_le s hs)
      have hSub_max : ∀ s ∈ C, s ⊆ s_max := fun s hs => hCard_sub s hs s_max hs_max (h_max_ge s hs)
      rcases (hMem_S_act s_max).mp (hC_sub hs_max) with ⟨_, ⟨T, hT, hs_max_T⟩, _⟩
      rcases (hMem_S_act s_min).mp (hC_sub hs_min) with ⟨_, _, hns_min⟩
      rcases Finset.not_subset.mp hns_min with ⟨a, ha_min, haV⟩
      have haT : a ∈ T := hs_max_T (hSub_min s_max hs_max ha_min)
      have hTc : T.card = 3 := hD_card3 T hT
      by_cases hHas2 : ∃ s₂ ∈ C, s₂.card = 2
      · rcases hHas2 with ⟨s₂, hs₂C, hs₂_card⟩
        have ha_s₂ : a ∈ s₂ := hSub_min s₂ hs₂C ha_min
        have hEr1 : (s₂.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha_s₂, hs₂_card]
        rcases Finset.card_eq_one.mp hEr1 with ⟨b, hb_eq⟩
        have hb_er : b ∈ s₂.erase a := by rw [hb_eq]; simp
        have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
        have hb_s₂ : b ∈ s₂ := (Finset.mem_erase.mp hb_er).2
        have hbT : b ∈ T := hs_max_T (hSub_max s₂ hs₂C hb_s₂)
        have hs₂_eq : s₂ = {a, b} := by
          calc s₂ = insert a (s₂.erase a) := (Finset.insert_erase ha_s₂).symm
            _ = {a, b} := by rw [hb_eq]
        refine ⟨mkTri T a b, (hMem_tris_dc _).mpr ⟨T, a, b, ⟨hT, haT, haV, hbT, hba⟩, rfl⟩, ?_⟩
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨s, hsC, rfl⟩
        have hs_bd := hS_act_card s (hC_sub hsC)
        have hs_cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
        dsimp only [mkTri]
        rcases hs_cases with hc1 | hc2 | hc3
        · have has : a ∈ s := hSub_min s hsC ha_min
          have hEq1 : ({a} : Finset (Fin N)) = s :=
            Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr has) (by simp [hc1])
          rw [← hEq1]; simp
        · have hEq2 : s = s₂ := Finset.Subset.antisymm
            (hCard_sub s hsC s₂ hs₂C (by omega)) (hCard_sub s₂ hs₂C s hsC (by omega))
          rw [hEq2, hs₂_eq]; simp
        · have hsT : s ⊆ T := Finset.Subset.trans (hSub_max s hsC) hs_max_T
          have hEq3 : s = T := Finset.eq_of_subset_of_card_le hsT (by omega)
          rw [hEq3]; simp
      · have hEr_pos : 0 < (T.erase a).card := by rw [Finset.card_erase_of_mem haT, hTc]; decide
        rcases Finset.card_pos.mp hEr_pos with ⟨b, hb_er⟩
        have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
        have hbT : b ∈ T := (Finset.mem_erase.mp hb_er).2
        refine ⟨mkTri T a b, (hMem_tris_dc _).mpr ⟨T, a, b, ⟨hT, haT, haV, hbT, hba⟩, rfl⟩, ?_⟩
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨s, hsC, rfl⟩
        have hs_bd := hS_act_card s (hC_sub hsC)
        have hne2 : s.card ≠ 2 := fun h2 => hHas2 ⟨s, hsC, h2⟩
        have hs_cases : s.card = 1 ∨ s.card = 3 := by omega
        dsimp only [mkTri]
        rcases hs_cases with hc1 | hc3
        · have has : a ∈ s := hSub_min s hsC ha_min
          have hEq1 : ({a} : Finset (Fin N)) = s :=
            Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr has) (by simp [hc1])
          rw [← hEq1]; simp
        · have hsT : s ⊆ T := Finset.Subset.trans (hSub_max s hsC) hs_max_T
          have hEq3 : s = T := Finset.eq_of_subset_of_card_le hsT (by omega)
          rw [hEq3]; simp
    · rintro ⟨hβ_ne, f, hf, hβf⟩
      rcases (hMem_tris_dc f).mp hf with ⟨T, a, b, hVT, rfl⟩
      rcases hValid_in_S_act hVT with ⟨h1, h2, h3, _⟩
      let F₀ : Finset (Finset (Fin N)) := {{a}, {a, b}, T}
      let C₀ : Finset (Finset (Fin N)) := F₀.filter (fun s => ι s ∈ β)
      have hImg : C₀.image ι = β := by
        ext u
        simp only [C₀, F₀, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨s, ⟨_, hu⟩, rfl⟩; exact hu
        · intro hu
          have huf : u ∈ mkTri T a b := hβf hu
          simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at huf
          rcases huf with rfl | rfl | rfl
          · exact ⟨{a}, ⟨by simp, hu⟩, rfl⟩
          · exact ⟨{a, b}, ⟨by simp, hu⟩, rfl⟩
          · exact ⟨T, ⟨by simp, hu⟩, rfl⟩
      have hC₀_ne : C₀ ≠ ∅ := by
        intro hEmpty
        rw [hEmpty, Finset.image_empty] at hImg
        exact hβ_ne.ne_empty hImg.symm
      have hF₀_sub : F₀ ⊆ S_act := by
        intro s hs
        simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption
      have hsub12 : ({a} : Finset (Fin N)) ⊆ {a, b} := by simp
      have hsub23 : ({a, b} : Finset (Fin N)) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hVT.2.1
        · exact hVT.2.2.2.1
      have hsub13 : ({a} : Finset (Fin N)) ⊆ T := Finset.Subset.trans hsub12 hsub23
      have hC₀_raw : C₀ ∈ rawChains := by
        simp only [rawChains, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
        refine ⟨⟨hC₀_ne, Finset.Subset.trans (Finset.filter_subset _ _) hF₀_sub⟩, ?_⟩
        intro x hx y hy
        have hxF : x ∈ F₀ := (Finset.mem_filter.mp hx).1
        have hyF : y ∈ F₀ := (Finset.mem_filter.mp hy).1
        simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hxF hyF
        rcases hxF with rfl | rfl | rfl <;> rcases hyF with rfl | rfl | rfl
        · exact Or.inl Finset.Subset.rfl
        · exact Or.inl hsub12
        · exact Or.inl hsub13
        · exact Or.inr hsub12
        · exact Or.inl Finset.Subset.rfl
        · exact Or.inl hsub23
        · exact Or.inr hsub13
        · exact Or.inr hsub23
        · exact Or.inl Finset.Subset.rfl
      exact Finset.mem_image.mpr ⟨C₀, hC₀_raw, hImg⟩

  have hCarrier_eq : surf2Carrier M tris_dc =
      {w : Fin M → ℝ | ∃ β ∈ P_chains, w ∈ simplexCarrier M β} := by
    ext w
    dsimp only [surf2Carrier, simplexCarrier]
    constructor
    · rintro ⟨f, hf, hw0, hw1, hwsupp⟩
      have hfc : 0 < f.card := by rw [hDc_card3 f hf]; decide
      exact ⟨f, (hChain_iff f).mpr ⟨Finset.card_pos.mp hfc, f, hf, Finset.Subset.rfl⟩,
        hw0, hw1, hwsupp⟩
    · rintro ⟨β, hβ, hw0, hw1, hwsupp⟩
      rcases (hChain_iff β).mp hβ with ⟨_, f, hf, hβf⟩
      exact ⟨f, hf, hw0, hw1, fun i hi => hwsupp i (fun hiβ => hi (hβf hiβ))⟩

  have hAlt_eq_chi : (∑ β ∈ P_chains, (-1 : ℤ) ^ (β.card - 1)) =
      ((surf2Verts M tris_dc).card : ℤ) - ((surf2Edges M tris_dc).card : ℤ) +
        (tris_dc.length : ℤ) := by
    let P1 := P_chains.filter (fun β => β.card = 1)
    let P2 := P_chains.filter (fun β => β.card = 2)
    let P3 := P_chains.filter (fun β => β.card = 3)
    have hPart : P_chains = (P1 ∪ P2) ∪ P3 := by
      ext β
      simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hβ
        rcases (hChain_iff β).mp hβ with ⟨hβ_ne, f, hf, hβf⟩
        have h1 : 1 ≤ β.card := Finset.card_pos.mpr hβ_ne
        have h3 : β.card ≤ 3 := le_trans (Finset.card_le_card hβf) (hDc_card3 f hf).le
        have hc : β.card = 1 ∨ β.card = 2 ∨ β.card = 3 := by omega
        rcases hc with h | h | h
        · exact Or.inl (Or.inl ⟨hβ, h⟩)
        · exact Or.inl (Or.inr ⟨hβ, h⟩)
        · exact Or.inr ⟨hβ, h⟩
      · rintro ((⟨hβ, _⟩ | ⟨hβ, _⟩) | ⟨hβ, _⟩) <;> exact hβ
    have hDisj12 : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro β h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hDisj12_3 : Disjoint (P1 ∪ P2) P3 := by
      rw [Finset.disjoint_left]; intro β h12 h3
      have c3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_filter.mp h1).2; omega
      · have c2 := (Finset.mem_filter.mp h2).2; omega
    have hP1_eq : P1 = (surf2Verts M tris_dc).image (fun v => ({v} : Finset (Fin M))) := by
      ext β
      simp only [P1, surf2Verts, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hβ, hc1⟩
        rcases Finset.card_eq_one.mp hc1 with ⟨v, rfl⟩
        rcases (hChain_iff {v}).mp hβ with ⟨_, f, hf, hvf⟩
        exact ⟨v, ⟨f, hf, Finset.singleton_subset_iff.mp hvf⟩, rfl⟩
      · rintro ⟨v, ⟨f, hf, hvf⟩, rfl⟩
        exact ⟨(hChain_iff {v}).mpr ⟨Finset.singleton_nonempty v, f, hf,
          Finset.singleton_subset_iff.mpr hvf⟩, Finset.card_singleton v⟩
    have hP2_eq : P2 = surf2Edges M tris_dc := by
      ext β
      simp only [P2, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hβ, hc2⟩
        rcases (hChain_iff β).mp hβ with ⟨_, f, hf, hβf⟩
        exact ⟨hc2, f, hf, hβf⟩
      · rintro ⟨hc2, f, hf, hβf⟩
        have hpos : 0 < β.card := by omega
        exact ⟨(hChain_iff β).mpr ⟨Finset.card_pos.mp hpos, f, hf, hβf⟩, hc2⟩
    have hP3_eq : P3 = tris_dc.toFinset := by
      ext β
      simp only [P3, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hβ, hc3⟩
        rcases (hChain_iff β).mp hβ with ⟨_, f, hf, hβf⟩
        have hEq : β = f := Finset.eq_of_subset_of_card_le hβf (by rw [hDc_card3 f hf, hc3])
        rwa [hEq]
      · intro hf
        have hc3 : β.card = 3 := hDc_card3 β hf
        have hpos : 0 < β.card := by omega
        exact ⟨(hChain_iff β).mpr ⟨Finset.card_pos.mp hpos, β, hf, Finset.Subset.rfl⟩, hc3⟩
    have hSum1 : ∑ β ∈ P1, (-1 : ℤ) ^ (β.card - 1) = ((surf2Verts M tris_dc).card : ℤ) := by
      have h1 : ∑ β ∈ P1, (-1 : ℤ) ^ (β.card - 1) = ∑ _β ∈ P1, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [(Finset.mem_filter.mp hβ).2]; rfl
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hP1_eq,
        Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h)]
    have hSum2 : ∑ β ∈ P2, (-1 : ℤ) ^ (β.card - 1) = -((surf2Edges M tris_dc).card : ℤ) := by
      have h2 : ∑ β ∈ P2, (-1 : ℤ) ^ (β.card - 1) = ∑ _β ∈ P2, (-1 : ℤ) := by
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [(Finset.mem_filter.mp hβ).2]; rfl
      rw [h2, Finset.sum_const, nsmul_eq_mul, mul_neg_one, hP2_eq]
    have hSum3 : ∑ β ∈ P3, (-1 : ℤ) ^ (β.card - 1) = (tris_dc.length : ℤ) := by
      have h3 : ∑ β ∈ P3, (-1 : ℤ) ^ (β.card - 1) = ∑ _β ∈ P3, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [(Finset.mem_filter.mp hβ).2]; rfl
      rw [h3, Finset.sum_const, nsmul_eq_mul, mul_one, hP3_eq, List.toFinset_card_of_nodup hDc_nodup]
    conv_lhs => rw [hPart]
    rw [Finset.sum_union hDisj12_3, Finset.sum_union hDisj12, hSum1, hSum2, hSum3]
    ring

  
  have hVerts_dc_eq : surf2Verts M tris_dc = S_act.image ι := by
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨f, hf, hvf⟩
      rcases (hMem_tris_dc f).mp hf with ⟨T, a, b, hVT, rfl⟩
      rcases hValid_in_S_act hVT with ⟨h1, h2, h3, _⟩
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl
      · exact ⟨{a}, h1, rfl⟩
      · exact ⟨{a, b}, h2, rfl⟩
      · exact ⟨T, h3, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      have hSingleton_raw : ({S} : Finset (Finset (Fin N))) ∈ rawChains := by
        simp only [rawChains, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
        refine ⟨⟨Finset.singleton_ne_empty S, Finset.singleton_subset_iff.mpr hS⟩, ?_⟩
        intro x hx y hy
        rw [Finset.mem_singleton] at hx hy; subst hx; subst hy
        exact Or.inl Finset.Subset.rfl
      have hP : ({ι S} : Finset (Fin M)) ∈ P_chains := by
        refine Finset.mem_image.mpr ⟨{S}, hSingleton_raw, ?_⟩
        simp
      rcases (hChain_iff {ι S}).mp hP with ⟨_, f, hf, hsub⟩
      exact ⟨f, hf, Finset.singleton_subset_iff.mp hsub⟩

  let P2_pairs : Finset (Finset (Fin N) × Finset (Fin N)) :=
    (S_act ×ˢ S_act).filter (fun p => p.1 ⊂ p.2)

  have hEdges_dc_eq : surf2Edges M tris_dc =
      P2_pairs.image (fun p => ({ι p.1, ι p.2} : Finset (Fin M))) := by
    ext e'
    simp only [surf2Edges, P2_pairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨he'_card, f, hf, he'_sub⟩
      rcases (hMem_tris_dc f).mp hf with ⟨T, a, b, hVT, rfl⟩
      rcases hValid_in_S_act hVT with ⟨h1, h2, h3, h2c⟩
      have hTc : T.card = 3 := hD_card3 T hVT.1
      have hsub12 : ({a} : Finset (Fin N)) ⊂ {a, b} := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by simp, fun h => ?_⟩
        have hc := congrArg Finset.card h; simp [h2c] at hc
      have hsub23 : ({a, b} : Finset (Fin N)) ⊂ T := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, fun h => ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hVT.2.1
          · exact hVT.2.2.2.1
        · have hc := congrArg Finset.card h; omega
      have hsub13 : ({a} : Finset (Fin N)) ⊂ T := lt_trans hsub12 hsub23
      have hfc3 : (mkTri T a b).card = 3 := hMkTri_card3 hVT
      have hDiff1 : ((mkTri T a b) \ e').card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card he'_sub
        omega
      rcases Finset.card_eq_one.mp hDiff1 with ⟨w, hw_eq⟩
      have hw_mem : w ∈ (mkTri T a b) \ e' := by rw [hw_eq]; simp
      have hw_in_f : w ∈ mkTri T a b := (Finset.mem_sdiff.mp hw_mem).1
      have he'_er : e' = (mkTri T a b).erase w := by
        ext x
        simp only [Finset.mem_erase]
        constructor
        · intro hx
          refine ⟨fun hxw => ?_, he'_sub hx⟩
          subst hxw
          exact (Finset.mem_sdiff.mp hw_mem).2 hx
        · rintro ⟨hxw, hxf⟩
          by_contra hnx
          have hxd : x ∈ (mkTri T a b) \ e' := Finset.mem_sdiff.mpr ⟨hxf, hnx⟩
          rw [hw_eq, Finset.mem_singleton] at hxd
          exact hxw hxd
      have hne12 : ι {a} ≠ ι {a, b} := fun h => by
        have hc := congrArg Finset.card (hInj h1 h2 h); simp [h2c] at hc
      have hne13 : ι {a} ≠ ι T := fun h => by
        have hc := congrArg Finset.card (hInj h1 h3 h); simp [hTc] at hc
      have hne23 : ι {a, b} ≠ ι T := fun h => by
        have hc := congrArg Finset.card (hInj h2 h3 h); omega
      have hErase3 : ∀ {x y z : Fin M}, x ≠ y → x ≠ z → y ≠ z →
          (({x, y, z} : Finset (Fin M)).erase x = {y, z}) ∧
          (({x, y, z} : Finset (Fin M)).erase y = {x, z}) ∧
          (({x, y, z} : Finset (Fin M)).erase z = {x, y}) := by
        intro x y z hxy hxz hyz
        refine ⟨?_, ?_, ?_⟩
        · ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Ne.symm hxy, Or.inr (Or.inl rfl)⟩
            · exact ⟨Ne.symm hxz, Or.inr (Or.inr rfl)⟩
        · ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hxy, Or.inl rfl⟩
            · exact ⟨Ne.symm hyz, Or.inr (Or.inr rfl)⟩
        · ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hne
          · rintro (rfl | rfl)
            · exact ⟨hxz, Or.inl rfl⟩
            · exact ⟨hyz, Or.inr (Or.inl rfl)⟩
      obtain ⟨hEr1, hEr2, hEr3⟩ := hErase3 hne12 hne13 hne23
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at hw_in_f
      rcases hw_in_f with rfl | rfl | rfl
      · exact ⟨({a, b}, T), ⟨⟨h2, h3⟩, hsub23⟩, (he'_er.trans hEr1).symm⟩
      · exact ⟨({a}, T), ⟨⟨h1, h3⟩, hsub13⟩, (he'_er.trans hEr2).symm⟩
      · exact ⟨({a}, {a, b}), ⟨⟨h1, h2⟩, hsub12⟩, (he'_er.trans hEr3).symm⟩
    · rintro ⟨⟨A, B⟩, ⟨⟨hA, hB⟩, hAB⟩, rfl⟩
      have hneAB : ι A ≠ ι B := fun hEq => hAB.ne (hInj hA hB hEq)
      have hc2 : ({ι A, ι B} : Finset (Fin M)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hneAB]), Finset.card_singleton]
      have hRaw : ({A, B} : Finset (Finset (Fin N))) ∈ rawChains := by
        simp only [rawChains, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
        refine ⟨⟨by simp, ?_⟩, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro x hx y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inl hAB.subset
          · exact Or.inr hAB.subset
          · exact Or.inl Finset.Subset.rfl
      have hP : ({ι A, ι B} : Finset (Fin M)) ∈ P_chains := by
        refine Finset.mem_image.mpr ⟨{A, B}, hRaw, ?_⟩
        ext u; simp
      rcases (hChain_iff {ι A, ι B}).mp hP with ⟨_, f, hf, hsub⟩
      exact ⟨hc2, f, hf, hsub⟩

  have hP2_inj : Set.InjOn (fun p : Finset (Fin N) × Finset (Fin N) =>
      ({ι p.1, ι p.2} : Finset (Fin M))) (↑P2_pairs) := by
    rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ hEq
    simp only [P2_pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hA₁, hB₁⟩, hlt₁⟩
    rcases hp₂ with ⟨⟨hA₂, hB₂⟩, hlt₂⟩
    have hc1 : A₁.card < B₁.card := Finset.card_lt_card hlt₁
    have hc2 : A₂.card < B₂.card := Finset.card_lt_card hlt₂
    dsimp only at hEq
    have hmemA₁ : ι A₁ ∈ ({ι A₂, ι B₂} : Finset (Fin M)) := by rw [← hEq]; simp
    have hmemB₁ : ι B₁ ∈ ({ι A₂, ι B₂} : Finset (Fin M)) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmemA₁ hmemB₁
    have hA_eq : A₁ = A₂ := by
      rcases hmemA₁ with hA | hA
      · exact hInj hA₁ hA₂ hA
      · have hAB : A₁ = B₂ := hInj hA₁ hB₂ hA
        rcases hmemB₁ with hB | hB
        · have hBA : B₁ = A₂ := hInj hB₁ hA₂ hB
          rw [hAB, hBA] at hc1; omega
        · have hBB : B₁ = B₂ := hInj hB₁ hB₂ hB
          rw [hAB, hBB] at hc1; omega
    subst hA_eq
    have hB_eq : B₁ = B₂ := by
      rcases hmemB₁ with hB | hB
      · have hBA : B₁ = A₁ := hInj hB₁ hA₂ hB
        rw [hBA] at hc1; omega
      · exact hInj hB₁ hB₂ hB
    subst hB_eq
    rfl

  
  have hPair_in_mkTri : ∀ {A B T a b},
      A ∈ S_act → B ∈ S_act → ValidTriple T a b →
      (({ι A, ι B} : Finset (Fin M)) ⊆ mkTri T a b ↔
        (A = {a} ∨ A = {a, b} ∨ A = T) ∧ (B = {a} ∨ B = {a, b} ∨ B = T)) := by
    intro A B T a b hA hB hVT
    rcases hValid_in_S_act hVT with ⟨h1, h2, h3, _⟩
    constructor
    · intro hsub
      have hmA : ι A ∈ mkTri T a b := hsub (by simp)
      have hmB : ι B ∈ mkTri T a b := hsub (by simp)
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at hmA hmB
      refine ⟨?_, ?_⟩
      · rcases hmA with h | h | h
        · exact Or.inl (hInj hA h1 h)
        · exact Or.inr (Or.inl (hInj hA h2 h))
        · exact Or.inr (Or.inr (hInj hA h3 h))
      · rcases hmB with h | h | h
        · exact Or.inl (hInj hB h1 h)
        · exact Or.inr (Or.inl (hInj hB h2 h))
        · exact Or.inr (Or.inr (hInj hB h3 h))
    · rintro ⟨hAm, hBm⟩ x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      dsimp only [mkTri]
      rcases hx with rfl | rfl
      · rcases hAm with rfl | rfl | rfl <;> simp
      · rcases hBm with rfl | rfl | rfl <;> simp

  have hEdgeDeg_12 : ∀ (a₀ : Fin N) (e₀ : Finset (Fin N)),
      ({a₀} : Finset (Fin N)) ∈ S_act → e₀ ∈ S_act → e₀.card = 2 → a₀ ∈ e₀ →
      (tris_dc.filter (fun f => decide (({ι {a₀}, ι e₀} : Finset (Fin M)) ⊆ f))).length =
        (D.filter (fun T => decide (e₀ ⊆ T))).length := by
    intro a₀ e₀ ha₀ he₀ he₀_card ha₀_in
    rw [hFilter_len_eq_card tris_dc _ hDc_nodup, hFilter_len_eq_card D _ hD_nodup]
    have ha₀V : a₀ ∉ V_γ := fun h => ((hMem_S_act {a₀}).mp ha₀).2.2 (Finset.singleton_subset_iff.mpr h)
    have hEr1 : (e₀.erase a₀).card = 1 := by rw [Finset.card_erase_of_mem ha₀_in, he₀_card]
    rcases Finset.card_eq_one.mp hEr1 with ⟨b₀, hb₀_eq⟩
    have hb₀_er : b₀ ∈ e₀.erase a₀ := by rw [hb₀_eq]; simp
    have hb₀_ne : b₀ ≠ a₀ := (Finset.mem_erase.mp hb₀_er).1
    have he₀_eq : e₀ = {a₀, b₀} := by
      calc e₀ = insert a₀ (e₀.erase a₀) := (Finset.insert_erase ha₀_in).symm
        _ = {a₀, b₀} := by rw [hb₀_eq]
    have hImg : tris_dc.toFinset.filter (fun f => ({ι {a₀}, ι e₀} : Finset (Fin M)) ⊆ f) =
        (D.toFinset.filter (fun T => e₀ ⊆ T)).image (fun T => mkTri T a₀ b₀) := by
      ext f
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨hf, hsub⟩
        rcases (hMem_tris_dc f).mp hf with ⟨T, a, b, hVT, rfl⟩
        rcases (hValid_in_S_act hVT) with ⟨_, _, _, h2c⟩
        have hTc : T.card = 3 := hD_card3 T hVT.1
        rcases (hPair_in_mkTri ha₀ he₀ hVT).mp hsub with ⟨hA, hB⟩
        have ha_eq : a₀ = a := by
          rcases hA with h | h | h
          · exact Finset.singleton_inj.mp h
          · exfalso; have hc := congrArg Finset.card h; simp [h2c] at hc
          · exfalso; have hc := congrArg Finset.card h; simp [hTc] at hc
        subst ha_eq
        have he_eq : e₀ = {a₀, b} := by
          rcases hB with h | h | h
          · exfalso; have hc := congrArg Finset.card h; simp [he₀_card] at hc
          · exact h
          · exfalso; have hc := congrArg Finset.card h; omega
        have hb_eq : b = b₀ := hPair_inj a₀ b b₀ (he_eq.symm.trans he₀_eq)
        subst hb_eq
        refine ⟨T, ⟨hVT.1, ?_⟩, rfl⟩
        rw [he₀_eq]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hVT.2.1
        · exact hVT.2.2.2.1
      · rintro ⟨T, ⟨hT, heT⟩, rfl⟩
        have hb₀T : b₀ ∈ T := heT (by rw [he₀_eq]; simp)
        have ha₀T : a₀ ∈ T := heT ha₀_in
        have hVT : ValidTriple T a₀ b₀ := ⟨hT, ha₀T, ha₀V, hb₀T, hb₀_ne⟩
        refine ⟨(hMem_tris_dc _).mpr ⟨T, a₀, b₀, hVT, rfl⟩, ?_⟩
        rw [hPair_in_mkTri ha₀ he₀ hVT]
        exact ⟨Or.inl rfl, Or.inr (Or.inl he₀_eq)⟩
    rw [hImg, Finset.card_image_of_injOn]
    intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hT₁ hT₂
    have hV₁ : ValidTriple T₁ a₀ b₀ :=
      ⟨hT₁.1, hT₁.2 ha₀_in, ha₀V, hT₁.2 (by rw [he₀_eq]; simp), hb₀_ne⟩
    have hV₂ : ValidTriple T₂ a₀ b₀ :=
      ⟨hT₂.1, hT₂.2 ha₀_in, ha₀V, hT₂.2 (by rw [he₀_eq]; simp), hb₀_ne⟩
    exact (hParam_rec hV₁ hV₂ hEq).1

  have hEdgeDeg_13 : ∀ (a₀ : Fin N) (T₀ : Finset (Fin N)),
      ({a₀} : Finset (Fin N)) ∈ S_act → T₀ ∈ D → a₀ ∈ T₀ →
      (tris_dc.filter (fun f => decide (({ι {a₀}, ι T₀} : Finset (Fin M)) ⊆ f))).length = 2 := by
    intro a₀ T₀ ha₀ hT₀ ha₀_in
    rw [hFilter_len_eq_card tris_dc _ hDc_nodup]
    have ha₀V : a₀ ∉ V_γ := fun h => ((hMem_S_act {a₀}).mp ha₀).2.2 (Finset.singleton_subset_iff.mpr h)
    have hT₀c : T₀.card = 3 := hD_card3 T₀ hT₀
    have hT₀_act : T₀ ∈ S_act := by
      rw [hMem_S_act]
      exact ⟨Finset.card_pos.mp (by omega), ⟨T₀, hT₀, Finset.Subset.rfl⟩, hNoTri T₀ hT₀⟩
    have hImg : tris_dc.toFinset.filter (fun f => ({ι {a₀}, ι T₀} : Finset (Fin M)) ⊆ f) =
        (T₀.erase a₀).image (fun b => mkTri T₀ a₀ b) := by
      ext f
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hf, hsub⟩
        rcases (hMem_tris_dc f).mp hf with ⟨T, a, b, hVT, rfl⟩
        rcases hValid_in_S_act hVT with ⟨_, _, _, h2c⟩
        have hTc : T.card = 3 := hD_card3 T hVT.1
        rcases (hPair_in_mkTri ha₀ hT₀_act hVT).mp hsub with ⟨hA, hB⟩
        have ha_eq : a₀ = a := by
          rcases hA with h | h | h
          · exact Finset.singleton_inj.mp h
          · exfalso; have hc := congrArg Finset.card h; simp [h2c] at hc
          · exfalso; have hc := congrArg Finset.card h; simp [hTc] at hc
        have hT_eq : T₀ = T := by
          rcases hB with h | h | h
          · exfalso; have hc := congrArg Finset.card h; simp [hT₀c] at hc
          · exfalso; have hc := congrArg Finset.card h; omega
          · exact h
        subst ha_eq; subst hT_eq
        exact ⟨b, ⟨hVT.2.2.2.2, hVT.2.2.2.1⟩, rfl⟩
      · rintro ⟨b, ⟨hba, hbT⟩, rfl⟩
        have hVT : ValidTriple T₀ a₀ b := ⟨hT₀, ha₀_in, ha₀V, hbT, hba⟩
        refine ⟨(hMem_tris_dc _).mpr ⟨T₀, a₀, b, hVT, rfl⟩, ?_⟩
        rw [hPair_in_mkTri ha₀ hT₀_act hVT]
        exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
    rw [hImg, Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem ha₀_in, hT₀c]
    · intro b₁ hb₁ b₂ hb₂ hEq
      simp only [Finset.mem_coe, Finset.mem_erase] at hb₁ hb₂
      exact (hParam_rec ⟨hT₀, ha₀_in, ha₀V, hb₁.2, hb₁.1⟩ ⟨hT₀, ha₀_in, ha₀V, hb₂.2, hb₂.1⟩ hEq).2.2

  have hEdgeDeg_23 : ∀ (e₀ T₀ : Finset (Fin N)),
      e₀ ∈ S_act → e₀.card = 2 → T₀ ∈ D → e₀ ⊆ T₀ →
      (tris_dc.filter (fun f => decide (({ι e₀, ι T₀} : Finset (Fin M)) ⊆ f))).length =
        (e₀ \ V_γ).card := by
    intro e₀ T₀ he₀ he₀_card hT₀ he₀T
    rw [hFilter_len_eq_card tris_dc _ hDc_nodup]
    have hT₀c : T₀.card = 3 := hD_card3 T₀ hT₀
    have hT₀_act : T₀ ∈ S_act := by
      rw [hMem_S_act]
      exact ⟨Finset.card_pos.mp (by omega), ⟨T₀, hT₀, Finset.Subset.rfl⟩, hNoTri T₀ hT₀⟩
    have hBi : tris_dc.toFinset.filter (fun f => ({ι e₀, ι T₀} : Finset (Fin M)) ⊆ f) =
        (e₀ \ V_γ).biUnion (fun a => (e₀.erase a).image (fun b => mkTri T₀ a b)) := by
      ext f
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hf, hsub⟩
        rcases (hMem_tris_dc f).mp hf with ⟨T, a, b, hVT, rfl⟩
        rcases hValid_in_S_act hVT with ⟨_, _, _, h2c⟩
        have hTc : T.card = 3 := hD_card3 T hVT.1
        rcases (hPair_in_mkTri he₀ hT₀_act hVT).mp hsub with ⟨hA, hB⟩
        have he_eq : e₀ = {a, b} := by
          rcases hA with h | h | h
          · exfalso; have hc := congrArg Finset.card h; simp [he₀_card] at hc
          · exact h
          · exfalso; have hc := congrArg Finset.card h; omega
        have hT_eq : T₀ = T := by
          rcases hB with h | h | h
          · exfalso; have hc := congrArg Finset.card h; simp [hT₀c] at hc
          · exfalso; have hc := congrArg Finset.card h; omega
          · exact h
        subst hT_eq
        refine ⟨a, ⟨by rw [he_eq]; simp, hVT.2.2.1⟩, b, ⟨hVT.2.2.2.2, by rw [he_eq]; simp⟩, rfl⟩
      · rintro ⟨a, ⟨hae, haV⟩, b, ⟨hba, hbe⟩, rfl⟩
        have hVT : ValidTriple T₀ a b := ⟨hT₀, he₀T hae, haV, he₀T hbe, hba⟩
        have hab_sub : ({a, b} : Finset (Fin N)) ⊆ e₀ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hab_eq : ({a, b} : Finset (Fin N)) = e₀ :=
          Finset.eq_of_subset_of_card_le hab_sub (by rw [(hValid_in_S_act hVT).2.2.2, he₀_card])
        refine ⟨(hMem_tris_dc _).mpr ⟨T₀, a, b, hVT, rfl⟩, ?_⟩
        rw [hPair_in_mkTri he₀ hT₀_act hVT]
        exact ⟨Or.inr (Or.inl hab_eq.symm), Or.inr (Or.inr rfl)⟩
    rw [hBi, Finset.card_biUnion]
    · have hSum1 : ∑ a ∈ e₀ \ V_γ, ((e₀.erase a).image (fun b => mkTri T₀ a b)).card =
          ∑ _a ∈ e₀ \ V_γ, 1 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_sdiff] at ha
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_erase_of_mem ha.1, he₀_card]
        · intro b₁ hb₁ b₂ hb₂ hEq
          simp only [Finset.mem_coe, Finset.mem_erase] at hb₁ hb₂
          exact (hParam_rec ⟨hT₀, he₀T ha.1, ha.2, he₀T hb₁.2, hb₁.1⟩
            ⟨hT₀, he₀T ha.1, ha.2, he₀T hb₂.2, hb₂.1⟩ hEq).2.2
      rw [hSum1, Finset.sum_const, smul_eq_mul, mul_one]
    · intro a₁ ha₁ a₂ ha₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      simp only [Finset.mem_coe, Finset.mem_sdiff] at ha₁ ha₂
      simp only [Finset.mem_image, Finset.mem_erase] at hf₁ hf₂
      rcases hf₁ with ⟨b₁, hb₁, rfl⟩
      rcases hf₂ with ⟨b₂, hb₂, hEq⟩
      exact hne (hParam_rec ⟨hT₀, he₀T ha₂.1, ha₂.2, he₀T hb₂.2, hb₂.1⟩
        ⟨hT₀, he₀T ha₁.1, ha₁.2, he₀T hb₁.2, hb₁.1⟩ hEq).2.1.symm

  
  have hP2_cases : ∀ {A B : Finset (Fin N)}, (A, B) ∈ P2_pairs →
      (A.card = 1 ∧ B.card = 2 ∧ B ∈ surf2Edges N D ∧ ∃ a₀ : Fin N, A = {a₀} ∧ a₀ ∈ B \ V_γ) ∨
      (A.card = 1 ∧ B.card = 3 ∧ B ∈ D ∧ ∃ a₀ : Fin N, A = {a₀} ∧ a₀ ∈ B \ V_γ) ∨
      (A.card = 2 ∧ B.card = 3 ∧ A ∈ surf2Edges N D ∧ B ∈ D ∧ A ⊆ B) := by
    intro A B hp
    simp only [P2_pairs, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hA, hB⟩, hAB⟩
    have hcA := hS_act_card A hA
    have hcB := hS_act_card B hB
    have hlt : A.card < B.card := Finset.card_lt_card hAB
    have hCases : (A.card = 1 ∧ B.card = 2) ∨ (A.card = 1 ∧ B.card = 3) ∨ (A.card = 2 ∧ B.card = 3) := by
      omega
    rcases hCases with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · left
      rcases Finset.card_eq_one.mp h1 with ⟨a₀, rfl⟩
      have ha₀B : a₀ ∈ B := Finset.singleton_subset_iff.mp hAB.subset
      have ha₀V : a₀ ∉ V_γ := fun h => ((hMem_S_act {a₀}).mp hA).2.2 (Finset.singleton_subset_iff.mpr h)
      rcases (hMem_S_act B).mp hB with ⟨_, ⟨T, hT, hBT⟩, _⟩
      exact ⟨h1, h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, T, hT, hBT⟩,
        a₀, rfl, Finset.mem_sdiff.mpr ⟨ha₀B, ha₀V⟩⟩
    · right; left
      rcases Finset.card_eq_one.mp h1 with ⟨a₀, rfl⟩
      have ha₀B : a₀ ∈ B := Finset.singleton_subset_iff.mp hAB.subset
      have ha₀V : a₀ ∉ V_γ := fun h => ((hMem_S_act {a₀}).mp hA).2.2 (Finset.singleton_subset_iff.mpr h)
      rcases (hMem_S_act B).mp hB with ⟨_, ⟨T, hT, hBT⟩, _⟩
      have hBT_eq : B = T := Finset.eq_of_subset_of_card_le hBT (by rw [hD_card3 T hT, h3])
      subst hBT_eq
      exact ⟨h1, h3, hT, a₀, rfl, Finset.mem_sdiff.mpr ⟨ha₀B, ha₀V⟩⟩
    · right; right
      rcases (hMem_S_act A).mp hA with ⟨_, ⟨TA, hTA, hATA⟩, _⟩
      rcases (hMem_S_act B).mp hB with ⟨_, ⟨TB, hTB, hBTB⟩, _⟩
      have hBT_eq : B = TB := Finset.eq_of_subset_of_card_le hBTB (by rw [hD_card3 TB hTB, h3])
      subst hBT_eq
      exact ⟨h2, h3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, TA, hTA, hATA⟩, hTB, hAB.subset⟩

  have hDc_edgeDeg : ∀ e' ∈ surf2Edges M tris_dc,
      (tris_dc.filter (fun f => decide (e' ⊆ f))).length = 1 ∨
      (tris_dc.filter (fun f => decide (e' ⊆ f))).length = 2 := by
    intro e' he'
    rw [hEdges_dc_eq] at he'
    rcases Finset.mem_image.mp he' with ⟨⟨A, B⟩, hp, rfl⟩
    have hA : A ∈ S_act := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hB : B ∈ S_act := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rcases hP2_cases hp with ⟨_, h2, hBe, a₀, rfl, ha₀⟩ | ⟨_, _, hBD, a₀, rfl, ha₀⟩ | ⟨h2, _, _, hBD, hAB⟩
    · rw [hEdgeDeg_12 a₀ B hA hB h2 (Finset.mem_sdiff.mp ha₀).1]
      exact hD_edgeDeg B hBe
    · right
      exact hEdgeDeg_13 a₀ B hA hBD (Finset.mem_sdiff.mp ha₀).1
    · rw [hEdgeDeg_23 A B hA h2 hBD hAB]
      have hns : ¬ (A ⊆ V_γ) := ((hMem_S_act A).mp hA).2.2
      have hpos : 0 < (A \ V_γ).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hns)
      have hle : (A \ V_γ).card ≤ 2 := le_trans (Finset.card_le_card Finset.sdiff_subset) h2.le
      omega

  
  have hBdry_pair_iff : ∀ {A B : Finset (Fin N)}, (A, B) ∈ P2_pairs →
      (({ι A, ι B} : Finset (Fin M)) ∈ surf2BdryEdges M tris_dc ↔
        (A.card = 1 ∧ B ∈ surf2BdryEdges N D) ∨
        (A.card = 2 ∧ B.card = 3 ∧ (A \ V_γ).card = 1)) := by
    intro A B hp
    have hEdge : ({ι A, ι B} : Finset (Fin M)) ∈ surf2Edges M tris_dc := by
      rw [hEdges_dc_eq]; exact Finset.mem_image.mpr ⟨(A, B), hp, rfl⟩
    have hA : A ∈ S_act := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hB : B ∈ S_act := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    simp only [surf2BdryEdges, Finset.mem_filter, hEdge, true_and]
    rcases hP2_cases hp with ⟨h1, h2, hBe, a₀, rfl, ha₀⟩ | ⟨h1, h3, hBD, a₀, rfl, ha₀⟩ | ⟨h2, h3, _, hBD, hAB⟩
    · rw [hEdgeDeg_12 a₀ B hA hB h2 (Finset.mem_sdiff.mp ha₀).1]
      simp [h1, h2, hBe]
    · rw [hEdgeDeg_13 a₀ B hA hBD (Finset.mem_sdiff.mp ha₀).1]
      have hnb : B ∉ surf2Edges N D := by
        intro hBe
        have hc := (Finset.mem_filter.mp hBe).2.1
        omega
      simp [h1, h3, hnb]
    · rw [hEdgeDeg_23 A B hA h2 hBD hAB]
      simp [h2, h3]

  have hDc_bdryNe : (surf2BdryEdges M tris_dc).Nonempty := by
    rcases hD_bdryNe with ⟨e₀, he₀_bdry⟩
    have he₀_edge : e₀ ∈ surf2Edges N D := (Finset.mem_filter.mp he₀_bdry).1
    rcases (Finset.mem_filter.mp he₀_edge).2 with ⟨he₀_card, T₀, hT₀, he₀T₀⟩
    by_cases hSub_e₀ : e₀ ⊆ V_γ
    · have hDiff1 : (T₀ \ e₀).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card he₀T₀
        have hTc := hD_card3 T₀ hT₀
        omega
      rcases Finset.card_eq_one.mp hDiff1 with ⟨a, ha_eq⟩
      have ha_diff : a ∈ T₀ \ e₀ := by rw [ha_eq]; simp
      have haT₀ : a ∈ T₀ := (Finset.mem_sdiff.mp ha_diff).1
      have ha_ne₀ : a ∉ e₀ := (Finset.mem_sdiff.mp ha_diff).2
      have haV : a ∉ V_γ := by
        intro haV
        apply hNoTri T₀ hT₀
        intro x hx
        by_cases hxe : x ∈ e₀
        · exact hSub_e₀ hxe
        · have hxd : x ∈ T₀ \ e₀ := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
          rw [ha_eq, Finset.mem_singleton] at hxd
          rwa [hxd]
      have he₀_pos : 0 < e₀.card := by omega
      rcases Finset.card_pos.mp he₀_pos with ⟨u, hu_e₀⟩
      have huV : u ∈ V_γ := hSub_e₀ hu_e₀
      have hau : a ≠ u := fun h => ha_ne₀ (h ▸ hu_e₀)
      let e₁ : Finset (Fin N) := {a, u}
      have he₁_card : e₁.card = 2 := by
        dsimp only [e₁]; rw [Finset.card_insert_of_notMem (by simp [hau]), Finset.card_singleton]
      have he₁_sub : e₁ ⊆ T₀ := by
        intro x hx
        simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haT₀
        · exact he₀T₀ hu_e₀
      have he₁_sdiff : e₁ \ V_γ = {a} := by
        ext x
        simp only [e₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hxV⟩
          · rfl
          · exact absurd huV hxV
        · rintro rfl; exact ⟨Or.inl rfl, haV⟩
      have he₁_act : e₁ ∈ S_act := by
        rw [hMem_S_act]
        refine ⟨⟨a, by simp [e₁]⟩, ⟨T₀, hT₀, he₁_sub⟩, ?_⟩
        intro hsub; exact haV (hsub (by simp [e₁]))
      have hT₀c : T₀.card = 3 := hD_card3 T₀ hT₀
      have hT₀_act : T₀ ∈ S_act := by
        rw [hMem_S_act]
        exact ⟨Finset.card_pos.mp (by omega), ⟨T₀, hT₀, Finset.Subset.rfl⟩, hNoTri T₀ hT₀⟩
      have hp : (e₁, T₀) ∈ P2_pairs := by
        simp only [P2_pairs, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨he₁_act, hT₀_act⟩, Finset.ssubset_iff_subset_ne.mpr ⟨he₁_sub, fun h => ?_⟩⟩
        have hc := congrArg Finset.card h; omega
      refine ⟨{ι e₁, ι T₀}, (hBdry_pair_iff hp).mpr (Or.inr ⟨he₁_card, hT₀c, ?_⟩)⟩
      rw [he₁_sdiff, Finset.card_singleton]
    · rcases Finset.not_subset.mp hSub_e₀ with ⟨a, ha_e₀, haV⟩
      have ha_act : ({a} : Finset (Fin N)) ∈ S_act := by
        rw [hMem_S_act]
        refine ⟨Finset.singleton_nonempty a, ⟨T₀, hT₀, Finset.singleton_subset_iff.mpr (he₀T₀ ha_e₀)⟩, ?_⟩
        intro hsub; exact haV (hsub (Finset.mem_singleton_self a))
      have he₀_act : e₀ ∈ S_act := by
        rw [hMem_S_act]
        exact ⟨⟨a, ha_e₀⟩, ⟨T₀, hT₀, he₀T₀⟩, hSub_e₀⟩
      have hp : ({a}, e₀) ∈ P2_pairs := by
        simp only [P2_pairs, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨ha_act, he₀_act⟩, Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr ha_e₀, fun h => ?_⟩⟩
        have hc := congrArg Finset.card h; simp [he₀_card] at hc
      exact ⟨{ι {a}, ι e₀}, (hBdry_pair_iff hp).mpr (Or.inl ⟨Finset.card_singleton a, he₀_bdry⟩)⟩

  
  have hBdry_inc_0_or_2 : ∀ S ∈ S_act,
      ((surf2BdryEdges M tris_dc).filter (fun e' => ι S ∈ e')).card = 0 ∨
      ((surf2BdryEdges M tris_dc).filter (fun e' => ι S ∈ e')).card = 2 := by
    intro S hS
    let BP_S := P2_pairs.filter (fun p =>
      (p.1 = S ∨ p.2 = S) ∧
      ((p.1.card = 1 ∧ p.2 ∈ surf2BdryEdges N D) ∨
       (p.1.card = 2 ∧ p.2.card = 3 ∧ (p.1 \ V_γ).card = 1)))
    have hEq_BP : (surf2BdryEdges M tris_dc).filter (fun e' => ι S ∈ e') =
        BP_S.image (fun p => ({ι p.1, ι p.2} : Finset (Fin M))) := by
      ext e'
      simp only [BP_S, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨he'_bdry, hS_mem⟩
        have he'_edge : e' ∈ surf2Edges M tris_dc := (Finset.mem_filter.mp he'_bdry).1
        rw [hEdges_dc_eq] at he'_edge
        rcases Finset.mem_image.mp he'_edge with ⟨⟨A, B⟩, hp, rfl⟩
        have hA : A ∈ S_act := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hB : B ∈ S_act := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS_mem
        have hSor : A = S ∨ B = S := by
          rcases hS_mem with h | h
          · exact Or.inl (hInj hA hS h.symm)
          · exact Or.inr (hInj hB hS h.symm)
        exact ⟨(A, B), ⟨hp, hSor, (hBdry_pair_iff hp).mp he'_bdry⟩, rfl⟩
      · rintro ⟨⟨A, B⟩, ⟨hp, hSor, hCond⟩, rfl⟩
        refine ⟨(hBdry_pair_iff hp).mpr hCond, ?_⟩
        rcases hSor with rfl | rfl <;> simp
    have hCard_BP : ((surf2BdryEdges M tris_dc).filter (fun e' => ι S ∈ e')).card = BP_S.card := by
      rw [hEq_BP, Finset.card_image_of_injOn (hP2_inj.mono (Finset.filter_subset _ _))]
    rw [hCard_BP]
    have hcS := hS_act_card S hS
    have hScases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hScases with hS1 | hS2 | hS3
    · 
      rcases Finset.card_eq_one.mp hS1 with ⟨a, rfl⟩
      have haV : a ∉ V_γ := fun h => ((hMem_S_act {a}).mp hS).2.2 (Finset.singleton_subset_iff.mpr h)
      rcases (hMem_S_act {a}).mp hS with ⟨_, ⟨Ta, hTa, haTa⟩, _⟩
      have ha_vert : a ∈ surf2Verts N D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ta, hTa, Finset.singleton_subset_iff.mp haTa⟩
      have hBP1 : BP_S = ((surf2BdryEdges N D).filter (fun e => a ∈ e)).image (fun e => ({a}, e)) := by
        ext ⟨A, B⟩
        simp only [BP_S, P2_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨hA, _⟩, hAB⟩, hSor, hCond⟩
          have hlt := Finset.card_lt_card hAB
          rcases hSor with rfl | rfl
          · rcases hCond with ⟨_, hB_bdry⟩ | ⟨hc2, _, _⟩
            · exact ⟨B, ⟨hB_bdry, Finset.singleton_subset_iff.mp hAB.subset⟩, rfl⟩
            · simp at hc2
          · rw [Finset.card_singleton] at hlt
            have hcA := (hS_act_card A hA).1
            omega
        · rintro ⟨e, ⟨he_bdry, hae⟩, hEq⟩
          injection hEq with hEqA hEqB; subst hEqA; subst hEqB
          have he_edge : e ∈ surf2Edges N D := (Finset.mem_filter.mp he_bdry).1
          rcases (Finset.mem_filter.mp he_edge).2 with ⟨he_card, Te, hTe, heTe⟩
          have he_act : e ∈ S_act := by
            rw [hMem_S_act]
            exact ⟨⟨a, hae⟩, ⟨Te, hTe, heTe⟩, fun hsub => haV (hsub hae)⟩
          refine ⟨⟨⟨hS, he_act⟩, Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.singleton_subset_iff.mpr hae, fun h => ?_⟩⟩, Or.inl rfl,
            Or.inl ⟨Finset.card_singleton a, he_bdry⟩⟩
          have hc := congrArg Finset.card h; simp [he_card] at hc
      rw [hBP1, Finset.card_image_of_injective _ (fun e₁ e₂ h => by injection h)]
      by_cases hEx : ∃ e ∈ surf2BdryEdges N D, a ∈ e
      · right
        have hLk := (hD_links a ha_vert).2.1 hEx
        have hUniv := (hLink_props N D a).2.2
        omega
      · left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hae
        exact hEx ⟨e, he, hae⟩
    · 
      rcases (hMem_S_act S).mp hS with ⟨_, ⟨TS, hTS, hSTS⟩, hnsS⟩
      have hSe : S ∈ surf2Edges N D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS2, TS, hTS, hSTS⟩
      let BP_I := BP_S.filter (fun p => p.2 = S)
      let BP_II := BP_S.filter (fun p => p.1 = S)
      have hUnion2 : BP_S = BP_I ∪ BP_II := by
        ext p
        simp only [BP_I, BP_II, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          rcases (Finset.mem_filter.mp hp).2.1 with h1 | h2
          · exact Or.inr ⟨hp, h1⟩
          · exact Or.inl ⟨hp, h2⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hDisj2 : Disjoint BP_I BP_II := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h2 := (Finset.mem_filter.mp hp1).2
        have h1 := (Finset.mem_filter.mp hp2).2
        have hp_mem : p ∈ P2_pairs := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1
        have hlt := Finset.card_lt_card (Finset.mem_filter.mp hp_mem).2
        rw [h1, h2] at hlt; omega
      have hBP_I_eq : BP_I = if S ∈ surf2BdryEdges N D then
          (S \ V_γ).image (fun a => (({a} : Finset (Fin N)), S)) else ∅ := by
        split_ifs with hS_bdry
        · ext ⟨A, B⟩
          simp only [BP_I, BP_S, P2_pairs, Finset.mem_filter, Finset.mem_product,
            Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨⟨⟨hA, _⟩, hAB⟩, _, _⟩, hBS⟩
            subst B
            have hlt := Finset.card_lt_card hAB
            have hcA := (hS_act_card A hA).1
            have hA1 : A.card = 1 := by omega
            rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
            have haS : a ∈ S := Finset.singleton_subset_iff.mp hAB.subset
            have haV : a ∉ V_γ := fun h => ((hMem_S_act {a}).mp hA).2.2 (Finset.singleton_subset_iff.mpr h)
            exact ⟨a, ⟨haS, haV⟩, rfl⟩
          · rintro ⟨a, ⟨haS, haV⟩, hEq⟩
            injection hEq with hEqA hEqB; subst hEqA; subst hEqB
            have ha_act : ({a} : Finset (Fin N)) ∈ S_act := by
              rw [hMem_S_act]
              exact ⟨Finset.singleton_nonempty a, ⟨TS, hTS, Finset.singleton_subset_iff.mpr (hSTS haS)⟩,
                fun hsub => haV (hsub (Finset.mem_singleton_self a))⟩
            refine ⟨⟨⟨⟨ha_act, hS⟩, Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.singleton_subset_iff.mpr haS, fun h => ?_⟩⟩, Or.inr rfl,
              Or.inl ⟨Finset.card_singleton a, hS_bdry⟩⟩, rfl⟩
            have hc := congrArg Finset.card h; simp [hS2] at hc
        · rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨A, B⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hpB, rfl⟩
          rcases Finset.mem_filter.mp hpB with ⟨hpP, _, hCond⟩
          have hlt := Finset.card_lt_card (Finset.mem_filter.mp hpP).2
          rcases hCond with ⟨_, hB_bdry⟩ | ⟨_, hc3, _⟩
          · exact hS_bdry hB_bdry
          · omega
      have hBP_II_eq : BP_II = if (S \ V_γ).card = 1 then
          (D.toFinset.filter (fun T => S ⊆ T)).image (fun T => (S, T)) else ∅ := by
        split_ifs with hSc1
        · ext ⟨A, B⟩
          simp only [BP_II, BP_S, P2_pairs, Finset.mem_filter, Finset.mem_product,
            Finset.mem_image, List.mem_toFinset]
          constructor
          · rintro ⟨⟨⟨⟨_, hB⟩, hAB⟩, _, hCond⟩, rfl⟩
            have hlt := Finset.card_lt_card hAB
            have hcB := (hS_act_card B hB).2
            have hB3 : B.card = 3 := by omega
            rcases (hMem_S_act B).mp hB with ⟨_, ⟨TB, hTB, hBTB⟩, _⟩
            have hBT_eq : B = TB := Finset.eq_of_subset_of_card_le hBTB (by rw [hD_card3 TB hTB, hB3])
            subst hBT_eq
            exact ⟨B, ⟨hTB, hAB.subset⟩, rfl⟩
          · rintro ⟨T, ⟨hT, hST⟩, hEq⟩
            injection hEq with hEqA hEqB; subst hEqA; subst hEqB
            have hTc : T.card = 3 := hD_card3 T hT
            have hT_act : T ∈ S_act := by
              rw [hMem_S_act]
              exact ⟨Finset.card_pos.mp (by omega), ⟨T, hT, Finset.Subset.rfl⟩, hNoTri T hT⟩
            refine ⟨⟨⟨⟨hS, hT_act⟩, Finset.ssubset_iff_subset_ne.mpr ⟨hST, fun h => ?_⟩⟩,
              Or.inl rfl, Or.inr ⟨hS2, hTc, hSc1⟩⟩, rfl⟩
            have hc := congrArg Finset.card h; omega
        · rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨A, B⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hpB, rfl⟩
          rcases Finset.mem_filter.mp hpB with ⟨_, _, hCond⟩
          rcases hCond with ⟨hc1, _⟩ | ⟨_, _, h1⟩
          · omega
          · exact hSc1 h1
      rw [hUnion2, Finset.card_union_of_disjoint hDisj2, hBP_I_eq, hBP_II_eq]
      have hk_pos : 0 < (S \ V_γ).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnsS)
      have hk_le : (S \ V_γ).card ≤ 2 := le_trans (Finset.card_le_card Finset.sdiff_subset) hS2.le
      have hk_12 : (S \ V_γ).card = 1 ∨ (S \ V_γ).card = 2 := by omega
      have hd_eq : (D.toFinset.filter (fun T => S ⊆ T)).card =
          (D.filter (fun T => decide (S ⊆ T))).length :=
        (hFilter_len_eq_card D _ hD_nodup).symm
      have hd_12 : (D.toFinset.filter (fun T => S ⊆ T)).card = 1 ∨
          (D.toFinset.filter (fun T => S ⊆ T)).card = 2 := by
        rw [hd_eq]; exact hD_edgeDeg S hSe
      have hBdry_iff_d1 : S ∈ surf2BdryEdges N D ↔ (D.toFinset.filter (fun T => S ⊆ T)).card = 1 := by
        simp [surf2BdryEdges, hSe, hd_eq]
      have hcI : ((S \ V_γ).image (fun a => (({a} : Finset (Fin N)), S))).card = (S \ V_γ).card :=
        Finset.card_image_of_injective _ (fun a₁ a₂ h => by
          injection h with h1 _; exact Finset.singleton_inj.mp h1)
      have hcII : ((D.toFinset.filter (fun T => S ⊆ T)).image (fun T => (S, T))).card =
          (D.toFinset.filter (fun T => S ⊆ T)).card :=
        Finset.card_image_of_injective _ (fun T₁ T₂ h => by injection h)
      split_ifs with h1 h2 h2
      · rw [hcI, hcII, h2, hBdry_iff_d1.mp h1]; decide
      · rw [hcI]
        rcases hk_12 with hk1 | hk2
        · exact absurd hk1 h2
        · exact Or.inr hk2
      · rw [Finset.card_empty, zero_add, hcII]
        rcases hd_12 with hd1 | hd2
        · exact absurd (hBdry_iff_d1.mpr hd1) h1
        · exact Or.inr hd2
      · simp
    · 
      rcases (hMem_S_act S).mp hS with ⟨_, ⟨TS, hTS, hSTS⟩, hnsS⟩
      have hST_eq : S = TS := Finset.eq_of_subset_of_card_le hSTS (by rw [hD_card3 TS hTS, hS3])
      subst hST_eq
      let Cross := (S \ V_γ) ×ˢ (S ∩ V_γ)
      have hBP3 : BP_S = Cross.image (fun p => (({p.1, p.2} : Finset (Fin N)), S)) := by
        ext ⟨A, B⟩
        simp only [BP_S, Cross, P2_pairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨⟨⟨hA, _⟩, hAB⟩, hSor, hCond⟩
          have hlt := Finset.card_lt_card hAB
          have hcB := (hS_act_card B ‹B ∈ S_act›).2
          rcases hSor with rfl | rfl
          · omega
          · rcases hCond with ⟨_, hS_bdry⟩ | ⟨hA2, _, hAs1⟩
            · have hcS2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS_bdry).1).2.1
              omega
            · have hAi1 : (A ∩ V_γ).card = 1 := by
                have hadd := Finset.card_sdiff_add_card_inter A V_γ
                omega
              rcases Finset.card_eq_one.mp hAs1 with ⟨u, hu_eq⟩
              rcases Finset.card_eq_one.mp hAi1 with ⟨w, hw_eq⟩
              have hu_mem : u ∈ A \ V_γ := by rw [hu_eq]; simp
              have hw_mem : w ∈ A ∩ V_γ := by rw [hw_eq]; simp
              rw [Finset.mem_sdiff] at hu_mem
              rw [Finset.mem_inter] at hw_mem
              have huw_ne : u ≠ w := fun h => hu_mem.2 (h ▸ hw_mem.2)
              have hA_uw : ({u, w} : Finset (Fin N)) = A := by
                refine Finset.eq_of_subset_of_card_le ?_ ?_
                · intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hu_mem.1
                  · exact hw_mem.1
                · rw [hA2, Finset.card_insert_of_notMem (by simp [huw_ne]), Finset.card_singleton]
              exact ⟨(u, w), ⟨⟨hAB.subset hu_mem.1, hu_mem.2⟩, ⟨hAB.subset hw_mem.1, hw_mem.2⟩⟩,
                by rw [hA_uw]⟩
        · rintro ⟨⟨u, w⟩, ⟨⟨huS, huV⟩, ⟨hwS, hwV⟩⟩, hEq⟩
          injection hEq with hEqA hEqB; subst hEqA; subst hEqB
          have huw_ne : u ≠ w := fun h => huV (h ▸ hwV)
          have hA2 : ({u, w} : Finset (Fin N)).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [huw_ne]), Finset.card_singleton]
          have hA_sub : ({u, w} : Finset (Fin N)) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hA_sdiff : ({u, w} : Finset (Fin N)) \ V_γ = {u} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hxV⟩
              · rfl
              · exact absurd hwV hxV
            · rintro rfl; exact ⟨Or.inl rfl, huV⟩
          have hA_act : ({u, w} : Finset (Fin N)) ∈ S_act := by
            rw [hMem_S_act]
            exact ⟨⟨u, by simp⟩, ⟨S, hTS, hA_sub⟩, fun hsub => huV (hsub (by simp))⟩
          refine ⟨⟨⟨hA_act, hS⟩, Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun h => ?_⟩⟩,
            Or.inr rfl, Or.inr ⟨hA2, hS3, by rw [hA_sdiff, Finset.card_singleton]⟩⟩
          dsimp only at h
          have hc := congrArg Finset.card h; omega
      rw [hBP3, Finset.card_image_of_injOn]
      · rw [Finset.card_product]
        have hadd := Finset.card_sdiff_add_card_inter S V_γ
        have hu_pos : 0 < (S \ V_γ).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnsS)
        have hCases3 : ((S \ V_γ).card = 1 ∧ (S ∩ V_γ).card = 2) ∨
            ((S \ V_γ).card = 2 ∧ (S ∩ V_γ).card = 1) ∨
            ((S \ V_γ).card = 3 ∧ (S ∩ V_γ).card = 0) := by omega
        rcases hCases3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; rw [h1, h2]
        · right; rw [h1, h2]
        · left; rw [h1, h2]
      · rintro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ hEq
        simp only [Cross, Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_inter] at hp₁ hp₂
        injection hEq with hSet _
        have hu₁_in : u₁ ∈ ({u₂, w₂} : Finset (Fin N)) := by rw [← hSet]; simp
        have hw₁_in : w₁ ∈ ({u₂, w₂} : Finset (Fin N)) := by rw [← hSet]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_in hw₁_in
        have hu_eq : u₁ = u₂ := by
          rcases hu₁_in with rfl | rfl
          · rfl
          · exact absurd hp₂.2.2 hp₁.1.2
        have hw_eq : w₁ = w₂ := by
          rcases hw₁_in with rfl | rfl
          · exact absurd hp₁.2.2 hp₂.1.2
          · rfl
        exact Prod.ext hu_eq hw_eq

  
  have hDc_links : ∀ v ∈ surf2Verts M tris_dc,
      let lkEdges := (tris_dc.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges M tris_dc, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges M tris_dc, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hv lkEdges lkVerts
    obtain ⟨hLk_mem, hLk_deg, hLk_bdryCard⟩ := hLink_props M tris_dc v
    have hv_img : v ∈ S_act.image ι := by rwa [← hVerts_dc_eq]
    rcases Finset.mem_image.mp hv_img with ⟨S, hS, rfl⟩
    
    have hDeg_all : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      rw [hLk_deg u hu]
      exact hDc_edgeDeg {ι S, u} ((hLk_mem u).mp hu).2
    have hBdry_branch : (∃ e ∈ surf2BdryEdges M tris_dc, ι S ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      rintro ⟨e, he_bdry, hSe⟩
      refine ⟨?_, hDeg_all⟩
      rw [hLk_bdryCard]
      have hne0 : 0 < ((surf2BdryEdges M tris_dc).filter (fun e' => ι S ∈ e')).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he_bdry, hSe⟩⟩
      rcases hBdry_inc_0_or_2 S hS with h0 | h2
      · omega
      · exact h2
    have hInt_branch : (¬ ∃ e ∈ surf2BdryEdges M tris_dc, ι S ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro hNoBdry u hu
      rcases hDeg_all u hu with h1 | h2
      · exfalso
        have he_edge : ({ι S, u} : Finset (Fin M)) ∈ surf2Edges M tris_dc := ((hLk_mem u).mp hu).2
        rw [hLk_deg u hu] at h1
        have he_bdry : ({ι S, u} : Finset (Fin M)) ∈ surf2BdryEdges M tris_dc :=
          Finset.mem_filter.mpr ⟨he_edge, h1⟩
        exact hNoBdry ⟨{ι S, u}, he_bdry, by simp⟩
      · exact h2
    refine ⟨?_, hBdry_branch, hInt_branch⟩
    
    let lkRel (x y : Fin M) : Prop := ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s
    have hRel_symm : ∀ x y, lkRel x y → lkRel y x := by
      rintro x y ⟨s, hs, hx, hy⟩; exact ⟨s, hs, hy, hx⟩
    have hStep_of_tri : ∀ {f : Finset (Fin M)} {x y : Fin M},
        f ∈ tris_dc → ι S ∈ f → x ∈ f → x ≠ ι S → y ∈ f → y ≠ ι S → lkRel x y := by
      intro f x y hf hSf hxf hxn hyf hyn
      refine ⟨f \ {ι S}, ?_, ?_, ?_⟩
      · simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨f, ⟨hf, hSf⟩, rfl⟩
      · simp [hxf, hxn]
      · simp [hyf, hyn]
    
    suffices hStar : ∃ u₀ ∈ lkVerts, ∀ u ∈ lkVerts, Relation.ReflTransGen lkRel u₀ u by
      rcases hStar with ⟨u₀, hu₀, hReach⟩
      exact ⟨⟨u₀, hu₀⟩, fun u hu w hw =>
        Relation.ReflTransGen.trans (hSymm_rtg hRel_symm (hReach u hu)) (hReach w hw)⟩
    have hMem_lk_unpack : ∀ u ∈ lkVerts,
        ∃ T a b, ValidTriple T a b ∧ ι S ∈ mkTri T a b ∧ u ∈ mkTri T a b ∧ u ≠ ι S := by
      intro u hu
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
      rcases hu with ⟨_, ⟨f, ⟨hf, hSf⟩, rfl⟩, hus⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hus
      rcases (hMem_tris_dc f).mp hf with ⟨T, a, b, hVT, rfl⟩
      exact ⟨T, a, b, hVT, hSf, hus.1, hus.2⟩
    have hcS := hS_act_card S hS
    have hScases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hScases with hS1 | hS2 | hS3
    · 
      rcases Finset.card_eq_one.mp hS1 with ⟨a, rfl⟩
      have haV : a ∉ V_γ := fun h => ((hMem_S_act {a}).mp hS).2.2 (Finset.singleton_subset_iff.mpr h)
      rcases (hMem_S_act {a}).mp hS with ⟨_, ⟨Ta, hTa, haTa⟩, _⟩
      have ha_vert : a ∈ surf2Verts N D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ta, hTa, Finset.singleton_subset_iff.mp haTa⟩
      let lkEdges_D := (D.filter (fun T => decide (a ∈ T))).map (fun T => T \ {a})
      let lkVerts_D := Finset.univ.filter (fun b => ∃ s ∈ lkEdges_D, b ∈ s)
      have hConn_D := (hD_links a ha_vert).1
      rcases hConn_D.1 with ⟨b₀, hb₀_lk⟩
      have hMem_lkD : ∀ b : Fin N, b ∈ lkVerts_D ↔ ∃ T ∈ D, a ∈ T ∧ b ∈ T ∧ b ≠ a := by
        intro b
        simp only [lkVerts_D, lkEdges_D, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨T, ⟨hT, haT⟩, rfl⟩, hbs⟩
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hbs
          exact ⟨T, hT, haT, hbs.1, hbs.2⟩
        · rintro ⟨T, hT, haT, hbT, hba⟩
          exact ⟨T \ {a}, ⟨T, ⟨hT, haT⟩, rfl⟩, by simp [hbT, hba]⟩
      have hb₀_in : ∃ T₀ ∈ D, a ∈ T₀ ∧ b₀ ∈ T₀ ∧ b₀ ≠ a := (hMem_lkD b₀).mp hb₀_lk
      rcases hb₀_in with ⟨T₀, hT₀, haT₀, hb₀T₀, hb₀_ne⟩
      have hVT₀ : ValidTriple T₀ a b₀ := ⟨hT₀, haT₀, haV, hb₀T₀, hb₀_ne⟩
      rcases hValid_in_S_act hVT₀ with ⟨h1₀, h2₀, _, h2c₀⟩
      have hu₀_ne : ι {a, b₀} ≠ ι {a} := fun h => by
        have hc := congrArg Finset.card (hInj h2₀ h1₀ h); simp [h2c₀] at hc
      have hu₀_mem : ι {a, b₀} ∈ lkVerts := by
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        refine ⟨mkTri T₀ a b₀ \ {ι {a}}, ⟨mkTri T₀ a b₀, ⟨(hMem_tris_dc _).mpr ⟨T₀, a, b₀, hVT₀, rfl⟩,
          by simp [mkTri]⟩, rfl⟩, ?_⟩
        simp [mkTri, hu₀_ne]
      have hLift_step : ∀ {b₁ b₂ : Fin N},
          (∃ s ∈ lkEdges_D, b₁ ∈ s ∧ b₂ ∈ s) → Relation.ReflTransGen lkRel (ι {a, b₁}) (ι {a, b₂}) := by
        rintro b₁ b₂ ⟨_, hsmem, hb₁s, hb₂s⟩
        simp only [lkEdges_D, List.mem_map, List.mem_filter, decide_eq_true_eq] at hsmem
        rcases hsmem with ⟨T, ⟨hT, haT⟩, rfl⟩
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hb₁s hb₂s
        have hV₁ : ValidTriple T a b₁ := ⟨hT, haT, haV, hb₁s.1, hb₁s.2⟩
        have hV₂ : ValidTriple T a b₂ := ⟨hT, haT, haV, hb₂s.1, hb₂s.2⟩
        rcases hValid_in_S_act hV₁ with ⟨h1₁, h2₁, h3₁, h2c₁⟩
        rcases hValid_in_S_act hV₂ with ⟨h1₂, h2₂, _, h2c₂⟩
        have hTc : T.card = 3 := hD_card3 T hT
        have hne_ab₁ : ι {a, b₁} ≠ ι {a} := fun h => by
          have hc := congrArg Finset.card (hInj h2₁ h1₁ h); simp [h2c₁] at hc
        have hne_ab₂ : ι {a, b₂} ≠ ι {a} := fun h => by
          have hc := congrArg Finset.card (hInj h2₂ h1₂ h); simp [h2c₂] at hc
        have hne_Ta : ι T ≠ ι {a} := fun h => by
          have hc := congrArg Finset.card (hInj h3₁ h1₁ h); simp [hTc] at hc
        have hs1 : lkRel (ι {a, b₁}) (ι T) :=
          hStep_of_tri ((hMem_tris_dc _).mpr ⟨T, a, b₁, hV₁, rfl⟩)
            (by simp [mkTri]) (by simp [mkTri]) hne_ab₁ (by simp [mkTri]) hne_Ta
        have hs2 : lkRel (ι T) (ι {a, b₂}) :=
          hStep_of_tri ((hMem_tris_dc _).mpr ⟨T, a, b₂, hV₂, rfl⟩)
            (by simp [mkTri]) (by simp [mkTri]) hne_Ta (by simp [mkTri]) hne_ab₂
        exact Relation.ReflTransGen.trans (.single hs1) (.single hs2)
      have hLift_rtg : ∀ {b₁ b₂ : Fin N},
          Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_D, x ∈ s ∧ y ∈ s) b₁ b₂ →
          Relation.ReflTransGen lkRel (ι {a, b₁}) (ι {a, b₂}) := by
        intro b₁ b₂ hRT
        induction hRT with
        | refl => exact .refl
        | tail _ hstep ih => exact Relation.ReflTransGen.trans ih (hLift_step hstep)
      refine ⟨ι {a, b₀}, hu₀_mem, ?_⟩
      intro u hu
      rcases hMem_lk_unpack u hu with ⟨T, a', b, hVT, hSf, huf, hun⟩
      rcases hValid_in_S_act hVT with ⟨h1', h2', h3', h2c'⟩
      have hTc : T.card = 3 := hD_card3 T hVT.1
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at hSf
      have ha_eq : a = a' := by
        rcases hSf with h | h | h
        · exact Finset.singleton_inj.mp (hInj hS h1' h)
        · exfalso; have hc := congrArg Finset.card (hInj hS h2' h); simp [h2c'] at hc
        · exfalso; have hc := congrArg Finset.card (hInj hS h3' h); simp [hTc] at hc
      subst ha_eq
      have hb_lkD : b ∈ lkVerts_D := (hMem_lkD b).mpr ⟨T, hVT.1, hVT.2.1, hVT.2.2.2.1, hVT.2.2.2.2⟩
      have hPath_b : Relation.ReflTransGen lkRel (ι {a, b₀}) (ι {a, b}) :=
        hLift_rtg (hConn_D.2 b₀ hb₀_lk b hb_lkD)
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact absurd rfl hun
      · exact hPath_b
      · have hne_ab : ι {a, b} ≠ ι {a} := fun h => by
          have hc := congrArg Finset.card (hInj h2' hS h); simp [h2c'] at hc
        have hsT : lkRel (ι {a, b}) (ι T) :=
          hStep_of_tri ((hMem_tris_dc _).mpr ⟨T, a, b, hVT, rfl⟩)
            (by simp [mkTri]) (by simp [mkTri]) hne_ab (by simp [mkTri]) hun
        exact Relation.ReflTransGen.tail hPath_b hsT
    · 
      rcases (hMem_S_act S).mp hS with ⟨_, ⟨T₀, hT₀, hST₀⟩, hnsS⟩
      rcases Finset.not_subset.mp hnsS with ⟨a₀, ha₀S, ha₀V⟩
      have hAdj_e : ∀ {a : Fin N} {T : Finset (Fin N)},
          a ∈ S → a ∉ V_γ → T ∈ D → S ⊆ T → lkRel (ι {a}) (ι T) := by
        intro a T haS haV hT hST
        have hEr1 : (S.erase a).card = 1 := by rw [Finset.card_erase_of_mem haS, hS2]
        rcases Finset.card_eq_one.mp hEr1 with ⟨b, hb_eq⟩
        have hb_er : b ∈ S.erase a := by rw [hb_eq]; simp
        have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
        have hS_ab : S = {a, b} := by
          calc S = insert a (S.erase a) := (Finset.insert_erase haS).symm
            _ = {a, b} := by rw [hb_eq]
        have hVT : ValidTriple T a b := ⟨hT, hST haS, haV, hST (Finset.mem_erase.mp hb_er).2, hba⟩
        rcases hValid_in_S_act hVT with ⟨h1, _, h3, _⟩
        have hTc : T.card = 3 := hD_card3 T hT
        have hne_aS : ι {a} ≠ ι S := fun h => by
          have hc := congrArg Finset.card (hInj h1 hS h); simp [hS2] at hc
        have hne_TS : ι T ≠ ι S := fun h => by
          have hc := congrArg Finset.card (hInj h3 hS h); omega
        exact hStep_of_tri ((hMem_tris_dc _).mpr ⟨T, a, b, hVT, rfl⟩)
          (by rw [hS_ab]; simp [mkTri]) (by simp [mkTri]) hne_aS (by simp [mkTri]) hne_TS
      have hs₀ : lkRel (ι {a₀}) (ι T₀) := hAdj_e ha₀S ha₀V hT₀ hST₀
      have hu₀_mem : ι {a₀} ∈ lkVerts := by
        rcases hs₀ with ⟨s, hs, ha₀s, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, ha₀s⟩
      refine ⟨ι {a₀}, hu₀_mem, ?_⟩
      intro u hu
      rcases hMem_lk_unpack u hu with ⟨T, a, b, hVT, hSf, huf, hun⟩
      rcases hValid_in_S_act hVT with ⟨h1, h2, h3, _⟩
      have hTc : T.card = 3 := hD_card3 T hVT.1
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at hSf
      have hS_eq : S = {a, b} := by
        rcases hSf with h | h | h
        · exfalso; have hc := congrArg Finset.card (hInj hS h1 h); simp [hS2] at hc
        · exact hInj hS h2 h
        · exfalso; have hc := congrArg Finset.card (hInj hS h3 h); omega
      have haS : a ∈ S := by rw [hS_eq]; simp
      have hST : S ⊆ T := by
        rw [hS_eq]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hVT.2.1
        · exact hVT.2.2.2.1
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact Relation.ReflTransGen.trans (.single hs₀)
          (.single (hRel_symm _ _ (hAdj_e haS hVT.2.2.1 hT₀ hST₀)))
      · exact absurd (congrArg ι hS_eq.symm) hun
      · exact .single (hAdj_e ha₀S ha₀V hVT.1 hST)
    · 
      rcases (hMem_S_act S).mp hS with ⟨_, ⟨TS, hTS, hSTS⟩, hnsS⟩
      have hST_eq : S = TS := Finset.eq_of_subset_of_card_le hSTS (by rw [hD_card3 TS hTS, hS3])
      subst hST_eq
      rcases Finset.not_subset.mp hnsS with ⟨a₀, ha₀S, ha₀V⟩
      have hEr_pos : 0 < (S.erase a₀).card := by rw [Finset.card_erase_of_mem ha₀S, hS3]; decide
      rcases Finset.card_pos.mp hEr_pos with ⟨b₀, hb₀_er⟩
      have hVT₀ : ValidTriple S a₀ b₀ :=
        ⟨hTS, ha₀S, ha₀V, (Finset.mem_erase.mp hb₀_er).2, (Finset.mem_erase.mp hb₀_er).1⟩
      rcases hValid_in_S_act hVT₀ with ⟨h1₀, h2₀, _, h2c₀⟩
      have hne_a₀S : ι {a₀} ≠ ι S := fun h => by
        have hc := congrArg Finset.card (hInj h1₀ hS h); simp [hS3] at hc
      have hne_ab₀S : ι {a₀, b₀} ≠ ι S := fun h => by
        have hc := congrArg Finset.card (hInj h2₀ hS h); omega
      have hs₀ : lkRel (ι {a₀}) (ι {a₀, b₀}) :=
        hStep_of_tri ((hMem_tris_dc _).mpr ⟨S, a₀, b₀, hVT₀, rfl⟩)
          (by simp [mkTri]) (by simp [mkTri]) hne_a₀S (by simp [mkTri]) hne_ab₀S
      have hu₀_mem : ι {a₀} ∈ lkVerts := by
        rcases hs₀ with ⟨s, hs, ha₀s, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, ha₀s⟩
      have hConn_a : ∀ a : Fin N, a ∈ S → a ∉ V_γ → Relation.ReflTransGen lkRel (ι {a₀}) (ι {a}) := by
        intro a haS haV
        by_cases ha_eq : a = a₀
        · subst ha_eq; exact .refl
        · have hV1 : ValidTriple S a₀ a := ⟨hTS, ha₀S, ha₀V, haS, ha_eq⟩
          have hV2 : ValidTriple S a a₀ := ⟨hTS, haS, haV, ha₀S, Ne.symm ha_eq⟩
          rcases hValid_in_S_act hV1 with ⟨_, h2_1, _, h2c_1⟩
          rcases hValid_in_S_act hV2 with ⟨h1_2, _, _, _⟩
          have hne_mS : ι {a₀, a} ≠ ι S := fun h => by
            have hc := congrArg Finset.card (hInj h2_1 hS h); omega
          have hne_aS : ι {a} ≠ ι S := fun h => by
            have hc := congrArg Finset.card (hInj h1_2 hS h); simp [hS3] at hc
          have hstep1 : lkRel (ι {a₀}) (ι {a₀, a}) :=
            hStep_of_tri ((hMem_tris_dc _).mpr ⟨S, a₀, a, hV1, rfl⟩)
              (by simp [mkTri]) (by simp [mkTri]) hne_a₀S (by simp [mkTri]) hne_mS
          have hstep2 : lkRel (ι {a₀, a}) (ι {a}) := by
            rw [Finset.pair_comm a₀ a]
            exact hStep_of_tri ((hMem_tris_dc _).mpr ⟨S, a, a₀, hV2, rfl⟩)
              (by simp [mkTri]) (by simp [mkTri]) (by rwa [Finset.pair_comm]) (by simp [mkTri]) hne_aS
          exact Relation.ReflTransGen.trans (.single hstep1) (.single hstep2)
      refine ⟨ι {a₀}, hu₀_mem, ?_⟩
      intro u hu
      rcases hMem_lk_unpack u hu with ⟨T, a, b, hVT, hSf, huf, hun⟩
      rcases hValid_in_S_act hVT with ⟨h1, h2, h3, h2c⟩
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at hSf
      have hT_eq : S = T := by
        rcases hSf with h | h | h
        · exfalso; have hc := congrArg Finset.card (hInj hS h1 h); simp [hS3] at hc
        · exfalso; have hc := congrArg Finset.card (hInj hS h2 h); omega
        · exact hInj hS h3 h
      subst hT_eq
      have hPath_a : Relation.ReflTransGen lkRel (ι {a₀}) (ι {a}) := hConn_a a hVT.2.1 hVT.2.2.1
      simp only [mkTri, Finset.mem_insert, Finset.mem_singleton] at huf
      rcases huf with rfl | rfl | rfl
      · exact hPath_a
      · have hne_aS : ι {a} ≠ ι S := fun h => by
          have hc := congrArg Finset.card (hInj h1 hS h); simp [hS3] at hc
        have hs_ab : lkRel (ι {a}) (ι {a, b}) :=
          hStep_of_tri ((hMem_tris_dc _).mpr ⟨S, a, b, hVT, rfl⟩)
            (by simp [mkTri]) (by simp [mkTri]) hne_aS (by simp [mkTri]) hun
        exact Relation.ReflTransGen.tail hPath_a hs_ab
      · exact absurd rfl hun

  
  let adj_dc (x y : Fin M) : Prop := ∃ c ∈ tris_dc, x ∈ c ∧ y ∈ c

  have hIntEdge_step : ∀ {T₁ T₂ e : Finset (Fin N)},
      T₁ ∈ D → T₂ ∈ D → T₁ ≠ T₂ → e.card = 2 → e ⊆ T₁ → e ⊆ T₂ →
      Relation.ReflTransGen adj_dc (ι T₁) (ι T₂) := by
    intro T₁ T₂ e hT₁ hT₂ hne he_card he₁ he₂
    have he_edge : e ∈ surf2Edges N D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, T₁, hT₁, he₁⟩
    have he_not_bdry : e ∉ surf2BdryEdges N D := by
      intro hbdry
      have hlen1 : (D.filter (fun T => decide (e ⊆ T))).length = 1 := (Finset.mem_filter.mp hbdry).2
      rw [hFilter_len_eq_card D _ hD_nodup] at hlen1
      have hsub2 : ({T₁, T₂} : Finset (Finset (Fin N))) ⊆ D.toFinset.filter (fun T => e ⊆ T) := by
        intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        simp only [Finset.mem_filter, List.mem_toFinset]
        rcases hX with rfl | rfl
        · exact ⟨hT₁, he₁⟩
        · exact ⟨hT₂, he₂⟩
      have hle2 : ({T₁, T₂} : Finset (Finset (Fin N))).card ≤ 1 :=
        hlen1 ▸ Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle2
      omega
    have hns : ¬ (e ⊆ V_γ) := fun hsub => he_not_bdry (hNoIntEdge e he_edge hsub)
    rcases Finset.not_subset.mp hns with ⟨a, hae, haV⟩
    have hEr1 : (e.erase a).card = 1 := by rw [Finset.card_erase_of_mem hae, he_card]
    rcases Finset.card_eq_one.mp hEr1 with ⟨b, hb_eq⟩
    have hb_er : b ∈ e.erase a := by rw [hb_eq]; simp
    have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
    have hbe : b ∈ e := (Finset.mem_erase.mp hb_er).2
    have hf₁ : mkTri T₁ a b ∈ tris_dc :=
      (hMem_tris_dc _).mpr ⟨T₁, a, b, ⟨hT₁, he₁ hae, haV, he₁ hbe, hba⟩, rfl⟩
    have hf₂ : mkTri T₂ a b ∈ tris_dc :=
      (hMem_tris_dc _).mpr ⟨T₂, a, b, ⟨hT₂, he₂ hae, haV, he₂ hbe, hba⟩, rfl⟩
    have hs₁ : adj_dc (ι T₁) (ι {a}) := ⟨mkTri T₁ a b, hf₁, by simp [mkTri], by simp [mkTri]⟩
    have hs₂ : adj_dc (ι {a}) (ι T₂) := ⟨mkTri T₂ a b, hf₂, by simp [mkTri], by simp [mkTri]⟩
    exact Relation.ReflTransGen.trans (.single hs₁) (.single hs₂)

  have hSharedPair_step : ∀ {T₁ T₂ : Finset (Fin N)} {v x : Fin N},
      T₁ ∈ D → T₂ ∈ D → v ∈ T₁ → v ∈ T₂ → x ∈ T₁ \ {v} → x ∈ T₂ \ {v} →
      Relation.ReflTransGen adj_dc (ι T₁) (ι T₂) := by
    intro T₁ T₂ v x hT₁ hT₂ hv₁ hv₂ hx₁ hx₂
    by_cases hEq : T₁ = T₂
    · subst hEq; exact .refl
    · rw [Finset.mem_sdiff, Finset.mem_singleton] at hx₁ hx₂
      have hc2 : ({v, x} : Finset (Fin N)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx₁.2]), Finset.card_singleton]
      have hs1 : ({v, x} : Finset (Fin N)) ⊆ T₁ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact hv₁; exact hx₁.1]
      have hs2 : ({v, x} : Finset (Fin N)) ⊆ T₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact hv₂; exact hx₂.1]
      exact hIntEdge_step hT₁ hT₂ hEq hc2 hs1 hs2

  have hSharedVert_step : ∀ {T₁ T₂ : Finset (Fin N)} {v : Fin N},
      T₁ ∈ D → T₂ ∈ D → v ∈ T₁ → v ∈ T₂ →
      Relation.ReflTransGen adj_dc (ι T₁) (ι T₂) := by
    intro T₁ T₂ v hT₁ hT₂ hv₁ hv₂
    have hv_vert : v ∈ surf2Verts N D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₁, hT₁, hv₁⟩
    let lkEdges_v := (D.filter (fun T => decide (v ∈ T))).map (fun T => T \ {v})
    let lkVerts_v := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_v, u ∈ s)
    have hConn_v := (hD_links v hv_vert).1
    have hEr1 : 0 < (T₁.erase v).card := by rw [Finset.card_erase_of_mem hv₁, hD_card3 T₁ hT₁]; decide
    have hEr2 : 0 < (T₂.erase v).card := by rw [Finset.card_erase_of_mem hv₂, hD_card3 T₂ hT₂]; decide
    rcases Finset.card_pos.mp hEr1 with ⟨u₁, hu₁_er⟩
    rcases Finset.card_pos.mp hEr2 with ⟨u₂, hu₂_er⟩
    have hu₁_diff : u₁ ∈ T₁ \ {v} := by
      rw [Finset.mem_erase] at hu₁_er; exact Finset.mem_sdiff.mpr ⟨hu₁_er.2, by simp [hu₁_er.1]⟩
    have hu₂_diff : u₂ ∈ T₂ \ {v} := by
      rw [Finset.mem_erase] at hu₂_er; exact Finset.mem_sdiff.mpr ⟨hu₂_er.2, by simp [hu₂_er.1]⟩
    have hu₁_lk : u₁ ∈ lkVerts_v := by
      simp only [lkVerts_v, lkEdges_v, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨T₁ \ {v}, ⟨T₁, ⟨hT₁, hv₁⟩, rfl⟩, hu₁_diff⟩
    have hu₂_lk : u₂ ∈ lkVerts_v := by
      simp only [lkVerts_v, lkEdges_v, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨T₂ \ {v}, ⟨T₂, ⟨hT₂, hv₂⟩, rfl⟩, hu₂_diff⟩
    have hInd : ∀ {u' : Fin N},
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_v, x ∈ s ∧ y ∈ s) u₁ u' →
        ∀ T' ∈ D, v ∈ T' → u' ∈ T' \ {v} → Relation.ReflTransGen adj_dc (ι T₁) (ι T') := by
      intro u' hRT
      induction hRT with
      | refl =>
        intro T' hT' hv' hu'
        exact hSharedPair_step hT₁ hT' hv₁ hv' hu₁_diff hu'
      | tail _ hstep ih =>
        rcases hstep with ⟨_, hsmem, hum, hun⟩
        simp only [lkEdges_v, List.mem_map, List.mem_filter, decide_eq_true_eq] at hsmem
        rcases hsmem with ⟨T_mid, ⟨hTm, hvm⟩, rfl⟩
        intro T' hT' hv' hu'
        exact Relation.ReflTransGen.trans (ih T_mid hTm hvm hum)
          (hSharedPair_step hTm hT' hvm hv' hun hu')
    exact hInd (hConn_v.2 u₁ hu₁_lk u₂ hu₂_lk) T₂ hT₂ hv₂ hu₂_diff

  have hAllTris_step : ∀ {T₁ T₂ : Finset (Fin N)},
      T₁ ∈ D → T₂ ∈ D → Relation.ReflTransGen adj_dc (ι T₁) (ι T₂) := by
    intro T₁ T₂ hT₁ hT₂
    have hc1 : 0 < T₁.card := by rw [hD_card3 T₁ hT₁]; decide
    have hc2 : 0 < T₂.card := by rw [hD_card3 T₂ hT₂]; decide
    rcases Finset.card_pos.mp hc1 with ⟨w₁, hw₁⟩
    rcases Finset.card_pos.mp hc2 with ⟨w₂, hw₂⟩
    have hw₁_v : w₁ ∈ surf2Verts N D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₁, hT₁, hw₁⟩
    have hw₂_v : w₂ ∈ surf2Verts N D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₂, hT₂, hw₂⟩
    have hInd : ∀ {w' : Fin N},
        Relation.ReflTransGen (fun a b => ∃ Q ∈ D, a ∈ Q ∧ b ∈ Q) w₁ w' →
        ∀ T' ∈ D, w' ∈ T' → Relation.ReflTransGen adj_dc (ι T₁) (ι T') := by
      intro w' hRT
      induction hRT with
      | refl =>
        intro T' hT' hw'
        exact hSharedVert_step hT₁ hT' hw₁ hw'
      | tail _ hstep ih =>
        rcases hstep with ⟨Q, hQ, hwm, hwn⟩
        intro T' hT' hw'
        exact Relation.ReflTransGen.trans (ih Q hQ hwm) (hSharedVert_step hQ hT' hwn hw')
    exact hInd (hD_conn.2 w₁ hw₁_v w₂ hw₂_v) T₂ hT₂ hw₂

  have hDc_conn : IsSimpleGraphConn (surf2Verts M tris_dc) tris_dc := by
    rcases List.exists_mem_of_ne_nil tris_dc hDc_ne with ⟨f₀, hf₀⟩
    have hf₀_pos : 0 < f₀.card := by rw [hDc_card3 f₀ hf₀]; decide
    rcases Finset.card_pos.mp hf₀_pos with ⟨v₀, hv₀⟩
    refine ⟨⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hv₀⟩⟩, ?_⟩
    intro x hx y hy
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨fx, hfx, hxfx⟩
    rcases hy with ⟨fy, hfy, hyfy⟩
    rcases (hMem_tris_dc fx).mp hfx with ⟨Tx, ax, bx, hVTx, rfl⟩
    rcases (hMem_tris_dc fy).mp hfy with ⟨Ty, ay, by_, hVTy, rfl⟩
    have hs1 : adj_dc x (ι Tx) := ⟨mkTri Tx ax bx, hfx, hxfx, by simp [mkTri]⟩
    have hs2 : adj_dc (ι Ty) y := ⟨mkTri Ty ay by_, hfy, by simp [mkTri], hyfy⟩
    exact Relation.ReflTransGen.trans (.single hs1)
      (Relation.ReflTransGen.trans (hAllTris_step hVTx.1 hVTy.1) (.single hs2))

  
  let V_D : ℕ := (surf2Verts N D).card
  let E_D : ℕ := (surf2Edges N D).card
  let F_D : ℕ := D.length
  let E_γ : Finset (Finset (Fin N)) := (surf2Edges N D).filter (fun e => e ⊆ V_γ)
  let deg_D (u : Fin N) : ℕ := ((surf2Edges N D).filter (fun e => u ∈ e)).card
  let d_D (u : Fin N) : ℕ := (D.toFinset.filter (fun T => u ∈ T)).card

  have hFD_eq : D.toFinset.card = F_D := List.toFinset_card_of_nodup hD_nodup

  
  have hVdc_eq : (surf2Verts M tris_dc).card + V_γ.card + E_γ.card = V_D + E_D + F_D := by
    have hV_Sact : (surf2Verts M tris_dc).card = S_act.card := by
      rw [hVerts_dc_eq, Finset.card_image_of_injOn hInj]
    let S1 := S_act.filter (fun s => s.card = 1)
    let S2 := S_act.filter (fun s => s.card = 2)
    let S3 := S_act.filter (fun s => s.card = 3)
    have hSPart : S_act = (S1 ∪ S2) ∪ S3 := by
      ext s
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs
        have hbd := hS_act_card s hs
        have hc : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
        rcases hc with h | h | h
        · exact Or.inl (Or.inl ⟨hs, h⟩)
        · exact Or.inl (Or.inr ⟨hs, h⟩)
        · exact Or.inr ⟨hs, h⟩
      · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
    have hDisjS12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hDisjS12_3 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro s h12 h3
      have c3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_filter.mp h1).2; omega
      · have c2 := (Finset.mem_filter.mp h2).2; omega
    have hS1_eq : S1 = ((surf2Verts N D) \ V_γ).image (fun v => ({v} : Finset (Fin N))) := by
      ext s
      simp only [S1, surf2Verts, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs, hc1⟩
        rcases Finset.card_eq_one.mp hc1 with ⟨v, rfl⟩
        rcases (hMem_S_act {v}).mp hs with ⟨_, ⟨T, hT, hvT⟩, hnv⟩
        refine ⟨v, ⟨⟨T, hT, Finset.singleton_subset_iff.mp hvT⟩, ?_⟩, rfl⟩
        intro hvV; exact hnv (Finset.singleton_subset_iff.mpr hvV)
      · rintro ⟨v, ⟨⟨T, hT, hvT⟩, hvV⟩, rfl⟩
        refine ⟨(hMem_S_act {v}).mpr ⟨Finset.singleton_nonempty v,
          ⟨T, hT, Finset.singleton_subset_iff.mpr hvT⟩,
          fun hsub => hvV (hsub (Finset.mem_singleton_self v))⟩, Finset.card_singleton v⟩
    have hS1_card : S1.card + V_γ.card = V_D := by
      rw [hS1_eq, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h)]
      exact Finset.card_sdiff_add_card_eq_card hSub
    have hS2_eq : S2 = (surf2Edges N D) \ E_γ := by
      ext s
      simp only [S2, E_γ, surf2Edges, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs, hc2⟩
        rcases (hMem_S_act s).mp hs with ⟨_, ⟨T, hT, hsT⟩, hns⟩
        exact ⟨⟨hc2, T, hT, hsT⟩, fun ⟨_, hsub⟩ => hns hsub⟩
      · rintro ⟨⟨hc2, T, hT, hsT⟩, hne_γ⟩
        have hpos : 0 < s.card := by omega
        refine ⟨(hMem_S_act s).mpr ⟨Finset.card_pos.mp hpos, ⟨T, hT, hsT⟩, ?_⟩, hc2⟩
        intro hsub; exact hne_γ ⟨⟨hc2, T, hT, hsT⟩, hsub⟩
    have hS2_card : S2.card + E_γ.card = E_D := by
      rw [hS2_eq]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hS3_eq : S3 = D.toFinset := by
      ext s
      simp only [S3, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hs, hc3⟩
        rcases (hMem_S_act s).mp hs with ⟨_, ⟨T, hT, hsT⟩, _⟩
        have hEq : s = T := Finset.eq_of_subset_of_card_le hsT (by rw [hD_card3 T hT, hc3])
        rwa [hEq]
      · intro hT
        have hc3 : s.card = 3 := hD_card3 s hT
        have hpos : 0 < s.card := by omega
        exact ⟨(hMem_S_act s).mpr ⟨Finset.card_pos.mp hpos, ⟨s, hT, Finset.Subset.rfl⟩, hNoTri s hT⟩, hc3⟩
    have hS3_card : S3.card = F_D := by rw [hS3_eq, hFD_eq]
    have hSact_sum : S_act.card = S1.card + S2.card + S3.card := by
      rw [hSPart, Finset.card_union_of_disjoint hDisjS12_3, Finset.card_union_of_disjoint hDisjS12]
    omega

  
  let P_12 := P2_pairs.filter (fun p => p.1.card = 1 ∧ p.2.card = 2)
  let P_13 := P2_pairs.filter (fun p => p.1.card = 1 ∧ p.2.card = 3)
  let P_23 := P2_pairs.filter (fun p => p.1.card = 2 ∧ p.2.card = 3)

  have hEdc_part : (surf2Edges M tris_dc).card = P_12.card + P_13.card + P_23.card := by
    rw [hEdges_dc_eq, Finset.card_image_of_injOn hP2_inj]
    have hPart : P2_pairs = (P_12 ∪ P_13) ∪ P_23 := by
      ext p
      simp only [P_12, P_13, P_23, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases hP2_cases hp with ⟨h1, h2, _⟩ | ⟨h1, h3, _⟩ | ⟨h2, h3, _⟩
        · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
        · exact Or.inl (Or.inr ⟨hp, h1, h3⟩)
        · exact Or.inr ⟨hp, h2, h3⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hD12_13 : Disjoint P_12 P_13 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have c1 := (Finset.mem_filter.mp h1).2.2; have c2 := (Finset.mem_filter.mp h2).2.2; omega
    have hD1213_23 : Disjoint (P_12 ∪ P_13) P_23 := by
      rw [Finset.disjoint_left]; intro p h12 h23
      have c23 := (Finset.mem_filter.mp h23).2.1
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_filter.mp h1).2.1; omega
      · have c2 := (Finset.mem_filter.mp h2).2.1; omega
    rw [hPart, Finset.card_union_of_disjoint hD1213_23, Finset.card_union_of_disjoint hD12_13]

  have hInter_sum_swap : ∀ ( X : Finset (Finset (Fin N)) ),
      ∑ s ∈ X, (s ∩ V_γ).card = ∑ u ∈ V_γ, (X.filter (fun s => u ∈ s)).card := by
    intro X
    have h1 : ∀ s : Finset (Fin N), (s ∩ V_γ).card = ∑ u ∈ V_γ, if u ∈ s then 1 else 0 := by
      intro s
      have hEq : s ∩ V_γ = V_γ.filter (fun u => u ∈ s) := by
        ext u; simp [and_comm]
      rw [hEq, Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]

  have hP12_card : P_12.card + ∑ u ∈ V_γ, deg_D u = 2 * E_D := by
    have hBi : P_12 = (surf2Edges N D).biUnion
        (fun e => (e \ V_γ).image (fun a => (({a} : Finset (Fin N)), e))) := by
      ext ⟨A, B⟩
      simp only [P_12, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨hp, h1, h2⟩
        rcases hP2_cases hp with ⟨_, _, hBe, a₀, rfl, ha₀⟩ | ⟨_, hc3, _⟩ | ⟨hc2, _⟩
        · rw [Finset.mem_sdiff] at ha₀
          exact ⟨B, hBe, a₀, ha₀, rfl⟩
        · omega
        · omega
      · rintro ⟨e, he, a, ⟨hae, haV⟩, hEq⟩
        injection hEq with hEqA hEqB; subst hEqA; subst hEqB
        rcases (Finset.mem_filter.mp he).2 with ⟨he_card, Te, hTe, heTe⟩
        have ha_act : ({a} : Finset (Fin N)) ∈ S_act := by
          rw [hMem_S_act]
          exact ⟨Finset.singleton_nonempty a, ⟨Te, hTe, Finset.singleton_subset_iff.mpr (heTe hae)⟩,
            fun hsub => haV (hsub (Finset.mem_singleton_self a))⟩
        have he_act : e ∈ S_act := by
          rw [hMem_S_act]
          exact ⟨⟨a, hae⟩, ⟨Te, hTe, heTe⟩, fun hsub => haV (hsub hae)⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_act, he_act⟩,
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hae, fun h => ?_⟩⟩,
          Finset.card_singleton a, he_card⟩
        have hc := congrArg Finset.card h; simp [he_card] at hc
    have hP12_sum : P_12.card = ∑ e ∈ surf2Edges N D, (e \ V_γ).card := by
      rw [hBi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun e _ => ?_
        exact Finset.card_image_of_injective _ (fun a₁ a₂ h => by
          injection h with h1 _; exact Finset.singleton_inj.mp h1)
      · intro e₁ _ e₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
        injection hEq with _ h2; exact hne h2.symm
    rw [hP12_sum, ← hInter_sum_swap (surf2Edges N D), ← Finset.sum_add_distrib]
    have hEach : ∀ e ∈ surf2Edges N D, (e \ V_γ).card + (e ∩ V_γ).card = 2 := by
      intro e he
      rw [Finset.card_sdiff_add_card_inter]
      exact (Finset.mem_filter.mp he).2.1
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]

  have hP13_eq : P_13 = D.toFinset.biUnion
      (fun T => (T \ V_γ).image (fun a => (({a} : Finset (Fin N)), T))) := by
    ext ⟨A, B⟩
    simp only [P_13, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
      Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, h1, h3⟩
      rcases hP2_cases hp with ⟨_, hc2, _⟩ | ⟨_, _, hBD, a₀, rfl, ha₀⟩ | ⟨hc2, _⟩
      · omega
      · rw [Finset.mem_sdiff] at ha₀
        exact ⟨B, hBD, a₀, ha₀, rfl⟩
      · omega
    · rintro ⟨T, hT, a, ⟨haT, haV⟩, hEq⟩
      injection hEq with hEqA hEqB; subst hEqA; subst hEqB
      have hTc : T.card = 3 := hD_card3 T hT
      have ha_act : ({a} : Finset (Fin N)) ∈ S_act := by
        rw [hMem_S_act]
        exact ⟨Finset.singleton_nonempty a, ⟨T, hT, Finset.singleton_subset_iff.mpr haT⟩,
          fun hsub => haV (hsub (Finset.mem_singleton_self a))⟩
      have hT_act : T ∈ S_act := by
        rw [hMem_S_act]
        exact ⟨Finset.card_pos.mp (by omega), ⟨T, hT, Finset.Subset.rfl⟩, hNoTri T hT⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_act, hT_act⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr haT, fun h => ?_⟩⟩,
        Finset.card_singleton a, hTc⟩
      dsimp only at h
      have hc := congrArg Finset.card h; simp [hTc] at hc

  have hP13_sum : P_13.card = ∑ T ∈ D.toFinset, (T \ V_γ).card := by
    rw [hP13_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun T _ => ?_
      exact Finset.card_image_of_injective _ (fun a₁ a₂ h => by
        injection h with h1 _; exact Finset.singleton_inj.mp h1)
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
      injection hEq with _ h2; exact hne h2.symm

  have hP13_card : P_13.card + ∑ u ∈ V_γ, d_D u = 3 * F_D := by
    rw [hP13_sum, ← hInter_sum_swap D.toFinset, ← Finset.sum_add_distrib]
    have hEach : ∀ T ∈ D.toFinset, (T \ V_γ).card + (T ∩ V_γ).card = 3 := by
      intro T hT
      rw [Finset.card_sdiff_add_card_inter]
      exact hD_card3 T (List.mem_toFinset.mp hT)
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, hFD_eq, mul_comm]

  have hFdc_card : tris_dc.length = 2 * P_13.card := by
    rw [← List.toFinset_card_of_nodup hDc_nodup, hP13_sum, Finset.mul_sum]
    let Triples : Finset (Finset (Fin N) × Fin N × Fin N) :=
      D.toFinset.biUnion (fun T => (T \ V_γ).biUnion
        (fun a => (T.erase a).image (fun b => (T, a, b))))
    have hToFin : tris_dc.toFinset = Triples.image (fun q => mkTri q.1 q.2.1 q.2.2) := by
      ext f
      simp only [Triples, List.mem_toFinset, hMem_tris_dc, ValidTriple, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨T, a, b, ⟨hT, haT, haV, hbT, hba⟩, rfl⟩
        exact ⟨(T, a, b), ⟨T, hT, a, ⟨haT, haV⟩, b, ⟨hba, hbT⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨T, a, b⟩, ⟨T', hT', a', ⟨haT, haV⟩, b', ⟨hba, hbT⟩, hEq⟩, rfl⟩
        injection hEq with h1 h2; injection h2 with h2a h2b
        subst T'; subst a'; subst b'
        exact ⟨T, a, b, ⟨hT', haT, haV, hbT, hba⟩, rfl⟩
    rw [hToFin, Finset.card_image_of_injOn]
    · dsimp only [Triples]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hTc : T.card = 3 := hD_card3 T (List.mem_toFinset.mp hT)
        rw [Finset.card_biUnion]
        · have hInner : ∀ a ∈ T \ V_γ, ((T.erase a).image (fun b => (T, a, b))).card = 2 := by
            intro a ha
            rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by injection h with _ h2; injection h2),
              Finset.card_erase_of_mem (Finset.mem_sdiff.mp ha).1, hTc]
          rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro a₁ _ a₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro q hq₁ hq₂
          rcases Finset.mem_image.mp hq₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hq₂ with ⟨_, _, hEq⟩
          injection hEq with _ h2; injection h2 with ha _; exact hne ha.symm
      · intro T₁ _ T₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro q hq₁ hq₂
        simp only [Finset.mem_biUnion, Finset.mem_image] at hq₁ hq₂
        rcases hq₁ with ⟨_, _, _, _, rfl⟩
        rcases hq₂ with ⟨_, _, _, _, hEq⟩
        injection hEq with h1 _; exact hne h1.symm
    · rintro ⟨T₁, a₁, b₁⟩ hq₁ ⟨T₂, a₂, b₂⟩ hq₂ hEq
      simp only [Triples, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset,
        Finset.mem_sdiff, Finset.mem_image, Finset.mem_erase] at hq₁ hq₂
      rcases hq₁ with ⟨T₁', hT₁, a₁', ⟨ha₁, ha₁V⟩, b₁', ⟨hb₁a, hb₁⟩, hE₁⟩
      rcases hq₂ with ⟨T₂', hT₂, a₂', ⟨ha₂, ha₂V⟩, b₂', ⟨hb₂a, hb₂⟩, hE₂⟩
      injection hE₁ with h1a h1b; injection h1b with h1c h1d; subst T₁'; subst a₁'; subst b₁'
      injection hE₂ with h2a h2b; injection h2b with h2c h2d; subst T₂'; subst a₂'; subst b₂'
      rcases hParam_rec ⟨hT₁, ha₁, ha₁V, hb₁, hb₁a⟩ ⟨hT₂, ha₂, ha₂V, hb₂, hb₂a⟩ hEq with ⟨rfl, rfl, rfl⟩
      rfl

  have hP23_card : P_23.card + E_γ.card = 3 * F_D := by
    let All_23 : Finset (Finset (Fin N) × Finset (Fin N)) :=
      D.toFinset.biUnion (fun T => (T.powersetCard 2).image (fun e => (e, T)))
    have hAll_card : All_23.card = 3 * F_D := by
      dsimp only [All_23]
      rw [Finset.card_biUnion]
      · have hEach : ∀ T ∈ D.toFinset, ((T.powersetCard 2).image (fun e => (e, T))).card = 3 := by
          intro T hT
          rw [Finset.card_image_of_injective _ (fun e₁ e₂ h => by injection h),
            Finset.card_powersetCard, hD_card3 T (List.mem_toFinset.mp hT)]
          decide
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, hFD_eq, mul_comm]
      · intro T₁ _ T₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
        injection hEq with _ h2; exact hne h2.symm
    let Q_neg := All_23.filter (fun p => ¬ (p.1 ⊆ V_γ))
    let Q_pos := All_23.filter (fun p => p.1 ⊆ V_γ)
    have hQ_part : All_23 = Q_neg ∪ Q_pos := by
      ext p; simp only [Q_neg, Q_pos, Finset.mem_union, Finset.mem_filter]; tauto
    have hQ_disj : Disjoint Q_neg Q_pos := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hQneg_eq : Q_neg = P_23 := by
      ext ⟨e, T⟩
      simp only [Q_neg, All_23, P_23, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
        Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨T', hT', e', ⟨he'T, he'2⟩, hEq⟩, hns⟩
        injection hEq with h1 h2; subst e'; subst T'
        have hTc : T.card = 3 := hD_card3 T hT'
        have he_act : e ∈ S_act := by
          rw [hMem_S_act]
          exact ⟨Finset.card_pos.mp (by omega), ⟨T, hT', he'T⟩, hns⟩
        have hT_act : T ∈ S_act := by
          rw [hMem_S_act]
          exact ⟨Finset.card_pos.mp (by omega), ⟨T, hT', Finset.Subset.rfl⟩, hNoTri T hT'⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he_act, hT_act⟩,
          Finset.ssubset_iff_subset_ne.mpr ⟨he'T, fun h => ?_⟩⟩, he'2, hTc⟩
        dsimp only at h
        have hc := congrArg Finset.card h; omega
      · rintro ⟨hp, he2, _⟩
        rcases hP2_cases hp with ⟨hc1, _⟩ | ⟨hc1, _⟩ | ⟨_, _, _, hTD, heT⟩
        · omega
        · omega
        · have he_act : e ∈ S_act := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          exact ⟨⟨T, hTD, e, ⟨heT, he2⟩, rfl⟩, ((hMem_S_act e).mp he_act).2.2⟩
    have hQpos_img : E_γ = Q_pos.image Prod.fst := by
      ext e
      simp only [E_γ, Q_pos, All_23, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨he2, T, hT, heT⟩, heV⟩
        exact ⟨(e, T), ⟨⟨T, hT, e, ⟨heT, he2⟩, rfl⟩, heV⟩, rfl⟩
      · rintro ⟨⟨e', T⟩, ⟨⟨T', hT', e'', ⟨heT, he2⟩, hEq⟩, heV⟩, rfl⟩
        injection hEq with h1 h2; subst e''; subst T'
        exact ⟨⟨he2, T, hT', heT⟩, heV⟩
    have hQpos_inj : Set.InjOn (Prod.fst : Finset (Fin N) × Finset (Fin N) → Finset (Fin N))
        (↑Q_pos : Set (Finset (Fin N) × Finset (Fin N))) := by
      rintro ⟨e₁, T₁⟩ hp₁ ⟨e₂, T₂⟩ hp₂ hEq
      dsimp only at hEq; subst e₂
      simp only [Q_pos, All_23, Finset.mem_coe, Finset.mem_filter, Finset.mem_biUnion,
        List.mem_toFinset, Finset.mem_image, Finset.mem_powersetCard] at hp₁ hp₂
      rcases hp₁ with ⟨⟨T₁'', hT₁', e₁'', ⟨heT₁, he2⟩, hE₁⟩, heV⟩
      rcases hp₂ with ⟨⟨T₂'', hT₂', e₂'', ⟨heT₂, _⟩, hE₂⟩, _⟩
      injection hE₁ with h1a h1b; subst e₁''; subst T₁''
      injection hE₂ with h2a h2b; subst e₂''; subst T₂''
      have he_edge : e₁ ∈ surf2Edges N D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, T₁, hT₁', heT₁⟩
      have he_bdry : e₁ ∈ surf2BdryEdges N D := hNoIntEdge e₁ he_edge heV
      have hlen1 : (D.filter (fun T => decide (e₁ ⊆ T))).length = 1 :=
        (Finset.mem_filter.mp he_bdry).2
      rw [hFilter_len_eq_card D _ hD_nodup] at hlen1
      have hle1 : (D.toFinset.filter (fun T => e₁ ⊆ T)).card ≤ 1 := hlen1.le
      have hm1 : T₁ ∈ D.toFinset.filter (fun T => e₁ ⊆ T) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hT₁', heT₁⟩
      have hm2 : T₂ ∈ D.toFinset.filter (fun T => e₁ ⊆ T) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hT₂', heT₂⟩
      exact Prod.ext rfl (Finset.card_le_one.mp hle1 T₁ hm1 T₂ hm2)
    have hQpos_card : Q_pos.card = E_γ.card := by
      rw [hQpos_img, Finset.card_image_of_injOn hQpos_inj]
    rw [← hQneg_eq, ← hQpos_card, ← Finset.card_union_of_disjoint hQ_disj, ← hQ_part, hAll_card]

  
  have hHandshake : ∀ u ∈ V_γ, d_D u + 1 = deg_D u := by
    intro u hu
    have hu_vert : u ∈ surf2Verts N D := hSub hu
    have hu_bdry : ∃ e ∈ surf2BdryEdges N D, u ∈ e := hNoIntVert u hu
    let lkEdges := (D.filter (fun T => decide (u ∈ T))).map (fun T => T \ {u})
    let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
    obtain ⟨hV1_card, hDeg12⟩ := (hD_links u hu_vert).2.1 hu_bdry
    obtain ⟨hMem_u, _, _⟩ := hLink_props N D u
    
    have hVerts_deg : lkVerts.card = deg_D u := by
      have hImg : (surf2Edges N D).filter (fun e => u ∈ e) =
          lkVerts.image (fun w => ({u, w} : Finset (Fin N))) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨he_edge, hue⟩
          have he2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
          have hEr1 : (e.erase u).card = 1 := by rw [Finset.card_erase_of_mem hue, he2]
          rcases Finset.card_eq_one.mp hEr1 with ⟨w, hw_eq⟩
          have hw_er : w ∈ e.erase u := by rw [hw_eq]; simp
          have hwu : w ≠ u := (Finset.mem_erase.mp hw_er).1
          have he_uw : ({u, w} : Finset (Fin N)) = e := by
            calc ({u, w} : Finset (Fin N)) = insert u {w} := rfl
              _ = insert u (e.erase u) := by rw [← hw_eq]
              _ = e := Finset.insert_erase hue
          exact ⟨w, (hMem_u w).mpr ⟨hwu, by rwa [he_uw]⟩, he_uw⟩
        · rintro ⟨w, hw_lk, rfl⟩
          exact ⟨((hMem_u w).mp hw_lk).2, by simp⟩
      dsimp only [deg_D]
      rw [hImg, Finset.card_image_of_injective _ (hPair_inj u)]
    
    have hLkEdges_nodup : lkEdges.Nodup := by
      dsimp only [lkEdges]
      have hnd_f : (D.filter (fun T => decide (u ∈ T))).Nodup := hD_nodup.filter _
      rw [List.nodup_map_iff_inj_on hnd_f]
      intro T₁ hT₁ T₂ hT₂ hEq
      simp only [List.mem_filter, decide_eq_true_eq] at hT₁ hT₂
      have hIns : ∀ {T : Finset (Fin N)}, u ∈ T → insert u (T \ {u}) = T := by
        intro T huT
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hx, _⟩)
          · exact huT
          · exact hx
        · intro hx
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hx, hxu⟩
      calc T₁ = insert u (T₁ \ {u}) := (hIns hT₁.2).symm
        _ = insert u (T₂ \ {u}) := by rw [hEq]
        _ = T₂ := hIns hT₂.2
    have hLkEdges_card : lkEdges.toFinset.card = d_D u := by
      rw [List.toFinset_card_of_nodup hLkEdges_nodup]
      dsimp only [lkEdges, d_D]
      rw [List.length_map]
      exact hFilter_len_eq_card D (fun T => u ∈ T) hD_nodup
    
    let incSum : ℕ := ∑ w ∈ lkVerts, ∑ s ∈ lkEdges.toFinset, if w ∈ s then 1 else 0
    let V1 := lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)
    let V2 := lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 2)
    have hV_part : lkVerts = V1 ∪ V2 := by
      ext w
      simp only [V1, V2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        rcases hDeg12 w hw with h1 | h2
        · exact Or.inl ⟨hw, h1⟩
        · exact Or.inr ⟨hw, h2⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hV_disj : Disjoint V1 V2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hDeg_split : deg_D u = 2 + V2.card := by
      rw [← hVerts_deg, hV_part, Finset.card_union_of_disjoint hV_disj, hV1_card]
    have hRow_sum : incSum = 2 + 2 * V2.card := by
      have hRow : ∀ w ∈ lkVerts,
          (∑ s ∈ lkEdges.toFinset, if w ∈ s then 1 else 0) =
            (lkEdges.filter (fun s => decide (w ∈ s))).length := by
        intro w _
        rw [← Finset.card_filter, ← hFilter_len_eq_card lkEdges (fun s => w ∈ s) hLkEdges_nodup]
      dsimp only [incSum]
      rw [Finset.sum_congr rfl hRow, hV_part, Finset.sum_union hV_disj]
      have hSumV1 : ∑ w ∈ V1, (lkEdges.filter (fun s => decide (w ∈ s))).length = 2 := by
        have h1 : ∀ w ∈ V1, (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 :=
          fun w hw => (Finset.mem_filter.mp hw).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hV1_card]
      have hSumV2 : ∑ w ∈ V2, (lkEdges.filter (fun s => decide (w ∈ s))).length = 2 * V2.card := by
        have h2 : ∀ w ∈ V2, (lkEdges.filter (fun s => decide (w ∈ s))).length = 2 :=
          fun w hw => (Finset.mem_filter.mp hw).2
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hSumV1, hSumV2]
    have hCol_sum : incSum = 2 * d_D u := by
      dsimp only [incSum]
      rw [Finset.sum_comm]
      have hCol : ∀ s ∈ lkEdges.toFinset, (∑ w ∈ lkVerts, if w ∈ s then 1 else 0) = 2 := by
        intro s hs
        rw [List.mem_toFinset] at hs
        have hs_sub : s ⊆ lkVerts := by
          intro w hws
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hws⟩
        have hFilt : lkVerts.filter (fun w => w ∈ s) = s := by
          ext w; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hs_sub h, h⟩⟩
        rw [← Finset.card_filter, hFilt]
        simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs
        rcases hs with ⟨T, ⟨hT, huT⟩, rfl⟩
        have hEq_er : T \ {u} = T.erase u := by ext x; simp [and_comm]
        rw [hEq_er, Finset.card_erase_of_mem huT, hD_card3 T hT]
      rw [Finset.sum_congr rfl hCol, Finset.sum_const, smul_eq_mul, hLkEdges_card, mul_comm]
    omega

  have hSum_handshake : (∑ u ∈ V_γ, d_D u) + V_γ.card = ∑ u ∈ V_γ, deg_D u := by
    have h1 : ∑ u ∈ V_γ, deg_D u = ∑ u ∈ V_γ, (d_D u + 1) :=
      Finset.sum_congr rfl fun u hu => (hHandshake u hu).symm
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

  
  have hChi_dc : ((surf2Verts M tris_dc).card : ℤ) - ((surf2Edges M tris_dc).card : ℤ) +
      (tris_dc.length : ℤ) = 1 := by
    have hD_chi' : (V_D : ℤ) - (E_D : ℤ) + (F_D : ℤ) = 1 := hD_chi
    omega

  refine ⟨tris_dc,
    ⟨hDc_ne, hDc_nodup, hDc_card3, hDc_edgeDeg, hDc_links, hDc_conn, hDc_bdryNe⟩,
    hChi_dc, hAlt_eq_chi.trans hChi_dc, hCarrier_eq⟩


theorem sd2_poset_link_disks_and_euler_one : ∀ (hWind : WindingEngineSpec)
      (hPunc : PuncturedCubeChartSpec)
      (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
        IsOrientedTriSurf2 S →
        (let S' := cutSurfByPlanes planes S;
         (S ≠ [] → S' ≠ []) ∧
         IsOrientedTriSurf2 S' ∧
         annSurfCarrier S' = annSurfCarrier S ∧
         annBdryCarrier S' = annBdryCarrier S ∧
         annNegTwoChi S' = annNegTwoChi S ∧
         (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
         (∀ t' ∈ S', ∀ p ∈ planes,
           (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
      (hMeisters : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris ∧
          (ε = 1 →
            ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
              ParabolaHomeoData Q tris uTris Φ))
      (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ),
      Continuous h_tilde →
      Function.Injective h_tilde →
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      IsSd2PosetLinkBundle K₀ V_S₀ S₀ sideOfSimp sgn :=
by
  intro _hWind _hPunc hCutPlanes _hMeisters
    h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn
    hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
    hSgn hBundle
  have hEulerLe1 : Simplicial2EulerLeOneProp := simplicial_2complex_f2_euler_le_one
  have hTK : PAOrientedToolkitProp := pa_oriented_open_map_and_chamber_toolkit
  obtain ⟨hTri3, hNo4, hVertInS0, hEdgeDeg, hVertGamma⟩ :=
    sd2_collar_rim_bdry_of_core_slit hTK hCutPlanes
      h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
      hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
      hBundle
  let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
  let W_core : Set R3 :=
    {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
  rcases hBundle with
    ⟨_, _, _, _, _, _, _, _, hLoc_K0,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     hSimp3_S0, hCoOri_uniq, hSide_val, hSide_mono, hLkConn_S0, _⟩
  have hCoOri_S0 : ∀ τ ∈ S₀, ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s ∧
        ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ := by
    intro τ hτ s hs
    obtain ⟨t₀, ⟨ht₀, hSub, hSide, hOut⟩, _⟩ := hCoOri_uniq τ hτ s hs
    exact ⟨t₀, ht₀, hSub, hSide, fun w hw => (hOut w hw).1⟩
  obtain ⟨hConj2, hChi3, hEdgeAll, hVertAll⟩ :=
    sd2_edge_and_vert_link_hemisphere_pre_disks W_core K₀ V_S₀ S₀ sideOfSimp sgn
      hLoc_K0 hSgn hTri3 hNo4 hVertInS0 hSimp3_S0 hCoOri_S0 hSide_val hSide_mono
      hLkConn_S0 hEdgeDeg hVertGamma
  have hVertDiskAndChi : ∀ v ∈ V_S₀,
      sd2PosetChi K₀ V_S₀ sideOfSimp sgn {v} = 1 ∧
      ∃ (tris_v : List (Finset (Fin (combSd K₀).n))) (cyc_v : List (Fin (combSd K₀).n)),
        IsCombDisk2 (combSd K₀).n tris_v ∧
        IsBdryCycleWalk2 (combSd K₀).n tris_v cyc_v ∧
        surf2Carrier (combSd K₀).n tris_v =
          {w₁ : Fin (combSd K₀).n → ℝ |
            ∃ β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn {v},
              w₁ ∈ simplexCarrier (combSd K₀).n β} := by
    intro v hv
    let D_pos := (K₀.tets.filter (fun t =>
      @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = 1)
        (Classical.propDecidable _))).map (fun t => tetFinset t \ {v})
    let D_neg := (K₀.tets.filter (fun t =>
      @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = -1)
        (Classical.propDecidable _))).map (fun t => tetFinset t \ {v})
    let D_sgn := (K₀.tets.filter (fun t =>
      @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
        (Classical.propDecidable _))).map (fun t => tetFinset t \ {v})
    let V_γ : Finset (Fin K₀.n) := (surf2Verts K₀.n D_sgn) ∩ V_S₀
    let S_act : Finset (Finset (Fin K₀.n)) :=
      (D_sgn.toFinset.biUnion (fun T => T.powerset.erase ∅)).filter (fun s => ¬ (s ⊆ V_γ))
    let rawChains : Finset (Finset (Finset (Fin K₀.n))) :=
      (S_act.powerset.erase ∅).filter (fun C => ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a)
    obtain ⟨hPre_pos, hPre_neg, hChi_sum, hNoTri, hNoIntEdge, hNoIntVert,
        ⟨ι_v, hInj_ι, hSimps_eq⟩⟩ := hVertAll v hv
    have hChi_sum' :
        (((surf2Verts K₀.n D_pos).card : ℤ) - ((surf2Edges K₀.n D_pos).card : ℤ) +
          (D_pos.length : ℤ)) +
        (((surf2Verts K₀.n D_neg).card : ℤ) - ((surf2Edges K₀.n D_neg).card : ℤ) +
          (D_neg.length : ℤ)) = 2 := hChi_sum
    have hLe_pos : ((surf2Verts K₀.n D_pos).card : ℤ) -
        ((surf2Edges K₀.n D_pos).card : ℤ) + (D_pos.length : ℤ) ≤ 1 :=
      (sd2_pre_disk2_euler_one_gives_disk2_and_cycle hEulerLe1 K₀.n D_pos hPre_pos).1
    have hLe_neg : ((surf2Verts K₀.n D_neg).card : ℤ) -
        ((surf2Edges K₀.n D_neg).card : ℤ) + (D_neg.length : ℤ) ≤ 1 :=
      (sd2_pre_disk2_euler_one_gives_disk2_and_cycle hEulerLe1 K₀.n D_neg hPre_neg).1
    have hEq_pos : ((surf2Verts K₀.n D_pos).card : ℤ) -
        ((surf2Edges K₀.n D_pos).card : ℤ) + (D_pos.length : ℤ) = 1 := by omega
    have hEq_neg : ((surf2Verts K₀.n D_neg).card : ℤ) -
        ((surf2Edges K₀.n D_neg).card : ℤ) + (D_neg.length : ℤ) = 1 := by omega
    have hDisk_Dsgn : IsCombDisk2 K₀.n D_sgn := by
      rcases hSgn with h1 | hm1
      · have hEqD : D_sgn = D_pos := by dsimp only [D_sgn, D_pos]; subst h1; rfl
        rw [hEqD]
        exact ((sd2_pre_disk2_euler_one_gives_disk2_and_cycle
          hEulerLe1 K₀.n D_pos hPre_pos).2 hEq_pos).1
      · have hEqD : D_sgn = D_neg := by dsimp only [D_sgn, D_neg]; subst hm1; rfl
        rw [hEqD]
        exact ((sd2_pre_disk2_euler_one_gives_disk2_and_cycle
          hEulerLe1 K₀.n D_neg hPre_neg).2 hEq_neg).1
    obtain ⟨tris_v, hPre_v, hChi_v, hPosetChi_v, hCar_v⟩ :=
      sd2_derived_complement_pre_disk2_and_chi K₀.n (combSd K₀).n D_sgn V_γ ι_v
        hDisk_Dsgn Finset.inter_subset_left hNoTri hNoIntEdge hNoIntVert hInj_ι
    obtain ⟨hDisk_v, ⟨cyc_v, hCyc_v⟩⟩ :=
      (sd2_pre_disk2_euler_one_gives_disk2_and_cycle
        hEulerLe1 (combSd K₀).n tris_v hPre_v).2 hChi_v
    have hChi_one : sd2PosetChi K₀ V_S₀ sideOfSimp sgn {v} = 1 := by
      unfold sd2PosetChi
      rw [hSimps_eq]
      exact hPosetChi_v
    refine ⟨hChi_one, tris_v, cyc_v, hDisk_v, hCyc_v, ?_⟩
    rw [hSimps_eq]
    exact hCar_v
  refine ⟨?_, hConj2, fun e he he_sub he2 => (hEdgeAll e he he_sub he2).2,
    fun v hv => (hVertDiskAndChi v hv).2⟩
  intro σ hσ hσ_sub
  have hσ_ne : σ.Nonempty := by
    rcases Finset.mem_biUnion.mp hσ with ⟨t, _, hmem⟩
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hmem).1
  have hCard_pos : 0 < σ.card := Finset.card_pos.mpr hσ_ne
  have hCard_le : σ.card ≤ 3 := hNo4 σ hσ hσ_sub
  have hCases : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
  rcases hCases with h1 | h2 | h3
  · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
    have hv : v ∈ V_S₀ := Finset.singleton_subset_iff.mp hσ_sub
    exact (hVertDiskAndChi v hv).1
  · exact (hEdgeAll σ hσ hσ_sub h2).1
  · exact hChi3 σ hσ hσ_sub h3


theorem oriented_tri_surf_double_edge_euler_eq : (∀ S : List AnnTri3, IsOrientedTriSurf2 S →
      annNegTwoChi S = -2 * (((sd2AnnVertFinset S).card : ℤ) -
        ((annUndirEdges S).card : ℤ) + ((sd2AnnTriFinset S).card : ℤ))) ∧
    (∀ (W_core F_core : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
       (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n)),
      IsLocalCombMan3 W_core K₀ →
      Set.InjOn K₀.geomMap K₀.carrier →
      (∀ s ∈ combManSimps K₀, s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F_core) →
      (∀ τ ∈ S₀, ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀) →
      (let S_base : List AnnTri3 := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2));
       IsOrientedTriSurf2 S_base →
       annSurfCarrier S_base = F_core →
       (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) ∧
       ∑ σ ∈ (combManSimps K₀).filter (fun σ => σ ⊆ V_S₀), (-1 : ℤ) ^ (σ.card - 1) =
         (((sd2AnnVertFinset S_base).card : ℤ) -
           ((annUndirEdges S_base).card : ℤ) + ((sd2AnnTriFinset S_base).card : ℤ)))) :=
by
  classical
  have hTriNe : ∀ S : List AnnTri3, IsOrientedTriSurf2 S →
      ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro S hOri t ht
    have hnc := hOri.2.2.1 t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hnc
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
        ext x; simp [h]
      rw [hset]
      exact collinear_pair ℝ t.2.1 t.2.2
    · intro h
      apply hnc
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        ext x; simp [h]
      rw [hset]
      exact collinear_pair ℝ t.1 t.2.2
    · intro h
      apply hnc
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        ext x; simp [h]; tauto
      rw [hset]
      exact collinear_pair ℝ t.1 t.2.1
  have hDirEdgeNe : ∀ S : List AnnTri3, IsOrientedTriSurf2 S →
      ∀ e ∈ annDirEdges S, e.1 ≠ e.2 := by
    intro S hOri e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
    obtain ⟨h12, h23, h31⟩ := hTriNe S hOri t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl
    · exact h12
    · exact h23
    · exact h31
  have hDirLen : ∀ S : List AnnTri3, (annDirEdges S).length = 3 * S.length := by
    intro S
    induction S with
    | nil => rfl
    | cons t ts ih =>
      simp only [annDirEdges, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  have hCardTri : ∀ S : List AnnTri3, S.Nodup → (sd2AnnTriFinset S).card = S.length := by
    intro S hnd
    unfold sd2AnnTriFinset
    exact List.toFinset_card_of_nodup hnd
  have hCardVerts : ∀ S : List AnnTri3, (sd2AnnVertFinset S).card = (annSurfVerts S).length := by
    intro S
    have hnd : (annSurfVerts S).Nodup := by
      unfold annSurfVerts
      exact @List.nodup_dedup R3 (Classical.decEq R3) _
    unfold sd2AnnVertFinset
    exact List.toFinset_card_of_nodup hnd
  refine ⟨?_, ?_⟩
  · intro S hOri
    let D : Finset (R3 × R3) := (annDirEdges S).toFinset
    let B : Finset (R3 × R3) := (annBdryEdges S).toFinset
    let U_dir : Finset (R3 × R3) := D ∪ D.image Prod.swap
    let π : R3 × R3 → Finset R3 := fun x => ({x.1, x.2} : Finset R3)
    have hD_card : D.card = 3 * S.length := by
      dsimp only [D]
      rw [List.toFinset_card_of_nodup hOri.2.1, hDirLen]
    have hB_card : B.card = (annBdryEdges S).length := by
      dsimp only [B]
      exact List.toFinset_card_of_nodup (hOri.2.1.filter _)
    have hMemB : ∀ x : R3 × R3, x ∈ B ↔ x ∈ D ∧ Prod.swap x ∉ D := by
      intro x
      simp only [B, D, annBdryEdges, List.mem_toFinset, List.mem_filter]
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      rfl
    have hU_eq : U_dir = D ∪ B.image Prod.swap := by
      ext x
      simp only [U_dir, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (hxD | ⟨a, haD, rfl⟩)
        · exact Or.inl hxD
        · by_cases hxD : Prod.swap a ∈ D
          · exact Or.inl hxD
          · right
            refine ⟨a, (hMemB a).mpr ⟨haD, hxD⟩, rfl⟩
      · rintro (hxD | ⟨a, haB, rfl⟩)
        · exact Or.inl hxD
        · exact Or.inr ⟨a, ((hMemB a).mp haB).1, rfl⟩
    have hDisj : Disjoint D (B.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro x hxD hxB
      rcases Finset.mem_image.mp hxB with ⟨a, haB, rfl⟩
      exact ((hMemB a).mp haB).2 hxD
    have hU_card1 : U_dir.card = 3 * S.length + (annBdryEdges S).length := by
      rw [hU_eq, Finset.card_union_of_disjoint hDisj,
        Finset.card_image_of_injective B Prod.swap_injective, hD_card, hB_card]
    have hU_ne : ∀ x ∈ U_dir, x.1 ≠ x.2 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxD | hxS
      · exact hDirEdgeNe S hOri x (List.mem_toFinset.mp hxD)
      · rcases Finset.mem_image.mp hxS with ⟨a, haD, rfl⟩
        exact (hDirEdgeNe S hOri a (List.mem_toFinset.mp haD)).symm
    have hUndir_eq : annUndirEdges S = D.image π := rfl
    have hMaps : Set.MapsTo π (U_dir : Set (R3 × R3)) (annUndirEdges S : Set (Finset R3)) := by
      intro x hx
      simp only [Finset.mem_coe, hUndir_eq] at hx ⊢
      rcases Finset.mem_union.mp hx with hxD | hxS
      · exact Finset.mem_image_of_mem π hxD
      · rcases Finset.mem_image.mp hxS with ⟨a, haD, rfl⟩
        rw [show π (Prod.swap a) = π a from Finset.pair_comm a.2 a.1]
        exact Finset.mem_image_of_mem π haD
    have hFib : ∀ s ∈ annUndirEdges S, ({x ∈ U_dir | π x = s}).card = 2 := by
      intro s hs
      rw [hUndir_eq] at hs
      rcases Finset.mem_image.mp hs with ⟨e, heD, rfl⟩
      have he_ne : e.1 ≠ e.2 := hDirEdgeNe S hOri e (List.mem_toFinset.mp heD)
      have hswap_ne : e ≠ Prod.swap e := fun h => he_ne (congr_arg Prod.fst h)
      have hfib_eq : ({x ∈ U_dir | π x = π e}) = {e, Prod.swap e} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxU, hπ⟩
          have hx_ne : x.1 ≠ x.2 := hU_ne x hxU
          have hx1 : x.1 = e.1 ∨ x.1 = e.2 := by
            have hm : x.1 ∈ π x := by simp [π]
            rw [hπ] at hm
            simpa [π] using hm
          have hx2 : x.2 = e.1 ∨ x.2 = e.2 := by
            have hm : x.2 ∈ π x := by simp [π]
            rw [hπ] at hm
            simpa [π] using hm
          rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hx_ne
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)
          · exact absurd (h1.trans h2.symm) hx_ne
        · rintro (rfl | rfl)
          · exact ⟨Finset.mem_union_left _ heD, rfl⟩
          · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ heD),
              Finset.pair_comm e.2 e.1⟩
      rw [hfib_eq, Finset.card_pair hswap_ne]
    have hU_card2 : U_dir.card = 2 * (annUndirEdges S).card := by
      rw [Finset.card_eq_sum_card_fiberwise hMaps, Finset.sum_congr rfl hFib,
        Finset.sum_const, smul_eq_mul]
      omega
    have hEdgeRel : 3 * S.length + (annBdryEdges S).length = 2 * (annUndirEdges S).card :=
      hU_card1.symm.trans hU_card2
    unfold annNegTwoChi
    rw [hCardTri S hOri.1, hCardVerts S]
    omega
  · intro W_core F_core K₀ V_S₀ S₀ hMan hInj hFull hTet S_base hOri_Sbase hCar
    let ψ : AnnTri3 → Finset R3 := fun t => {t.1, t.2.1, t.2.2}
    let K_base : Finset (Finset R3) :=
      (sd2AnnTriFinset S_base).biUnion (fun t => (ψ t).powerset.erase ∅)
    have hBasisMem : ∀ v : Fin K₀.n, Pi.single v (1 : ℝ) ∈ simplexCarrier K₀.n {v} := by
      intro v
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases h : i = v
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro i _ hne; exact Pi.single_eq_of_ne hne 1
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro i hi
        simp only [Finset.mem_singleton] at hi
        exact Pi.single_eq_of_ne hi 1
    have hCarrierMono : ∀ {s₁ s₂ : Finset (Fin K₀.n)}, s₁ ⊆ s₂ →
        simplexCarrier K₀.n s₁ ⊆ simplexCarrier K₀.n s₂ := by
      intro s₁ s₂ hsub w hw
      exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs₁ => hi (hsub hs₁))⟩
    have hGeomBasis : ∀ v : Fin K₀.n, K₀.geomMap (Pi.single v (1 : ℝ)) = K₀.pos v := by
      intro v
      unfold CombMan3.geomMap
      rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have hBasisInCarrier : ∀ v : Fin K₀.n, Pi.single v (1 : ℝ) ∈ K₀.carrier := by
      intro v
      obtain ⟨t, ht, hv⟩ := hMan.2.2.1 v
      exact ⟨t, ht, hCarrierMono (Finset.singleton_subset_iff.mpr hv) (hBasisMem v)⟩
    have hPos_inj : Function.Injective K₀.pos := by
      intro u v huv
      have hgeom : K₀.geomMap (Pi.single u (1 : ℝ)) = K₀.geomMap (Pi.single v (1 : ℝ)) := by
        rw [hGeomBasis u, hGeomBasis v, huv]
      have heq := hInj (hBasisInCarrier u) (hBasisInCarrier v) hgeom
      have eval_u := congr_fun heq u
      simp only [Pi.single_eq_same] at eval_u
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at eval_u
      norm_num at eval_u
    have hTriCarrierEq : ∀ τ : Fin K₀.n × Fin K₀.n × Fin K₀.n,
        K₀.geomMap '' simplexCarrier K₀.n (dTriFinset τ) =
          annTriSet (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) := by
      intro τ
      apply Set.Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        have hsum_eq : ∑ i ∈ dTriFinset τ, w i = 1 := by
          rw [← hw.2.1]
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
        have hgeom_eq : K₀.geomMap w = (dTriFinset τ).centerMass w K₀.pos := by
          unfold CombMan3.geomMap Finset.centerMass
          rw [hsum_eq, inv_one, one_smul]
          exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
            rw [hw.2.2 i hi, zero_smul])).symm
        rw [hgeom_eq]
        apply Finset.centerMass_mem_convexHull (dTriFinset τ)
        · intro i _; exact hw.1 i
        · rw [hsum_eq]; exact zero_lt_one
        · intro i hi
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> simp
      · apply convexHull_min
        · intro y hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl
          · exact ⟨Pi.single τ.1 1,
              hCarrierMono (by simp [dTriFinset]) (hBasisMem τ.1), hGeomBasis τ.1⟩
          · exact ⟨Pi.single τ.2.1 1,
              hCarrierMono (by simp [dTriFinset]) (hBasisMem τ.2.1), hGeomBasis τ.2.1⟩
          · exact ⟨Pi.single τ.2.2 1,
              hCarrierMono (by simp [dTriFinset]) (hBasisMem τ.2.2), hGeomBasis τ.2.2⟩
        · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
          refine ⟨a • w₁ + b • w₂, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro i
            exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
          · intro i hi
            simp [hw₁.2.2 i hi, hw₂.2.2 i hi]
          · unfold CombMan3.geomMap
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
              Finset.sum_add_distrib, ← Finset.smul_sum]
    have hBaryMem : ∀ σ : Finset (Fin K₀.n), σ.Nonempty →
        simpBarycenter K₀.n σ ∈ simplexCarrier K₀.n σ ∧
        ∀ i ∈ σ, 0 < simpBarycenter K₀.n σ i := by
      intro σ hσ_ne
      have hc_pos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hσ_ne)
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        unfold simpBarycenter
        split_ifs
        · exact div_nonneg zero_le_one (le_of_lt hc_pos)
        · exact le_rfl
      · have hsub : ∑ i : Fin K₀.n, simpBarycenter K₀.n σ i =
            ∑ i ∈ σ, simpBarycenter K₀.n σ i :=
          (Finset.sum_subset (Finset.subset_univ σ) (fun i _ hi => by
            simp [simpBarycenter, hi])).symm
        rw [hsub]
        have hcongr : ∑ i ∈ σ, simpBarycenter K₀.n σ i = ∑ _i ∈ σ, (1 : ℝ) / (σ.card : ℝ) :=
          Finset.sum_congr rfl (fun i hi => by simp [simpBarycenter, hi])
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hc_pos)]
      · intro i hi
        simp [simpBarycenter, hi]
      · intro i hi
        simp only [simpBarycenter, hi, ↓reduceIte]
        exact div_pos zero_lt_one hc_pos
    let S₀_simps : Finset (Finset (Fin K₀.n)) :=
      (combManSimps K₀).filter (fun σ => σ ⊆ V_S₀)
    have hMemCombSimps : ∀ s : Finset (Fin K₀.n),
        s ∈ combManSimps K₀ ↔ s.Nonempty ∧ ∃ t ∈ K₀.tets, s ⊆ tetFinset t := by
      intro s
      simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
        Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
      tauto
    have hSimpsIff : ∀ σ : Finset (Fin K₀.n),
        σ ∈ S₀_simps ↔ σ.Nonempty ∧ ∃ τ ∈ S₀, σ ⊆ dTriFinset τ := by
      intro σ
      simp only [S₀_simps, Finset.mem_filter]
      constructor
      · rintro ⟨hσ_mem, hσ_sub⟩
        obtain ⟨hσ_ne, t, ht, hσ_tet⟩ := (hMemCombSimps σ).mp hσ_mem
        refine ⟨hσ_ne, ?_⟩
        obtain ⟨hb_mem, hb_pos⟩ := hBaryMem σ hσ_ne
        have hb_car : simpBarycenter K₀.n σ ∈ K₀.carrier :=
          ⟨t, ht, hCarrierMono hσ_tet hb_mem⟩
        have hgb_F : K₀.geomMap (simpBarycenter K₀.n σ) ∈ F_core :=
          (hFull σ hσ_mem).mp hσ_sub (Set.mem_image_of_mem _ hb_mem)
        rw [← hCar] at hgb_F
        rcases hgb_F with ⟨t_img, ht_img, hgb_tri⟩
        rcases List.mem_map.mp ht_img with ⟨τ, hτ, rfl⟩
        rw [← hTriCarrierEq τ] at hgb_tri
        rcases hgb_tri with ⟨w, hw_mem, hw_eq⟩
        obtain ⟨t₀, ht₀, hτ_tet⟩ := hTet τ hτ
        have hw_car : w ∈ K₀.carrier := ⟨t₀, ht₀, hCarrierMono hτ_tet hw_mem⟩
        have hwb : w = simpBarycenter K₀.n σ := hInj hw_car hb_car hw_eq
        refine ⟨τ, hτ, ?_⟩
        intro i hi
        by_contra hi_not
        have hw0 : w i = 0 := hw_mem.2.2 i hi_not
        rw [hwb] at hw0
        linarith [hb_pos i hi]
      · rintro ⟨hσ_ne, τ, hτ, hσ_τ⟩
        obtain ⟨t₀, ht₀, hτ_tet⟩ := hTet τ hτ
        have hσ_mem : σ ∈ combManSimps K₀ :=
          (hMemCombSimps σ).mpr ⟨hσ_ne, t₀, ht₀, hσ_τ.trans hτ_tet⟩
        refine ⟨hσ_mem, (hFull σ hσ_mem).mpr ?_⟩
        intro y hy
        have hy_tri : y ∈ annTriSet (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) := by
          rw [← hTriCarrierEq τ]
          exact Set.image_mono (hCarrierMono hσ_τ) hy
        rw [← hCar]
        exact ⟨(K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2), List.mem_map_of_mem hτ, hy_tri⟩
    refine ⟨?_, ?_⟩
    · intro σ hσ_mem hσ_sub
      obtain ⟨_, τ, _, hσ_τ⟩ := (hSimpsIff σ).mp (Finset.mem_filter.mpr ⟨hσ_mem, hσ_sub⟩)
      have h1 : σ.card ≤ (dTriFinset τ).card := Finset.card_le_card hσ_τ
      dsimp only [dTriFinset] at h1
      have h2 := Finset.card_insert_le τ.1 ({τ.2.1, τ.2.2} : Finset (Fin K₀.n))
      have h3 := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin K₀.n))
      rw [Finset.card_singleton] at h3
      omega
    · have hKbase_eq : K_base = S₀_simps.image (fun σ => σ.image K₀.pos) := by
        ext A
        simp only [K_base, sd2AnnTriFinset, Finset.mem_biUnion, List.mem_toFinset,
          Finset.mem_erase, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨t, ht_Sbase, hA_ne, hA_sub⟩
          rcases List.mem_map.mp ht_Sbase with ⟨τ, hτ, rfl⟩
          have hIm_τ : (dTriFinset τ).image K₀.pos = ψ (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) := by
            simp [dTriFinset, ψ]
          let σ : Finset (Fin K₀.n) := (dTriFinset τ).filter (fun j => K₀.pos j ∈ A)
          have hσ_im : σ.image K₀.pos = A := by
            ext y
            simp only [σ, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨j, ⟨_, hjA⟩, rfl⟩; exact hjA
            · intro hyA
              have hy_ψ : y ∈ (dTriFinset τ).image K₀.pos := by
                rw [hIm_τ]; exact hA_sub hyA
              rcases Finset.mem_image.mp hy_ψ with ⟨j, hj, rfl⟩
              exact ⟨j, ⟨hj, hyA⟩, rfl⟩
          have hσ_ne : σ.Nonempty := by
            have hIm_ne : (σ.image K₀.pos).Nonempty := by
              rw [hσ_im]
              exact Finset.nonempty_iff_ne_empty.mpr hA_ne
            exact Finset.image_nonempty.mp hIm_ne
          exact ⟨σ, (hSimpsIff σ).mpr ⟨hσ_ne, τ, hτ, Finset.filter_subset _ _⟩, hσ_im⟩
        · rintro ⟨σ, hσ_mem, rfl⟩
          obtain ⟨hσ_ne, τ, hτ, hσ_τ⟩ := (hSimpsIff σ).mp hσ_mem
          refine ⟨(K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2), List.mem_map_of_mem hτ,
            Finset.nonempty_iff_ne_empty.mp (hσ_ne.image K₀.pos), ?_⟩
          calc σ.image K₀.pos
              ⊆ (dTriFinset τ).image K₀.pos := Finset.image_subset_image hσ_τ
            _ = ψ (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2) := by simp [dTriFinset, ψ]
      have hSumPush : ∑ σ ∈ S₀_simps, (-1 : ℤ) ^ (σ.card - 1) =
          ∑ A ∈ K_base, (-1 : ℤ) ^ (A.card - 1) := by
        rw [hKbase_eq, Finset.sum_image (fun σ₁ _ σ₂ _ h => Finset.image_injective hPos_inj h)]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.card_image_of_injective σ hPos_inj]
      rw [hSumPush]
      have hψ_card : ∀ t ∈ S_base, (ψ t).card = 3 := by
        intro t ht
        obtain ⟨h12, h23, h31⟩ := hTriNe S_base hOri_Sbase t ht
        dsimp only [ψ]
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h31.symm]
      have hMemK : ∀ A : Finset R3, A ∈ K_base ↔ A ≠ ∅ ∧ ∃ t ∈ S_base, A ⊆ ψ t := by
        intro A
        simp only [K_base, sd2AnnTriFinset, Finset.mem_biUnion, List.mem_toFinset,
          Finset.mem_erase, Finset.mem_powerset]
        tauto
      let K₁ := K_base.filter (fun A => A.card = 1)
      let K₂ := K_base.filter (fun A => A.card = 2)
      let K₃ := K_base.filter (fun A => A.card = 3)
      have hPart : K_base = (K₁ ∪ K₂) ∪ K₃ := by
        ext A
        simp only [K₁, K₂, K₃, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hA
          obtain ⟨hne, t, ht, hsub⟩ := (hMemK A).mp hA
          have hc1 : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
          have hc3 : A.card ≤ 3 := (Finset.card_le_card hsub).trans (le_of_eq (hψ_card t ht))
          have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
          rcases hcases with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hA, h1⟩)
          · exact Or.inl (Or.inr ⟨hA, h2⟩)
          · exact Or.inr ⟨hA, h3⟩
        · rintro ((⟨hA, _⟩ | ⟨hA, _⟩) | ⟨hA, _⟩) <;> exact hA
      have hDisj12 : Disjoint K₁ K₂ := by
        rw [Finset.disjoint_left]
        intro A h1 h2
        have c1 := (Finset.mem_filter.mp h1).2
        have c2 := (Finset.mem_filter.mp h2).2
        omega
      have hDisj123 : Disjoint (K₁ ∪ K₂) K₃ := by
        rw [Finset.disjoint_left]
        intro A h12 h3
        have c3 := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have c1 := (Finset.mem_filter.mp h1).2; omega
        · have c2 := (Finset.mem_filter.mp h2).2; omega
      have hSumSplit : ∑ A ∈ K_base, (-1 : ℤ) ^ (A.card - 1) =
          (K₁.card : ℤ) - (K₂.card : ℤ) + (K₃.card : ℤ) := by
        conv_lhs => rw [hPart]
        rw [Finset.sum_union hDisj123, Finset.sum_union hDisj12]
        have hs1 : ∑ A ∈ K₁, (-1 : ℤ) ^ (A.card - 1) = (K₁.card : ℤ) := by
          rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2])]
          simp
        have hs2 : ∑ A ∈ K₂, (-1 : ℤ) ^ (A.card - 1) = -(K₂.card : ℤ) := by
          rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2])]
          simp
        have hs3 : ∑ A ∈ K₃, (-1 : ℤ) ^ (A.card - 1) = (K₃.card : ℤ) := by
          rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2])]
          simp
        rw [hs1, hs2, hs3]
        ring
      have hMemVerts : ∀ v : R3, v ∈ annSurfVerts S_base ↔ ∃ t ∈ S_base, v ∈ ψ t := by
        intro v
        unfold annSurfVerts
        rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
        simp [ψ]
      have hK1_card : K₁.card = (sd2AnnVertFinset S_base).card := by
        have hK1_eq : K₁ = (sd2AnnVertFinset S_base).image (fun v => ({v} : Finset R3)) := by
          ext A
          simp only [K₁, sd2AnnVertFinset, Finset.mem_filter, hMemK, Finset.mem_image,
            List.mem_toFinset, hMemVerts]
          constructor
          · rintro ⟨⟨_, t, ht, hsub⟩, hc1⟩
            obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
            exact ⟨v, ⟨t, ht, Finset.singleton_subset_iff.mp hsub⟩, rfl⟩
          · rintro ⟨v, ⟨t, ht, hv⟩, rfl⟩
            exact ⟨⟨Finset.singleton_ne_empty v, t, ht, Finset.singleton_subset_iff.mpr hv⟩,
              Finset.card_singleton v⟩
        rw [hK1_eq, Finset.card_image_of_injective _ Finset.singleton_injective]
      have hK2_card : K₂.card = (annUndirEdges S_base).card := by
        have hK2_eq : K₂ = annUndirEdges S_base := by
          ext A
          simp only [K₂, annUndirEdges, Finset.mem_filter, hMemK, Finset.mem_image,
            List.mem_toFinset]
          constructor
          · rintro ⟨⟨_, t, ht, hsub⟩, hc2⟩
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
            have hu : u = t.1 ∨ u = t.2.1 ∨ u = t.2.2 := by
              have := hsub (Finset.mem_insert_self u {v})
              simpa [ψ] using this
            have hv : v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
              have := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
              simpa [ψ] using this
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · exact ⟨(t.1, t.2.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, rfl⟩
            · exact ⟨(t.2.2, t.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, Finset.pair_comm _ _⟩
            · exact ⟨(t.1, t.2.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, Finset.pair_comm _ _⟩
            · exact absurd rfl huv
            · exact ⟨(t.2.1, t.2.2), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, rfl⟩
            · exact ⟨(t.2.2, t.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, rfl⟩
            · exact ⟨(t.2.1, t.2.2), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, Finset.pair_comm _ _⟩
            · exact absurd rfl huv
          · rintro ⟨e, he, rfl⟩
            have he_ne : e.1 ≠ e.2 := hDirEdgeNe S_base hOri_Sbase e he
            rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at het
            have hsub : ({e.1, e.2} : Finset R3) ⊆ ψ t := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases het with rfl | rfl | rfl <;> rcases hz with rfl | rfl <;> simp [ψ]
            exact ⟨⟨Finset.insert_ne_empty e.1 {e.2}, t, ht, hsub⟩, Finset.card_pair he_ne⟩
        rw [hK2_eq]
      let edgesOf : AnnTri3 → List (R3 × R3) :=
        fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
      have hDisjEdges : ∀ t₁ ∈ S_base, ∀ t₂ ∈ S_base, t₁ ≠ t₂ →
          List.Disjoint (edgesOf t₁) (edgesOf t₂) := by
        have hPair : S_base.Pairwise (Function.onFun List.Disjoint edgesOf) :=
          (List.nodup_flatMap.mp hOri_Sbase.2.1).2
        intro t₁ ht₁ t₂ ht₂ hne
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
        have hij_ne : i ≠ j := fun h => hne (by simp [h])
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact List.pairwise_iff_getElem.mp hPair i j hi hj hij
        · exact absurd rfl hij_ne
        · exact (List.pairwise_iff_getElem.mp hPair j i hj hi hji).symm
      have hNoOppLink : ∀ v ∈ annSurfVerts S_base, ∀ b c : R3,
          (b, c) ∈ annLinkArrows S_base v → (c, b) ∈ annLinkArrows S_base v → False := by
        intro v hv b c hbc hcb
        obtain ⟨us, hus_nd, _, hBranch⟩ := hOri_Sbase.2.2.2.2 v hv
        rcases hBranch with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
        · rcases List.mem_map.mp (hPerm.mem_iff.mp hbc) with ⟨i, _, hi_eq⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hcb) with ⟨j, _, hj_eq⟩
          have hi1 : us[i.val]'i.isLt = b := Prod.mk.injEq _ _ _ _ ▸ hi_eq |>.1
          have hi2 : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = c :=
            Prod.mk.injEq _ _ _ _ ▸ hi_eq |>.2
          have hj1 : us[j.val]'j.isLt = c := Prod.mk.injEq _ _ _ _ ▸ hj_eq |>.1
          have hj2 : us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = b :=
            Prod.mk.injEq _ _ _ _ ▸ hj_eq |>.2
          have heq1 : (i.val + 1) % us.length = j.val :=
            (hus_nd.getElem_inj_iff).mp (hi2.trans hj1.symm)
          have heq2 : (j.val + 1) % us.length = i.val :=
            (hus_nd.getElem_inj_iff).mp (hj2.trans hi1.symm)
          have hi_lt := i.isLt
          have hj_lt := j.isLt
          by_cases hci : i.val + 1 < us.length <;> by_cases hcj : j.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hci] at heq1
            rw [Nat.mod_eq_of_lt hcj] at heq2
            omega
          · have hj_end : j.val + 1 = us.length := by omega
            rw [Nat.mod_eq_of_lt hci] at heq1
            rw [hj_end, Nat.mod_self] at heq2
            omega
          · have hi_end : i.val + 1 = us.length := by omega
            rw [hi_end, Nat.mod_self] at heq1
            rw [Nat.mod_eq_of_lt hcj] at heq2
            omega
          · have hi_end : i.val + 1 = us.length := by omega
            rw [hi_end, Nat.mod_self] at heq1
            omega
        · rcases List.mem_map.mp (hPerm.mem_iff.mp hbc) with ⟨i, _, hi_eq⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hcb) with ⟨j, _, hj_eq⟩
          have hi1 : us[i.val]'(by omega) = b := (Prod.ext_iff.mp hi_eq).1
          have hi2 : us[i.val + 1]'(by omega) = c := (Prod.ext_iff.mp hi_eq).2
          have hj1 : us[j.val]'(by omega) = c := (Prod.ext_iff.mp hj_eq).1
          have hj2 : us[j.val + 1]'(by omega) = b := (Prod.ext_iff.mp hj_eq).2
          have heq1 : i.val + 1 = j.val := (hus_nd.getElem_inj_iff).mp (hi2.trans hj1.symm)
          have heq2 : j.val + 1 = i.val := (hus_nd.getElem_inj_iff).mp (hj2.trans hi1.symm)
          omega
      have hLinkMem : ∀ t ∈ S_base,
          (t.2.1, t.2.2) ∈ annLinkArrows S_base t.1 ∧
          (t.2.2, t.1) ∈ annLinkArrows S_base t.2.1 ∧
          (t.1, t.2.1) ∈ annLinkArrows S_base t.2.2 := by
        intro t ht
        obtain ⟨h12, h23, h31⟩ := hTriNe S_base hOri_Sbase t ht
        refine ⟨?_, ?_, ?_⟩
        · unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht, by simp⟩
        · unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht, by simp [h12.symm]⟩
        · unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht, by simp [h31, h23.symm]⟩
      have hInjψ : Set.InjOn ψ (sd2AnnTriFinset S_base : Set AnnTri3) := by
        rintro ⟨a, b, c⟩ ht₁ ⟨x, y, z⟩ ht₂ hψ_eq
        simp only [sd2AnnTriFinset, Finset.mem_coe, List.mem_toFinset] at ht₁ ht₂
        obtain ⟨hab, hbc, hca⟩ := hTriNe S_base hOri_Sbase (a, b, c) ht₁
        obtain ⟨hxy, hyz, hzx⟩ := hTriNe S_base hOri_Sbase (x, y, z) ht₂
        dsimp only at hab hbc hca hxy hyz hzx
        have hx : x = a ∨ x = b ∨ x = c := by
          have : x ∈ ψ (x, y, z) := by simp [ψ]
          rw [← hψ_eq] at this
          simpa [ψ] using this
        have hy : y = a ∨ y = b ∨ y = c := by
          have : y ∈ ψ (x, y, z) := by simp [ψ]
          rw [← hψ_eq] at this
          simpa [ψ] using this
        have hz : z = a ∨ z = b ∨ z = c := by
          have : z ∈ ψ (x, y, z) := by simp [ψ]
          rw [← hψ_eq] at this
          simpa [ψ] using this
        have ha_vert : a ∈ annSurfVerts S_base :=
          (hMemVerts a).mpr ⟨(a, b, c), ht₁, by simp [ψ]⟩
        have h_t1_link : (b, c) ∈ annLinkArrows S_base a := (hLinkMem (a, b, c) ht₁).1
        rcases hx with hxa | hxb | hxc
        · rcases hy with hya | hyb | hyc
          · exact absurd (hxa.trans hya.symm) hxy
          · rcases hz with hza | hzb | hzc
            · exact absurd (hza.trans hxa.symm) hzx
            · exact absurd (hyb.trans hzb.symm) hyz
            · rw [hxa, hyb, hzc]
          · rcases hz with hza | hzb | hzc
            · exact absurd (hza.trans hxa.symm) hzx
            · rw [hxa, hyc, hzb] at ht₂
              exact False.elim (hNoOppLink a ha_vert b c h_t1_link (hLinkMem (a, c, b) ht₂).1)
            · exact absurd (hyc.trans hzc.symm) hyz
        · rcases hy with hya | hyb | hyc
          · rcases hz with hza | hzb | hzc
            · exact absurd (hya.trans hza.symm) hyz
            · exact absurd (hzb.trans hxb.symm) hzx
            · rw [hxb, hya, hzc] at ht₂
              exact False.elim (hNoOppLink a ha_vert b c h_t1_link (hLinkMem (b, a, c) ht₂).2.1)
          · exact absurd (hxb.trans hyb.symm) hxy
          · rcases hz with hza | hzb | hzc
            · rw [hxb, hyc, hza] at ht₂
              exfalso
              have hne_t : (a, b, c) ≠ (b, c, a) := fun h => hab (Prod.ext_iff.mp h).1
              have hm1 : (a, b) ∈ edgesOf (a, b, c) := by simp [edgesOf]
              have hm2 : (a, b) ∈ edgesOf (b, c, a) := by simp [edgesOf]
              exact hDisjEdges (a, b, c) ht₁ (b, c, a) ht₂ hne_t hm1 hm2
            · exact absurd (hzb.trans hxb.symm) hzx
            · exact absurd (hyc.trans hzc.symm) hyz
        · rcases hy with hya | hyb | hyc
          · rcases hz with hza | hzb | hzc
            · exact absurd (hya.trans hza.symm) hyz
            · rw [hxc, hya, hzb] at ht₂
              exfalso
              have hne_t : (a, b, c) ≠ (c, a, b) := fun h => hca.symm (Prod.ext_iff.mp h).1
              have hm1 : (a, b) ∈ edgesOf (a, b, c) := by simp [edgesOf]
              have hm2 : (a, b) ∈ edgesOf (c, a, b) := by simp [edgesOf]
              exact hDisjEdges (a, b, c) ht₁ (c, a, b) ht₂ hne_t hm1 hm2
            · exact absurd (hzc.trans hxc.symm) hzx
          · rcases hz with hza | hzb | hzc
            · rw [hxc, hyb, hza] at ht₂
              exact False.elim (hNoOppLink a ha_vert b c h_t1_link (hLinkMem (c, b, a) ht₂).2.2)
            · exact absurd (hyb.trans hzb.symm) hyz
            · exact absurd (hzc.trans hxc.symm) hzx
          · exact absurd (hxc.trans hyc.symm) hxy
      have hK3_card : K₃.card = (sd2AnnTriFinset S_base).card := by
        have hK3_eq : K₃ = (sd2AnnTriFinset S_base).image ψ := by
          ext A
          simp only [K₃, sd2AnnTriFinset, Finset.mem_filter, hMemK, Finset.mem_image,
            List.mem_toFinset]
          constructor
          · rintro ⟨⟨_, t, ht, hsub⟩, hc3⟩
            have hA_eq : A = ψ t :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hψ_card t ht, hc3])
            exact ⟨t, ht, hA_eq.symm⟩
          · rintro ⟨t, ht, rfl⟩
            have hc3 := hψ_card t ht
            have hne : ψ t ≠ ∅ :=
              Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
            exact ⟨⟨hne, t, ht, Finset.Subset.rfl⟩, hc3⟩
        rw [hK3_eq, Finset.card_image_of_injOn hInjψ]
      rw [hSumSplit, hK1_card, hK2_card, hK3_card]


theorem planar_tri_winding_carrier_and_edge_count : ∀ (hWind : WindingEngineSpec)
      (Q : List (ℝ × ℝ))
      (tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (ε_M : ℤ)
      (tris_M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q →
      tris₂ ≠ [] →
      tris₂.Nodup →
      (let dirE : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
         tris₂.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]);
       dirE.Nodup →
       (∀ t ∈ tris₂, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
       (∀ t₁ ∈ tris₂, ∀ t₂ ∈ tris₂,
         triHull2D t₁ ∩ triHull2D t₂ =
           convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) →
       (∀ i : Fin Q.length,
         (Q[i.val]'i.isLt,
          Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ dirE) →
       (∀ e ∈ dirE,
         (e.2, e.1) ∉ dirE ↔
           ∃ i : Fin Q.length,
             e = (Q[i.val]'i.isLt,
                  Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
       PolyTriangulationData Q ε_M tris_M →
       Q.Nodup ∧
       (∀ q ∈ Q, q ∈ sd2PlanarVerts tris₂) ∧
       2 * ((sd2PlanarUndirEdges tris₂).card : ℤ) = 3 * (tris₂.length : ℤ) + (Q.length : ℤ) ∧
       List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris₂ ∧
       (∀ v ∈ sd2PlanarVerts tris₂, ∀ t ∈ tris₂,
         v ∈ triHull2D t → v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧
       ε_M = 1 ∧
       (⋃ t ∈ tris₂, triHull2D t) = (⋃ s ∈ tris_M, triHull2D s) ∧
       (∀ v ∈ sd2PlanarVerts tris₂, v ∉ Q →
         ∃ δ : ℝ, 0 < δ ∧ Metric.ball v δ ⊆ ⋃ t ∈ tris₂, triHull2D t)) :=
by
  classical
  intro hWind Q tris₂ ε_M tris_M hSimple hTris2_ne hTris2_nd dirE hDirE_nd hDet2 hInter2
    hQ_in_dirE hBdry_iff hPT_M
  let M : ℕ := Q.length
  have hM3 : 3 ≤ M := hSimple.1
  have hM_pos : 0 < M := by omega

  
  have hQ_nd : Q.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij hEq
    change i < M at hi
    change j < M at hj
    by_cases h_adj : j = i + 1
    · have hmod : (i + 1) % M = j := by
        rw [← h_adj]
        exact Nat.mod_eq_of_lt hj
      have hne := hSimple.2.1 ⟨i, hi⟩
      dsimp only at hne
      have hget : Q[(i + 1) % M]'(Nat.mod_lt _ hM_pos) = Q[j]'hj := by simp [hmod]
      exact hne (hEq.trans hget.symm)
    · by_cases h_wrap : i = 0 ∧ j = M - 1
      · rcases h_wrap with ⟨rfl, hjM⟩
        have hj1 : j + 1 = M := by omega
        have hmod : (j + 1) % M = 0 := by rw [hj1, Nat.mod_self]
        have hne := hSimple.2.1 ⟨j, hj⟩
        dsimp only at hne
        have hget : Q[(j + 1) % M]'(Nat.mod_lt _ hM_pos) = Q[0]'hi := by simp [hmod]
        exact hne (hEq.symm.trans hget.symm)
      · have hij_ne : i ≠ j := by omega
        have hi1_lt : i + 1 < M := by omega
        have hi1_ne_j : (i + 1) % M ≠ j := by
          rw [Nat.mod_eq_of_lt hi1_lt]
          exact Ne.symm h_adj
        have hj1_ne_i : (j + 1) % M ≠ i := by
          by_cases hj1_lt : j + 1 < M
          · rw [Nat.mod_eq_of_lt hj1_lt]; omega
          · have hj1_eq : j + 1 = M := by omega
            rw [hj1_eq, Nat.mod_self]
            intro h0
            exact h_wrap ⟨h0.symm, by omega⟩
        have hDisj := hSimple.2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hij_ne hi1_ne_j hj1_ne_i
        have hmem_i : Q[i]'hi ∈ segment ℝ (Q[i]'hi) (Q[(i + 1) % M]'(Nat.mod_lt _ hM_pos)) :=
          left_mem_segment ℝ _ _
        have hmem_j : Q[i]'hi ∈ segment ℝ (Q[j]'hj) (Q[(j + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
          rw [hEq]
          exact left_mem_segment ℝ _ _
        exact Set.disjoint_left.mp hDisj hmem_i hmem_j

  have hQ_sub_V2 : ∀ q ∈ Q, q ∈ sd2PlanarVerts tris₂ := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
    have hmem_dir : (Q[i]'hi, Q[(i + 1) % M]'(Nat.mod_lt _ hM_pos)) ∈ dirE :=
      hQ_in_dirE ⟨i, hi⟩
    rcases List.mem_flatMap.mp hmem_dir with ⟨t, ht, ht_ed⟩
    unfold sd2PlanarVerts
    rw [Finset.mem_biUnion]
    refine ⟨t, List.mem_toFinset.mpr ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_ed
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ht_ed with h1 | h2 | h3
    · exact Or.inl (Prod.mk.inj h1).1
    · exact Or.inr (Or.inl (Prod.mk.inj h2).1)
    · exact Or.inr (Or.inr (Prod.mk.inj h3).1)

  
  have hTriDistinct : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t hdet
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    · intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    · intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith

  have hDirNe : ∀ e ∈ dirE, e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, ht_ed⟩
    obtain ⟨h12, h23, h31⟩ := hTriDistinct t (hDet2 t ht)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_ed
    rcases ht_ed with rfl | rfl | rfl
    · exact h12
    · exact h23
    · exact h31

  have hFlatLen : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (L.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])).length = 3 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega

  let D : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := dirE.toFinset
  have hD_card : D.card = 3 * tris₂.length := by
    rw [List.toFinset_card_of_nodup hDirE_nd]
    exact hFlatLen tris₂

  let B_dir : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := D.filter (fun e => (e.2, e.1) ∉ dirE)
  let β : Fin M → (ℝ × ℝ) × (ℝ × ℝ) := fun i =>
    (Q[i.val]'i.isLt, Q[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

  have hβ_mem : ∀ i : Fin M, β i ∈ B_dir := by
    intro i
    have h_in : β i ∈ dirE := hQ_in_dirE i
    have h_not : ((β i).2, (β i).1) ∉ dirE := (hBdry_iff (β i) h_in).mpr ⟨i, rfl⟩
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h_in, h_not⟩

  have hβ_inj : ∀ i₁ i₂ : Fin M, β i₁ = β i₂ → i₁ = i₂ := by
    intro i₁ i₂ hEq
    have h1 : Q[i₁.val]'i₁.isLt = Q[i₂.val]'i₂.isLt := (Prod.mk.inj hEq).1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hQ_nd).mp h1)

  have hβ_surj : ∀ e ∈ B_dir, ∃ i : Fin M, β i = e := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_D, he_not⟩
    rcases (hBdry_iff e (List.mem_toFinset.mp he_D)).mp he_not with ⟨i, rfl⟩
    exact ⟨i, rfl⟩

  have hB_card : B_dir.card = M := by
    symm
    rw [← Finset.card_fin M]
    refine Finset.card_bij (fun i _ => β i)
      (fun i _ => hβ_mem i)
      (fun i₁ _ i₂ _ h => hβ_inj i₁ i₂ h)
      (fun e he => ?_)
    obtain ⟨i, rfl⟩ := hβ_surj e he
    exact ⟨i, Finset.mem_univ i, rfl⟩

  let U_dir : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := D ∪ D.image Prod.swap
  have hU_eq : U_dir = D ∪ B_dir.image Prod.swap := by
    ext x
    simp only [U_dir, B_dir, D, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      List.mem_toFinset]
    constructor
    · rintro (hx | ⟨e, he, rfl⟩)
      · exact Or.inl hx
      · by_cases hrev : (e.2, e.1) ∈ dirE
        · exact Or.inl hrev
        · exact Or.inr ⟨e, ⟨he, hrev⟩, rfl⟩
    · rintro (hx | ⟨e, ⟨he, _⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨e, he, rfl⟩

  have hDisj_DB : Disjoint D (B_dir.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro x hxD hxB
    rcases Finset.mem_image.mp hxB with ⟨e, heB, rfl⟩
    have he_not : (e.2, e.1) ∉ dirE := (Finset.mem_filter.mp heB).2
    exact he_not (List.mem_toFinset.mp hxD)

  have hU_card : U_dir.card = 3 * tris₂.length + M := by
    rw [hU_eq, Finset.card_union_of_disjoint hDisj_DB,
        Finset.card_image_of_injective _ Prod.swap_injective, hD_card, hB_card]

  let π : (ℝ × ℝ) × (ℝ × ℝ) → Finset (ℝ × ℝ) := fun e => {e.1, e.2}
  let E₂ : Finset (Finset (ℝ × ℝ)) := sd2PlanarUndirEdges tris₂
  have hE2_eq : E₂ = D.image π := by
    ext s
    simp [E₂, sd2PlanarUndirEdges, D, dirE, π]

  have hU_ne : ∀ x ∈ U_dir, x.1 ≠ x.2 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxD | hxS
    · exact hDirNe x (List.mem_toFinset.mp hxD)
    · rcases Finset.mem_image.mp hxS with ⟨e, heD, rfl⟩
      exact (hDirNe e (List.mem_toFinset.mp heD)).symm

  have hMaps_π : Set.MapsTo π ↑U_dir ↑E₂ := by
    intro x hx
    rw [Finset.mem_coe, hE2_eq]
    rcases Finset.mem_union.mp hx with hxD | hxS
    · exact Finset.mem_image_of_mem π hxD
    · rcases Finset.mem_image.mp hxS with ⟨e, heD, rfl⟩
      have hcomm : π (Prod.swap e) = π e := Finset.pair_comm e.2 e.1
      rw [hcomm]
      exact Finset.mem_image_of_mem π heD

  have hFiber2 : ∀ s ∈ E₂, ({x ∈ U_dir | π x = s}).card = 2 := by
    intro s hs
    rw [hE2_eq] at hs
    rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab_D, rfl⟩
    have hab_ne : a ≠ b := hDirNe (a, b) (List.mem_toFinset.mp hab_D)
    have hFibEq : ({x ∈ U_dir | π x = π (a, b)}) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, π]
      constructor
      · rintro ⟨huv_U, hpair⟩
        have huv_ne : u ≠ v := hU_ne (u, v) huv_U
        have hu_mem : u ∈ ({a, b} : Finset (ℝ × ℝ)) := by
          rw [← hpair]; exact Finset.mem_insert_self u {v}
        have hv_mem : v ∈ ({a, b} : Finset (ℝ × ℝ)) := by
          rw [← hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
        rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
        · exact absurd rfl huv_ne
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl huv_ne
      · rintro (h1 | h2)
        · cases h1
          exact ⟨Finset.mem_union_left _ hab_D, rfl⟩
        · cases h2
          exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.swap hab_D),
            Finset.pair_comm b a⟩
    rw [hFibEq]
    exact Finset.card_pair (fun h => hab_ne (Prod.mk.inj h).1)

  have hDoubleEdge_nat : U_dir.card = 2 * E₂.card := by
    rw [Finset.card_eq_sum_card_fiberwise hMaps_π, Finset.sum_congr rfl hFiber2,
        Finset.sum_const, smul_eq_mul, mul_comm]

  have hDoubleEdge : 2 * ((sd2PlanarUndirEdges tris₂).card : ℤ) =
      3 * (tris₂.length : ℤ) + (Q.length : ℤ) := by
    dsimp only [E₂, M] at hDoubleEdge_nat hU_card
    omega

  
  have hwRayTri : ∀ (a b c x : ℝ × ℝ),
      wRay [a, b, c] x =
        ([(a, b), (b, c), (c, a)].map (fun e => edgeCrossInt e.1 e.2 x)).sum := by
    intro a b c x
    unfold wRay
    change ((List.finRange 3).map (fun i =>
      edgeCrossInt ([a, b, c][i.val]'i.isLt)
        ([a, b, c][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) x)).sum = _
    rw [show List.finRange 3 = [0, 1, 2] from rfl]
    simp

  have hwRayFlatSum : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (x : ℝ × ℝ),
      (L.map (fun t => wRay [t.1, t.2.1, t.2.2] x)).sum =
        ((L.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])).map
          (fun e => edgeCrossInt e.1 e.2 x)).sum := by
    intro L x
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      rw [hwRayTri t.1 t.2.1 t.2.2 x, ih]
      simp

  have hW_eq : ∀ x : ℝ × ℝ,
      wRay Q x = (tris₂.map (fun t => wRay [t.1, t.2.1, t.2.2] x)).sum := by
    intro x
    rw [hwRayFlatSum tris₂ x]
    change wRay Q x = (dirE.map (fun e => edgeCrossInt e.1 e.2 x)).sum
    rw [← List.sum_toFinset (fun e => edgeCrossInt e.1 e.2 x) hDirE_nd]
    change wRay Q x = ∑ e ∈ D, edgeCrossInt e.1 e.2 x
    rw [← Finset.sum_filter_add_sum_filter_not D (fun e => (e.2, e.1) ∈ dirE)]
    let I_dir : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := D.filter (fun e => (e.2, e.1) ∈ dirE)
    have hI_zero : ∑ e ∈ I_dir, edgeCrossInt e.1 e.2 x = 0 := by
      refine Finset.sum_involution (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
      · intro e _
        dsimp only
        have hanti := hWind.1 e.1 e.2 x
        omega
      · intro e heI _ hswap_eq
        have hne : e.1 ≠ e.2 := hDirNe e (List.mem_toFinset.mp (Finset.mem_filter.mp heI).1)
        exact hne (Prod.mk.inj hswap_eq).1.symm
      · intro e heI
        rcases Finset.mem_filter.mp heI with ⟨heD, heRev⟩
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr heRev, List.mem_toFinset.mp heD⟩
      · intro e _
        exact Prod.mk.eta
    have hB_sum : wRay Q x = ∑ e ∈ B_dir, edgeCrossInt e.1 e.2 x := by
      unfold wRay
      change ((List.finRange M).map (fun i => edgeCrossInt (β i).1 (β i).2 x)).sum = _
      rw [← Fin.sum_univ_def]
      refine Finset.sum_bij (fun i _ => β i)
        (fun i _ => hβ_mem i)
        (fun i₁ _ i₂ _ h => hβ_inj i₁ i₂ h)
        (fun e he => ?_)
        (fun _ _ => rfl)
      obtain ⟨i, rfl⟩ := hβ_surj e he
      exact ⟨i, Finset.mem_univ i, rfl⟩
    change wRay Q x = (∑ e ∈ I_dir, edgeCrossInt e.1 e.2 x) + ∑ e ∈ B_dir, edgeCrossInt e.1 e.2 x
    rw [hI_zero, zero_add, hB_sum]

  
  let bary1 (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
    det2D (p - t.1) (t.2.2 - t.1) / det2D (t.2.1 - t.1) (t.2.2 - t.1)
  let bary2 (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
    det2D (t.2.1 - t.1) (p - t.1) / det2D (t.2.1 - t.1) (t.2.2 - t.1)
  let bary0 (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
    1 - bary1 t p - bary2 t p

  have hBaryRecon : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 = p := by
    rintro ⟨⟨ax, ay⟩, ⟨bx, by_⟩, ⟨cx, cy⟩⟩ ⟨px, py⟩ hdet
    let t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((ax, ay), (bx, by_), (cx, cy))
    let p : ℝ × ℝ := (px, py)
    let det_t : ℝ := det2D (t.2.1 - t.1) (t.2.2 - t.1)
    have hD : det_t ≠ 0 := ne_of_gt hdet
    have hb1 : bary1 t p * det_t = det2D (p - t.1) (t.2.2 - t.1) := div_mul_cancel₀ _ hD
    have hb2 : bary2 t p * det_t = det2D (t.2.1 - t.1) (p - t.1) := div_mul_cancel₀ _ hD
    ext
    · apply mul_right_cancel₀ hD
      calc (bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2).1 * det_t
          = (det_t - bary1 t p * det_t - bary2 t p * det_t) * ax +
              (bary1 t p * det_t) * bx + (bary2 t p * det_t) * cx := by
            dsimp [t, bary0]; ring
        _ = (det_t - det2D (p - t.1) (t.2.2 - t.1) - det2D (t.2.1 - t.1) (p - t.1)) * ax +
              det2D (p - t.1) (t.2.2 - t.1) * bx + det2D (t.2.1 - t.1) (p - t.1) * cx := by
            rw [hb1, hb2]
        _ = p.1 * det_t := by dsimp [det_t, t, p, det2D]; ring
    · apply mul_right_cancel₀ hD
      calc (bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2).2 * det_t
          = (det_t - bary1 t p * det_t - bary2 t p * det_t) * ay +
              (bary1 t p * det_t) * by_ + (bary2 t p * det_t) * cy := by
            dsimp [t, bary0]; ring
        _ = (det_t - det2D (p - t.1) (t.2.2 - t.1) - det2D (t.2.1 - t.1) (p - t.1)) * ay +
              det2D (p - t.1) (t.2.2 - t.1) * by_ + det2D (t.2.1 - t.1) (p - t.1) * cy := by
            rw [hb1, hb2]
        _ = p.2 * det_t := by dsimp [det_t, t, p, det2D]; ring

  have hBaryKron : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (bary0 t t.1 = 1 ∧ bary1 t t.1 = 0 ∧ bary2 t t.1 = 0) ∧
      (bary0 t t.2.1 = 0 ∧ bary1 t t.2.1 = 1 ∧ bary2 t t.2.1 = 0) ∧
      (bary0 t t.2.2 = 0 ∧ bary1 t t.2.2 = 0 ∧ bary2 t t.2.2 = 1) := by
    rintro ⟨⟨ax, ay⟩, ⟨bx, by_⟩, ⟨cx, cy⟩⟩ hdet
    let t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((ax, ay), (bx, by_), (cx, cy))
    have hD : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := ne_of_gt hdet
    have h11 : bary1 t t.1 = 0 := (div_eq_iff hD).mpr (by dsimp [t, det2D]; ring)
    have h12 : bary2 t t.1 = 0 := (div_eq_iff hD).mpr (by dsimp [t, det2D]; ring)
    have h10 : bary0 t t.1 = 1 := by dsimp [bary0]; linarith
    have h21 : bary1 t t.2.1 = 1 := (div_eq_iff hD).mpr (by dsimp [t, det2D]; ring)
    have h22 : bary2 t t.2.1 = 0 := (div_eq_iff hD).mpr (by dsimp [t, det2D]; ring)
    have h20 : bary0 t t.2.1 = 0 := by dsimp [bary0]; linarith
    have h31 : bary1 t t.2.2 = 0 := (div_eq_iff hD).mpr (by dsimp [t, det2D]; ring)
    have h32 : bary2 t t.2.2 = 1 := (div_eq_iff hD).mpr (by dsimp [t, det2D]; ring)
    have h30 : bary0 t t.2.2 = 0 := by dsimp [bary0]; linarith
    exact ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩, ⟨h30, h31, h32⟩⟩

  have hBaryAff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p q : ℝ × ℝ) (α β : ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) → α + β = 1 →
      bary0 t (α • p + β • q) = α * bary0 t p + β * bary0 t q ∧
      bary1 t (α • p + β • q) = α * bary1 t p + β * bary1 t q ∧
      bary2 t (α • p + β • q) = α * bary2 t p + β * bary2 t q := by
    rintro ⟨⟨ax, ay⟩, ⟨bx, by_⟩, ⟨cx, cy⟩⟩ ⟨px, py⟩ ⟨qx, qy⟩ α β hdet hαβ
    have hD : (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax) ≠ 0 := by
      simpa [det2D] using ne_of_gt hdet
    have hβ : β = 1 - α := by linarith
    rw [hβ]
    refine ⟨?_, ?_, ?_⟩ <;>
      dsimp [bary0, bary1, bary2, det2D] <;>
      field_simp [hD] <;> ring

  have hHullChar : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (p ∈ triHull2D t ↔ 0 ≤ bary0 t p ∧ 0 ≤ bary1 t p ∧ 0 ≤ bary2 t p) := by
    intro t p hdet
    obtain ⟨hk1, hk2, hk3⟩ := hBaryKron t hdet
    constructor
    · intro hp
      let H : Set (ℝ × ℝ) := {q | 0 ≤ bary0 t q ∧ 0 ≤ bary1 t q ∧ 0 ≤ bary2 t q}
      have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ H := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨by linarith [hk1.1], by linarith [hk1.2.1], by linarith [hk1.2.2]⟩
        · exact ⟨by linarith [hk2.1], by linarith [hk2.2.1], by linarith [hk2.2.2]⟩
        · exact ⟨by linarith [hk3.1], by linarith [hk3.2.1], by linarith [hk3.2.2]⟩
      have hConvH : Convex ℝ H := by
        intro x hx y hy α β hα hβ hαβ
        obtain ⟨ha0, ha1, ha2⟩ := hBaryAff t x y α β hdet hαβ
        exact ⟨by rw [ha0]; exact add_nonneg (mul_nonneg hα hx.1) (mul_nonneg hβ hy.1),
               by rw [ha1]; exact add_nonneg (mul_nonneg hα hx.2.1) (mul_nonneg hβ hy.2.1),
               by rw [ha2]; exact add_nonneg (mul_nonneg hα hx.2.2) (mul_nonneg hβ hy.2.2)⟩
      exact convexHull_min hSub hConvH hp
    · rintro ⟨hl0, hl1, hl2⟩
      have hsum : bary0 t p + (bary1 t p + bary2 t p) = 1 := by dsimp [bary0]; ring
      have ht1 : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have ht2 : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have ht3 : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
      by_cases hs0 : bary1 t p + bary2 t p = 0
      · have hb1 : bary1 t p = 0 := by linarith
        have hb2 : bary2 t p = 0 := by linarith
        have hb0 : bary0 t p = 1 := by linarith
        have hp_eq := hBaryRecon t p hdet
        rw [hb0, hb1, hb2, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hp_eq
        rwa [← hp_eq]
      · have hs_pos : 0 < bary1 t p + bary2 t p :=
          lt_of_le_of_ne (add_nonneg hl1 hl2) (Ne.symm hs0)
        let s : ℝ := bary1 t p + bary2 t p
        let m : ℝ × ℝ := (bary1 t p / s) • t.2.1 + (bary2 t p / s) • t.2.2
        have hm : m ∈ triHull2D t := by
          refine hConv ht2 ht3 (div_nonneg hl1 (le_of_lt hs_pos))
            (div_nonneg hl2 (le_of_lt hs_pos)) ?_
          dsimp only [s]
          field_simp [hs0]
        have hp_m : bary0 t p • t.1 + s • m = p := by
          dsimp only [m]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hs0, mul_div_cancel₀ _ hs0, ← add_assoc]
          exact hBaryRecon t p hdet
        rw [← hp_m]
        exact hConv ht1 hm hl0 (le_of_lt hs_pos) hsum

  have hSegZero : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (∀ p ∈ segment ℝ t.1 t.2.1, bary2 t p = 0) ∧
      (∀ p ∈ segment ℝ t.2.1 t.2.2, bary0 t p = 0) ∧
      (∀ p ∈ segment ℝ t.2.2 t.1, bary1 t p = 0) := by
    intro t hdet
    obtain ⟨hk1, hk2, hk3⟩ := hBaryKron t hdet
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨θ, hθ, rfl⟩
      have haff := (hBaryAff t t.1 t.2.1 (1 - θ) θ hdet (by ring)).2.2
      dsimp only at haff ⊢
      rw [haff, hk1.2.2, hk2.2.2]; ring
    · intro p hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨θ, hθ, rfl⟩
      have haff := (hBaryAff t t.2.1 t.2.2 (1 - θ) θ hdet (by ring)).1
      dsimp only at haff ⊢
      rw [haff, hk2.1, hk3.1]; ring
    · intro p hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨θ, hθ, rfl⟩
      have haff := (hBaryAff t t.2.2 t.1 (1 - θ) θ hdet (by ring)).2.1
      dsimp only at haff ⊢
      rw [haff, hk3.2.1, hk1.2.1]; ring

  have hOppOffSeg : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      t.2.2 ∉ segment ℝ t.1 t.2.1 ∧
      t.1 ∉ segment ℝ t.2.1 t.2.2 ∧
      t.2.1 ∉ segment ℝ t.2.2 t.1 := by
    intro t hdet
    obtain ⟨hk1, hk2, hk3⟩ := hBaryKron t hdet
    obtain ⟨hs12, hs23, hs31⟩ := hSegZero t hdet
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hs12 t.2.2 h; linarith [hk3.2.2]
    · have := hs23 t.1 h; linarith [hk1.1]
    · have := hs31 t.2.1 h; linarith [hk2.2.1]

  have hIntChar : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (p ∈ triInt2D t ↔ 0 < bary0 t p ∧ 0 < bary1 t p ∧ 0 < bary2 t p) := by
    intro t p hdet
    obtain ⟨hs12, hs23, hs31⟩ := hSegZero t hdet
    constructor
    · rintro ⟨hp_hull, hp_nedge⟩
      obtain ⟨hl0, hl1, hl2⟩ := (hHullChar t p hdet).mp hp_hull
      have hsum : bary0 t p + bary1 t p + bary2 t p = 1 := by dsimp [bary0]; ring
      have hrec := hBaryRecon t p hdet
      refine ⟨lt_of_le_of_ne hl0 ?_, lt_of_le_of_ne hl1 ?_, lt_of_le_of_ne hl2 ?_⟩
      · intro h0
        apply hp_nedge; left; right
        rw [segment_eq_image]
        refine ⟨bary2 t p, ⟨hl2, by linarith⟩, ?_⟩
        dsimp only
        have hb1 : bary1 t p = 1 - bary2 t p := by linarith
        calc (1 - bary2 t p) • t.2.1 + bary2 t p • t.2.2
            = (0 : ℝ) • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := by
              rw [← hb1, zero_smul, zero_add]
          _ = bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := by rw [← h0]
          _ = p := hrec
      · intro h1
        apply hp_nedge; right
        rw [segment_eq_image]
        refine ⟨bary0 t p, ⟨hl0, by linarith⟩, ?_⟩
        dsimp only
        have hb2 : bary2 t p = 1 - bary0 t p := by linarith
        calc (1 - bary0 t p) • t.2.2 + bary0 t p • t.1
            = bary0 t p • t.1 + (0 : ℝ) • t.2.1 + bary2 t p • t.2.2 := by
              rw [← hb2, zero_smul, add_zero, add_comm]
          _ = bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := by rw [← h1]
          _ = p := hrec
      · intro h2
        apply hp_nedge; left; left
        rw [segment_eq_image]
        refine ⟨bary1 t p, ⟨hl1, by linarith⟩, ?_⟩
        dsimp only
        have hb0 : bary0 t p = 1 - bary1 t p := by linarith
        calc (1 - bary1 t p) • t.1 + bary1 t p • t.2.1
            = bary0 t p • t.1 + bary1 t p • t.2.1 + (0 : ℝ) • t.2.2 := by
              rw [← hb0, zero_smul, add_zero]
          _ = bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := by rw [← h2]
          _ = p := hrec
    · rintro ⟨hl0, hl1, hl2⟩
      refine ⟨(hHullChar t p hdet).mpr ⟨le_of_lt hl0, le_of_lt hl1, le_of_lt hl2⟩, ?_⟩
      rintro ((h12 | h23) | h31)
      · linarith [hs12 p h12]
      · linarith [hs23 p h23]
      · linarith [hs31 p h31]

  have hCentroid : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ((1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2) ∈ triInt2D t := by
    rintro ⟨⟨ax, ay⟩, ⟨bx, by_⟩, ⟨cx, cy⟩⟩ hdet
    let t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := ((ax, ay), (bx, by_), (cx, cy))
    have hD : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := ne_of_gt hdet
    let c_t : ℝ × ℝ := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    have hc1 : bary1 t c_t = 1 / 3 := (div_eq_iff hD).mpr (by dsimp [c_t, t, det2D]; ring)
    have hc2 : bary2 t c_t = 1 / 3 := (div_eq_iff hD).mpr (by dsimp [c_t, t, det2D]; ring)
    have hc0 : bary0 t c_t = 1 / 3 := by dsimp [bary0]; linarith
    exact (hIntChar t c_t hdet).mpr ⟨by linarith, by linarith, by linarith⟩

  have hDense : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ p ∈ triHull2D t, ∀ r : ℝ, 0 < r → ∃ q ∈ Metric.ball p r, q ∈ triInt2D t := by
    intro t hdet p hp r hr
    obtain ⟨hl0, hl1, hl2⟩ := (hHullChar t p hdet).mp hp
    let c_t : ℝ × ℝ := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    obtain ⟨hc0, hc1, hc2⟩ := (hIntChar t c_t hdet).mp (hCentroid t hdet)
    let d : ℝ := ‖c_t - p‖
    have hd_nn : 0 ≤ d := norm_nonneg _
    have hden_pos : 0 < 2 * (d + 1) := by linarith
    let θ : ℝ := min (1 / 2 : ℝ) (r / (2 * (d + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr hden_pos)
    have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
    have hθ_le_div : θ ≤ r / (2 * (d + 1)) := min_le_right _ _
    have h1θ_nn : 0 ≤ 1 - θ := by linarith
    let q : ℝ × ℝ := (1 - θ) • p + θ • c_t
    obtain ⟨hq0, hq1, hq2⟩ := hBaryAff t p c_t (1 - θ) θ hdet (by ring)
    have hq_int : q ∈ triInt2D t := by
      refine (hIntChar t q hdet).mpr ⟨?_, ?_, ?_⟩
      · rw [hq0]; nlinarith
      · rw [hq1]; nlinarith
      · rw [hq2]; nlinarith
    have hq_sub : q - p = θ • (c_t - p) := by
      ext <;> dsimp [q] <;> ring
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, hq_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
      change θ * d < r
      have hmul : θ * (2 * (d + 1)) ≤ r := by
        have := mul_le_mul_of_nonneg_right hθ_le_div (le_of_lt hden_pos)
        rwa [div_mul_cancel₀ r (ne_of_gt hden_pos)] at this
      nlinarith
    exact ⟨q, hq_ball, hq_int⟩

  have hMissingBound : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (S : Set (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      S ⊆ {t.1, t.2.1, t.2.2} →
      (t.1 ∉ S → ∀ p ∈ convexHull ℝ S, bary0 t p ≤ 0) ∧
      (t.2.1 ∉ S → ∀ p ∈ convexHull ℝ S, bary1 t p ≤ 0) ∧
      (t.2.2 ∉ S → ∀ p ∈ convexHull ℝ S, bary2 t p ≤ 0) := by
    intro t S hdet hS_sub
    obtain ⟨hk1, hk2, hk3⟩ := hBaryKron t hdet
    refine ⟨?_, ?_, ?_⟩
    · intro hnot1
      refine convexHull_min (fun x hx => ?_) (fun x hx y hy α β hα hβ hαβ => ?_)
      · have hx3 := hS_sub hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx3
        rcases hx3 with rfl | rfl | rfl
        · exact absurd hx hnot1
        · change bary0 t t.2.1 ≤ 0; linarith [hk2.1]
        · change bary0 t t.2.2 ≤ 0; linarith [hk3.1]
      · change bary0 t (α • x + β • y) ≤ 0
        rw [(hBaryAff t x y α β hdet hαβ).1]
        have hx0 : bary0 t x ≤ 0 := hx
        have hy0 : bary0 t y ≤ 0 := hy
        nlinarith
    · intro hnot2
      refine convexHull_min (fun x hx => ?_) (fun x hx y hy α β hα hβ hαβ => ?_)
      · have hx3 := hS_sub hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx3
        rcases hx3 with rfl | rfl | rfl
        · change bary1 t t.1 ≤ 0; linarith [hk1.2.1]
        · exact absurd hx hnot2
        · change bary1 t t.2.2 ≤ 0; linarith [hk3.2.1]
      · change bary1 t (α • x + β • y) ≤ 0
        rw [(hBaryAff t x y α β hdet hαβ).2.1]
        have hx0 : bary1 t x ≤ 0 := hx
        have hy0 : bary1 t y ≤ 0 := hy
        nlinarith
    · intro hnot3
      refine convexHull_min (fun x hx => ?_) (fun x hx y hy α β hα hβ hαβ => ?_)
      · have hx3 := hS_sub hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx3
        rcases hx3 with rfl | rfl | rfl
        · change bary2 t t.1 ≤ 0; linarith [hk1.2.2]
        · change bary2 t t.2.1 ≤ 0; linarith [hk2.2.2]
        · exact absurd hx hnot3
      · change bary2 t (α • x + β • y) ≤ 0
        rw [(hBaryAff t x y α β hdet hαβ).2.2]
        have hx0 : bary2 t x ≤ 0 := hx
        have hy0 : bary2 t y ≤ 0 := hy
        nlinarith

  have hIso_tris2 : ∀ v ∈ sd2PlanarVerts tris₂, ∀ t ∈ tris₂,
      v ∈ triHull2D t → v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v hv t ht hv_t
    unfold sd2PlanarVerts at hv
    rw [Finset.mem_biUnion] at hv
    rcases hv with ⟨tv, htv_fs, hv_tv_fs⟩
    have htv : tv ∈ tris₂ := List.mem_toFinset.mp htv_fs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_tv_fs
    have hdet_tv := hDet2 tv htv
    obtain ⟨hk1, hk2, hk3⟩ := hBaryKron tv hdet_tv
    let S : Set (ℝ × ℝ) := ({tv.1, tv.2.1, tv.2.2} : Set (ℝ × ℝ)) ∩ {t.1, t.2.1, t.2.2}
    have hS_sub : S ⊆ {tv.1, tv.2.1, tv.2.2} := Set.inter_subset_left
    obtain ⟨hm0, hm1, hm2⟩ := hMissingBound tv S hdet_tv hS_sub
    have hv_tv_hull : v ∈ triHull2D tv := by
      refine subset_convexHull ℝ _ ?_
      simpa using hv_tv_fs
    have hv_convS : v ∈ convexHull ℝ S := by
      rw [← hInter2 tv htv t ht]
      exact ⟨hv_tv_hull, hv_t⟩
    by_contra hnot_t
    have hv_not_S : v ∉ S := by
      intro hvS
      have hvt : v ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := hvS.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvt
      exact hnot_t hvt
    rcases hv_tv_fs with rfl | rfl | rfl
    · have := hm0 hv_not_S _ hv_convS; linarith [hk1.1]
    · have := hm1 hv_not_S _ hv_convS; linarith [hk2.2.1]
    · have := hm2 hv_not_S _ hv_convS; linarith [hk3.2.2]

  let triEdgeList : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  have hPairDisjDir : List.Pairwise (Function.onFun List.Disjoint triEdgeList) tris₂ :=
    (List.nodup_flatMap.mp hDirE_nd).2

  have hDisjIntHull : ∀ t₁ ∈ tris₂, ∀ t₂ ∈ tris₂, t₁ ≠ t₂ →
      Disjoint (triInt2D t₁) (triHull2D t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hdet₁ := hDet2 t₁ ht₁
    have hdet₂ := hDet2 t₂ ht₂
    obtain ⟨hl0, hl1, hl2⟩ := (hIntChar t₁ p hdet₁).mp hp₁
    let S : Set (ℝ × ℝ) := ({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}
    obtain ⟨hm0, hm1, hm2⟩ := hMissingBound t₁ S hdet₁ Set.inter_subset_left
    have hp_convS : p ∈ convexHull ℝ S := by
      rw [← hInter2 t₁ ht₁ t₂ ht₂]
      exact ⟨hp₁.1, hp₂⟩
    have h1_in_S : t₁.1 ∈ S := by
      by_contra h; linarith [hm0 h p hp_convS]
    have h2_in_S : t₁.2.1 ∈ S := by
      by_contra h; linarith [hm1 h p hp_convS]
    have h3_in_S : t₁.2.2 ∈ S := by
      by_contra h; linarith [hm2 h p hp_convS]
    obtain ⟨hd12, hd23, hd31⟩ := hTriDistinct t₁ hdet₁
    have hEdgeDisj : List.Disjoint (triEdgeList t₁) (triEdgeList t₂) :=
      @List.Pairwise.forall _ _ _ ⟨fun _ _ h => h.symm⟩ hPairDisjDir t₁ ht₁ t₂ ht₂ hne
    have ha : t₁.1 = t₂.1 ∨ t₁.1 = t₂.2.1 ∨ t₁.1 = t₂.2.2 := by
      simpa using h1_in_S.2
    have hb : t₁.2.1 = t₂.1 ∨ t₁.2.1 = t₂.2.1 ∨ t₁.2.1 = t₂.2.2 := by
      simpa using h2_in_S.2
    have hc : t₁.2.2 = t₂.1 ∨ t₁.2.2 = t₂.2.1 ∨ t₁.2.2 = t₂.2.2 := by
      simpa using h3_in_S.2
    rcases t₁ with ⟨a, b, c⟩
    rcases t₂ with ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩
    let x : ℝ × ℝ := (x1, x2)
    let y : ℝ × ℝ := (y1, y2)
    let z : ℝ × ℝ := (z1, z2)
    change a = x ∨ a = y ∨ a = z at ha
    change b = x ∨ b = y ∨ b = z at hb
    change c = x ∨ c = y ∨ c = z at hc
    change a ≠ b at hd12
    change b ≠ c at hd23
    change c ≠ a at hd31
    change (a, b, c) ≠ (x, y, z) at hne
    change 0 < det2D (b - a) (c - a) at hdet₁
    change 0 < det2D (y - x) (z - x) at hdet₂
    have hNo12 : (a, b) ∉ [(x, y), (y, z), (z, x)] :=
      @hEdgeDisj (a, b) (by simp [triEdgeList])
    have hOdd1 : det2D (z - x) (y - x) + det2D (y - x) (z - x) = 0 := by
      dsimp [x, y, z, det2D]; ring
    have hOdd2 : det2D (x - y) (z - y) + det2D (y - x) (z - x) = 0 := by
      dsimp [x, y, z, det2D]; ring
    have hOdd3 : det2D (y - z) (x - z) + det2D (y - x) (z - x) = 0 := by
      dsimp [x, y, z, det2D]; ring
    rcases ha with ha | ha | ha <;>
      rcases hb with hb | hb | hb <;>
      rcases hc with hc | hc | hc <;>
      (rw [ha, hb] at hd12 hNo12;
       rw [hb, hc] at hd23;
       rw [hc, ha] at hd31;
       rw [ha, hb, hc] at hne hdet₁;
       first
       | exact hd12 rfl
       | exact hd23 rfl
       | exact hd31 rfl
       | exact hne rfl
       | (apply hNo12; simp; done)
       | linarith)

  have hDisj_tris2 : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris₂ := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : tris₂[i]'hi ≠ tris₂[j]'hj :=
      (List.pairwise_iff_getElem.mp hTris2_nd) i j hi hj hij
    exact (hDisjIntHull _ (List.getElem_mem hi) _ (List.getElem_mem hj) hne).mono_right
      Set.sdiff_subset

  
  have hTriEdgesSub : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), triEdges2D t ⊆ triHull2D t := by
    intro t
    have hConv : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
    have ht1 : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have ht2 : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have ht3 : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    rintro p ((h12 | h23) | h31)
    · exact hConv.segment_subset ht1 ht2 h12
    · exact hConv.segment_subset ht2 ht3 h23
    · exact hConv.segment_subset ht3 ht1 h31

  have hQEdgeTri : ∀ i : Fin M,
      ∃ t ∈ tris₂,
        (β i = (t.1, t.2.1) ∨ β i = (t.2.1, t.2.2) ∨ β i = (t.2.2, t.1)) ∧
        segment ℝ (β i).1 (β i).2 ⊆ triEdges2D t := by
    intro i
    have hβ_dir : β i ∈ dirE := hQ_in_dirE i
    rcases List.mem_flatMap.mp hβ_dir with ⟨t, ht, ht_ed⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_ed
    refine ⟨t, ht, ht_ed, ?_⟩
    rcases ht_ed with h1 | h2 | h3
    · rw [h1]
      exact fun p hp => Or.inl (Or.inl hp)
    · rw [h2]
      exact fun p hp => Or.inl (Or.inr hp)
    · rw [h3]
      exact fun p hp => Or.inr hp

  let D₂ : Set (ℝ × ℝ) := ⋃ t ∈ tris₂, triHull2D t
  let D_M : Set (ℝ × ℝ) := ⋃ s ∈ tris_M, triHull2D s

  have hSubD2 : polyEdgeSet2D Q ⊆ D₂ := by
    intro p hp
    rw [polyEdgeSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨i, hi_seg⟩
    obtain ⟨t, ht, _, hseg_sub⟩ := hQEdgeTri i
    exact Set.mem_biUnion ht (hTriEdgesSub t (hseg_sub hi_seg))

  have hDisjIntEdge : ∀ t₀ ∈ tris₂, Disjoint (triInt2D t₀) (polyEdgeSet2D Q) := by
    intro t₀ ht₀
    rw [Set.disjoint_left]
    intro p hp_int hp_poly
    rw [polyEdgeSet2D, Set.mem_iUnion] at hp_poly
    rcases hp_poly with ⟨i, hi_seg⟩
    obtain ⟨t_i, ht_i, _, hseg_sub⟩ := hQEdgeTri i
    have hp_edges : p ∈ triEdges2D t_i := hseg_sub hi_seg
    by_cases heq : t_i = t₀
    · subst heq
      exact hp_int.2 hp_edges
    · exact Set.disjoint_left.mp (hDisjIntHull t₀ ht₀ t_i ht_i (Ne.symm heq)) hp_int
        (hTriEdgesSub t_i hp_edges)

  have hSingleHitSum : ∀ {α : Type} (L : List α) (g : α → ℤ) (a₀ : α),
      L.Nodup → a₀ ∈ L → g a₀ = 1 → (∀ a ∈ L, a ≠ a₀ → g a = 0) → (L.map g).sum = 1 := by
    intro α L g a₀
    induction L with
    | nil =>
      intro _ ha₀ _ _
      cases ha₀
    | cons b bs ih =>
      intro hnd ha₀ hg1 hg0
      rcases List.nodup_cons.mp hnd with ⟨hb_not, hbs_nd⟩
      rcases List.mem_cons.mp ha₀ with rfl | ha₀_bs
      · simp only [List.map_cons, List.sum_cons, hg1]
        have hzero : (bs.map g).sum = 0 := by
          refine List.sum_eq_zero (fun z hz => ?_)
          rcases List.mem_map.mp hz with ⟨a, ha_bs, rfl⟩
          exact hg0 a (List.mem_cons_of_mem _ ha_bs) (fun h => hb_not (h ▸ ha_bs))
        rw [hzero, add_zero]
      · simp only [List.map_cons, List.sum_cons]
        have hb0 : g b = 0 := hg0 b (List.mem_cons_self ..) (fun h => hb_not (h ▸ ha₀_bs))
        have hrest : (bs.map g).sum = 1 :=
          ih hbs_nd ha₀_bs hg1 (fun a ha => hg0 a (List.mem_cons_of_mem b ha))
        rw [hb0, hrest, zero_add]

  have hIntWinding1 : ∀ t₀ ∈ tris₂, ∀ x ∈ triInt2D t₀, wRay Q x = 1 := by
    intro t₀ ht₀ x hx
    rw [hW_eq x]
    refine hSingleHitSum tris₂ (fun t => wRay [t.1, t.2.1, t.2.2] x) t₀ hTris2_nd ht₀ ?_ ?_
    · exact (hWind.2.2.2.2.1 t₀.1 t₀.2.1 t₀.2.2 1 (Or.inl rfl)
        (by simpa using hDet2 t₀ ht₀)).2.1 x hx
    · intro t ht hne
      have hx_not : x ∉ triHull2D t :=
        Set.disjoint_left.mp (hDisjIntHull t₀ ht₀ t ht (Ne.symm hne)) hx
      exact (hWind.2.2.2.2.1 t.1 t.2.1 t.2.2 1 (Or.inl rfl)
        (by simpa using hDet2 t ht)).1 x hx_not

  have hε1 : ε_M = 1 := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil tris₂ hTris2_ne
    let c₀ := (1 / 3 : ℝ) • t₀.1 + (1 / 3 : ℝ) • t₀.2.1 + (1 / 3 : ℝ) • t₀.2.2
    have hc₀_int : c₀ ∈ triInt2D t₀ := hCentroid t₀ (hDet2 t₀ ht₀)
    have hc₀_w1 : wRay Q c₀ = 1 := hIntWinding1 t₀ ht₀ c₀ hc₀_int
    have hc₀_not_edge : c₀ ∉ polyEdgeSet2D Q :=
      Set.disjoint_left.mp (hDisjIntEdge t₀ ht₀) hc₀_int
    have hOr : wRay Q c₀ = 0 ∨ wRay Q c₀ = ε_M := (hPT_M.2.2.2.2.1 c₀ hc₀_not_edge).2
    omega

  have hDM_sub_D2 : D_M ⊆ D₂ := by
    intro p hp_DM
    by_contra hp_not_D2
    have hp_not_edge : p ∉ polyEdgeSet2D Q := fun hp_e => hp_not_D2 (hSubD2 hp_e)
    have hw1 : wRay Q p = 1 := by
      have hwε := (hPT_M.2.2.2.2.1 p hp_not_edge).1.mp hp_DM
      rwa [hε1] at hwε
    have hw0 : wRay Q p = 0 := by
      rw [hW_eq p]
      refine List.sum_eq_zero (fun z hz => ?_)
      rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
      have hp_not_t : p ∉ triHull2D t := fun hpt => hp_not_D2 (Set.mem_biUnion ht hpt)
      exact (hWind.2.2.2.2.1 t.1 t.2.1 t.2.2 1 (Or.inl rfl)
        (by simpa using hDet2 t ht)).1 p hp_not_t
    omega

  have hClosed_DM : IsClosed D_M := by
    have hClosedList : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        IsClosed (⋃ s ∈ L, triHull2D s) := by
      intro L
      induction L with
      | nil => simp
      | cons s ss ih =>
        have hEq : (⋃ u ∈ s :: ss, triHull2D u) = triHull2D s ∪ (⋃ u ∈ ss, triHull2D u) := by
          ext p; simp
        rw [hEq]
        have hFin : ({s.1, s.2.1, s.2.2} : Set (ℝ × ℝ)).Finite := by simp
        exact (hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed.union ih
    exact hClosedList tris_M

  have hD2_sub_DM : D₂ ⊆ D_M := by
    intro p hp_D2
    rcases Set.mem_iUnion₂.mp hp_D2 with ⟨t, ht, hp_t⟩
    by_contra hp_not_DM
    obtain ⟨r, hr_pos, hBall_compl⟩ :=
      Metric.isOpen_iff.mp hClosed_DM.isOpen_compl p hp_not_DM
    obtain ⟨q, hq_ball, hq_int⟩ := hDense t (hDet2 t ht) p hp_t r hr_pos
    have hq_not_edge : q ∉ polyEdgeSet2D Q :=
      Set.disjoint_left.mp (hDisjIntEdge t ht) hq_int
    have hq_w1 : wRay Q q = ε_M := by
      rw [hIntWinding1 t ht q hq_int, hε1]
    have hq_DM : q ∈ D_M := (hPT_M.2.2.2.2.1 q hq_not_edge).1.mpr hq_w1
    exact hBall_compl hq_ball hq_DM

  have hCarrierEq : D₂ = D_M := Set.Subset.antisymm hD2_sub_DM hDM_sub_D2

  have hClosed_poly : IsClosed (polyEdgeSet2D Q) := by
    unfold polyEdgeSet2D
    refine isClosed_iUnion_of_finite (fun i => ?_)
    rw [segment_eq_image]
    have hCont : Continuous (fun θ : ℝ =>
        (1 - θ) • (Q[i.val]'i.isLt) +
          θ • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (isCompact_Icc.image hCont).isClosed

  have hIntBall : ∀ v ∈ sd2PlanarVerts tris₂, v ∉ Q →
      ∃ δ : ℝ, 0 < δ ∧ Metric.ball v δ ⊆ D₂ := by
    intro v hv hv_not_Q
    have hv_tv_ex : ∃ tv ∈ tris₂, v ∈ triHull2D tv := by
      unfold sd2PlanarVerts at hv
      rw [Finset.mem_biUnion] at hv
      rcases hv with ⟨tv, htv_fs, hv_fs⟩
      refine ⟨tv, List.mem_toFinset.mp htv_fs, subset_convexHull ℝ _ ?_⟩
      simpa using hv_fs
    obtain ⟨tv, htv, hv_tv⟩ := hv_tv_ex
    have hv_not_edge : v ∉ polyEdgeSet2D Q := by
      intro hv_edge
      rw [polyEdgeSet2D, Set.mem_iUnion] at hv_edge
      rcases hv_edge with ⟨i, hv_seg⟩
      obtain ⟨ti, hti, hti_cases, hseg_sub⟩ := hQEdgeTri i
      have hv_ti_hull : v ∈ triHull2D ti := hTriEdgesSub ti (hseg_sub hv_seg)
      have hv_iso := hIso_tris2 v hv ti hti hv_ti_hull
      obtain ⟨hopp12, hopp23, hopp31⟩ := hOppOffSeg ti (hDet2 ti hti)
      have hQi_mem : (β i).1 ∈ Q := List.getElem_mem i.isLt
      have hQi1_mem : (β i).2 ∈ Q := List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      change v ∈ segment ℝ (β i).1 (β i).2 at hv_seg
      rcases hti_cases with h1 | h2 | h3
      · have he1 : (β i).1 = ti.1 := (Prod.mk.inj h1).1
        have he2 : (β i).2 = ti.2.1 := (Prod.mk.inj h1).2
        rcases hv_iso with hv1 | hv2 | hv3
        · exact hv_not_Q (by rw [hv1, ← he1]; exact hQi_mem)
        · exact hv_not_Q (by rw [hv2, ← he2]; exact hQi1_mem)
        · rw [hv3, he1, he2] at hv_seg
          exact hopp12 hv_seg
      · have he1 : (β i).1 = ti.2.1 := (Prod.mk.inj h2).1
        have he2 : (β i).2 = ti.2.2 := (Prod.mk.inj h2).2
        rcases hv_iso with hv1 | hv2 | hv3
        · rw [hv1, he1, he2] at hv_seg
          exact hopp23 hv_seg
        · exact hv_not_Q (by rw [hv2, ← he1]; exact hQi_mem)
        · exact hv_not_Q (by rw [hv3, ← he2]; exact hQi1_mem)
      · have he1 : (β i).1 = ti.2.2 := (Prod.mk.inj h3).1
        have he2 : (β i).2 = ti.1 := (Prod.mk.inj h3).2
        rcases hv_iso with hv1 | hv2 | hv3
        · exact hv_not_Q (by rw [hv1, ← he2]; exact hQi1_mem)
        · rw [hv2, he1, he2] at hv_seg
          exact hopp31 hv_seg
        · exact hv_not_Q (by rw [hv3, ← he1]; exact hQi_mem)
    obtain ⟨δ, hδ_pos, hBall_compl⟩ :=
      Metric.isOpen_iff.mp hClosed_poly.isOpen_compl v hv_not_edge
    have hDisj_ball : Disjoint (Metric.ball v δ) (polyEdgeSet2D Q) :=
      Set.disjoint_left.mpr (fun z hz hze => hBall_compl hz hze)
    obtain ⟨y, hy_ball, hy_int⟩ := hDense tv (hDet2 tv htv) v hv_tv δ hδ_pos
    have hy_w1 : wRay Q y = 1 := hIntWinding1 tv htv y hy_int
    refine ⟨δ, hδ_pos, fun z hz => ?_⟩
    have hz_w : wRay Q z = wRay Q y :=
      hWind.2.2.1 Q hM3 (Metric.ball v δ) (convex_ball v δ).isPreconnected
        hDisj_ball z hz y hy_ball
    have hz_not_edge : z ∉ polyEdgeSet2D Q := hBall_compl hz
    have hz_wε : wRay Q z = ε_M := by rw [hz_w, hy_w1, hε1]
    have hz_DM : z ∈ D_M := (hPT_M.2.2.2.2.1 z hz_not_edge).1.mpr hz_wε
    rwa [hCarrierEq]

  exact ⟨hQ_nd, hQ_sub_V2, hDoubleEdge, hDisj_tris2, hIso_tris2, hε1, hCarrierEq, hIntBall⟩


theorem local_cone_angle_invariance_2d : (∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      triLocalAngle2D t t.1 + triLocalAngle2D t t.2.1 + triLocalAngle2D t t.2.2 = Real.pi) ∧
    (∀ x : ℝ × ℝ,
      ∃ t_big : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (t_big.2.1 - t_big.1) (t_big.2.2 - t_big.1) ∧
        x ∈ triInt2D t_big ∧
        Metric.ball x (1 / 2) ⊆ triHull2D t_big) ∧
    (∀ (T₁ T₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (x : ℝ × ℝ) (r : ℝ),
      0 < r →
      (∀ t ∈ T₁, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      List.Pairwise (fun a b => Disjoint (triInt2D a) (triInt2D b)) T₁ →
      (∀ s ∈ T₂, 0 < det2D (s.2.1 - s.1) (s.2.2 - s.1)) →
      List.Pairwise (fun a b => Disjoint (triInt2D a) (triInt2D b)) T₂ →
      Metric.ball x r ∩ (⋃ t ∈ T₁, triHull2D t) =
        Metric.ball x r ∩ (⋃ s ∈ T₂, triHull2D s) →
      (T₁.map (fun t => triLocalAngle2D t x)).sum =
        (T₂.map (fun s => triLocalAngle2D s x)).sum) :=
by
  classical
  let wedgeAngle : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun u v => InnerProductGeometry.angle (toE2 u) (toE2 v)
  let coneWedge : (ℝ × ℝ) → (ℝ × ℝ) → Set (ℝ × ℝ) :=
    fun u v => {z | 0 ≤ det2D u z ∧ 0 ≤ det2D z v}
  let openConeWedge : (ℝ × ℝ) → (ℝ × ℝ) → Set (ℝ × ℝ) :=
    fun u v => {z | 0 < det2D u z ∧ 0 < det2D z v}

  
  
  
  have hPlucker : ∀ a b c d : ℝ × ℝ,
      det2D a b * det2D c d - det2D a c * det2D b d + det2D a d * det2D b c = 0 := by
    intro a b c d; simp only [det2D]; ring

  have hDetSwap : ∀ u v : ℝ × ℝ, det2D v u = -det2D u v := by
    intro u v; simp only [det2D]; ring

  have hDetSelf : ∀ u : ℝ × ℝ, det2D u u = 0 := by
    intro u; simp only [det2D]; ring

  have hDetSmulL : ∀ (c : ℝ) (u v : ℝ × ℝ), det2D (c • u) v = c * det2D u v := by
    intro c u v; simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

  have hDetSmulR : ∀ (c : ℝ) (u v : ℝ × ℝ), det2D u (c • v) = c * det2D u v := by
    intro c u v; simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

  have hToE2_zero : toE2 0 = 0 := by
    ext i; fin_cases i <;> simp [toE2]

  have hToE2_add : ∀ p q : ℝ × ℝ, toE2 (p + q) = toE2 p + toE2 q := by
    intro p q; ext i; fin_cases i <;> simp [toE2]

  have hToE2_sub : ∀ p q : ℝ × ℝ, toE2 (p - q) = toE2 p - toE2 q := by
    intro p q; ext i; fin_cases i <;> simp [toE2]

  have hToE2_neg : ∀ p : ℝ × ℝ, toE2 (-p) = -toE2 p := by
    intro p; ext i; fin_cases i <;> simp [toE2]

  have hToE2_smul : ∀ (c : ℝ) (p : ℝ × ℝ), toE2 (c • p) = c • toE2 p := by
    intro c p; ext i; fin_cases i <;> simp [toE2]

  have hToE2_inj : ∀ {p q : ℝ × ℝ}, toE2 p = toE2 q → p = q := by
    intro p q h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 1) h
    simp [toE2] at h0 h1
    exact Prod.ext h0 h1

  have hVertEq : ∀ p a q : ℝ × ℝ,
      EuclideanGeometry.angle (toE2 p) (toE2 a) (toE2 q) = wedgeAngle (p - a) (q - a) := by
    intro p a q
    change InnerProductGeometry.angle (toE2 p -ᵥ toE2 a) (toE2 q -ᵥ toE2 a) =
      InnerProductGeometry.angle (toE2 (p - a)) (toE2 (q - a))
    rw [vsub_eq_sub, vsub_eq_sub, ← hToE2_sub, ← hToE2_sub]

  have hAngleOrigin : ∀ u v : ℝ × ℝ,
      EuclideanGeometry.angle (toE2 u) 0 (toE2 v) = wedgeAngle u v := by
    intro u v
    rw [← hToE2_zero, hVertEq, sub_zero, sub_zero]

  have hScale : ∀ (u v : ℝ × ℝ) (c₁ c₂ : ℝ),
      0 < c₁ → 0 < c₂ → wedgeAngle (c₁ • u) (c₂ • v) = wedgeAngle u v := by
    intro u v c₁ c₂ hc₁ hc₂
    dsimp only [wedgeAngle]
    rw [hToE2_smul, hToE2_smul,
        InnerProductGeometry.angle_smul_left_of_pos _ _ hc₁,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hc₂]

  have hTriVertNe : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t hdet
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h] at hdet; simp [det2D] at hdet
    · intro h; rw [h] at hdet; simp [det2D] at hdet
    · intro h; rw [h, hDetSelf] at hdet; linarith

  have hTriSumPi : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      triLocalAngle2D t t.1 + triLocalAngle2D t t.2.1 + triLocalAngle2D t t.2.2 = Real.pi := by
    intro t hdet
    obtain ⟨h12, h13, h23⟩ := hTriVertNe t hdet
    have h1_hull : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have h2_hull : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have h3_hull : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have ha1 : triLocalAngle2D t t.1 = EuclideanGeometry.angle (toE2 t.2.1) (toE2 t.1) (toE2 t.2.2) := by
      unfold triLocalAngle2D; simp only [h1_hull, not_true_eq_false, ↓reduceIte]
    have ha2 : triLocalAngle2D t t.2.1 = EuclideanGeometry.angle (toE2 t.2.2) (toE2 t.2.1) (toE2 t.1) := by
      unfold triLocalAngle2D; simp only [h2_hull, not_true_eq_false, h12.symm, ↓reduceIte]
    have ha3 : triLocalAngle2D t t.2.2 = EuclideanGeometry.angle (toE2 t.1) (toE2 t.2.2) (toE2 t.2.1) := by
      unfold triLocalAngle2D; simp only [h3_hull, not_true_eq_false, h13.symm, h23.symm, ↓reduceIte]
    rw [ha1, ha2, ha3]
    have hE12 : toE2 t.1 ≠ toE2 t.2.1 := fun h => h12 (hToE2_inj h)
    have hSum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
      (p₁ := toE2 t.2.1) (p₂ := toE2 t.1) (toE2 t.2.2) hE12
    linarith

  have hEdgePi : ∀ (u v a : ℝ × ℝ) (c : ℝ),
      c < 0 → u = c • v → wedgeAngle u a + wedgeAngle a v = Real.pi := by
    intro u v a c hc hu
    dsimp only [wedgeAngle]
    rw [hu, hToE2_smul,
        InnerProductGeometry.angle_smul_left_of_neg _ _ hc,
        InnerProductGeometry.angle_neg_left,
        InnerProductGeometry.angle_comm (toE2 a) (toE2 v)]
    ring

  have hSplit : ∀ u v w : ℝ × ℝ,
      0 < det2D u w → 0 < det2D w v → 0 < det2D u v →
      wedgeAngle u w + wedgeAngle w v = wedgeAngle u v := by
    intro u v w huw hwv huv
    let D : ℝ := det2D u v
    have hD : 0 < D := huv
    let α : ℝ := det2D w v / D
    let β : ℝ := det2D u w / D
    have hα : 0 < α := div_pos hwv hD
    have hβ : 0 < β := div_pos huw hD
    let s : ℝ := α + β
    have hs : 0 < s := add_pos hα hβ
    let θ : ℝ := β / s
    have hθ_pos : 0 < θ := div_pos hβ hs
    have h1θ_eq : 1 - θ = α / s := by
      dsimp only [θ, s]; field_simp [ne_of_gt hs]; ring
    have h1θ_pos : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos hα hs
    have hw_eq : w = α • u + β • v := by
      apply Prod.ext
      · dsimp only [α, β, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [ne_of_gt hD]
        dsimp only [D, det2D]; ring
      · dsimp only [α, β, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [ne_of_gt hD]
        dsimp only [D, det2D]; ring
    let m : ℝ × ℝ := s⁻¹ • w
    have hw_sm : w = s • m := (smul_inv_smul₀ (ne_of_gt hs) w).symm
    have hm_eq : m = (1 - θ) • u + θ • v := by
      rw [h1θ_eq]
      dsimp only [m, θ]
      rw [hw_eq, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
    let u_e := toE2 u
    let v_e := toE2 v
    let m_e := toE2 m
    have hu_ne : u_e ≠ 0 := by
      intro h
      have hu0 : u = 0 := hToE2_inj (h.trans hToE2_zero.symm)
      rw [hu0] at huv; simp [det2D] at huv
    have hv_ne : v_e ≠ 0 := by
      intro h
      have hv0 : v = 0 := hToE2_inj (h.trans hToE2_zero.symm)
      rw [hv0] at huv; simp [det2D] at huv
    have hme_eq : m_e = (1 - θ) • u_e + θ • v_e := by
      dsimp only [m_e, u_e, v_e]
      rw [hm_eq, hToE2_add, hToE2_smul, hToE2_smul]
    have hmu : m_e - u_e = θ • (v_e - u_e) := by
      rw [hme_eq]; ext i; simp; ring
    have hmv : m_e - v_e = (1 - θ) • (u_e - v_e) := by
      rw [hme_eq]; ext i; simp; ring
    have hum : u_e - m_e = (-θ) • (v_e - u_e) := by
      rw [hme_eq]; ext i; simp; ring
    have hvm : v_e - m_e = (1 - θ) • (v_e - u_e) := by
      rw [hme_eq]; ext i; simp; ring
    have hT1 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := 0) (p₂ := u_e) m_e hu_ne
    have hT2 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := 0) (p₂ := v_e) m_e hv_ne
    have hT3 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := 0) (p₂ := u_e) v_e hu_ne
    have hA1 : EuclideanGeometry.angle 0 u_e m_e = EuclideanGeometry.angle 0 u_e v_e := by
      change InnerProductGeometry.angle (0 -ᵥ u_e) (m_e -ᵥ u_e) =
        InnerProductGeometry.angle (0 -ᵥ u_e) (v_e -ᵥ u_e)
      rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, hmu,
          InnerProductGeometry.angle_smul_right_of_pos _ _ hθ_pos]
    have hA2 : EuclideanGeometry.angle 0 v_e m_e = EuclideanGeometry.angle u_e v_e 0 := by
      rw [EuclideanGeometry.angle_comm u_e v_e 0]
      change InnerProductGeometry.angle (0 -ᵥ v_e) (m_e -ᵥ v_e) =
        InnerProductGeometry.angle (0 -ᵥ v_e) (u_e -ᵥ v_e)
      rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, hmv,
          InnerProductGeometry.angle_smul_right_of_pos _ _ h1θ_pos]
    have hA3 : EuclideanGeometry.angle u_e m_e 0 + EuclideanGeometry.angle v_e m_e 0 = Real.pi := by
      change InnerProductGeometry.angle (u_e -ᵥ m_e) (0 -ᵥ m_e) +
        InnerProductGeometry.angle (v_e -ᵥ m_e) (0 -ᵥ m_e) = Real.pi
      rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, hum, hvm,
          InnerProductGeometry.angle_smul_left_of_neg _ _ (neg_lt_zero.mpr hθ_pos),
          InnerProductGeometry.angle_smul_left_of_pos _ _ h1θ_pos,
          InnerProductGeometry.angle_neg_left]
      ring
    have hO1 : EuclideanGeometry.angle m_e 0 u_e = wedgeAngle u m := by
      rw [EuclideanGeometry.angle_comm m_e 0 u_e]; exact hAngleOrigin u m
    have hO2 : EuclideanGeometry.angle m_e 0 v_e = wedgeAngle m v := hAngleOrigin m v
    have hO3 : EuclideanGeometry.angle v_e 0 u_e = wedgeAngle u v := by
      rw [EuclideanGeometry.angle_comm v_e 0 u_e]; exact hAngleOrigin u v
    have hSumM : wedgeAngle u m + wedgeAngle m v = wedgeAngle u v := by linarith
    have hw1 : wedgeAngle u w = wedgeAngle u m := by
      rw [hw_sm, ← one_smul ℝ u, hScale u m 1 s zero_lt_one hs, one_smul]
    have hw2 : wedgeAngle w v = wedgeAngle m v := by
      rw [hw_sm]
      nth_rw 1 [← one_smul ℝ v]
      rw [hScale m v s 1 hs zero_lt_one]
    rw [hw1, hw2, hSumM]

  have hIntTwoPi : ∀ a b c : ℝ × ℝ,
      0 < det2D b c → 0 < det2D c a → 0 < det2D a b →
      wedgeAngle b c + wedgeAngle c a + wedgeAngle a b = 2 * Real.pi := by
    intro a b c hbc hca hab
    have hb_na : 0 < det2D b (-a) := by
      have h : det2D b (-a) = det2D a b := by simp [det2D]; ring
      linarith
    have hna_c : 0 < det2D (-a) c := by
      have h : det2D (-a) c = det2D c a := by simp [det2D]; ring
      linarith
    have hsp := hSplit b c (-a) hb_na hna_c hbc
    have hw1 : wedgeAngle b (-a) = Real.pi - wedgeAngle a b := by
      dsimp only [wedgeAngle]
      rw [hToE2_neg, InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_comm]
    have hw2 : wedgeAngle (-a) c = Real.pi - wedgeAngle c a := by
      dsimp only [wedgeAngle]
      rw [hToE2_neg, InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_comm]
    linarith

  
  
  
  let bary0 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t p => det2D (t.2.1 - p) (t.2.2 - p) / det2D (t.2.1 - t.1) (t.2.2 - t.1)
  let bary1 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t p => det2D (t.2.2 - p) (t.1 - p) / det2D (t.2.1 - t.1) (t.2.2 - t.1)
  let bary2 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t p => det2D (t.1 - p) (t.2.1 - p) / det2D (t.2.1 - t.1) (t.2.2 - t.1)
  let rotTri : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun t => (t.2.1, t.2.2, t.1)
  let lipConst : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun t =>
      let D := det2D (t.2.1 - t.1) (t.2.2 - t.1)
      (|t.2.2.1 - t.2.1.1| + |t.2.2.2 - t.2.1.2| +
       |t.1.1 - t.2.2.1| + |t.1.2 - t.2.2.2| +
       |t.2.1.1 - t.1.1| + |t.2.1.2 - t.1.2|) / D + 1

  have hBarySum : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      bary0 t p + bary1 t p + bary2 t p = 1 := by
    intro t p hD
    dsimp only [bary0, bary1, bary2]
    field_simp [ne_of_gt hD]
    simp only [det2D, Prod.fst_sub, Prod.snd_sub]
    ring

  have hBaryRec : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 = p := by
    intro t p hD
    apply Prod.ext
    · dsimp only [bary0, bary1, bary2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [ne_of_gt hD]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    · dsimp only [bary0, bary1, bary2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [ne_of_gt hD]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring

  have hBaryAff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p q : ℝ × ℝ) (α β : ℝ),
      α + β = 1 →
      bary0 t (α • p + β • q) = α * bary0 t p + β * bary0 t q ∧
      bary1 t (α • p + β • q) = α * bary1 t p + β * bary1 t q ∧
      bary2 t (α • p + β • q) = α * bary2 t p + β * bary2 t q := by
    intro t p q α β hαβ
    have hβ_eq : β = 1 - α := by linarith
    subst hβ_eq
    refine ⟨?_, ?_, ?_⟩ <;> {
      dsimp only [bary0, bary1, bary2, det2D, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    }

  have hBaryVerts : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (bary0 t t.1 = 1 ∧ bary1 t t.1 = 0 ∧ bary2 t t.1 = 0) ∧
      (bary0 t t.2.1 = 0 ∧ bary1 t t.2.1 = 1 ∧ bary2 t t.2.1 = 0) ∧
      (bary0 t t.2.2 = 0 ∧ bary1 t t.2.2 = 0 ∧ bary2 t t.2.2 = 1) := by
    intro t hD
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> {
      dsimp only [bary0, bary1, bary2]
      rw [div_eq_iff (ne_of_gt hD)]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    }

  have hHullIff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (p ∈ triHull2D t ↔ 0 ≤ bary0 t p ∧ 0 ≤ bary1 t p ∧ 0 ≤ bary2 t p) := by
    intro t p hD
    obtain ⟨hv1, hv2, hv3⟩ := hBaryVerts t hD
    constructor
    · intro hp
      let S : Set (ℝ × ℝ) := {y | 0 ≤ bary0 t y ∧ 0 ≤ bary1 t y ∧ 0 ≤ bary2 t y}
      have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ S := by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨by linarith [hv1.1], by linarith [hv1.2.1], by linarith [hv1.2.2]⟩
        · exact ⟨by linarith [hv2.1], by linarith [hv2.2.1], by linarith [hv2.2.2]⟩
        · exact ⟨by linarith [hv3.1], by linarith [hv3.2.1], by linarith [hv3.2.2]⟩
      have hConvS : Convex ℝ S := by
        intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
        obtain ⟨ha0, ha1, ha2⟩ := hBaryAff t y₁ y₂ α β hαβ
        exact ⟨by rw [ha0]; nlinarith [hy₁.1, hy₂.1],
               by rw [ha1]; nlinarith [hy₁.2.1, hy₂.2.1],
               by rw [ha2]; nlinarith [hy₁.2.2, hy₂.2.2]⟩
      exact convexHull_min hSub hConvS hp
    · rintro ⟨h0, h1, h2⟩
      have hsum := hBarySum t p hD
      have hrec := hBaryRec t p hD
      have hConv := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))
      have ht1 : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have ht2 : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      have ht3 : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      by_cases h12 : bary1 t p + bary2 t p = 0
      · have hb1 : bary1 t p = 0 := by linarith
        have hb2 : bary2 t p = 0 := by linarith
        have hb0 : bary0 t p = 1 := by linarith
        have hp1 : p = t.1 := by
          calc p = bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := hrec.symm
            _ = (1 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 := by rw [hb0, hb1, hb2]
            _ = t.1 := by simp
        rw [hp1]; exact ht1
      · have h12_pos : 0 < bary1 t p + bary2 t p := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let s := bary1 t p + bary2 t p
        let q := (bary1 t p / s) • t.2.1 + (bary2 t p / s) • t.2.2
        have hq : q ∈ triHull2D t := by
          refine hConv ht2 ht3 (div_nonneg h1 (le_of_lt h12_pos))
            (div_nonneg h2 (le_of_lt h12_pos)) ?_
          dsimp only [s]; field_simp [ne_of_gt h12_pos]
        have hp_eq : p = bary0 t p • t.1 + s • q := by
          calc p = bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := hrec.symm
            _ = bary0 t p • t.1 + s • q := by
                dsimp only [q, s]
                rw [smul_add, smul_smul, smul_smul,
                    mul_div_cancel₀ _ (ne_of_gt h12_pos),
                    mul_div_cancel₀ _ (ne_of_gt h12_pos), ← add_assoc]
        rw [hp_eq]
        exact hConv ht1 hq h0 (le_of_lt h12_pos) (by dsimp only [s]; linarith)

  have hEdgesIff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      p ∈ triHull2D t →
      (p ∈ triEdges2D t ↔ bary0 t p = 0 ∨ bary1 t p = 0 ∨ bary2 t p = 0) := by
    intro t p hD hp_hull
    obtain ⟨h0, h1, h2⟩ := (hHullIff t p hD).mp hp_hull
    obtain ⟨hv1, hv2, hv3⟩ := hBaryVerts t hD
    have hsum := hBarySum t p hD
    have hrec := hBaryRec t p hD
    constructor
    · intro hp_edges
      rcases hp_edges with (hab | hbc) | hca
      · rcases hab with ⟨α, β, _, _, hαβ, rfl⟩
        right; right
        rw [(hBaryAff t t.1 t.2.1 α β hαβ).2.2, hv1.2.2, hv2.2.2]; ring
      · rcases hbc with ⟨α, β, _, _, hαβ, rfl⟩
        left
        rw [(hBaryAff t t.2.1 t.2.2 α β hαβ).1, hv2.1, hv3.1]; ring
      · rcases hca with ⟨α, β, _, _, hαβ, rfl⟩
        right; left
        rw [(hBaryAff t t.2.2 t.1 α β hαβ).2.1, hv3.2.1, hv1.2.1]; ring
    · rintro (hz0 | hz1 | hz2)
      · left; right
        refine ⟨bary1 t p, bary2 t p, h1, h2, by linarith, ?_⟩
        calc bary1 t p • t.2.1 + bary2 t p • t.2.2
            = (0 : ℝ) • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := by simp
          _ = bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := by rw [hz0]
          _ = p := hrec
      · right
        refine ⟨bary2 t p, bary0 t p, h2, h0, by linarith, ?_⟩
        calc bary2 t p • t.2.2 + bary0 t p • t.1
            = bary0 t p • t.1 + (0 : ℝ) • t.2.1 + bary2 t p • t.2.2 := by
                simp only [zero_smul, add_zero]; exact add_comm _ _
          _ = bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := by rw [hz1]
          _ = p := hrec
      · left; left
        refine ⟨bary0 t p, bary1 t p, h0, h1, by linarith, ?_⟩
        calc bary0 t p • t.1 + bary1 t p • t.2.1
            = bary0 t p • t.1 + bary1 t p • t.2.1 + (0 : ℝ) • t.2.2 := by simp
          _ = bary0 t p • t.1 + bary1 t p • t.2.1 + bary2 t p • t.2.2 := by rw [hz2]
          _ = p := hrec

  have hIntIff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (p ∈ triInt2D t ↔ 0 < bary0 t p ∧ 0 < bary1 t p ∧ 0 < bary2 t p) := by
    intro t p hD
    constructor
    · rintro ⟨hp_hull, hp_not_edges⟩
      obtain ⟨h0, h1, h2⟩ := (hHullIff t p hD).mp hp_hull
      have hnz : ¬ (bary0 t p = 0 ∨ bary1 t p = 0 ∨ bary2 t p = 0) :=
        fun h => hp_not_edges ((hEdgesIff t p hD hp_hull).mpr h)
      exact ⟨lt_of_le_of_ne h0 (fun h => hnz (Or.inl h.symm)),
             lt_of_le_of_ne h1 (fun h => hnz (Or.inr (Or.inl h.symm))),
             lt_of_le_of_ne h2 (fun h => hnz (Or.inr (Or.inr h.symm)))⟩
    · rintro ⟨h0, h1, h2⟩
      have hp_hull : p ∈ triHull2D t :=
        (hHullIff t p hD).mpr ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩
      refine ⟨hp_hull, fun hp_edges => ?_⟩
      rcases (hEdgesIff t p hD hp_hull).mp hp_edges with hz0 | hz1 | hz2 <;> linarith

  have hLipPos : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) → 0 < lipConst t := by
    intro t hD
    dsimp only [lipConst]
    have hnum : 0 ≤ |t.2.2.1 - t.2.1.1| + |t.2.2.2 - t.2.1.2| +
        |t.1.1 - t.2.2.1| + |t.1.2 - t.2.2.2| +
        |t.2.1.1 - t.1.1| + |t.2.1.2 - t.1.2| := by positivity
    have hdiv : 0 ≤ (|t.2.2.1 - t.2.1.1| + |t.2.2.2 - t.2.1.2| +
        |t.1.1 - t.2.2.1| + |t.1.2 - t.2.2.2| +
        |t.2.1.1 - t.1.1| + |t.2.1.2 - t.1.2|) / det2D (t.2.1 - t.1) (t.2.2 - t.1) :=
      div_nonneg hnum (le_of_lt hD)
    linarith

  have hBaryPerturb : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x z : ℝ × ℝ) (ρ : ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      x + z ∈ Metric.ball x ρ →
      |bary0 t (x + z) - bary0 t x| < lipConst t * ρ ∧
      |bary1 t (x + z) - bary1 t x| < lipConst t * ρ ∧
      |bary2 t (x + z) - bary2 t x| < lipConst t * ρ := by
    intro t x z ρ hD hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_sub_cancel_left,
        max_lt_iff] at hball
    obtain ⟨hz1, hz2⟩ := hball
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (abs_nonneg z.1) hz1
    have hDetBound : ∀ e : ℝ × ℝ, |det2D e z| ≤ (|e.1| + |e.2|) * ρ := by
      intro e
      calc |det2D e z|
          = |e.1 * z.2 + (-e.2) * z.1| := by dsimp only [det2D]; ring_nf
        _ ≤ |e.1 * z.2| + |(-e.2) * z.1| := abs_add_le _ _
        _ = |e.1| * |z.2| + |e.2| * |z.1| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ |e.1| * ρ + |e.2| * ρ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hz2) (abs_nonneg _))
                       (mul_le_mul_of_nonneg_left (le_of_lt hz1) (abs_nonneg _))
        _ = (|e.1| + |e.2|) * ρ := by ring
    let D := det2D (t.2.1 - t.1) (t.2.2 - t.1)
    let N := |t.2.2.1 - t.2.1.1| + |t.2.2.2 - t.2.1.2| +
             |t.1.1 - t.2.2.1| + |t.1.2 - t.2.2.2| +
             |t.2.1.1 - t.1.1| + |t.2.1.2 - t.1.2|
    have h0_diff : bary0 t (x + z) - bary0 t x = det2D (t.2.2 - t.2.1) z / D := by
      dsimp only [bary0, D]; field_simp [ne_of_gt hD]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    have h1_diff : bary1 t (x + z) - bary1 t x = det2D (t.1 - t.2.2) z / D := by
      dsimp only [bary1, D]; field_simp [ne_of_gt hD]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    have h2_diff : bary2 t (x + z) - bary2 t x = det2D (t.2.1 - t.1) z / D := by
      dsimp only [bary2, D]; field_simp [ne_of_gt hD]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    have hb0 := hDetBound (t.2.2 - t.2.1)
    have hb1 := hDetBound (t.1 - t.2.2)
    have hb2 := hDetBound (t.2.1 - t.1)
    simp only [Prod.fst_sub, Prod.snd_sub] at hb0 hb1 hb2
    have hNN0 : |t.2.2.1 - t.2.1.1| + |t.2.2.2 - t.2.1.2| ≤ N := by
      dsimp only [N]; linarith [abs_nonneg (t.1.1 - t.2.2.1), abs_nonneg (t.1.2 - t.2.2.2),
        abs_nonneg (t.2.1.1 - t.1.1), abs_nonneg (t.2.1.2 - t.1.2)]
    have hNN1 : |t.1.1 - t.2.2.1| + |t.1.2 - t.2.2.2| ≤ N := by
      dsimp only [N]; linarith [abs_nonneg (t.2.2.1 - t.2.1.1), abs_nonneg (t.2.2.2 - t.2.1.2),
        abs_nonneg (t.2.1.1 - t.1.1), abs_nonneg (t.2.1.2 - t.1.2)]
    have hNN2 : |t.2.1.1 - t.1.1| + |t.2.1.2 - t.1.2| ≤ N := by
      dsimp only [N]; linarith [abs_nonneg (t.2.2.1 - t.2.1.1), abs_nonneg (t.2.2.2 - t.2.1.2),
        abs_nonneg (t.1.1 - t.2.2.1), abs_nonneg (t.1.2 - t.2.2.2)]
    have hBoundDiv : ∀ {v : ℝ}, |v| ≤ N * ρ → |v / D| < lipConst t * ρ := by
      intro v hv
      rw [abs_div, abs_of_pos hD]
      have hle : |v| / D ≤ (N / D) * ρ := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hv (le_of_lt hD)
      change |v| / D < (N / D + 1) * ρ
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [h0_diff]; exact hBoundDiv (le_trans hb0 (mul_le_mul_of_nonneg_right hNN0 (le_of_lt hρ_pos)))
    · rw [h1_diff]; exact hBoundDiv (le_trans hb1 (mul_le_mul_of_nonneg_right hNN1 (le_of_lt hρ_pos)))
    · rw [h2_diff]; exact hBoundDiv (le_trans hb2 (mul_le_mul_of_nonneg_right hNN2 (le_of_lt hρ_pos)))

  
  have hEncloseBig : ∀ x : ℝ × ℝ,
      ∃ t_big : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (t_big.2.1 - t_big.1) (t_big.2.2 - t_big.1) ∧
        x ∈ triInt2D t_big ∧
        Metric.ball x (1 / 2) ⊆ triHull2D t_big := by
    intro x
    let t_big : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      ((x.1 - 1, x.2 - 1), (x.1 + 2, x.2 - 1), (x.1 - 1, x.2 + 2))
    have hD_big : det2D (t_big.2.1 - t_big.1) (t_big.2.2 - t_big.1) = 9 := by
      dsimp only [t_big, det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hD_pos : 0 < det2D (t_big.2.1 - t_big.1) (t_big.2.2 - t_big.1) := by linarith
    refine ⟨t_big, hD_pos, ?_, ?_⟩
    · rw [hIntIff t_big x hD_pos]
      have hb0 : bary0 t_big x = 1 / 3 := by
        dsimp only [bary0]; rw [hD_big]
        dsimp only [t_big, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hb1 : bary1 t_big x = 1 / 3 := by
        dsimp only [bary1]; rw [hD_big]
        dsimp only [t_big, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hb2 : bary2 t_big x = 1 / 3 := by
        dsimp only [bary2]; rw [hD_big]
        dsimp only [t_big, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hb0, hb1, hb2]; norm_num
    · intro y hy
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hy
      obtain ⟨hy1, hy2⟩ := hy
      rcases abs_lt.mp hy1 with ⟨hy1_lo, hy1_hi⟩
      rcases abs_lt.mp hy2 with ⟨hy2_lo, hy2_hi⟩
      rw [hHullIff t_big y hD_pos]
      have hb0 : bary0 t_big y = (1 - (y.1 - x.1) - (y.2 - x.2)) / 3 := by
        dsimp only [bary0]; rw [hD_big]
        dsimp only [t_big, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hb1 : bary1 t_big y = (y.1 - x.1 + 1) / 3 := by
        dsimp only [bary1]; rw [hD_big]
        dsimp only [t_big, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hb2 : bary2 t_big y = (y.2 - x.2 + 1) / 3 := by
        dsimp only [bary2]; rw [hD_big]
        dsimp only [t_big, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hb0, hb1, hb2]
      exact ⟨by linarith, by linarith, by linarith⟩

  
  have hRotProps : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      det2D ((rotTri t).2.1 - (rotTri t).1) ((rotTri t).2.2 - (rotTri t).1) =
        det2D (t.2.1 - t.1) (t.2.2 - t.1) ∧
      triHull2D (rotTri t) = triHull2D t ∧
      triInt2D (rotTri t) = triInt2D t ∧
      (∀ x : ℝ × ℝ, triLocalAngle2D (rotTri t) x = triLocalAngle2D t x) ∧
      (∀ p : ℝ × ℝ, bary0 (rotTri t) p = bary1 t p ∧
                    bary1 (rotTri t) p = bary2 t p ∧
                    bary2 (rotTri t) p = bary0 t p) := by
    intro t hD
    obtain ⟨h12, h13, h23⟩ := hTriVertNe t hD
    have hDetEq : det2D ((rotTri t).2.1 - (rotTri t).1) ((rotTri t).2.2 - (rotTri t).1) =
        det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
      dsimp only [rotTri, det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hSetEq : ({(rotTri t).1, (rotTri t).2.1, (rotTri t).2.2} : Set (ℝ × ℝ)) =
        {t.1, t.2.1, t.2.2} := by
      dsimp only [rotTri]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hHullEq : triHull2D (rotTri t) = triHull2D t := by
      dsimp only [triHull2D]; rw [hSetEq]
    have hEdgesEq : triEdges2D (rotTri t) = triEdges2D t := by
      dsimp only [rotTri, triEdges2D]; ext y; simp only [Set.mem_union]; tauto
    have hIntEq : triInt2D (rotTri t) = triInt2D t := by
      dsimp only [triInt2D]; rw [hHullEq, hEdgesEq]
    refine ⟨hDetEq, hHullEq, hIntEq, ?_, ?_⟩
    · intro x
      unfold triLocalAngle2D
      rw [hHullEq, hIntEq]
      dsimp only [rotTri]
      by_cases hx_hull : x ∈ triHull2D t
      · simp only [hx_hull, not_true_eq_false, ↓reduceIte]
        by_cases hx1 : x = t.1
        · subst hx1; simp only [h12, h13, ↓reduceIte]
        · by_cases hx2 : x = t.2.1
          · subst hx2; simp only [h12.symm, ↓reduceIte]
          · by_cases hx3 : x = t.2.2
            · subst hx3; simp only [h13.symm, h23.symm, ↓reduceIte]
            · simp only [hx1, hx2, hx3, ↓reduceIte]
      · simp only [hx_hull, not_false_eq_true, ↓reduceIte]
    · intro p
      dsimp only [bary0, bary1, bary2]; rw [hDetEq]; dsimp only [rotTri]
      exact ⟨rfl, rfl, rfl⟩

  
  have hVertexAt1 : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∃ (ws : List ((ℝ × ℝ) × (ℝ × ℝ))) (ρ : ℝ),
        0 < ρ ∧
        (∀ w ∈ ws, 0 < det2D w.1 w.2) ∧
        List.Pairwise (fun w₁ w₂ => Disjoint (openConeWedge w₁.1 w₁.2) (openConeWedge w₂.1 w₂.2)) ws ∧
        (ws.map (fun w => wedgeAngle w.1 w.2)).sum = triLocalAngle2D t t.1 ∧
        (∀ z : ℝ × ℝ, t.1 + z ∈ Metric.ball t.1 ρ →
          (t.1 + z ∈ triHull2D t ↔ ∃ w ∈ ws, z ∈ coneWedge w.1 w.2) ∧
          ((∃ w ∈ ws, z ∈ openConeWedge w.1 w.2) → t.1 + z ∈ triInt2D t)) := by
    intro t hD
    let u := t.2.1 - t.1
    let v := t.2.2 - t.1
    let ρ := 1 / (2 * lipConst t)
    have hL : 0 < lipConst t := hLipPos t hD
    have hρ : 0 < ρ := div_pos zero_lt_one (mul_pos zero_lt_two hL)
    refine ⟨[(u, v)], ρ, hρ, ?_, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_singleton] at hw; subst hw; exact hD
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1_hull : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
      unfold triLocalAngle2D
      simp only [h1_hull, not_true_eq_false, ↓reduceIte]
      exact (hVertEq t.2.1 t.1 t.2.2).symm
    · intro z hball
      have hp := (hBaryPerturb t t.1 z ρ hD hball).1
      have hLρ : lipConst t * ρ = 1 / 2 := by
        dsimp only [ρ]; field_simp [ne_of_gt hL]
      rw [hLρ, (hBaryVerts t hD).1.1] at hp
      have hb0_pos : 0 < bary0 t (t.1 + z) := by linarith [(abs_lt.mp hp).1]
      have hb1_eq : bary1 t (t.1 + z) * det2D u v = det2D z v := by
        dsimp only [bary1, u, v]; rw [div_mul_cancel₀ _ (ne_of_gt hD)]
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
      have hb2_eq : bary2 t (t.1 + z) * det2D u v = det2D u z := by
        dsimp only [bary2, u, v]; rw [div_mul_cancel₀ _ (ne_of_gt hD)]
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
      constructor
      · rw [hHullIff t (t.1 + z) hD]
        simp only [List.mem_singleton, exists_eq_left, coneWedge, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hb1, hb2⟩
          exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨huz, hzv⟩
          exact ⟨le_of_lt hb0_pos,
            le_of_not_gt fun h => by nlinarith,
            le_of_not_gt fun h => by nlinarith⟩
      · simp only [List.mem_singleton, exists_eq_left, openConeWedge, Set.mem_ofPred_eq]
        rintro ⟨huz, hzv⟩
        rw [hIntIff t (t.1 + z) hD]
        exact ⟨hb0_pos,
          lt_of_not_ge fun h => by nlinarith,
          lt_of_not_ge fun h => by nlinarith⟩

  
  have hEdgeAt0 : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      bary0 t x = 0 → 0 < bary1 t x → 0 < bary2 t x →
      ∃ (ws : List ((ℝ × ℝ) × (ℝ × ℝ))) (ρ : ℝ),
        0 < ρ ∧
        (∀ w ∈ ws, 0 < det2D w.1 w.2) ∧
        List.Pairwise (fun w₁ w₂ => Disjoint (openConeWedge w₁.1 w₁.2) (openConeWedge w₂.1 w₂.2)) ws ∧
        (ws.map (fun w => wedgeAngle w.1 w.2)).sum = triLocalAngle2D t x ∧
        (∀ z : ℝ × ℝ, x + z ∈ Metric.ball x ρ →
          (x + z ∈ triHull2D t ↔ ∃ w ∈ ws, z ∈ coneWedge w.1 w.2) ∧
          ((∃ w ∈ ws, z ∈ openConeWedge w.1 w.2) → x + z ∈ triInt2D t)) := by
    intro t x hD hl0 hl1 hl2
    let D := det2D (t.2.1 - t.1) (t.2.2 - t.1)
    let a' := t.1 - x
    let b' := t.2.1 - x
    let c' := t.2.2 - x
    let m12 := min (bary1 t x) (bary2 t x)
    have hm12 : 0 < m12 := lt_min hl1 hl2
    have hL : 0 < lipConst t := hLipPos t hD
    let ρ := m12 / (2 * lipConst t)
    have hρ : 0 < ρ := div_pos hm12 (mul_pos zero_lt_two hL)
    have hca : det2D c' a' = bary1 t x * D := by
      dsimp only [bary1, c', a', D]; rw [div_mul_cancel₀ _ (ne_of_gt hD)]
    have hab : det2D a' b' = bary2 t x * D := by
      dsimp only [bary2, a', b', D]; rw [div_mul_cancel₀ _ (ne_of_gt hD)]
    have hca_pos : 0 < det2D c' a' := by rw [hca]; exact mul_pos hl1 hD
    have hab_pos : 0 < det2D a' b' := by rw [hab]; exact mul_pos hl2 hD
    have hDisj : Disjoint (openConeWedge c' a') (openConeWedge a' b') := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have h := hDetSwap a' z
      linarith [hz1.2, hz2.1]
    refine ⟨[(c', a'), (a', b')], ρ, hρ, ?_, ?_, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hca_pos
      · exact hab_pos
    · rw [List.pairwise_cons]
      exact ⟨fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hDisj,
             List.pairwise_singleton _ _⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      obtain ⟨hv1, hv2, hv3⟩ := hBaryVerts t hD
      have hx_hull : x ∈ triHull2D t :=
        (hHullIff t x hD).mpr ⟨le_of_eq hl0.symm, le_of_lt hl1, le_of_lt hl2⟩
      have hx_not_int : x ∉ triInt2D t := by
        rw [hIntIff t x hD]; intro h; linarith [h.1]
      have hx1 : x ≠ t.1 := fun h => by subst h; linarith [hv1.1]
      have hx2 : x ≠ t.2.1 := fun h => by subst h; linarith [hv2.2.2]
      have hx3 : x ≠ t.2.2 := fun h => by subst h; linarith [hv3.2.1]
      have hAng : triLocalAngle2D t x = Real.pi := by
        unfold triLocalAngle2D
        simp only [hx_hull, not_true_eq_false, hx1, hx2, hx3, hx_not_int, ↓reduceIte]
      rw [hAng]
      have hsum12 : bary1 t x + bary2 t x = 1 := by
        have hs := hBarySum t x hD; linarith
      have hlin_bc : bary1 t x • b' + bary2 t x • c' = 0 := by
        have hrec := hBaryRec t x hD
        rw [hl0, zero_smul, zero_add] at hrec
        apply Prod.ext
        · have hf := congrArg Prod.fst hrec
          dsimp only [b', c', Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero] at hf ⊢
          calc bary1 t x * (t.2.1.1 - x.1) + bary2 t x * (t.2.2.1 - x.1)
              = (bary1 t x * t.2.1.1 + bary2 t x * t.2.2.1) - (bary1 t x + bary2 t x) * x.1 := by ring
            _ = x.1 - 1 * x.1 := by rw [hf, hsum12]
            _ = 0 := by ring
        · have hs := congrArg Prod.snd hrec
          dsimp only [b', c', Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero] at hs ⊢
          calc bary1 t x * (t.2.1.2 - x.2) + bary2 t x * (t.2.2.2 - x.2)
              = (bary1 t x * t.2.1.2 + bary2 t x * t.2.2.2) - (bary1 t x + bary2 t x) * x.2 := by ring
            _ = x.2 - 1 * x.2 := by rw [hs, hsum12]
            _ = 0 := by ring
      have hc'_eq : c' = (-(bary1 t x / bary2 t x)) • b' := by
        apply Prod.ext
        · have hf := congrArg Prod.fst hlin_bc
          dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at hf ⊢
          field_simp [ne_of_gt hl2]; linarith
        · have hs := congrArg Prod.snd hlin_bc
          dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at hs ⊢
          field_simp [ne_of_gt hl2]; linarith
      exact hEdgePi c' b' a' (-(bary1 t x / bary2 t x))
        (neg_lt_zero.mpr (div_pos hl1 hl2)) hc'_eq
    · intro z hball
      obtain ⟨_, hp1, hp2⟩ := hBaryPerturb t x z ρ hD hball
      have hLρ : lipConst t * ρ = m12 / 2 := by
        dsimp only [ρ]; field_simp [ne_of_gt hL]
      rw [hLρ] at hp1 hp2
      have hm1 : m12 ≤ bary1 t x := min_le_left _ _
      have hm2 : m12 ≤ bary2 t x := min_le_right _ _
      have hb1_pos : 0 < bary1 t (x + z) := by linarith [(abs_lt.mp hp1).1]
      have hb2_pos : 0 < bary2 t (x + z) := by linarith [(abs_lt.mp hp2).1]
      have hsum12 : bary1 t x + bary2 t x = 1 := by
        have hs := hBarySum t x hD; linarith
      have hlin_bc : bary1 t x • b' + bary2 t x • c' = 0 := by
        have hrec := hBaryRec t x hD
        rw [hl0, zero_smul, zero_add] at hrec
        apply Prod.ext
        · have hf := congrArg Prod.fst hrec
          dsimp only [b', c', Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero] at hf ⊢
          calc bary1 t x * (t.2.1.1 - x.1) + bary2 t x * (t.2.2.1 - x.1)
              = (bary1 t x * t.2.1.1 + bary2 t x * t.2.2.1) - (bary1 t x + bary2 t x) * x.1 := by ring
            _ = x.1 - 1 * x.1 := by rw [hf, hsum12]
            _ = 0 := by ring
        · have hs := congrArg Prod.snd hrec
          dsimp only [b', c', Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero] at hs ⊢
          calc bary1 t x * (t.2.1.2 - x.2) + bary2 t x * (t.2.2.2 - x.2)
              = (bary1 t x * t.2.1.2 + bary2 t x * t.2.2.2) - (bary1 t x + bary2 t x) * x.2 := by ring
            _ = x.2 - 1 * x.2 := by rw [hs, hsum12]
            _ = 0 := by ring
      have hdet_rel : bary2 t x * det2D c' z = bary1 t x * det2D z b' := by
        have hf := congrArg Prod.fst hlin_bc
        have hs := congrArg Prod.snd hlin_bc
        dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hf hs
        have hdiff0 : bary2 t x * det2D c' z - bary1 t x * det2D z b' = 0 := by
          calc bary2 t x * det2D c' z - bary1 t x * det2D z b'
              = (bary1 t x * b'.1 + bary2 t x * c'.1) * z.2 -
                (bary1 t x * b'.2 + bary2 t x * c'.2) * z.1 := by
                  dsimp only [det2D]; ring
            _ = 0 * z.2 - 0 * z.1 := by rw [hf, hs]
            _ = 0 := by ring
        linarith
      have hb0_rel : bary2 t x * (bary0 t (x + z) * D) = det2D z b' := by
        have h0_diff : bary0 t (x + z) * D = det2D b' c' + det2D (c' - b') z := by
          dsimp only [bary0, D, b', c']
          rw [div_mul_cancel₀ _ (ne_of_gt hD)]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
        have hbc0 : det2D b' c' = 0 := by
          have : bary0 t x * D = det2D b' c' := by
            dsimp only [bary0, D, b', c']; rw [div_mul_cancel₀ _ (ne_of_gt hD)]
          linarith [show bary0 t x * D = 0 by rw [hl0, zero_mul]]
        rw [h0_diff, hbc0, zero_add]
        have hsub_z : det2D (c' - b') z = det2D c' z + det2D z b' := by
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        rw [hsub_z]
        calc bary2 t x * (det2D c' z + det2D z b')
            = bary2 t x * det2D c' z + bary2 t x * det2D z b' := by ring
          _ = bary1 t x * det2D z b' + bary2 t x * det2D z b' := by rw [hdet_rel]
          _ = (bary1 t x + bary2 t x) * det2D z b' := by ring
          _ = 1 * det2D z b' := by rw [hsum12]
          _ = det2D z b' := by ring
      constructor
      · rw [hHullIff t (x + z) hD]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          coneWedge, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hb0, _, _⟩
          have hzb_nn : 0 ≤ det2D z b' := by nlinarith
          have hcz_nn : 0 ≤ det2D c' z := le_of_not_gt fun h => by nlinarith
          rcases le_total 0 (det2D z a') with hza | hza
          · exact Or.inl ⟨hcz_nn, hza⟩
          · exact Or.inr ⟨by linarith [hDetSwap a' z], hzb_nn⟩
        · rintro (⟨hcz, _⟩ | ⟨_, hzb⟩)
          · have hzb_nn : 0 ≤ det2D z b' := le_of_not_gt fun h => by nlinarith
            have hb0 : 0 ≤ bary0 t (x + z) := le_of_not_gt fun h => by nlinarith
            exact ⟨hb0, le_of_lt hb1_pos, le_of_lt hb2_pos⟩
          · have hb0 : 0 ≤ bary0 t (x + z) := le_of_not_gt fun h => by nlinarith
            exact ⟨hb0, le_of_lt hb1_pos, le_of_lt hb2_pos⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          openConeWedge, Set.mem_ofPred_eq]
        rw [hIntIff t (x + z) hD]
        rintro (⟨hcz, _⟩ | ⟨_, hzb⟩)
        · have hzb_pos : 0 < det2D z b' := lt_of_not_ge fun h => by nlinarith
          have hb0_pos : 0 < bary0 t (x + z) := lt_of_not_ge fun h => by nlinarith
          exact ⟨hb0_pos, hb1_pos, hb2_pos⟩
        · have hb0_pos : 0 < bary0 t (x + z) := lt_of_not_ge fun h => by nlinarith
          exact ⟨hb0_pos, hb1_pos, hb2_pos⟩

  
  have hSingleTri : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∃ (ws : List ((ℝ × ℝ) × (ℝ × ℝ))) (ρ : ℝ),
        0 < ρ ∧
        (∀ w ∈ ws, 0 < det2D w.1 w.2) ∧
        List.Pairwise (fun w₁ w₂ => Disjoint (openConeWedge w₁.1 w₁.2) (openConeWedge w₂.1 w₂.2)) ws ∧
        (ws.map (fun w => wedgeAngle w.1 w.2)).sum = triLocalAngle2D t x ∧
        (∀ z : ℝ × ℝ, x + z ∈ Metric.ball x ρ →
          (x + z ∈ triHull2D t ↔ ∃ w ∈ ws, z ∈ coneWedge w.1 w.2) ∧
          ((∃ w ∈ ws, z ∈ openConeWedge w.1 w.2) → x + z ∈ triInt2D t)) := by
    intro t x hD
    have hL : 0 < lipConst t := hLipPos t hD
    
    by_cases hx_hull : x ∈ triHull2D t
    · 
      by_cases hx1 : x = t.1
      · subst hx1; exact hVertexAt1 t hD
      · by_cases hx2 : x = t.2.1
        · subst hx2
          obtain ⟨hDetR, hHullR, hIntR, hAngR, _⟩ := hRotProps t hD
          have hD1 : 0 < det2D ((rotTri t).2.1 - (rotTri t).1) ((rotTri t).2.2 - (rotTri t).1) :=
            hDetR.symm ▸ hD
          obtain ⟨ws, ρ, hρ, hDetW, hPairW, hSumW, hLocW⟩ := hVertexAt1 (rotTri t) hD1
          refine ⟨ws, ρ, hρ, hDetW, hPairW, ?_, ?_⟩
          · rw [hSumW]; exact hAngR t.2.1
          · intro z hz
            have h := hLocW z hz
            rw [hHullR, hIntR] at h
            exact h
        · by_cases hx3 : x = t.2.2
          · subst hx3
            obtain ⟨hDetR1, hHullR1, hIntR1, hAngR1, _⟩ := hRotProps t hD
            have hD1 : 0 < det2D ((rotTri t).2.1 - (rotTri t).1) ((rotTri t).2.2 - (rotTri t).1) :=
              hDetR1.symm ▸ hD
            obtain ⟨hDetR2, hHullR2, hIntR2, hAngR2, _⟩ := hRotProps (rotTri t) hD1
            have hD2 : 0 < det2D ((rotTri (rotTri t)).2.1 - (rotTri (rotTri t)).1)
                ((rotTri (rotTri t)).2.2 - (rotTri (rotTri t)).1) :=
              hDetR2.symm ▸ hD1
            obtain ⟨ws, ρ, hρ, hDetW, hPairW, hSumW, hLocW⟩ := hVertexAt1 (rotTri (rotTri t)) hD2
            refine ⟨ws, ρ, hρ, hDetW, hPairW, ?_, ?_⟩
            · rw [hSumW, hAngR2 t.2.2, hAngR1 t.2.2]
            · intro z hz
              have h := hLocW z hz
              rw [hHullR2, hHullR1, hIntR2, hIntR1] at h
              exact h
          · 
            by_cases hx_int : x ∈ triInt2D t
            · 
              obtain ⟨hl0, hl1, hl2⟩ := (hIntIff t x hD).mp hx_int
              let D := det2D (t.2.1 - t.1) (t.2.2 - t.1)
              let a' := t.1 - x
              let b' := t.2.1 - x
              let c' := t.2.2 - x
              let m := min (bary0 t x) (min (bary1 t x) (bary2 t x))
              have hm : 0 < m := lt_min hl0 (lt_min hl1 hl2)
              let ρ := m / (2 * lipConst t)
              have hρ : 0 < ρ := div_pos hm (mul_pos zero_lt_two hL)
              have hbc : det2D b' c' = bary0 t x * D := by
                dsimp only [bary0, b', c', D]; rw [div_mul_cancel₀ _ (ne_of_gt hD)]
              have hca : det2D c' a' = bary1 t x * D := by
                dsimp only [bary1, c', a', D]; rw [div_mul_cancel₀ _ (ne_of_gt hD)]
              have hab : det2D a' b' = bary2 t x * D := by
                dsimp only [bary2, a', b', D]; rw [div_mul_cancel₀ _ (ne_of_gt hD)]
              have hbc_pos : 0 < det2D b' c' := by rw [hbc]; exact mul_pos hl0 hD
              have hca_pos : 0 < det2D c' a' := by rw [hca]; exact mul_pos hl1 hD
              have hab_pos : 0 < det2D a' b' := by rw [hab]; exact mul_pos hl2 hD
              refine ⟨[(b', c'), (c', a'), (a', b')], ρ, hρ, ?_, ?_, ?_, ?_⟩
              · intro w hw
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl <;> assumption
              · rw [List.pairwise_cons, List.pairwise_cons]
                refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
                · intro w hw
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl <;> {
                    rw [Set.disjoint_left]; intro z hz1 hz2
                    linarith [hz1.1, hz1.2, hz2.1, hz2.2, hDetSwap c' z, hDetSwap b' z]
                  }
                · intro w hw
                  simp only [List.mem_singleton] at hw; subst hw
                  rw [Set.disjoint_left]; intro z hz1 hz2
                  linarith [hz1.2, hz2.1, hDetSwap a' z]
              · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                have hAng : triLocalAngle2D t x = 2 * Real.pi := by
                  unfold triLocalAngle2D
                  simp only [hx_hull, not_true_eq_false, hx1, hx2, hx3, hx_int, ↓reduceIte]
                rw [hAng, ← add_assoc]
                exact hIntTwoPi a' b' c' hbc_pos hca_pos hab_pos
              · intro z hball
                obtain ⟨hp0, hp1, hp2⟩ := hBaryPerturb t x z ρ hD hball
                have hLρ : lipConst t * ρ = m / 2 := by
                  dsimp only [ρ]; field_simp [ne_of_gt hL]
                rw [hLρ] at hp0 hp1 hp2
                have hm0 : m ≤ bary0 t x := min_le_left _ _
                have hm1 : m ≤ bary1 t x := le_trans (min_le_right _ _) (min_le_left _ _)
                have hm2 : m ≤ bary2 t x := le_trans (min_le_right _ _) (min_le_right _ _)
                have hxz_int : x + z ∈ triInt2D t := by
                  rw [hIntIff t (x + z) hD]
                  exact ⟨by linarith [(abs_lt.mp hp0).1],
                         by linarith [(abs_lt.mp hp1).1],
                         by linarith [(abs_lt.mp hp2).1]⟩
                refine ⟨⟨fun _ => ?_, fun _ => hxz_int.1⟩, fun _ => hxz_int⟩
                
                have hsum := hBarySum t x hD
                have hrec := hBaryRec t x hD
                have hlin_z : bary0 t x * det2D a' z + bary1 t x * det2D b' z +
                    bary2 t x * det2D c' z = 0 := by
                  have hf := congrArg Prod.fst hrec
                  have hs := congrArg Prod.snd hrec
                  dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                    smul_eq_mul] at hf hs
                  have hf' : bary0 t x * a'.1 + bary1 t x * b'.1 + bary2 t x * c'.1 = 0 := by
                    dsimp only [a', b', c', Prod.fst_sub]
                    calc bary0 t x * (t.1.1 - x.1) + bary1 t x * (t.2.1.1 - x.1) +
                          bary2 t x * (t.2.2.1 - x.1)
                        = (bary0 t x * t.1.1 + bary1 t x * t.2.1.1 + bary2 t x * t.2.2.1) -
                          (bary0 t x + bary1 t x + bary2 t x) * x.1 := by ring
                      _ = x.1 - 1 * x.1 := by rw [hf, hsum]
                      _ = 0 := by ring
                  have hs' : bary0 t x * a'.2 + bary1 t x * b'.2 + bary2 t x * c'.2 = 0 := by
                    dsimp only [a', b', c', Prod.snd_sub]
                    calc bary0 t x * (t.1.2 - x.2) + bary1 t x * (t.2.1.2 - x.2) +
                          bary2 t x * (t.2.2.2 - x.2)
                        = (bary0 t x * t.1.2 + bary1 t x * t.2.1.2 + bary2 t x * t.2.2.2) -
                          (bary0 t x + bary1 t x + bary2 t x) * x.2 := by ring
                      _ = x.2 - 1 * x.2 := by rw [hs, hsum]
                      _ = 0 := by ring
                  calc bary0 t x * det2D a' z + bary1 t x * det2D b' z + bary2 t x * det2D c' z
                      = (bary0 t x * a'.1 + bary1 t x * b'.1 + bary2 t x * c'.1) * z.2 -
                        (bary0 t x * a'.2 + bary1 t x * b'.2 + bary2 t x * c'.2) * z.1 := by
                          dsimp only [det2D]; ring
                    _ = 0 * z.2 - 0 * z.1 := by rw [hf', hs']
                    _ = 0 := by ring
                by_contra hnone
                have hn1 : ¬ (0 ≤ det2D b' z ∧ 0 ≤ det2D z c') :=
                  fun h => hnone ⟨(b', c'), by simp, h⟩
                have hn2 : ¬ (0 ≤ det2D c' z ∧ 0 ≤ det2D z a') :=
                  fun h => hnone ⟨(c', a'), by simp, h⟩
                have hn3 : ¬ (0 ≤ det2D a' z ∧ 0 ≤ det2D z b') :=
                  fun h => hnone ⟨(a', b'), by simp, h⟩
                rw [hDetSwap c' z] at hn1
                rw [hDetSwap a' z] at hn2
                rw [hDetSwap b' z] at hn3
                by_cases ha_pos : 0 < det2D a' z
                · have hb_pos : 0 < det2D b' z := by
                    by_contra h; exact hn3 ⟨le_of_lt ha_pos, by linarith⟩
                  have hc_pos : 0 < det2D c' z := by
                    by_contra h; exact hn1 ⟨le_of_lt hb_pos, by linarith⟩
                  nlinarith
                · have ha_le : det2D a' z ≤ 0 := le_of_not_gt ha_pos
                  have hc_neg : det2D c' z < 0 := by
                    by_contra h; exact hn2 ⟨le_of_not_gt h, by linarith⟩
                  have hb_neg : det2D b' z < 0 := by
                    by_contra h; exact hn1 ⟨le_of_not_gt h, by linarith⟩
                  nlinarith
            · 
              obtain ⟨hl0, hl1, hl2⟩ := (hHullIff t x hD).mp hx_hull
              have hsum := hBarySum t x hD
              have hrec := hBaryRec t x hD
              have hZeroOr : bary0 t x = 0 ∨ bary1 t x = 0 ∨ bary2 t x = 0 :=
                (hEdgesIff t x hD hx_hull).mp (by
                  by_contra hne; exact hx_int ⟨hx_hull, hne⟩)
              have hNot12 : ¬ (bary1 t x = 0 ∧ bary2 t x = 0) := by
                rintro ⟨hz1, hz2⟩
                have hz0 : bary0 t x = 1 := by linarith
                rw [← hrec, hz0, hz1, hz2, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hx1
                exact hx1 rfl
              have hNot02 : ¬ (bary0 t x = 0 ∧ bary2 t x = 0) := by
                rintro ⟨hz0, hz2⟩
                have hz1 : bary1 t x = 1 := by linarith
                rw [← hrec, hz0, hz1, hz2, zero_smul, one_smul, zero_smul, zero_add, add_zero] at hx2
                exact hx2 rfl
              have hNot01 : ¬ (bary0 t x = 0 ∧ bary1 t x = 0) := by
                rintro ⟨hz0, hz1⟩
                have hz2 : bary2 t x = 1 := by linarith
                rw [← hrec, hz0, hz1, hz2, zero_smul, zero_smul, one_smul, add_zero, zero_add] at hx3
                exact hx3 rfl
              rcases hZeroOr with hz0 | hz1 | hz2
              · have hp1 : 0 < bary1 t x := lt_of_le_of_ne hl1 (fun h => hNot01 ⟨hz0, h.symm⟩)
                have hp2 : 0 < bary2 t x := lt_of_le_of_ne hl2 (fun h => hNot02 ⟨hz0, h.symm⟩)
                exact hEdgeAt0 t x hD hz0 hp1 hp2
              · have hp0 : 0 < bary0 t x := lt_of_le_of_ne hl0 (fun h => hNot01 ⟨h.symm, hz1⟩)
                have hp2 : 0 < bary2 t x := lt_of_le_of_ne hl2 (fun h => hNot12 ⟨hz1, h.symm⟩)
                obtain ⟨hDetR, hHullR, hIntR, hAngR, hBaryR⟩ := hRotProps t hD
                have hD1 : 0 < det2D ((rotTri t).2.1 - (rotTri t).1) ((rotTri t).2.2 - (rotTri t).1) :=
                  hDetR.symm ▸ hD
                obtain ⟨hbR0, hbR1, hbR2⟩ := hBaryR x
                obtain ⟨ws, ρ, hρ, hDetW, hPairW, hSumW, hLocW⟩ :=
                  hEdgeAt0 (rotTri t) x hD1 (hbR0.trans hz1) (hbR1.symm ▸ hp2) (hbR2.symm ▸ hp0)
                refine ⟨ws, ρ, hρ, hDetW, hPairW, ?_, ?_⟩
                · rw [hSumW, hAngR x]
                · intro z hz
                  have h := hLocW z hz
                  rw [hHullR, hIntR] at h
                  exact h
              · have hp0 : 0 < bary0 t x := lt_of_le_of_ne hl0 (fun h => hNot02 ⟨h.symm, hz2⟩)
                have hp1 : 0 < bary1 t x := lt_of_le_of_ne hl1 (fun h => hNot12 ⟨h.symm, hz2⟩)
                obtain ⟨hDetR1, hHullR1, hIntR1, hAngR1, hBaryR1⟩ := hRotProps t hD
                have hD1 : 0 < det2D ((rotTri t).2.1 - (rotTri t).1) ((rotTri t).2.2 - (rotTri t).1) :=
                  hDetR1.symm ▸ hD
                obtain ⟨hDetR2, hHullR2, hIntR2, hAngR2, hBaryR2⟩ := hRotProps (rotTri t) hD1
                have hD2 : 0 < det2D ((rotTri (rotTri t)).2.1 - (rotTri (rotTri t)).1)
                    ((rotTri (rotTri t)).2.2 - (rotTri (rotTri t)).1) :=
                  hDetR2.symm ▸ hD1
                obtain ⟨hb10, hb11, hb12⟩ := hBaryR1 x
                obtain ⟨hb20, hb21, hb22⟩ := hBaryR2 x
                obtain ⟨ws, ρ, hρ, hDetW, hPairW, hSumW, hLocW⟩ :=
                  hEdgeAt0 (rotTri (rotTri t)) x hD2
                    (hb20.trans (hb11.trans hz2))
                    ((hb21.trans hb12).symm ▸ hp0)
                    ((hb22.trans hb10).symm ▸ hp1)
                refine ⟨ws, ρ, hρ, hDetW, hPairW, ?_, ?_⟩
                · rw [hSumW, hAngR2 x, hAngR1 x]
                · intro z hz
                  have h := hLocW z hz
                  rw [hHullR2, hHullR1, hIntR2, hIntR1] at h
                  exact h
    · 
      have hNeg : bary0 t x < 0 ∨ bary1 t x < 0 ∨ bary2 t x < 0 := by
        rcases lt_or_ge (bary0 t x) 0 with h0 | h0
        · exact Or.inl h0
        · rcases lt_or_ge (bary1 t x) 0 with h1 | h1
          · exact Or.inr (Or.inl h1)
          · rcases lt_or_ge (bary2 t x) 0 with h2 | h2
            · exact Or.inr (Or.inr h2)
            · exfalso; exact hx_hull ((hHullIff t x hD).mpr ⟨h0, h1, h2⟩)
      have hAng : triLocalAngle2D t x = 0 := by
        unfold triLocalAngle2D; simp only [hx_hull, not_false_eq_true, ↓reduceIte]
      rcases hNeg with hn0 | hn1 | hn2
      · let ρ := (-bary0 t x) / (2 * lipConst t)
        have hρ : 0 < ρ := div_pos (neg_pos.mpr hn0) (mul_pos zero_lt_two hL)
        refine ⟨[], ρ, hρ, by simp, List.Pairwise.nil, by simp [hAng], ?_⟩
        intro z hball
        have hp0 := (hBaryPerturb t x z ρ hD hball).1
        have hLρ : lipConst t * ρ = (-bary0 t x) / 2 := by
          dsimp only [ρ]; field_simp [ne_of_gt hL]
        rw [hLρ] at hp0
        have hneg_xz : bary0 t (x + z) < 0 := by linarith [(abs_lt.mp hp0).2]
        have hnot_hull : x + z ∉ triHull2D t := fun hh =>
          not_le_of_gt hneg_xz ((hHullIff t (x + z) hD).mp hh).1
        simp [hnot_hull]
      · let ρ := (-bary1 t x) / (2 * lipConst t)
        have hρ : 0 < ρ := div_pos (neg_pos.mpr hn1) (mul_pos zero_lt_two hL)
        refine ⟨[], ρ, hρ, by simp, List.Pairwise.nil, by simp [hAng], ?_⟩
        intro z hball
        have hp1 := (hBaryPerturb t x z ρ hD hball).2.1
        have hLρ : lipConst t * ρ = (-bary1 t x) / 2 := by
          dsimp only [ρ]; field_simp [ne_of_gt hL]
        rw [hLρ] at hp1
        have hneg_xz : bary1 t (x + z) < 0 := by linarith [(abs_lt.mp hp1).2]
        have hnot_hull : x + z ∉ triHull2D t := fun hh =>
          not_le_of_gt hneg_xz ((hHullIff t (x + z) hD).mp hh).2.1
        simp [hnot_hull]
      · let ρ := (-bary2 t x) / (2 * lipConst t)
        have hρ : 0 < ρ := div_pos (neg_pos.mpr hn2) (mul_pos zero_lt_two hL)
        refine ⟨[], ρ, hρ, by simp, List.Pairwise.nil, by simp [hAng], ?_⟩
        intro z hball
        have hp2 := (hBaryPerturb t x z ρ hD hball).2.2
        have hLρ : lipConst t * ρ = (-bary2 t x) / 2 := by
          dsimp only [ρ]; field_simp [ne_of_gt hL]
        rw [hLρ] at hp2
        have hneg_xz : bary2 t (x + z) < 0 := by linarith [(abs_lt.mp hp2).2]
        have hnot_hull : x + z ∉ triHull2D t := fun hh =>
          not_le_of_gt hneg_xz ((hHullIff t (x + z) hD).mp hh).2.2
        simp [hnot_hull]

  
  
  
  let splitWedgeByRay : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun w q => if 0 < det2D w.1 q ∧ 0 < det2D q w.2 then [(w.1, q), (q, w.2)] else [w]
  let refineWedges : List ((ℝ × ℝ) × (ℝ × ℝ)) → List (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun W R => R.foldl (fun acc q => acc.flatMap (fun w => splitWedgeByRay w q)) W

  have hSplitSingleProps : ∀ (w : (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ),
      0 < det2D w.1 w.2 →
      (∀ w' ∈ splitWedgeByRay w q, 0 < det2D w'.1 w'.2) ∧
      List.Pairwise (fun a b => Disjoint (openConeWedge a.1 a.2) (openConeWedge b.1 b.2))
        (splitWedgeByRay w q) ∧
      ((splitWedgeByRay w q).map (fun w' => wedgeAngle w'.1 w'.2)).sum = wedgeAngle w.1 w.2 ∧
      (∀ z : ℝ × ℝ, (∃ w' ∈ splitWedgeByRay w q, z ∈ coneWedge w'.1 w'.2) ↔ z ∈ coneWedge w.1 w.2) ∧
      (∀ w' ∈ splitWedgeByRay w q, openConeWedge w'.1 w'.2 ⊆ openConeWedge w.1 w.2) ∧
      (∀ w' ∈ splitWedgeByRay w q, q ∉ openConeWedge w'.1 w'.2) ∧
      (∀ w' ∈ splitWedgeByRay w q,
        (w'.1 = w.1 ∨ w'.1 = q) ∧ (w'.2 = w.2 ∨ w'.2 = q)) := by
    intro w q hw_pos
    dsimp only [splitWedgeByRay]
    by_cases hcond : 0 < det2D w.1 q ∧ 0 < det2D q w.2
    · simp only [hcond, and_self, ↓reduceIte]
      obtain ⟨huq, hqv⟩ := hcond
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w' hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl <;> assumption
      · rw [List.pairwise_cons]
        refine ⟨fun w' hw' => ?_, List.pairwise_singleton _ _⟩
        simp only [List.mem_singleton] at hw'; subst hw'
        rw [Set.disjoint_left]; intro z hz1 hz2
        linarith [hz1.2, hz2.1, hDetSwap q z]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact hSplit w.1 w.2 q huq hqv hw_pos
      · intro z
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          coneWedge, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨huz, hzq⟩ | ⟨hqz, hzv⟩)
          · refine ⟨huz, ?_⟩
            have hp' : det2D w.1 q * det2D z w.2 =
                det2D w.1 w.2 * det2D z q + det2D q w.2 * det2D w.1 z := by
              simp only [det2D]; ring
            exact le_of_not_gt fun h => by nlinarith
          · refine ⟨?_, hzv⟩
            have hp' : det2D q w.2 * det2D w.1 z =
                det2D w.1 q * det2D z w.2 + det2D w.1 w.2 * det2D q z := by
              simp only [det2D]; ring
            exact le_of_not_gt fun h => by nlinarith
        · rintro ⟨huz, hzv⟩
          rcases le_total 0 (det2D z q) with hzq | hzq
          · exact Or.inl ⟨huz, hzq⟩
          · exact Or.inr ⟨by linarith [hDetSwap z q], hzv⟩
      · intro w' hw' z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · refine ⟨hz.1, ?_⟩
          have hp' : det2D w.1 q * det2D z w.2 =
              det2D w.1 w.2 * det2D z q + det2D q w.2 * det2D w.1 z := by
            simp only [det2D]; ring
          have h1 := hz.1; have h2 := hz.2
          exact lt_of_not_ge fun h => by nlinarith
        · refine ⟨?_, hz.2⟩
          have hp' : det2D q w.2 * det2D w.1 z =
              det2D w.1 q * det2D z w.2 + det2D w.1 w.2 * det2D q z := by
            simp only [det2D]; ring
          have h1 := hz.1; have h2 := hz.2
          exact lt_of_not_ge fun h => by nlinarith
      · intro w' hw' hq_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · have := hq_in.2; rw [hDetSelf] at this; linarith
        · have := hq_in.1; rw [hDetSelf] at this; linarith
      · intro w' hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl <;> simp
    · simp only [hcond, ↓reduceIte]
      refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_, ?_⟩
      · intro w' hw'; simp only [List.mem_singleton] at hw'; subst hw'; exact hw_pos
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      · intro z; simp only [List.mem_singleton, exists_eq_left]
      · intro w' hw'; simp only [List.mem_singleton] at hw'; subst hw'; exact Set.Subset.rfl
      · intro w' hw'; simp only [List.mem_singleton] at hw'; subst hw'; exact hcond
      · intro w' hw'; simp only [List.mem_singleton] at hw'; subst hw'; simp

  have hStepFlatMap : ∀ (W : List ((ℝ × ℝ) × (ℝ × ℝ))) (q : ℝ × ℝ),
      (∀ w ∈ W, 0 < det2D w.1 w.2) →
      List.Pairwise (fun a b => Disjoint (openConeWedge a.1 a.2) (openConeWedge b.1 b.2)) W →
      let W₁ := W.flatMap (fun w => splitWedgeByRay w q)
      (∀ w' ∈ W₁, 0 < det2D w'.1 w'.2) ∧
      List.Pairwise (fun a b => Disjoint (openConeWedge a.1 a.2) (openConeWedge b.1 b.2)) W₁ ∧
      (W₁.map (fun w' => wedgeAngle w'.1 w'.2)).sum =
        (W.map (fun w => wedgeAngle w.1 w.2)).sum ∧
      (∀ z : ℝ × ℝ, (∃ w' ∈ W₁, z ∈ coneWedge w'.1 w'.2) ↔ (∃ w ∈ W, z ∈ coneWedge w.1 w.2)) ∧
      (∀ w' ∈ W₁, ∃ w ∈ W, openConeWedge w'.1 w'.2 ⊆ openConeWedge w.1 w.2) ∧
      (∀ w' ∈ W₁, q ∉ openConeWedge w'.1 w'.2) ∧
      (∀ w' ∈ W₁, (∃ w ∈ W, w'.1 = w.1 ∨ w'.1 = w.2) ∨ w'.1 = q) ∧
      (∀ w' ∈ W₁, (∃ w ∈ W, w'.2 = w.1 ∨ w'.2 = w.2) ∨ w'.2 = q) := by
    intro W q hDetW hPairW W₁
    have hSumEq : (W₁.map (fun w' => wedgeAngle w'.1 w'.2)).sum =
        (W.map (fun w => wedgeAngle w.1 w.2)).sum := by
      dsimp only [W₁]
      induction W with
      | nil => simp
      | cons w ws ih =>
        have hw := hDetW w (List.mem_cons_self ..)
        have hws := fun u hu => hDetW u (List.mem_cons_of_mem w hu)
        have hPair_ws := (List.pairwise_cons.mp hPairW).2
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        rw [(hSplitSingleProps w q hw).2.2.1, ih hws hPair_ws]
    refine ⟨?_, ?_, hSumEq, ?_, ?_, ?_, ?_, ?_⟩
    · intro w' hw'
      rcases List.mem_flatMap.mp hw' with ⟨w, hwW, hw'S⟩
      exact (hSplitSingleProps w q (hDetW w hwW)).1 w' hw'S
    · dsimp only [W₁]
      rw [List.pairwise_flatMap]
      refine ⟨fun w hwW => (hSplitSingleProps w q (hDetW w hwW)).2.1, ?_⟩
      refine hPairW.imp_of_mem ?_
      intro w₁ w₂ hw₁ hw₂ hDisj12 x hx y hy
      exact Disjoint.mono
        ((hSplitSingleProps w₁ q (hDetW w₁ hw₁)).2.2.2.2.1 x hx)
        ((hSplitSingleProps w₂ q (hDetW w₂ hw₂)).2.2.2.2.1 y hy)
        hDisj12
    · intro z
      constructor
      · rintro ⟨w', hw', hz⟩
        rcases List.mem_flatMap.mp hw' with ⟨w, hwW, hw'S⟩
        exact ⟨w, hwW, ((hSplitSingleProps w q (hDetW w hwW)).2.2.2.1 z).mp ⟨w', hw'S, hz⟩⟩
      · rintro ⟨w, hwW, hz⟩
        obtain ⟨w', hw'S, hz'⟩ := ((hSplitSingleProps w q (hDetW w hwW)).2.2.2.1 z).mpr hz
        exact ⟨w', List.mem_flatMap.mpr ⟨w, hwW, hw'S⟩, hz'⟩
    · intro w' hw'
      rcases List.mem_flatMap.mp hw' with ⟨w, hwW, hw'S⟩
      exact ⟨w, hwW, (hSplitSingleProps w q (hDetW w hwW)).2.2.2.2.1 w' hw'S⟩
    · intro w' hw'
      rcases List.mem_flatMap.mp hw' with ⟨w, hwW, hw'S⟩
      exact (hSplitSingleProps w q (hDetW w hwW)).2.2.2.2.2.1 w' hw'S
    · intro w' hw'
      rcases List.mem_flatMap.mp hw' with ⟨w, hwW, hw'S⟩
      rcases ((hSplitSingleProps w q (hDetW w hwW)).2.2.2.2.2.2 w' hw'S).1 with h1 | hq
      · exact Or.inl ⟨w, hwW, Or.inl h1⟩
      · exact Or.inr hq
    · intro w' hw'
      rcases List.mem_flatMap.mp hw' with ⟨w, hwW, hw'S⟩
      rcases ((hSplitSingleProps w q (hDetW w hwW)).2.2.2.2.2.2 w' hw'S).2 with h2 | hq
      · exact Or.inl ⟨w, hwW, Or.inr h2⟩
      · exact Or.inr hq

  have hFoldRefine : ∀ (R : List (ℝ × ℝ)) (W : List ((ℝ × ℝ) × (ℝ × ℝ))),
      (∀ w ∈ W, 0 < det2D w.1 w.2) →
      List.Pairwise (fun a b => Disjoint (openConeWedge a.1 a.2) (openConeWedge b.1 b.2)) W →
      let W' := refineWedges W R
      (∀ w' ∈ W', 0 < det2D w'.1 w'.2) ∧
      List.Pairwise (fun a b => Disjoint (openConeWedge a.1 a.2) (openConeWedge b.1 b.2)) W' ∧
      (W'.map (fun w' => wedgeAngle w'.1 w'.2)).sum =
        (W.map (fun w => wedgeAngle w.1 w.2)).sum ∧
      (∀ z : ℝ × ℝ, (∃ w' ∈ W', z ∈ coneWedge w'.1 w'.2) ↔ (∃ w ∈ W, z ∈ coneWedge w.1 w.2)) ∧
      (∀ w' ∈ W', ∃ w ∈ W, openConeWedge w'.1 w'.2 ⊆ openConeWedge w.1 w.2) ∧
      (∀ q ∈ R, ∀ w' ∈ W', q ∉ openConeWedge w'.1 w'.2) ∧
      (∀ w' ∈ W', (∃ w ∈ W, w'.1 = w.1 ∨ w'.1 = w.2) ∨ w'.1 ∈ R) ∧
      (∀ w' ∈ W', (∃ w ∈ W, w'.2 = w.1 ∨ w'.2 = w.2) ∨ w'.2 ∈ R) := by
    intro R
    induction R with
    | nil =>
      intro W hDetW hPairW
      dsimp only [refineWedges, List.foldl_nil]
      exact ⟨hDetW, hPairW, rfl, fun _ => Iff.rfl,
        fun w hw => ⟨w, hw, Set.Subset.rfl⟩,
        fun _ hq => by simp at hq,
        fun w hw => Or.inl ⟨w, hw, Or.inl rfl⟩,
        fun w hw => Or.inl ⟨w, hw, Or.inr rfl⟩⟩
    | cons q qs ih =>
      intro W hDetW hPairW
      dsimp only [refineWedges, List.foldl_cons]
      obtain ⟨hDet1, hPair1, hSum1, hHull1, hSub1, hClearQ1, hEnd1_1, hEnd2_1⟩ :=
        hStepFlatMap W q hDetW hPairW
      obtain ⟨hDet2, hPair2, hSum2, hHull2, hSub2, hClearQs, hEnd1_2, hEnd2_2⟩ :=
        ih (W.flatMap (fun w => splitWedgeByRay w q)) hDet1 hPair1
      refine ⟨hDet2, hPair2, hSum2.trans hSum1,
        fun z => (hHull2 z).trans (hHull1 z), ?_, ?_, ?_, ?_⟩
      · intro w' hw'
        obtain ⟨w₁, hw₁, hsub₁⟩ := hSub2 w' hw'
        obtain ⟨w, hw, hsub₀⟩ := hSub1 w₁ hw₁
        exact ⟨w, hw, Set.Subset.trans hsub₁ hsub₀⟩
      · intro r hr w' hw'
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr_qs
        · obtain ⟨w₁, hw₁, hsub₁⟩ := hSub2 w' hw'
          exact fun h => hClearQ1 w₁ hw₁ (hsub₁ h)
        · exact hClearQs r hr_qs w' hw'
      · intro w' hw'
        rcases hEnd1_2 w' hw' with ⟨w₁, hw₁, h1 | h2⟩ | hmem_qs
        · rw [h1]
          rcases hEnd1_1 w₁ hw₁ with hwW | hq
          · exact Or.inl hwW
          · exact Or.inr (by simp [hq])
        · rw [h2]
          rcases hEnd2_1 w₁ hw₁ with hwW | hq
          · exact Or.inl hwW
          · exact Or.inr (by simp [hq])
        · exact Or.inr (List.mem_cons_of_mem q hmem_qs)
      · intro w' hw'
        rcases hEnd2_2 w' hw' with ⟨w₁, hw₁, h1 | h2⟩ | hmem_qs
        · rw [h1]
          rcases hEnd1_1 w₁ hw₁ with hwW | hq
          · exact Or.inl hwW
          · exact Or.inr (by simp [hq])
        · rw [h2]
          rcases hEnd2_1 w₁ hw₁ with hwW | hq
          · exact Or.inl hwW
          · exact Or.inr (by simp [hq])
        · exact Or.inr (List.mem_cons_of_mem q hmem_qs)

  
  have hMutualClearEq : ∀ (u₁ v₁ u₂ v₂ m : ℝ × ℝ),
      0 < det2D u₁ v₁ →
      0 < det2D u₂ v₂ →
      u₁ ∉ openConeWedge u₂ v₂ →
      v₁ ∉ openConeWedge u₂ v₂ →
      u₂ ∉ openConeWedge u₁ v₁ →
      v₂ ∉ openConeWedge u₁ v₁ →
      m ∈ openConeWedge u₁ v₁ →
      m ∈ coneWedge u₂ v₂ →
      openConeWedge u₂ v₂ = openConeWedge u₁ v₁ ∧ wedgeAngle u₂ v₂ = wedgeAngle u₁ v₁ := by
    intro u₁ v₁ u₂ v₂ m hD1 hD2 hu1_clr hv1_clr hu2_clr hv2_clr hm1 hm2
    obtain ⟨hu1m, hmv1⟩ := hm1
    obtain ⟨hu2m_nn, hmv2_nn⟩ := hm2
    
    have hu2m : 0 < det2D u₂ m := by
      rcases lt_or_eq_of_le hu2m_nn with hpos | hzero
      · exact hpos
      · exfalso
        have hp_u1 := hPlucker u₂ v₂ m u₁
        have hp_v1 := hPlucker u₂ v₂ m v₁
        rw [← hzero] at hp_u1 hp_v1
        have hmu1 : det2D m u₁ = -det2D u₁ m := hDetSwap u₁ m
        have hv2m_le : det2D v₂ m ≤ 0 := by linarith [hDetSwap m v₂]
        have hprod_pos : 0 < det2D u₂ u₁ * det2D v₂ m := by nlinarith
        have hv2m_ne : det2D v₂ m ≠ 0 := fun hz => by rw [hz, mul_zero] at hprod_pos; linarith
        have hv2m_neg : det2D v₂ m < 0 := lt_of_le_of_ne hv2m_le hv2m_ne
        have hu2u1_neg : det2D u₂ u₁ < 0 := lt_of_not_ge fun h => by nlinarith
        have hu1u2_pos : 0 < det2D u₁ u₂ := by linarith [hDetSwap u₁ u₂]
        have hu2v1_pos : 0 < det2D u₂ v₁ := lt_of_not_ge fun h => by nlinarith
        exact hu2_clr ⟨hu1u2_pos, hu2v1_pos⟩
    
    have hmv2 : 0 < det2D m v₂ := by
      rcases lt_or_eq_of_le hmv2_nn with hpos | hzero
      · exact hpos
      · exfalso
        have hv2m_zero : det2D v₂ m = 0 := by linarith [hDetSwap m v₂]
        have hp_u1 := hPlucker u₂ v₂ m u₁
        have hp_v1 := hPlucker u₂ v₂ m v₁
        rw [hv2m_zero] at hp_u1 hp_v1
        have hmu1 : det2D m u₁ = -det2D u₁ m := hDetSwap u₁ m
        have hv2u1_neg : det2D v₂ u₁ < 0 := lt_of_not_ge fun h => by nlinarith
        have hu1v2_pos : 0 < det2D u₁ v₂ := by linarith [hDetSwap u₁ v₂]
        have hv2v1_pos : 0 < det2D v₂ v₁ := lt_of_not_ge fun h => by nlinarith
        exact hv2_clr ⟨hu1v2_pos, hv2v1_pos⟩
    
    have hu1u2_zero : det2D u₁ u₂ = 0 := by
      rcases lt_trichotomy (det2D u₁ u₂) 0 with hneg | hzero | hpos
      · exfalso
        have hu2u1_pos : 0 < det2D u₂ u₁ := by linarith [hDetSwap u₁ u₂]
        have hu1v2_le : det2D u₁ v₂ ≤ 0 := le_of_not_gt fun h => hu1_clr ⟨hu2u1_pos, h⟩
        have hp := hPlucker u₂ u₁ m v₂
        nlinarith
      · exact hzero
      · exfalso
        have hu2v1_le : det2D u₂ v₁ ≤ 0 := le_of_not_gt fun h => hu2_clr ⟨hpos, h⟩
        have hp := hPlucker u₁ u₂ m v₁
        nlinarith
    
    have hv1v2_zero : det2D v₁ v₂ = 0 := by
      rcases lt_trichotomy (det2D v₁ v₂) 0 with hneg | hzero | hpos
      · exfalso
        have hv2v1_pos : 0 < det2D v₂ v₁ := by linarith [hDetSwap v₁ v₂]
        have hu1v2_le : det2D u₁ v₂ ≤ 0 := le_of_not_gt fun h => hv2_clr ⟨h, hv2v1_pos⟩
        have hp := hPlucker u₁ m v₂ v₁
        nlinarith
      · exact hzero
      · exfalso
        have hv1v2_pos : 0 < det2D v₁ v₂ := hpos
        have hu2v1_le : det2D u₂ v₁ ≤ 0 := le_of_not_gt fun h => hv1_clr ⟨h, hv1v2_pos⟩
        have hp := hPlucker u₂ m v₁ v₂
        nlinarith
    
    have hu2v1_pos : 0 < det2D u₂ v₁ := by
      have hp := hPlucker u₁ u₂ m v₁
      rw [hu1u2_zero] at hp
      exact lt_of_not_ge fun h => by nlinarith
    have hu1v2_pos : 0 < det2D u₁ v₂ := by
      have hp := hPlucker u₁ m v₂ v₁
      have hv2v1_zero : det2D v₂ v₁ = 0 := by linarith [hDetSwap v₁ v₂]
      rw [hv2v1_zero] at hp
      exact lt_of_not_ge fun h => by nlinarith
    have hu2_col : det2D u₁ v₁ • u₂ = det2D u₂ v₁ • u₁ := by
      have h0 := hu1u2_zero
      simp only [det2D] at h0
      apply Prod.ext
      · dsimp only [det2D, Prod.smul_fst, smul_eq_mul]
        have hd : (u₁.1 * v₁.2 - u₁.2 * v₁.1) * u₂.1 - (u₂.1 * v₁.2 - u₂.2 * v₁.1) * u₁.1 = 0 := by
          calc (u₁.1 * v₁.2 - u₁.2 * v₁.1) * u₂.1 - (u₂.1 * v₁.2 - u₂.2 * v₁.1) * u₁.1
              = (u₁.1 * u₂.2 - u₁.2 * u₂.1) * v₁.1 := by ring
            _ = 0 * v₁.1 := by rw [h0]
            _ = 0 := by ring
        linarith
      · dsimp only [det2D, Prod.smul_snd, smul_eq_mul]
        have hd : (u₁.1 * v₁.2 - u₁.2 * v₁.1) * u₂.2 - (u₂.1 * v₁.2 - u₂.2 * v₁.1) * u₁.2 = 0 := by
          calc (u₁.1 * v₁.2 - u₁.2 * v₁.1) * u₂.2 - (u₂.1 * v₁.2 - u₂.2 * v₁.1) * u₁.2
              = (u₁.1 * u₂.2 - u₁.2 * u₂.1) * v₁.2 := by ring
            _ = 0 * v₁.2 := by rw [h0]
            _ = 0 := by ring
        linarith
    have hv2_col : det2D u₁ v₁ • v₂ = det2D u₁ v₂ • v₁ := by
      have h0 := hv1v2_zero
      simp only [det2D] at h0
      apply Prod.ext
      · dsimp only [det2D, Prod.smul_fst, smul_eq_mul]
        have hd : (u₁.1 * v₁.2 - u₁.2 * v₁.1) * v₂.1 - (u₁.1 * v₂.2 - u₁.2 * v₂.1) * v₁.1 = 0 := by
          calc (u₁.1 * v₁.2 - u₁.2 * v₁.1) * v₂.1 - (u₁.1 * v₂.2 - u₁.2 * v₂.1) * v₁.1
              = -(v₁.1 * v₂.2 - v₁.2 * v₂.1) * u₁.1 := by ring
            _ = -0 * u₁.1 := by rw [h0]
            _ = 0 := by ring
        linarith
      · dsimp only [det2D, Prod.smul_snd, smul_eq_mul]
        have hd : (u₁.1 * v₁.2 - u₁.2 * v₁.1) * v₂.2 - (u₁.1 * v₂.2 - u₁.2 * v₂.1) * v₁.2 = 0 := by
          calc (u₁.1 * v₁.2 - u₁.2 * v₁.1) * v₂.2 - (u₁.1 * v₂.2 - u₁.2 * v₂.1) * v₁.2
              = -(v₁.1 * v₂.2 - v₁.2 * v₂.1) * u₁.2 := by ring
            _ = -0 * u₁.2 := by rw [h0]
            _ = 0 := by ring
        linarith
    constructor
    · ext z
      simp only [openConeWedge, Set.mem_ofPred_eq]
      have hz_u : det2D u₁ v₁ * det2D u₂ z = det2D u₂ v₁ * det2D u₁ z := by
        rw [← hDetSmulL, hu2_col, hDetSmulL]
      have hz_v : det2D u₁ v₁ * det2D z v₂ = det2D u₁ v₂ * det2D z v₁ := by
        rw [← hDetSmulR, hv2_col, hDetSmulR]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_not_ge fun h => by nlinarith,
               lt_of_not_ge fun h => by nlinarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_not_ge fun h => by nlinarith,
               lt_of_not_ge fun h => by nlinarith⟩
    · calc wedgeAngle u₂ v₂
          = wedgeAngle (det2D u₁ v₁ • u₂) (det2D u₁ v₁ • v₂) :=
            (hScale u₂ v₂ (det2D u₁ v₁) (det2D u₁ v₁) hD1 hD1).symm
        _ = wedgeAngle (det2D u₂ v₁ • u₁) (det2D u₁ v₂ • v₁) := by rw [hu2_col, hv2_col]
        _ = wedgeAngle u₁ v₁ := hScale u₁ v₁ (det2D u₂ v₁) (det2D u₁ v₂) hu2v1_pos hu1v2_pos

  have hListSumFin : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ))) (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
      (L.map f).sum = ∑ i : Fin L.length, f (L[i.val]'i.isLt) := by
    intro L f
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ih]

  have hCommonRefinementSumEq : ∀ W₁ W₂ : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (∀ w ∈ W₁, 0 < det2D w.1 w.2) →
      List.Pairwise (fun a b => Disjoint (openConeWedge a.1 a.2) (openConeWedge b.1 b.2)) W₁ →
      (∀ w ∈ W₂, 0 < det2D w.1 w.2) →
      List.Pairwise (fun a b => Disjoint (openConeWedge a.1 a.2) (openConeWedge b.1 b.2)) W₂ →
      (∀ z : ℝ × ℝ, (∃ w ∈ W₁, z ∈ coneWedge w.1 w.2) ↔ (∃ w ∈ W₂, z ∈ coneWedge w.1 w.2)) →
      (W₁.map (fun w => wedgeAngle w.1 w.2)).sum =
        (W₂.map (fun w => wedgeAngle w.1 w.2)).sum := by
    intro W₁ W₂ hDet1 hPair1 hDet2 hPair2 hCarrierEq
    let R : List (ℝ × ℝ) := (W₁ ++ W₂).flatMap (fun w => [w.1, w.2])
    let W₁' := refineWedges W₁ R
    let W₂' := refineWedges W₂ R
    obtain ⟨hDet1', hPair1', hSum1', hHull1', _, hClr1', hEnd1_1', hEnd2_1'⟩ :=
      hFoldRefine R W₁ hDet1 hPair1
    obtain ⟨hDet2', hPair2', hSum2', hHull2', _, hClr2', hEnd1_2', hEnd2_2'⟩ :=
      hFoldRefine R W₂ hDet2 hPair2
    have hMemR1 : ∀ w' ∈ W₁', w'.1 ∈ R ∧ w'.2 ∈ R := by
      intro w' hw'
      constructor
      · rcases hEnd1_1' w' hw' with ⟨w, hw, h1 | h2⟩ | hr
        · rw [h1]; exact List.mem_flatMap.mpr ⟨w, List.mem_append_left W₂ hw, by simp⟩
        · rw [h2]; exact List.mem_flatMap.mpr ⟨w, List.mem_append_left W₂ hw, by simp⟩
        · exact hr
      · rcases hEnd2_1' w' hw' with ⟨w, hw, h1 | h2⟩ | hr
        · rw [h1]; exact List.mem_flatMap.mpr ⟨w, List.mem_append_left W₂ hw, by simp⟩
        · rw [h2]; exact List.mem_flatMap.mpr ⟨w, List.mem_append_left W₂ hw, by simp⟩
        · exact hr
    have hMemR2 : ∀ w' ∈ W₂', w'.1 ∈ R ∧ w'.2 ∈ R := by
      intro w' hw'
      constructor
      · rcases hEnd1_2' w' hw' with ⟨w, hw, h1 | h2⟩ | hr
        · rw [h1]; exact List.mem_flatMap.mpr ⟨w, List.mem_append_right W₁ hw, by simp⟩
        · rw [h2]; exact List.mem_flatMap.mpr ⟨w, List.mem_append_right W₁ hw, by simp⟩
        · exact hr
      · rcases hEnd2_2' w' hw' with ⟨w, hw, h1 | h2⟩ | hr
        · rw [h1]; exact List.mem_flatMap.mpr ⟨w, List.mem_append_right W₁ hw, by simp⟩
        · rw [h2]; exact List.mem_flatMap.mpr ⟨w, List.mem_append_right W₁ hw, by simp⟩
        · exact hr
    have hHullEq' : ∀ z : ℝ × ℝ,
        (∃ w' ∈ W₁', z ∈ coneWedge w'.1 w'.2) ↔ (∃ w' ∈ W₂', z ∈ coneWedge w'.1 w'.2) :=
      fun z => (hHull1' z).trans ((hCarrierEq z).trans (hHull2' z).symm)
    have hMidOpen : ∀ u v : ℝ × ℝ, 0 < det2D u v → u + v ∈ openConeWedge u v := by
      intro u v huv
      refine ⟨?_, ?_⟩ <;> {
        have : det2D u (u + v) = det2D u v ∧ det2D (u + v) v = det2D u v := by
          constructor <;> { simp only [det2D, Prod.fst_add, Prod.snd_add]; ring }
        linarith
      }
    have hEx2 : ∀ i : Fin W₁'.length,
        ∃ j : Fin W₂'.length,
          (W₁'[i.val]'i.isLt).1 + (W₁'[i.val]'i.isLt).2 ∈
            coneWedge (W₂'[j.val]'j.isLt).1 (W₂'[j.val]'j.isLt).2 := by
      intro i
      let w₁ := W₁'[i.val]'i.isLt
      have hw₁_mem : w₁ ∈ W₁' := List.getElem_mem i.isLt
      have hm_open := hMidOpen w₁.1 w₁.2 (hDet1' w₁ hw₁_mem)
      have hm_cone : w₁.1 + w₁.2 ∈ coneWedge w₁.1 w₁.2 :=
        ⟨le_of_lt hm_open.1, le_of_lt hm_open.2⟩
      obtain ⟨w₂, hw₂_mem, hm2⟩ := (hHullEq' (w₁.1 + w₁.2)).mp ⟨w₁, hw₁_mem, hm_cone⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw₂_mem
      exact ⟨⟨j, hj⟩, hm2⟩
    let φ : Fin W₁'.length → Fin W₂'.length := fun i => Classical.choose (hEx2 i)
    have hφ_spec : ∀ i : Fin W₁'.length,
        openConeWedge (W₂'[(φ i).val]'(φ i).isLt).1 (W₂'[(φ i).val]'(φ i).isLt).2 =
          openConeWedge (W₁'[i.val]'i.isLt).1 (W₁'[i.val]'i.isLt).2 ∧
        wedgeAngle (W₂'[(φ i).val]'(φ i).isLt).1 (W₂'[(φ i).val]'(φ i).isLt).2 =
          wedgeAngle (W₁'[i.val]'i.isLt).1 (W₁'[i.val]'i.isLt).2 := by
      intro i
      let w₁ := W₁'[i.val]'i.isLt
      let w₂ := W₂'[(φ i).val]'(φ i).isLt
      have hw₁_mem : w₁ ∈ W₁' := List.getElem_mem i.isLt
      have hw₂_mem : w₂ ∈ W₂' := List.getElem_mem (φ i).isLt
      exact hMutualClearEq w₁.1 w₁.2 w₂.1 w₂.2 (w₁.1 + w₁.2)
        (hDet1' w₁ hw₁_mem) (hDet2' w₂ hw₂_mem)
        (hClr2' w₁.1 (hMemR1 w₁ hw₁_mem).1 w₂ hw₂_mem)
        (hClr2' w₁.2 (hMemR1 w₁ hw₁_mem).2 w₂ hw₂_mem)
        (hClr1' w₂.1 (hMemR2 w₂ hw₂_mem).1 w₁ hw₁_mem)
        (hClr1' w₂.2 (hMemR2 w₂ hw₂_mem).2 w₁ hw₁_mem)
        (hMidOpen w₁.1 w₁.2 (hDet1' w₁ hw₁_mem))
        (Classical.choose_spec (hEx2 i))
    have hDisjIdx1 : ∀ i₁ i₂ : Fin W₁'.length,
        (openConeWedge (W₁'[i₁.val]'i₁.isLt).1 (W₁'[i₁.val]'i₁.isLt).2 ∩
         openConeWedge (W₁'[i₂.val]'i₂.isLt).1 (W₁'[i₂.val]'i₂.isLt).2).Nonempty →
        i₁ = i₂ := by
      rintro i₁ i₂ ⟨z, hz1, hz2⟩
      have hPW := List.pairwise_iff_getElem.mp hPair1'
      rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
      · exfalso; exact Set.disjoint_left.mp (hPW i₁.val i₂.val i₁.isLt i₂.isLt hlt) hz1 hz2
      · exact Fin.ext heq
      · exfalso; exact Set.disjoint_left.mp (hPW i₂.val i₁.val i₂.isLt i₁.isLt hgt) hz2 hz1
    have hDisjIdx2 : ∀ j₁ j₂ : Fin W₂'.length,
        (openConeWedge (W₂'[j₁.val]'j₁.isLt).1 (W₂'[j₁.val]'j₁.isLt).2 ∩
         openConeWedge (W₂'[j₂.val]'j₂.isLt).1 (W₂'[j₂.val]'j₂.isLt).2).Nonempty →
        j₁ = j₂ := by
      rintro j₁ j₂ ⟨z, hz1, hz2⟩
      have hPW := List.pairwise_iff_getElem.mp hPair2'
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exfalso; exact Set.disjoint_left.mp (hPW j₁.val j₂.val j₁.isLt j₂.isLt hlt) hz1 hz2
      · exact Fin.ext heq
      · exfalso; exact Set.disjoint_left.mp (hPW j₂.val j₁.val j₂.isLt j₁.isLt hgt) hz2 hz1
    have hφ_inj : Function.Injective φ := by
      intro i₁ i₂ heq
      let w₁ := W₁'[i₁.val]'i₁.isLt
      have hm1 := hMidOpen w₁.1 w₁.2 (hDet1' w₁ (List.getElem_mem i₁.isLt))
      have hOpenEq :
          openConeWedge (W₁'[i₁.val]'i₁.isLt).1 (W₁'[i₁.val]'i₁.isLt).2 =
          openConeWedge (W₁'[i₂.val]'i₂.isLt).1 (W₁'[i₂.val]'i₂.isLt).2 := by
        rw [← (hφ_spec i₁).1, ← (hφ_spec i₂).1, heq]
      exact hDisjIdx1 i₁ i₂ ⟨w₁.1 + w₁.2, hm1, hOpenEq ▸ hm1⟩
    have hφ_surj : Function.Surjective φ := by
      intro j
      let w₂ := W₂'[j.val]'j.isLt
      have hw₂_mem : w₂ ∈ W₂' := List.getElem_mem j.isLt
      have hn_open := hMidOpen w₂.1 w₂.2 (hDet2' w₂ hw₂_mem)
      have hn_cone : w₂.1 + w₂.2 ∈ coneWedge w₂.1 w₂.2 :=
        ⟨le_of_lt hn_open.1, le_of_lt hn_open.2⟩
      obtain ⟨w₁, hw₁_mem, hn1⟩ := (hHullEq' (w₂.1 + w₂.2)).mpr ⟨w₂, hw₂_mem, hn_cone⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw₁_mem
      let idx_i : Fin W₁'.length := ⟨i, hi⟩
      have hw₁_eq := (hMutualClearEq w₂.1 w₂.2 (W₁'[i]'hi).1 (W₁'[i]'hi).2 (w₂.1 + w₂.2)
        (hDet2' w₂ hw₂_mem) (hDet1' (W₁'[i]'hi) hw₁_mem)
        (hClr1' w₂.1 (hMemR2 w₂ hw₂_mem).1 (W₁'[i]'hi) hw₁_mem)
        (hClr1' w₂.2 (hMemR2 w₂ hw₂_mem).2 (W₁'[i]'hi) hw₁_mem)
        (hClr2' (W₁'[i]'hi).1 (hMemR1 (W₁'[i]'hi) hw₁_mem).1 w₂ hw₂_mem)
        (hClr2' (W₁'[i]'hi).2 (hMemR1 (W₁'[i]'hi) hw₁_mem).2 w₂ hw₂_mem)
        hn_open hn1).1
      have hOpen2Eq :
          openConeWedge (W₂'[(φ idx_i).val]'(φ idx_i).isLt).1 (W₂'[(φ idx_i).val]'(φ idx_i).isLt).2 =
          openConeWedge w₂.1 w₂.2 :=
        (hφ_spec idx_i).1.trans hw₁_eq
      exact ⟨idx_i, hDisjIdx2 (φ idx_i) j ⟨w₂.1 + w₂.2, hOpen2Eq.symm ▸ hn_open, hn_open⟩⟩
    rw [← hSum1', ← hSum2']
    change (W₁'.map (fun w => wedgeAngle w.1 w.2)).sum =
      (W₂'.map (fun w => wedgeAngle w.1 w.2)).sum
    rw [hListSumFin W₁' (fun w => wedgeAngle w.1 w.2),
        hListSumFin W₂' (fun w => wedgeAngle w.1 w.2)]
    refine Finset.sum_bij (fun i _ => φ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ h; exact hφ_inj h
    · intro j _; obtain ⟨i, hi⟩ := hφ_surj j; exact ⟨i, Finset.mem_univ _, hi⟩
    · intro i _; exact (hφ_spec i).2.symm

  
  
  
  have hScaleBall : ∀ (x z : ℝ × ℝ) (ρ : ℝ), 0 < ρ →
      ∃ κ : ℝ, 0 < κ ∧
        x + κ • z ∈ Metric.ball x ρ ∧
        (∀ u v : ℝ × ℝ, (z ∈ coneWedge u v ↔ κ • z ∈ coneWedge u v) ∧
                        (z ∈ openConeWedge u v ↔ κ • z ∈ openConeWedge u v)) := by
    intro x z ρ hρ
    let M := max |z.1| |z.2| + 1
    have hM : 0 < M := by
      dsimp only [M]; linarith [abs_nonneg z.1, le_max_left |z.1| |z.2|]
    let κ := ρ / (2 * M)
    have hκ : 0 < κ := div_pos hρ (mul_pos zero_lt_two hM)
    refine ⟨κ, hκ, ?_, ?_⟩
    · simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
          Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hκ,
          max_lt_iff]
      have hz1_le : |z.1| < 2 * M := by
        dsimp only [M]; linarith [abs_nonneg z.1, le_max_left |z.1| |z.2|]
      have hz2_le : |z.2| < 2 * M := by
        dsimp only [M]; linarith [abs_nonneg z.2, le_max_right |z.1| |z.2|]
      constructor
      · calc κ * |z.1| < κ * (2 * M) := mul_lt_mul_of_pos_left hz1_le hκ
          _ = ρ := by dsimp only [κ]; field_simp [ne_of_gt hM]
      · calc κ * |z.2| < κ * (2 * M) := mul_lt_mul_of_pos_left hz2_le hκ
          _ = ρ := by dsimp only [κ]; field_simp [ne_of_gt hM]
    · intro u v
      constructor
      · simp only [coneWedge, Set.mem_ofPred_eq, hDetSmulR, hDetSmulL,
          mul_nonneg_iff_of_pos_left hκ]
      · simp only [openConeWedge, Set.mem_ofPred_eq, hDetSmulR, hDetSmulL,
          mul_pos_iff_of_pos_left hκ]

  have hListWedges : ∀ (T : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (x : ℝ × ℝ),
      (∀ t ∈ T, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      List.Pairwise (fun a b => Disjoint (triInt2D a) (triInt2D b)) T →
      ∃ (W : List ((ℝ × ℝ) × (ℝ × ℝ))) (ρ : ℝ),
        0 < ρ ∧
        (∀ w ∈ W, 0 < det2D w.1 w.2) ∧
        List.Pairwise (fun w₁ w₂ => Disjoint (openConeWedge w₁.1 w₁.2) (openConeWedge w₂.1 w₂.2)) W ∧
        (W.map (fun w => wedgeAngle w.1 w.2)).sum =
          (T.map (fun t => triLocalAngle2D t x)).sum ∧
        (∀ z : ℝ × ℝ, x + z ∈ Metric.ball x ρ →
          (x + z ∈ ⋃ t ∈ T, triHull2D t ↔ ∃ w ∈ W, z ∈ coneWedge w.1 w.2) ∧
          ((∃ w ∈ W, z ∈ openConeWedge w.1 w.2) → ∃ t ∈ T, x + z ∈ triInt2D t)) := by
    intro T x
    induction T with
    | nil =>
      intro _ _
      exact ⟨[], 1, zero_lt_one, by simp, List.Pairwise.nil, by simp, fun _ _ => by simp⟩
    | cons t ts ih =>
      intro hDetT hPairT
      obtain ⟨hDisj_head, hPair_ts⟩ := List.pairwise_cons.mp hPairT
      obtain ⟨ws_t, ρ_t, hρ_t, hDet_wt, hPair_wt, hSum_wt, hLoc_wt⟩ :=
        hSingleTri t x (hDetT t (List.mem_cons_self ..))
      obtain ⟨W_ts, ρ_ts, hρ_ts, hDet_Wts, hPair_Wts, hSum_Wts, hLoc_Wts⟩ :=
        ih (fun s hs => hDetT s (List.mem_cons_of_mem t hs)) hPair_ts
      let ρ := min ρ_t ρ_ts
      have hρ : 0 < ρ := lt_min hρ_t hρ_ts
      refine ⟨ws_t ++ W_ts, ρ, hρ, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact hDet_wt w h1
        · exact hDet_Wts w h2
      · rw [List.pairwise_append]
        refine ⟨hPair_wt, hPair_Wts, ?_⟩
        intro w₁ hw₁ w₂ hw₂
        rw [Set.disjoint_left]
        intro z hz1 hz2
        obtain ⟨κ, _, hball_κ, hcone_κ⟩ := hScaleBall x z ρ hρ
        have hball_t : x + κ • z ∈ Metric.ball x ρ_t :=
          Metric.ball_subset_ball (min_le_left _ _) hball_κ
        have hball_ts : x + κ • z ∈ Metric.ball x ρ_ts :=
          Metric.ball_subset_ball (min_le_right _ _) hball_κ
        have hint_t : x + κ • z ∈ triInt2D t :=
          (hLoc_wt (κ • z) hball_t).2 ⟨w₁, hw₁, (hcone_κ w₁.1 w₁.2).2.mp hz1⟩
        obtain ⟨s, hs_mem, hint_s⟩ :=
          (hLoc_Wts (κ • z) hball_ts).2 ⟨w₂, hw₂, (hcone_κ w₂.1 w₂.2).2.mp hz2⟩
        exact Set.disjoint_left.mp (hDisj_head s hs_mem) hint_t hint_s
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        rw [hSum_wt, hSum_Wts]
      · intro z hball
        have hball_t : x + z ∈ Metric.ball x ρ_t :=
          Metric.ball_subset_ball (min_le_left _ _) hball
        have hball_ts : x + z ∈ Metric.ball x ρ_ts :=
          Metric.ball_subset_ball (min_le_right _ _) hball
        obtain ⟨hHull_t, hInt_t⟩ := hLoc_wt z hball_t
        obtain ⟨hHull_ts, hInt_ts⟩ := hLoc_Wts z hball_ts
        constructor
        · simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, Set.mem_union, List.mem_append]
          rw [hHull_t, hHull_ts]
          constructor
          · rintro (⟨w, hw, hz⟩ | ⟨w, hw, hz⟩)
            · exact ⟨w, Or.inl hw, hz⟩
            · exact ⟨w, Or.inr hw, hz⟩
          · rintro ⟨w, hw | hw, hz⟩
            · exact Or.inl ⟨w, hw, hz⟩
            · exact Or.inr ⟨w, hw, hz⟩
        · rintro ⟨w, hw, hz⟩
          rcases List.mem_append.mp hw with hw_t | hw_ts
          · exact ⟨t, List.mem_cons_self .., hInt_t ⟨w, hw_t, hz⟩⟩
          · obtain ⟨s, hs, hint⟩ := hInt_ts ⟨w, hw_ts, hz⟩
            exact ⟨s, List.mem_cons_of_mem t hs, hint⟩

  refine ⟨hTriSumPi, hEncloseBig, ?_⟩
  intro T₁ T₂ x r hr hDet1 hPair1 hDet2 hPair2 hLocalEq
  obtain ⟨W₁, ρ₁, hρ₁, hDetW1, hPairW1, hSumW1, hLocW1⟩ := hListWedges T₁ x hDet1 hPair1
  obtain ⟨W₂, ρ₂, hρ₂, hDetW2, hPairW2, hSumW2, hLocW2⟩ := hListWedges T₂ x hDet2 hPair2
  let ρ_star := min r (min ρ₁ ρ₂)
  have hρ_star : 0 < ρ_star := lt_min hr (lt_min hρ₁ hρ₂)
  have hCarrierEq : ∀ z : ℝ × ℝ,
      (∃ w ∈ W₁, z ∈ coneWedge w.1 w.2) ↔ (∃ w ∈ W₂, z ∈ coneWedge w.1 w.2) := by
    intro z
    obtain ⟨κ, _, hball_star, hcone_κ⟩ := hScaleBall x z ρ_star hρ_star
    have hball_r : x + κ • z ∈ Metric.ball x r :=
      Metric.ball_subset_ball (min_le_left _ _) hball_star
    have hball_1 : x + κ • z ∈ Metric.ball x ρ₁ :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hball_star
    have hball_2 : x + κ • z ∈ Metric.ball x ρ₂ :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hball_star
    have heq_mem : (x + κ • z ∈ Metric.ball x r ∩ ⋃ t ∈ T₁, triHull2D t) ↔
        (x + κ • z ∈ Metric.ball x r ∩ ⋃ s ∈ T₂, triHull2D s) := by
      rw [hLocalEq]
    simp only [Set.mem_inter_iff, hball_r, true_and] at heq_mem
    rw [(hLocW1 (κ • z) hball_1).1, (hLocW2 (κ • z) hball_2).1] at heq_mem
    constructor
    · rintro ⟨w, hw, hz⟩
      obtain ⟨w', hw', hz'⟩ := heq_mem.mp ⟨w, hw, (hcone_κ w.1 w.2).1.mp hz⟩
      exact ⟨w', hw', (hcone_κ w'.1 w'.2).1.mpr hz'⟩
    · rintro ⟨w', hw', hz'⟩
      obtain ⟨w, hw, hz⟩ := heq_mem.mpr ⟨w', hw', (hcone_κ w'.1 w'.2).1.mp hz'⟩
      exact ⟨w, hw, (hcone_κ w.1 w.2).1.mpr hz⟩
  rw [← hSumW1, ← hSumW2]
  exact hCommonRefinementSumEq W₁ W₂ hDetW1 hPairW1 hDetW2 hPairW2 hCarrierEq

