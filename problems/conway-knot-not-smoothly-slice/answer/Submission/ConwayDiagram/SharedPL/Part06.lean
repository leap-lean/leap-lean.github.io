import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem closed_surf2_f2_triv_cap_disks_and_puncture : ∀ (N : ℕ) (tris_all : List (Finset (Fin N))) (Z_K midVerts : Finset (Fin N))
      (Z_edges : List (Finset (Fin N))),
      IsClosedCombSurf2 N tris_all →
      HasTrivialSurf2ZMod2H1 N tris_all →
      Disjoint Z_K midVerts →
      Z_K ⊆ surf2Verts N tris_all →
      IsSimpleGraphConn Z_K Z_edges →
      (∀ e ∈ Z_edges, e.card = 2 ∧ e ⊆ Z_K ∧ ∃ f ∈ tris_all, e ⊆ f) →
      (∀ f ∈ tris_all, ¬ (f ⊆ Z_K)) →
      (∀ f ∈ tris_all, ∀ a ∈ f, ∀ u ∈ f, a ∈ Z_K → u ∉ Z_K → u ∈ midVerts) →
      (∀ m ∈ midVerts,
        (∃ a ∈ Z_K, ∃ f ∈ tris_all, a ∈ f ∧ m ∈ f) ∧
        (let tris_Dcomp := tris_all.filter (fun f => decide (Disjoint f Z_K))
         m ∈ surf2Verts N tris_Dcomp ∧
         let lkEdges := (tris_Dcomp.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})
         let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
         IsSimpleGraphConn lkVerts lkEdges ∧
         (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
         ∀ u ∈ lkVerts,
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
      ∃ (tris_Sig tris_A : List (Finset (Fin N)))
        (caps : List (List (Finset (Fin N)) × List (Fin N)))
        (tris_punc : List (Finset (Fin N))) (cyc_punc : List (Fin N)),
        caps ≠ [] ∧
        (∀ f ∈ tris_Sig, f ∈ tris_all) ∧
        (∀ f ∈ tris_A, f ∈ tris_Sig ∧ (f ∩ Z_K).Nonempty) ∧
        (∀ s : Finset (Fin N), s.Nonempty → s ⊆ Z_K → (∃ f ∈ tris_all, s ⊆ f) →
          ∃ f_A ∈ tris_A, s ⊆ f_A) ∧
        surf2Carrier N tris_Sig = surf2Carrier N tris_A ∪ (⋃ dc ∈ caps, surf2Carrier N dc.1) ∧
        (∀ i j : Fin caps.length, i ≠ j →
          Disjoint (surf2Carrier N caps[i].1) (surf2Carrier N caps[j].1)) ∧
        (∀ dc ∈ caps, surf2Carrier N tris_A ∩ surf2Carrier N dc.1 ⊆ surf2BdryCarrier N dc.1) ∧
        (∀ dc ∈ caps,
          (∀ f ∈ dc.1, f ∈ tris_all) ∧
          IsCombDisk2 N dc.1 ∧
          IsBdryCycleWalk2 N dc.1 dc.2 ∧
          ∀ v ∈ dc.2, v ∈ midVerts) ∧
        IsCombDisk2 N tris_punc ∧
        IsBdryCycleWalk2 N tris_punc cyc_punc ∧
        surf2Carrier N tris_punc ⊆ surf2Carrier N tris_Sig ∧
        surf2Carrier N tris_A ⊆ surf2Carrier N tris_punc :=
by
  have hGenDualConn : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      (∀ f ∈ tris, f.card = 3) →
      IsSimpleGraphConn (surf2Verts N tris) tris →
      (∀ v ∈ surf2Verts N tris,
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges) →
      ∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
        Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₁ f₂ := by
    intro N tris hCard3 hVertConn hLinkConn
    let DualRel : Finset (Fin N) → Finset (Fin N) → Prop :=
      fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2
    have hSamePair : ∀ (v u : Fin N) (g₁ g₂ : Finset (Fin N)),
        v ≠ u → g₁ ∈ tris → g₂ ∈ tris → v ∈ g₁ → u ∈ g₁ → v ∈ g₂ → u ∈ g₂ →
        Relation.ReflTransGen DualRel g₁ g₂ := by
      intro v u g₁ g₂ hvu hg₁ hg₂ hv1 hu1 hv2 hu2
      by_cases hEq : g₁ = g₂
      · subst hEq; exact Relation.ReflTransGen.refl
      · have hSub : ({v, u} : Finset (Fin N)) ⊆ g₁ ∩ g₂ := by
          intro x hx
          rw [Finset.mem_inter]
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ⟨hv1, hv2⟩
          · rw [Finset.mem_singleton.mp hx']; exact ⟨hu1, hu2⟩
        have hle2 : 2 ≤ (g₁ ∩ g₂).card := by
          calc 2 = ({v, u} : Finset (Fin N)).card := (Finset.card_pair hvu).symm
            _ ≤ (g₁ ∩ g₂).card := Finset.card_le_card hSub
        have hle3 : (g₁ ∩ g₂).card ≤ 3 := by
          calc (g₁ ∩ g₂).card ≤ g₁.card := Finset.card_le_card Finset.inter_subset_left
            _ = 3 := hCard3 g₁ hg₁
        have hne3 : (g₁ ∩ g₂).card ≠ 3 := by
          intro hc3
          have hEq1 : g₁ ∩ g₂ = g₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard3 g₁ hg₁, hc3])
          have hSub12 : g₁ ⊆ g₂ := hEq1 ▸ Finset.inter_subset_right
          have hEq12 : g₁ = g₂ :=
            Finset.eq_of_subset_of_card_le hSub12 (by rw [hCard3 g₁ hg₁, hCard3 g₂ hg₂])
          exact hEq hEq12
        exact Relation.ReflTransGen.single ⟨hg₁, hg₂, by omega⟩
    have hSameVert : ∀ (v : Fin N) (g₁ g₂ : Finset (Fin N)),
        g₁ ∈ tris → g₂ ∈ tris → v ∈ g₁ → v ∈ g₂ →
        Relation.ReflTransGen DualRel g₁ g₂ := by
      intro v g₁ g₂ hg₁ hg₂ hv1 hv2
      have hv_V : v ∈ surf2Verts N tris := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨g₁, hg₁, hv1⟩
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      have hLC : IsSimpleGraphConn lkVerts lkEdges := hLinkConn v hv_V
      obtain ⟨u₁, hu₁_er⟩ := Finset.card_pos.mp (show 0 < (g₁.erase v).card by
        rw [Finset.card_erase_of_mem hv1, hCard3 g₁ hg₁]; omega)
      obtain ⟨u₂, hu₂_er⟩ := Finset.card_pos.mp (show 0 < (g₂.erase v).card by
        rw [Finset.card_erase_of_mem hv2, hCard3 g₂ hg₂]; omega)
      have hu₁_sdiff : u₁ ∈ g₁ \ {v} := by rwa [Finset.sdiff_singleton_eq_erase]
      have hu₂_sdiff : u₂ ∈ g₂ \ {v} := by rwa [Finset.sdiff_singleton_eq_erase]
      have hu₁_lk : u₁ ∈ lkVerts := by
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨g₁ \ {v}, List.mem_map.mpr ⟨g₁, List.mem_filter.mpr ⟨hg₁, decide_eq_true hv1⟩, rfl⟩,
          hu₁_sdiff⟩
      have hu₂_lk : u₂ ∈ lkVerts := by
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨g₂ \ {v}, List.mem_map.mpr ⟨g₂, List.mem_filter.mpr ⟨hg₂, decide_eq_true hv2⟩, rfl⟩,
          hu₂_sdiff⟩
      have hWalkLk : ∀ a b : Fin N,
          Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
          ∀ ga ∈ tris, v ∈ ga → a ∈ ga \ {v} →
          ∀ gb ∈ tris, v ∈ gb → b ∈ gb \ {v} →
          Relation.ReflTransGen DualRel ga gb := by
        intro a b hRel
        refine Relation.ReflTransGen.head_induction_on hRel ?_ fun {x y} hStep _ ih => ?_
        · intro ga hga hva hxa gb hgb hvb hxb
          rw [Finset.sdiff_singleton_eq_erase] at hxa hxb
          obtain ⟨hx_ne, hx_ga⟩ := Finset.mem_erase.mp hxa
          obtain ⟨_, hx_gb⟩ := Finset.mem_erase.mp hxb
          exact hSamePair v b ga gb hx_ne.symm hga hgb hva hx_ga hvb hx_gb
        · intro ga hga hva hxa gb hgb hvb hxb
          obtain ⟨s, hs_lk, hx_s, hy_s⟩ := hStep
          obtain ⟨h, hh_filt, rfl⟩ := List.mem_map.mp hs_lk
          obtain ⟨hh_mem, hvh_dec⟩ := List.mem_filter.mp hh_filt
          have hvh : v ∈ h := of_decide_eq_true hvh_dec
          rw [Finset.sdiff_singleton_eq_erase] at hxa hx_s
          obtain ⟨hxv, hx_ga⟩ := Finset.mem_erase.mp hxa
          obtain ⟨_, hx_h⟩ := Finset.mem_erase.mp hx_s
          exact (hSamePair v x ga h hxv.symm hga hh_mem hva hx_ga hvh hx_h).trans
            (ih h hh_mem hvh hy_s gb hgb hvb hxb)
      exact hWalkLk u₁ u₂ (hLC.2 u₁ hu₁_lk u₂ hu₂_lk) g₁ hg₁ hv1 hu₁_sdiff g₂ hg₂ hv2 hu₂_sdiff
    intro f₁ hf₁ f₂ hf₂
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (show 0 < f₁.card by rw [hCard3 f₁ hf₁]; omega)
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (show 0 < f₂.card by rw [hCard3 f₂ hf₂]; omega)
    have hu₁_V : u₁ ∈ surf2Verts N tris := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f₁, hf₁, hu₁⟩
    have hu₂_V : u₂ ∈ surf2Verts N tris := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f₂, hf₂, hu₂⟩
    have hWalkV : ∀ a b : Fin N,
        Relation.ReflTransGen (fun x y => ∃ c ∈ tris, x ∈ c ∧ y ∈ c) a b →
        ∀ ga ∈ tris, a ∈ ga → ∀ gb ∈ tris, b ∈ gb →
        Relation.ReflTransGen DualRel ga gb := by
      intro a b hRel
      refine Relation.ReflTransGen.head_induction_on hRel ?_ fun {x y} hStep _ ih => ?_
      · intro ga hga hba gb hgb hbb
        exact hSameVert b ga gb hga hgb hba hbb
      · intro ga hga hxa gb hgb hbb
        obtain ⟨h, hh_mem, hx_h, hy_h⟩ := hStep
        exact (hSameVert x ga h hga hh_mem hxa hx_h).trans (ih h hh_mem hy_h gb hgb hbb)
    exact hWalkV u₁ u₂ (hVertConn.2 u₁ hu₁_V u₂ hu₂_V) f₁ hf₁ hu₁ f₂ hf₂ hu₂
  have hGenLinkDeg : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N),
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card =
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card := by
    intro N tris v lkEdges lkVerts
    have hDegEq : ∀ u : Fin N, u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro u huv
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congr_arg List.length (List.filter_congr fun f _ => ?_)
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hu_sd, hv_f⟩ x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv_f
        · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_sdiff.mp hu_sd).1
      · intro hsub
        refine ⟨Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
          by simp [huv]⟩, hsub (Finset.mem_insert_self v {u})⟩
    have hVertsIff : ∀ u : Fin N,
        u ∈ lkVerts ↔ u ≠ v ∧ ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris := by
      intro u
      simp only [lkVerts, lkEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨f, ⟨hf_mem, hv_f⟩, rfl⟩, hu_sd⟩
        obtain ⟨hu_f, huv_s⟩ := Finset.mem_sdiff.mp hu_sd
        have huv : u ≠ v := fun hEq => huv_s (Finset.mem_singleton.mpr hEq)
        refine ⟨huv, Finset.card_pair huv.symm, f, hf_mem, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv_f
        · rw [Finset.mem_singleton.mp hx']; exact hu_f
      · rintro ⟨huv, _, f, hf_mem, hsub⟩
        exact ⟨f \ {v}, ⟨f, ⟨hf_mem, hsub (Finset.mem_insert_self v {u})⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
            by simp [huv]⟩⟩
    let S_lk := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
    have hImg : S_lk.image (fun u => ({v, u} : Finset (Fin N))) =
        (surf2BdryEdges N tris).filter (fun e => v ∈ e) := by
      ext e
      simp only [S_lk, surf2BdryEdges, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨hu_lk, hlen1⟩, rfl⟩
        obtain ⟨huv, he_E⟩ := (hVertsIff u).mp hu_lk
        rw [hDegEq u huv] at hlen1
        exact ⟨⟨he_E, hlen1⟩, Finset.mem_insert_self v {u}⟩
      · rintro ⟨⟨he_E, hlen1⟩, hv_e⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_E).2.1
        have hc1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv_e, he_card]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
        have hu_mem : u ∈ e.erase v := by rw [hu_eq]; exact Finset.mem_singleton_self u
        obtain ⟨huv, _⟩ := Finset.mem_erase.mp hu_mem
        have he_eq : ({v, u} : Finset (Fin N)) = e := by
          calc ({v, u} : Finset (Fin N))
              = insert v ({u} : Finset (Fin N)) := rfl
            _ = insert v (e.erase v) := by rw [← hu_eq]
            _ = e := Finset.insert_erase hv_e
        refine ⟨u, ⟨(hVertsIff u).mpr ⟨huv, he_eq.symm ▸ he_E⟩, ?_⟩, he_eq⟩
        rw [hDegEq u huv, he_eq]
        exact hlen1
    have hInj : Set.InjOn (fun u : Fin N => ({v, u} : Finset (Fin N))) S_lk := by
      intro u₁ hu₁ u₂ _ hEq
      have hEq' : ({v, u₁} : Finset (Fin N)) = {v, u₂} := hEq
      have hu₁_ne : u₁ ≠ v := ((hVertsIff u₁).mp (Finset.mem_filter.mp hu₁).1).1
      have hIn : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by
        rw [← hEq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
      rcases Finset.mem_insert.mp hIn with rfl | h2
      · exact absurd rfl hu₁_ne
      · exact Finset.mem_singleton.mp h2
    rw [← hImg, Finset.card_image_of_injOn hInj]
  have hS3 : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      (surf2BdryEdges N tris).Nonempty →
      (∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v) →
      (∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
        ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc := by
    intro N tris hNe hBdryConn hDeg2
    let E_B : Finset (Finset (Fin N)) := surf2BdryEdges N tris
    have hEB_card : ∀ e ∈ E_B, e.card = 2 := by
      intro e he
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
    let Nhd : Fin N → Finset (Fin N) :=
      fun y => Finset.univ.filter (fun z : Fin N => z ≠ y ∧ ({y, z} : Finset (Fin N)) ∈ E_B)
    have hNhd_card : ∀ y : Fin N, (∃ e ∈ E_B, y ∈ e) → (Nhd y).card = 2 := by
      intro y hy
      have hImg : (Nhd y).image (fun z => ({y, z} : Finset (Fin N))) =
          E_B.filter (fun e => y ∈ e) := by
        ext e
        simp only [Nhd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨z, ⟨_, hmem⟩, rfl⟩
          exact ⟨hmem, Finset.mem_insert_self y {z}⟩
        · rintro ⟨he, hy_e⟩
          have hc1 : (e.erase y).card = 1 := by
            rw [Finset.card_erase_of_mem hy_e, hEB_card e he]
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc1
          have hz_mem : z ∈ e.erase y := by rw [hz_eq]; exact Finset.mem_singleton_self z
          obtain ⟨hzy, hz_e⟩ := Finset.mem_erase.mp hz_mem
          have he_eq : ({y, z} : Finset (Fin N)) = e := by
            calc ({y, z} : Finset (Fin N))
                = insert y ({z} : Finset (Fin N)) := rfl
              _ = insert y (e.erase y) := by rw [← hz_eq]
              _ = e := Finset.insert_erase hy_e
          exact ⟨z, ⟨hzy, he_eq.symm ▸ he⟩, he_eq⟩
      have hInj : Set.InjOn (fun z : Fin N => ({y, z} : Finset (Fin N))) (Nhd y) := by
        intro z₁ hz₁ z₂ _ hEq
        have hEq' : ({y, z₁} : Finset (Fin N)) = {y, z₂} := hEq
        have hz₁_ne : z₁ ≠ y := (Finset.mem_filter.mp hz₁).2.1
        have hIn : z₁ ∈ ({y, z₂} : Finset (Fin N)) := by
          rw [← hEq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z₁)
        rcases Finset.mem_insert.mp hIn with rfl | h2
        · exact absurd rfl hz₁_ne
        · exact Finset.mem_singleton.mp h2
      rw [← Finset.card_image_of_injOn hInj, hImg]
      exact hDeg2 y hy
    let DirE : Fin N × Fin N → Prop :=
      fun q => q.1 ≠ q.2 ∧ ({q.1, q.2} : Finset (Fin N)) ∈ E_B
    let S : Fin N → Fin N → Finset (Fin N) := fun x y => (Nhd y).erase x
    let step : Fin N × Fin N → Fin N × Fin N :=
      fun q => (q.2, if h : (S q.1 q.2).Nonempty then (S q.1 q.2).min' h else q.2)
    let rev : Fin N × Fin N → Fin N × Fin N := fun q => (q.2, q.1)
    have hStep_spec : ∀ q, DirE q →
        DirE (step q) ∧ (step q).1 = q.2 ∧ (step q).2 ≠ q.1 ∧
        Nhd q.2 = {q.1, (step q).2} ∧ step (rev (step q)) = rev q := by
      rintro ⟨x, y⟩ ⟨hxy, he⟩
      have hy_B : ∃ e ∈ E_B, y ∈ e := ⟨{x, y}, he, by simp⟩
      have hx_nhd : x ∈ Nhd y := by
        simp only [Nhd, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxy, by rwa [Finset.pair_comm]⟩
      have hS_card : (S x y).card = 1 := by
        dsimp only [S]
        rw [Finset.card_erase_of_mem hx_nhd, hNhd_card y hy_B]
      have hS_ne : (S x y).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hS_card
      have hmin_eq_z : (S x y).min' hS_ne = z := by
        have hmin_in : (S x y).min' hS_ne ∈ ({z} : Finset (Fin N)) :=
          hz_eq ▸ Finset.min'_mem (S x y) hS_ne
        exact Finset.mem_singleton.mp hmin_in
      have hstep_eq : step (x, y) = (y, z) := by
        simp only [step, hS_ne, ↓reduceDIte, hmin_eq_z]
      have hz_S : z ∈ S x y := by rw [hz_eq]; exact Finset.mem_singleton_self z
      obtain ⟨hzx, hz_nhd⟩ := Finset.mem_erase.mp hz_S
      obtain ⟨hzy, hyz_mem⟩ := (Finset.mem_filter.mp hz_nhd).2
      have hNhd_eq : Nhd y = {x, z} := by
        calc Nhd y = insert x (S x y) := (Finset.insert_erase hx_nhd).symm
          _ = {x, z} := by rw [hz_eq]
      have hS_zy : S z y = {x} := by
        dsimp only [S]
        rw [hNhd_eq]
        ext w
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hwz, hwxz⟩ => hwxz.resolve_right hwz,
          fun hwx => ⟨hwx ▸ hzx.symm, Or.inl hwx⟩⟩
      have hS_zy_ne : (S z y).Nonempty := by rw [hS_zy]; exact Finset.singleton_nonempty x
      have hmin_eq_x : (S z y).min' hS_zy_ne = x := by
        have hmin_in : (S z y).min' hS_zy_ne ∈ ({x} : Finset (Fin N)) :=
          hS_zy ▸ Finset.min'_mem (S z y) hS_zy_ne
        exact Finset.mem_singleton.mp hmin_in
      have hrev_step : step (rev (step (x, y))) = rev (x, y) := by
        rw [hstep_eq]
        simp only [rev, step, hS_zy_ne, ↓reduceDIte, hmin_eq_x]
      rw [hstep_eq]
      exact ⟨⟨hzy.symm, hyz_mem⟩, rfl, hzx, hNhd_eq, by rwa [← hstep_eq]⟩
    have hStep_inj : ∀ q₁ q₂, DirE q₁ → DirE q₂ → step q₁ = step q₂ → q₁ = q₂ := by
      intro q₁ q₂ h1 h2 hEq
      have hr1 := (hStep_spec q₁ h1).2.2.2.2
      have hr2 := (hStep_spec q₂ h2).2.2.2.2
      rw [hEq] at hr1
      have hrev_eq : rev q₁ = rev q₂ := hr1.symm.trans hr2
      calc q₁ = rev (rev q₁) := rfl
        _ = rev (rev q₂) := by rw [hrev_eq]
        _ = q₂ := rfl
    obtain ⟨e₀, he₀⟩ := hNe
    obtain ⟨v₀, v₁, hv₀₁, rfl⟩ := Finset.card_eq_two.mp (hEB_card e₀ he₀)
    let p₀ : Fin N × Fin N := (v₀, v₁)
    have hp₀_dir : DirE p₀ := ⟨hv₀₁, he₀⟩
    let p : ℕ → Fin N × Fin N := fun n => (step^[n]) p₀
    have hp_succ : ∀ n : ℕ, p (n + 1) = step (p n) := fun n => Function.iterate_succ_apply' step n p₀
    have hp_dir : ∀ n : ℕ, DirE (p n) := by
      intro n
      induction n with
      | zero => exact hp₀_dir
      | succ n ih => rw [hp_succ]; exact (hStep_spec (p n) ih).1
    have hNoRev_le : ∀ d : ℕ, ∀ a : ℕ, p a ≠ rev (p (a + d)) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro a hEq
        match d with
        | 0 =>
          have h1 : (p a).1 = (p a).2 := congr_arg Prod.fst hEq
          exact (hp_dir a).1 h1
        | 1 =>
          rw [hp_succ a] at hEq
          have h2 : (p a).1 = (step (p a)).2 := congr_arg Prod.fst hEq
          exact (hStep_spec (p a) (hp_dir a)).2.2.1 h2.symm
        | d' + 2 =>
          have hIdx : a + (d' + 2) = (a + 1 + d') + 1 := by omega
          rw [hIdx, hp_succ] at hEq
          have hStepEq : p (a + 1) = rev (p (a + 1 + d')) := by
            rw [hp_succ a, hEq]
            exact (hStep_spec (p (a + 1 + d')) (hp_dir (a + 1 + d'))).2.2.2.2
          exact ih d' (by omega) (a + 1) hStepEq
    have hNoRev : ∀ a b : ℕ, p a ≠ rev (p b) := by
      intro a b hEq
      by_cases hab : a ≤ b
      · have hb : b = a + (b - a) := by omega
        rw [hb] at hEq
        exact hNoRev_le (b - a) a hEq
      · have ha : a = b + (a - b) := by omega
        have hEq' : p b = rev (p a) := by
          calc p b = rev (rev (p b)) := rfl
            _ = rev (p a) := by rw [← hEq]
        rw [ha] at hEq'
        exact hNoRev_le (a - b) b hEq'
    have hCancel : ∀ a b : ℕ, a ≤ b → p a = p b → p (b - a) = p 0 := by
      intro a
      induction a with
      | zero =>
        intro b _ hEq
        simpa using hEq.symm
      | succ a ih =>
        intro b hab hEq
        have hb : b = (b - 1) + 1 := by omega
        rw [hp_succ a, hb, hp_succ (b - 1)] at hEq
        have hPrev : p a = p (b - 1) := hStep_inj (p a) (p (b - 1)) (hp_dir a) (hp_dir (b - 1)) hEq
        have hSub : (b - 1) - a = b - (a + 1) := by omega
        rw [← hSub]
        exact ih (b - 1) (by omega) hPrev
    obtain ⟨n₁, n₂, hn_ne, hn_eq⟩ := Finite.exists_ne_map_eq_of_infinite p
    have hex_pos : ∃ m : ℕ, 0 < m ∧ p m = p 0 := by
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exact ⟨n₂ - n₁, by omega, hCancel n₁ n₂ (le_of_lt hlt) hn_eq⟩
      · exact absurd rfl hn_ne
      · exact ⟨n₁ - n₂, by omega, hCancel n₂ n₁ (le_of_lt hgt) hn_eq.symm⟩
    let M : ℕ := Nat.find hex_pos
    have hM_spec : 0 < M ∧ p M = p 0 := Nat.find_spec hex_pos
    have hM_pos : 0 < M := hM_spec.1
    have hM_per0 : p M = p 0 := hM_spec.2
    have hM_min : ∀ m : ℕ, m < M → ¬ (0 < m ∧ p m = p 0) := fun m hm => Nat.find_min hex_pos hm
    have hp_per : ∀ n : ℕ, p (n + M) = p n := by
      intro n
      induction n with
      | zero => simpa using hM_per0
      | succ n ih =>
        have hIdx : n + 1 + M = (n + M) + 1 := by omega
        rw [hIdx, hp_succ, hp_succ, ih]
    have hM_ge3 : 3 ≤ M := by
      by_contra hlt
      have hcases : M = 1 ∨ M = 2 := by omega
      rcases hcases with h1 | h2
      · rw [h1, hp_succ 0] at hM_per0
        have hEq1 : (step (p 0)).1 = (p 0).1 := congr_arg Prod.fst hM_per0
        rw [(hStep_spec (p 0) hp₀_dir).2.1] at hEq1
        exact hp₀_dir.1 hEq1.symm
      · rw [h2, hp_succ 1] at hM_per0
        have hEq2 : (step (p 1)).1 = (p 0).1 := congr_arg Prod.fst hM_per0
        rw [(hStep_spec (p 1) (hp_dir 1)).2.1, hp_succ 0] at hEq2
        exact (hStep_spec (p 0) hp₀_dir).2.2.1 hEq2
    let x : ℕ → Fin N := fun n => (p n).1
    have hx_snd : ∀ n : ℕ, (p n).2 = x (n + 1) := by
      intro n
      dsimp only [x]
      rw [hp_succ n, (hStep_spec (p n) (hp_dir n)).2.1]
    let cyc : List (Fin N) := (List.range M).map x
    have hcyc_len : cyc.length = M := by simp [cyc]
    have hx_lt_inj : ∀ i j : ℕ, i < j → j < M → x i ≠ x j := by
      intro i j hij hjM hEq_x
      let i' : ℕ := if i = 0 then M - 1 else i - 1
      have hi'_lt : i' < M := by dsimp only [i']; split_ifs <;> omega
      have hpi'_succ : p (i' + 1) = p i := by
        dsimp only [i']
        by_cases hi0 : i = 0
        · simp only [hi0, ↓reduceIte]
          have hM1 : M - 1 + 1 = M := by omega
          rw [hM1, hM_per0]
        · simp only [hi0, ↓reduceIte]
          have hi1 : i - 1 + 1 = i := by omega
          rw [hi1]
      have hpi'_snd : (p i').2 = x i := by
        rw [hx_snd i']
        exact congr_arg Prod.fst hpi'_succ
      have hNhd_xi : Nhd (x i) = {x i', x (i + 1)} := by
        have hN := (hStep_spec (p i') (hp_dir i')).2.2.2.1
        rw [hpi'_snd, ← hp_succ i', hpi'_succ, hx_snd i] at hN
        exact hN
      have hxj1_mem : x (j + 1) ∈ Nhd (x i) := by
        rw [hEq_x]
        simp only [Nhd, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdj : x j ≠ (p j).2 ∧ {x j, (p j).2} ∈ E_B := hp_dir j
        rw [hx_snd j] at hdj
        exact ⟨hdj.1.symm, hdj.2⟩
      rw [hNhd_xi, Finset.mem_insert, Finset.mem_singleton] at hxj1_mem
      rcases hxj1_mem with h_rev | h_same
      · have hp_rev : p j = rev (p i') :=
          Prod.ext (by change x j = (p i').2; rw [hpi'_snd, hEq_x])
                   (by change (p j).2 = x i'; rw [hx_snd j, h_rev])
        exact hNoRev j i' hp_rev
      · have hp_same : p i = p j :=
          Prod.ext hEq_x (by rw [hx_snd i, hx_snd j, h_same])
        have hPer_ji : p (j - i) = p 0 := hCancel i j (le_of_lt hij) hp_same
        exact hM_min (j - i) (by omega) ⟨by omega, hPer_ji⟩
    have hcyc_nodup : cyc.Nodup := by
      refine List.Nodup.map_on ?_ (List.nodup_range)
      intro i hi j hj hEq_x
      rw [List.mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hx_lt_inj i j hlt hj hEq_x)
      · rfl
      · exact False.elim (hx_lt_inj j i hgt hi hEq_x.symm)
    have hx_next_mod : ∀ i : ℕ, i < M → x ((i + 1) % M) = x (i + 1) := by
      intro i hi
      by_cases hi1 : i + 1 < M
      · rw [Nat.mod_eq_of_lt hi1]
      · have hiM : i + 1 = M := by omega
        rw [hiM, Nat.mod_self]
        exact (congr_arg Prod.fst hM_per0).symm
    have hcyc_edges : ∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N)) ∈ E_B := by
      intro k
      have hkM : k.val < M := by omega
      have hget1 : cyc[k.val]'k.isLt = x k.val := by simp [cyc]
      have hget2 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          x (k.val + 1) := by
        simp only [cyc, List.getElem_map, List.getElem_range, hcyc_len]
        exact hx_next_mod k.val hkM
      rw [hget1, hget2, ← hx_snd k.val]
      exact (hp_dir k.val).2
    have hcyc_verts : ∀ v : Fin N, v ∈ cyc ↔ ∃ e ∈ E_B, v ∈ e := by
      intro v
      constructor
      · intro hv
        simp only [cyc, List.mem_map, List.mem_range] at hv
        obtain ⟨k, _, rfl⟩ := hv
        exact ⟨{(p k).1, (p k).2}, (hp_dir k).2, Finset.mem_insert_self _ _⟩
      · intro hv_B
        have hv₀_B : ∃ e ∈ E_B, v₀ ∈ e := ⟨{v₀, v₁}, he₀, Finset.mem_insert_self _ _⟩
        have hv₀_cyc : v₀ ∈ cyc := by
          simp only [cyc, List.mem_map, List.mem_range]
          exact ⟨0, hM_pos, rfl⟩
        have hStepClosed : ∀ a c : Fin N, (∃ e ∈ E_B, a ∈ e ∧ c ∈ e) → c ∈ cyc → a ∈ cyc := by
          rintro a c ⟨e, he_mem, ha_e, hc_e⟩ hc_cyc
          by_cases hac : a = c
          · rwa [hac]
          · simp only [cyc, List.mem_map, List.mem_range] at hc_cyc ⊢
            obtain ⟨i, hiM, rfl⟩ := hc_cyc
            let i' : ℕ := if i = 0 then M - 1 else i - 1
            have hi'_lt : i' < M := by dsimp only [i']; split_ifs <;> omega
            have hpi'_succ : p (i' + 1) = p i := by
              dsimp only [i']
              by_cases hi0 : i = 0
              · simp only [hi0, ↓reduceIte]
                have hM1 : M - 1 + 1 = M := by omega
                rw [hM1, hM_per0]
              · simp only [hi0, ↓reduceIte]
                have hi1 : i - 1 + 1 = i := by omega
                rw [hi1]
            have hpi'_snd : (p i').2 = x i := by
              rw [hx_snd i']
              exact congr_arg Prod.fst hpi'_succ
            have hNhd_xi : Nhd (x i) = {x i', x (i + 1)} := by
              have hN := (hStep_spec (p i') (hp_dir i')).2.2.2.1
              rw [hpi'_snd, ← hp_succ i', hpi'_succ, hx_snd i] at hN
              exact hN
            have he_pair : ({x i, a} : Finset (Fin N)) = e := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro w hw
                rcases Finset.mem_insert.mp hw with rfl | hwa
                · exact hc_e
                · rw [Finset.mem_singleton.mp hwa]; exact ha_e
              · rw [hEB_card e he_mem, Finset.card_pair (Ne.symm hac)]
            have ha_nhd : a ∈ Nhd (x i) := by
              simp only [Nhd, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hac, he_pair.symm ▸ he_mem⟩
            rw [hNhd_xi, Finset.mem_insert, Finset.mem_singleton] at ha_nhd
            rcases ha_nhd with rfl | rfl
            · exact ⟨i', hi'_lt, rfl⟩
            · exact ⟨(i + 1) % M, Nat.mod_lt _ hM_pos, hx_next_mod i hiM⟩
        exact Relation.ReflTransGen.head_induction_on (hBdryConn v hv_B v₀ hv₀_B) hv₀_cyc
          (fun hStep _ ih => hStepClosed _ _ hStep ih)
    exact ⟨cyc, by omega, hcyc_nodup, hcyc_verts, hcyc_edges⟩
  have hS4 : ∀ (N : ℕ) (tris_Sig : List (Finset (Fin N))) (tau_inf : Finset (Fin N)),
      IsClosedCombSurf2 N tris_Sig →
      IsSimpleGraphConn (surf2Verts N tris_Sig) tris_Sig →
      (((surf2Verts N tris_Sig).card : ℤ) - ((surf2Edges N tris_Sig).card : ℤ) +
        (tris_Sig.length : ℤ) = 2) →
      tau_inf ∈ tris_Sig →
      ∃ cyc_punc : List (Fin N),
        IsCombDisk2 N (tris_Sig.erase tau_inf) ∧
        IsBdryCycleWalk2 N (tris_Sig.erase tau_inf) cyc_punc := by
    intro N tris_Sig tau_inf hSurf hConn hChi hτ_mem
    obtain ⟨hNe_Sig, hNodup_Sig, hCard3_Sig, hEdge2_Sig, hLink_Sig⟩ := hSurf
    have hFiltErase : ∀ {α : Type} [DecidableEq α] {L : List α}, L.Nodup →
        ∀ (x : α) (P : α → Bool), (L.erase x).filter P = (L.filter P).erase x := by
      intro α _ L hNod x P
      induction L with
      | nil => simp
      | cons hd tl ih =>
        obtain ⟨hhd_not, htl_nod⟩ := List.nodup_cons.mp hNod
        by_cases hEq : hd = x
        · subst hEq
          rw [List.erase_cons_head]
          by_cases hPx : P hd = true
          · simp [List.filter, hPx, List.erase_cons_head]
          · have hPx_f : P hd = false := Bool.eq_false_iff.mpr hPx
            simp only [List.filter, hPx_f]
            symm
            apply List.erase_of_not_mem
            intro hMem
            exact hhd_not (List.mem_of_mem_filter hMem)
        · have hne_beq : ¬ (hd == x) = true := fun h => hEq (eq_of_beq h)
          rw [List.erase_cons_tail hne_beq]
          by_cases hPhd : P hd = true
          · simp only [List.filter, hPhd, ih htl_nod, List.erase_cons_tail hne_beq]
          · have hPhd_f : P hd = false := Bool.eq_false_iff.mpr hPhd
            simp only [List.filter, hPhd_f, ih htl_nod]
    have hMapErase : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] {L : List α}
        {g : α → β} {x : α},
        (∀ y ∈ L, g y = g x → y = x) → (L.erase x).map g = (L.map g).erase (g x) := by
      intro α β _ _ L g x hInjAt
      induction L with
      | nil => simp
      | cons hd tl ih =>
        by_cases hEq : hd = x
        · subst hEq
          simp [List.erase_cons_head]
        · have hne_beq1 : ¬ (hd == x) = true := fun h => hEq (eq_of_beq h)
          have hg_ne : g hd ≠ g x := fun hg => hEq (hInjAt hd List.mem_cons_self hg)
          have hne_beq2 : ¬ (g hd == g x) = true := fun h => hg_ne (eq_of_beq h)
          simp only [List.erase_cons_tail hne_beq1, List.map_cons, List.erase_cons_tail hne_beq2]
          rw [ih (fun y hy => hInjAt y (List.mem_cons_of_mem _ hy))]
    let tris_punc : List (Finset (Fin N)) := tris_Sig.erase tau_inf
    let cyc_punc : List (Fin N) := tau_inf.toList
    have hτ_card : tau_inf.card = 3 := hCard3_Sig tau_inf hτ_mem
    have hNodup_punc : tris_punc.Nodup := hNodup_Sig.erase tau_inf
    have hSub_punc : ∀ f ∈ tris_punc, f ∈ tris_Sig := fun _ hf => List.mem_of_mem_erase hf
    have hCard3_punc : ∀ f ∈ tris_punc, f.card = 3 := fun f hf => hCard3_Sig f (hSub_punc f hf)
    have hMult_punc : ∀ e ∈ surf2Edges N tris_Sig,
        (e ⊆ tau_inf → (tris_punc.filter (fun f => decide (e ⊆ f))).length = 1) ∧
        (¬ (e ⊆ tau_inf) → (tris_punc.filter (fun f => decide (e ⊆ f))).length = 2) := by
      intro e he
      have hEqFilt : tris_punc.filter (fun f => decide (e ⊆ f)) =
          (tris_Sig.filter (fun f => decide (e ⊆ f))).erase tau_inf :=
        hFiltErase hNodup_Sig tau_inf _
      have hLen2 := hEdge2_Sig e he
      constructor
      · intro he_sub
        have hMemFilt : tau_inf ∈ tris_Sig.filter (fun f => decide (e ⊆ f)) :=
          List.mem_filter.mpr ⟨hτ_mem, decide_eq_true he_sub⟩
        rw [hEqFilt, List.length_erase_of_mem hMemFilt, hLen2]
      · intro hne_sub
        have hNotMemFilt : tau_inf ∉ tris_Sig.filter (fun f => decide (e ⊆ f)) := by
          intro hMem
          exact hne_sub (of_decide_eq_true (List.mem_filter.mp hMem).2)
        rw [hEqFilt, List.erase_of_not_mem hNotMemFilt, hLen2]
    have hEdgeInPunc : ∀ e ∈ surf2Edges N tris_Sig, ∃ f ∈ tris_punc, e ⊆ f := by
      intro e he
      have hPos : 0 < (tris_punc.filter (fun f => decide (e ⊆ f))).length := by
        by_cases hsub : e ⊆ tau_inf
        · rw [(hMult_punc e he).1 hsub]; omega
        · rw [(hMult_punc e he).2 hsub]; omega
      obtain ⟨f, hf_mem⟩ := List.exists_mem_of_length_pos hPos
      exact ⟨f, (List.mem_filter.mp hf_mem).1, of_decide_eq_true (List.mem_filter.mp hf_mem).2⟩
    obtain ⟨v₀_τ, hv₀_τ⟩ := Finset.card_pos.mp (show 0 < tau_inf.card by omega)
    obtain ⟨v₁_τ, hv₁_τ_er⟩ := Finset.card_pos.mp (show 0 < (tau_inf.erase v₀_τ).card by
      rw [Finset.card_erase_of_mem hv₀_τ, hτ_card]; omega)
    have he₀_Sig : ({v₀_τ, v₁_τ} : Finset (Fin N)) ∈ surf2Edges N tris_Sig := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨hv₁_ne, hv₁_τ⟩ := Finset.mem_erase.mp hv₁_τ_er
      refine ⟨Finset.card_pair hv₁_ne.symm, tau_inf, hτ_mem, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₀_τ
      · rw [Finset.mem_singleton.mp hx']; exact hv₁_τ
    have hNe_punc : tris_punc ≠ [] := by
      obtain ⟨f, hf, _⟩ := hEdgeInPunc _ he₀_Sig
      exact List.ne_nil_of_mem hf
    have hEdgesEq : surf2Edges N tris_punc = surf2Edges N tris_Sig := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hc, f, hf, hsub⟩
        exact ⟨hc, f, hSub_punc f hf, hsub⟩
      · rintro ⟨hc, f, hf, hsub⟩
        have he_Sig : e ∈ surf2Edges N tris_Sig := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hc, f, hf, hsub⟩
        exact ⟨hc, hEdgeInPunc e he_Sig⟩
    have hVertsEq : surf2Verts N tris_punc = surf2Verts N tris_Sig := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, hf, hv⟩
        exact ⟨f, hSub_punc f hf, hv⟩
      · rintro ⟨f, hf, hv⟩
        by_cases hf_eq : f = tau_inf
        · subst hf_eq
          obtain ⟨u, hu_er⟩ := Finset.card_pos.mp (show 0 < (f.erase v).card by
            rw [Finset.card_erase_of_mem hv, hτ_card]; omega)
          obtain ⟨huv, hu_f⟩ := Finset.mem_erase.mp hu_er
          have he_Sig : ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris_Sig := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Finset.card_pair huv.symm, f, hf, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hv
            · rw [Finset.mem_singleton.mp hx']; exact hu_f
          obtain ⟨f', hf', hsub'⟩ := hEdgeInPunc _ he_Sig
          exact ⟨f', hf', hsub' (Finset.mem_insert_self v {u})⟩
        · exact ⟨f, (List.mem_erase_of_ne hf_eq).mpr hf, hv⟩
    have hBdryChar : ∀ e : Finset (Fin N),
        e ∈ surf2BdryEdges N tris_punc ↔ e.card = 2 ∧ e ⊆ tau_inf := by
      intro e
      simp only [surf2BdryEdges, Finset.mem_filter]
      rw [hEdgesEq]
      constructor
      · rintro ⟨he_Sig, hlen1⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_Sig).2.1
        by_cases hsub : e ⊆ tau_inf
        · exact ⟨he_card, hsub⟩
        · have hlen2 := (hMult_punc e he_Sig).2 hsub
          omega
      · rintro ⟨he_card, hsub⟩
        have he_Sig : e ∈ surf2Edges N tris_Sig := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he_card, tau_inf, hτ_mem, hsub⟩
        exact ⟨he_Sig, (hMult_punc e he_Sig).1 hsub⟩
    have hBdryVertChar : ∀ v : Fin N,
        (∃ e ∈ surf2BdryEdges N tris_punc, v ∈ e) ↔ v ∈ tau_inf := by
      intro v
      constructor
      · rintro ⟨e, he, hv⟩
        exact (hBdryChar e).mp he |>.2 hv
      · intro hv
        obtain ⟨u, hu_er⟩ := Finset.card_pos.mp (show 0 < (tau_inf.erase v).card by
          rw [Finset.card_erase_of_mem hv, hτ_card]; omega)
        obtain ⟨huv, hu_τ⟩ := Finset.mem_erase.mp hu_er
        refine ⟨{v, u}, (hBdryChar {v, u}).mpr ⟨Finset.card_pair huv.symm, ?_⟩,
          Finset.mem_insert_self v {u}⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv
        · rw [Finset.mem_singleton.mp hx']; exact hu_τ
    have hWalk : IsBdryCycleWalk2 N tris_punc cyc_punc := by
      have hlen_c : cyc_punc.length = 3 := by
        dsimp only [cyc_punc]
        rw [Finset.length_toList, hτ_card]
      have hnod_c : cyc_punc.Nodup := Finset.nodup_toList tau_inf
      refine ⟨by omega, hnod_c, ?_, ?_⟩
      · intro v
        rw [hBdryVertChar]
        exact Finset.mem_toList
      · intro k
        rw [hBdryChar]
        have hk_ne : k.val ≠ (k.val + 1) % cyc_punc.length := by
          let kv : ℕ := k.val
          have hkv : kv < 3 := k.isLt.trans_eq hlen_c
          change kv ≠ (kv + 1) % cyc_punc.length
          rw [hlen_c]
          omega
        have hne_elem : cyc_punc[k.val]'k.isLt ≠
            cyc_punc[(k.val + 1) % cyc_punc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
          intro hEq
          have hIdxEq := (List.Nodup.getElem_inj_iff hnod_c).mp hEq
          exact hk_ne hIdxEq
        refine ⟨Finset.card_pair hne_elem, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_toList.mp (List.getElem_mem k.isLt)
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_toList.mp (List.getElem_mem _)
    have hEdge12_punc : ∀ e ∈ surf2Edges N tris_punc,
        (tris_punc.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris_punc.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rw [hEdgesEq] at he
      by_cases hsub : e ⊆ tau_inf
      · exact Or.inl ((hMult_punc e he).1 hsub)
      · exact Or.inr ((hMult_punc e he).2 hsub)
    have hConn_punc : IsSimpleGraphConn (surf2Verts N tris_punc) tris_punc := by
      rw [hVertsEq]
      refine ⟨hConn.1, fun u hu v hv => ?_⟩
      refine Relation.ReflTransGen.head_induction_on (hConn.2 u hu v hv)
        Relation.ReflTransGen.refl fun {a c} hStep _ ih => ?_
      obtain ⟨f, hf, ha, hc⟩ := hStep
      by_cases hac : a = c
      · subst hac; exact ih
      · by_cases hf_eq : f = tau_inf
        · subst hf_eq
          have he_Sig : ({a, c} : Finset (Fin N)) ∈ surf2Edges N tris_Sig := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Finset.card_pair hac, f, hf, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ha
            · rw [Finset.mem_singleton.mp hx']; exact hc
          obtain ⟨f', hf', hsub'⟩ := hEdgeInPunc _ he_Sig
          exact Relation.ReflTransGen.head
            ⟨f', hf', hsub' (Finset.mem_insert_self a {c}),
              hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩ ih
        · exact Relation.ReflTransGen.head ⟨f, (List.mem_erase_of_ne hf_eq).mpr hf, ha, hc⟩ ih
    have hBdryNe_punc : (surf2BdryEdges N tris_punc).Nonempty := by
      have hv₀_bdry := (hBdryVertChar v₀_τ).mpr hv₀_τ
      obtain ⟨e, he, _⟩ := hv₀_bdry
      exact ⟨e, he⟩
    have hBdryConn_punc : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris_punc, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris_punc, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris_punc, a ∈ e ∧ b ∈ e) u v := by
      intro u hu v hv
      rw [hBdryVertChar] at hu hv
      by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨{u, v}, (hBdryChar {u, v}).mpr ⟨Finset.card_pair huv, ?_⟩,
          Finset.mem_insert_self u {v}, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.mp hx']; exact hv
    have hChi_punc : ((surf2Verts N tris_punc).card : ℤ) -
        ((surf2Edges N tris_punc).card : ℤ) + (tris_punc.length : ℤ) = 1 := by
      have hLenPunc : tris_punc.length = tris_Sig.length - 1 :=
        List.length_erase_of_mem hτ_mem
      have hLenPos : 1 ≤ tris_Sig.length := List.length_pos_of_mem hτ_mem
      rw [hVertsEq, hEdgesEq, hLenPunc]
      omega
    have hLink_punc : ∀ v ∈ surf2Verts N tris_punc,
        let lkEdges := (tris_punc.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N tris_punc, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N tris_punc, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv_punc
      have hv_Sig : v ∈ surf2Verts N tris_Sig := hVertsEq ▸ hv_punc
      obtain ⟨hLkConn_S, hLkDeg2_S⟩ := hLink_Sig v hv_Sig
      let lkEdges_S := (tris_Sig.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts_S := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_S, u ∈ s)
      let lkEdges_P := (tris_punc.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts_P := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_P, u ∈ s)
      change IsSimpleGraphConn lkVerts_P lkEdges_P ∧
        ((∃ e ∈ surf2BdryEdges N tris_punc, v ∈ e) →
          (lkVerts_P.filter (fun u => (lkEdges_P.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts_P,
            (lkEdges_P.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges_P.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N tris_punc, v ∈ e) →
          ∀ u ∈ lkVerts_P, (lkEdges_P.filter (fun s => decide (u ∈ s))).length = 2)
      rw [hBdryVertChar v]
      have hFiltV : tris_punc.filter (fun f => decide (v ∈ f)) =
          (tris_Sig.filter (fun f => decide (v ∈ f))).erase tau_inf :=
        hFiltErase hNodup_Sig tau_inf _
      by_cases hv_τ : v ∈ tau_inf
      · let s₀ : Finset (Fin N) := tau_inf \ {v}
        have hs₀_card : s₀.card = 2 := by
          dsimp only [s₀]
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_τ, hτ_card]
        obtain ⟨a, b, hab, hs₀_eq⟩ := Finset.card_eq_two.mp hs₀_card
        have hNod_lkS : lkEdges_S.Nodup := by
          refine List.Nodup.map_on ?_ (hNodup_Sig.filter _)
          intro f₁ hf₁ f₂ hf₂ hEqS
          have hv1 : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
          have hv2 : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
          calc f₁ = insert v (f₁.erase v) := (Finset.insert_erase hv1).symm
            _ = insert v (f₁ \ {v}) := by rw [Finset.sdiff_singleton_eq_erase]
            _ = insert v (f₂ \ {v}) := by rw [hEqS]
            _ = insert v (f₂.erase v) := by rw [Finset.sdiff_singleton_eq_erase]
            _ = f₂ := Finset.insert_erase hv2
        have hLkP_eq : lkEdges_P = lkEdges_S.erase s₀ := by
          dsimp only [lkEdges_P, lkEdges_S, s₀]
          rw [hFiltV]
          refine hMapErase ?_
          intro f hf hEqS
          have hvf : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf).2
          calc f = insert v (f.erase v) := (Finset.insert_erase hvf).symm
            _ = insert v (f \ {v}) := by rw [Finset.sdiff_singleton_eq_erase]
            _ = insert v (tau_inf \ {v}) := by rw [hEqS]
            _ = insert v (tau_inf.erase v) := by rw [Finset.sdiff_singleton_eq_erase]
            _ = tau_inf := Finset.insert_erase hv_τ
        have hs₀_in_lkS : s₀ ∈ lkEdges_S := by
          dsimp only [lkEdges_S, s₀]
          exact List.mem_map.mpr ⟨tau_inf, List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hv_τ⟩, rfl⟩
        have hDeg_P : ∀ u ∈ lkVerts_S,
            (u ∈ s₀ → (lkEdges_P.filter (fun s => decide (u ∈ s))).length = 1) ∧
            (u ∉ s₀ → (lkEdges_P.filter (fun s => decide (u ∈ s))).length = 2) := by
          intro u hu
          have hFiltU : lkEdges_P.filter (fun s => decide (u ∈ s)) =
              (lkEdges_S.filter (fun s => decide (u ∈ s))).erase s₀ := by
            rw [hLkP_eq]
            exact hFiltErase hNod_lkS s₀ _
          have hLenS : (lkEdges_S.filter (fun s => decide (u ∈ s))).length = 2 := hLkDeg2_S u hu
          constructor
          · intro hu_s₀
            have hMemU : s₀ ∈ lkEdges_S.filter (fun s => decide (u ∈ s)) :=
              List.mem_filter.mpr ⟨hs₀_in_lkS, decide_eq_true hu_s₀⟩
            rw [hFiltU, List.length_erase_of_mem hMemU, hLenS]
          · intro hu_ns₀
            have hNotMemU : s₀ ∉ lkEdges_S.filter (fun s => decide (u ∈ s)) := by
              intro hMem
              exact hu_ns₀ (of_decide_eq_true (List.mem_filter.mp hMem).2)
            rw [hFiltU, List.erase_of_not_mem hNotMemU, hLenS]
        have hVerts_lk_eq : lkVerts_P = lkVerts_S := by
          ext u
          simp only [lkVerts_P, lkVerts_S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, hs, hu⟩
            rw [hLkP_eq] at hs
            exact ⟨s, List.mem_of_mem_erase hs, hu⟩
          · intro hu_ex
            have hu_S : u ∈ lkVerts_S := by
              simp only [lkVerts_S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hu_ex
            have hPos : 0 < (lkEdges_P.filter (fun s => decide (u ∈ s))).length := by
              by_cases hus : u ∈ s₀
              · rw [(hDeg_P u hu_S).1 hus]; omega
              · rw [(hDeg_P u hu_S).2 hus]; omega
            obtain ⟨s, hs_mem⟩ := List.exists_mem_of_length_pos hPos
            exact ⟨s, (List.mem_filter.mp hs_mem).1, of_decide_eq_true (List.mem_filter.mp hs_mem).2⟩
        have hDeg1_set : lkVerts_P.filter (fun u =>
            (lkEdges_P.filter (fun s => decide (u ∈ s))).length = 1) = s₀ := by
          rw [hVerts_lk_eq]
          ext u
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hu_S, hlen1⟩
            by_contra hns
            have hlen2 := (hDeg_P u hu_S).2 hns
            omega
          · intro hu_s₀
            have hu_S : u ∈ lkVerts_S := by
              simp only [lkVerts_S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s₀, hs₀_in_lkS, hu_s₀⟩
            exact ⟨hu_S, (hDeg_P u hu_S).1 hu_s₀⟩
        have hLkConn_P : IsSimpleGraphConn lkVerts_P lkEdges_P := by
          rw [hVerts_lk_eq]
          let AdjP : Fin N → Fin N → Prop := fun x y => ∃ s ∈ lkEdges_P, x ∈ s ∧ y ∈ s
          have hSymmP : ∀ x y, AdjP x y → AdjP y x := by
            rintro x y ⟨s, hs, hx, hy⟩; exact ⟨s, hs, hy, hx⟩
          have hRT_symm : ∀ x y, Relation.ReflTransGen AdjP x y → Relation.ReflTransGen AdjP y x := by
            intro x y hRel
            exact Relation.ReflTransGen.head_induction_on hRel Relation.ReflTransGen.refl
              (fun hStep _ ih => Relation.ReflTransGen.tail ih (hSymmP _ _ hStep))
          have hab_conn : Relation.ReflTransGen AdjP a b := by
            by_contra hNotConn
            classical
            let C_a : Finset (Fin N) :=
              lkVerts_S.filter (fun x => decide (Relation.ReflTransGen AdjP a x))
            let E_p : Finset (Finset (Fin N)) := lkEdges_P.toFinset
            have hNod_lkP : lkEdges_P.Nodup := by rw [hLkP_eq]; exact hNod_lkS.erase s₀
            have ha_lkS : a ∈ lkVerts_S := by
              simp only [lkVerts_S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s₀, hs₀_in_lkS, hs₀_eq ▸ Finset.mem_insert_self a {b}⟩
            have ha_Ca : a ∈ C_a := by
              simp only [C_a, Finset.mem_filter]
              exact ⟨ha_lkS, decide_eq_true Relation.ReflTransGen.refl⟩
            have hb_nCa : b ∉ C_a := by
              intro hb_mem
              exact hNotConn (of_decide_eq_true (Finset.mem_filter.mp hb_mem).2)
            have hDegEp : ∀ x ∈ lkVerts_S,
                (E_p.filter (fun s => x ∈ s)).card =
                  (lkEdges_P.filter (fun s => decide (x ∈ s))).length := by
              intro x _
              have hEqSet : E_p.filter (fun s => x ∈ s) =
                  (lkEdges_P.filter (fun s => decide (x ∈ s))).toFinset := by
                ext s
                simp [E_p]
              rw [hEqSet, List.toFinset_card_of_nodup (hNod_lkP.filter _)]
            have hSum_odd : ∑ x ∈ C_a, (E_p.filter (fun s => x ∈ s)).card =
                1 + 2 * (C_a.erase a).card := by
              rw [← Finset.add_sum_erase C_a _ ha_Ca]
              have ha_deg : (E_p.filter (fun s => a ∈ s)).card = 1 := by
                rw [hDegEp a ha_lkS]
                exact (hDeg_P a ha_lkS).1 (hs₀_eq ▸ Finset.mem_insert_self a {b})
              have hRest_deg : ∀ x ∈ C_a.erase a, (E_p.filter (fun s => x ∈ s)).card = 2 := by
                intro x hx
                obtain ⟨hxa, hx_Ca⟩ := Finset.mem_erase.mp hx
                have hx_lkS : x ∈ lkVerts_S := (Finset.mem_filter.mp hx_Ca).1
                have hx_ns₀ : x ∉ s₀ := by
                  rw [hs₀_eq]
                  intro hx_ab
                  rcases Finset.mem_insert.mp hx_ab with rfl | hxb
                  · exact hxa rfl
                  · rw [Finset.mem_singleton.mp hxb] at hx_Ca
                    exact hb_nCa hx_Ca
                rw [hDegEp x hx_lkS]
                exact (hDeg_P x hx_lkS).2 hx_ns₀
              rw [ha_deg, Finset.sum_congr rfl hRest_deg, Finset.sum_const, smul_eq_mul, mul_comm]
            have hDoubleCount : ∑ x ∈ C_a, (E_p.filter (fun s => x ∈ s)).card =
                ∑ s ∈ E_p, (C_a.filter (fun x => x ∈ s)).card := by
              calc ∑ x ∈ C_a, (E_p.filter (fun s => x ∈ s)).card
                  = ∑ x ∈ C_a, ∑ s ∈ E_p, (if x ∈ s then 1 else 0) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.card_filter]
                _ = ∑ s ∈ E_p, ∑ x ∈ C_a, (if x ∈ s then 1 else 0) := Finset.sum_comm
                _ = ∑ s ∈ E_p, (C_a.filter (fun x => x ∈ s)).card := by
                    refine Finset.sum_congr rfl fun s _ => ?_
                    rw [Finset.card_filter]
            have hEven : 2 ∣ ∑ s ∈ E_p, (C_a.filter (fun x => x ∈ s)).card := by
              refine Finset.dvd_sum fun s hs_Ep => ?_
              have hs_lkP : s ∈ lkEdges_P := List.mem_toFinset.mp hs_Ep
              obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs_lkP
              obtain ⟨hf_punc, hvf_dec⟩ := List.mem_filter.mp hf_filt
              have hvf : v ∈ f := of_decide_eq_true hvf_dec
              have hs_card : (f \ {v}).card = 2 := by
                rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf,
                  hCard3_punc f hf_punc]
              obtain ⟨p, q, hpq, hs_pq⟩ := Finset.card_eq_two.mp hs_card
              have hp_lkS : p ∈ lkVerts_S := by
                rw [← hVerts_lk_eq]
                simp only [lkVerts_P, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨f \ {v}, hs_lkP, hs_pq ▸ Finset.mem_insert_self p {q}⟩
              have hq_lkS : q ∈ lkVerts_S := by
                rw [← hVerts_lk_eq]
                simp only [lkVerts_P, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨f \ {v}, hs_lkP,
                  hs_pq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩
              have hpq_adj : AdjP p q :=
                ⟨f \ {v}, hs_lkP, hs_pq ▸ Finset.mem_insert_self p {q},
                  hs_pq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩
              by_cases hp_Ca : p ∈ C_a
              · have hq_Ca : q ∈ C_a := by
                  have hp_rt : Relation.ReflTransGen AdjP a p :=
                    of_decide_eq_true (Finset.mem_filter.mp hp_Ca).2
                  simp only [C_a, Finset.mem_filter]
                  exact ⟨hq_lkS, decide_eq_true (Relation.ReflTransGen.tail hp_rt hpq_adj)⟩
                have hFiltEq : C_a.filter (fun x => x ∈ f \ {v}) = {p, q} := by
                  rw [hs_pq]
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => h.2, fun h => by rcases h with rfl | rfl <;> exact ⟨‹_›, by simp⟩⟩
                rw [hFiltEq, Finset.card_pair hpq]
              · have hq_nCa : q ∉ C_a := by
                  intro hq_Ca
                  have hq_rt : Relation.ReflTransGen AdjP a q :=
                    of_decide_eq_true (Finset.mem_filter.mp hq_Ca).2
                  have hp_Mem : p ∈ C_a := by
                    simp only [C_a, Finset.mem_filter]
                    exact ⟨hp_lkS,
                      decide_eq_true (Relation.ReflTransGen.tail hq_rt (hSymmP p q hpq_adj))⟩
                  exact hp_Ca hp_Mem
                have hFiltEmpty : C_a.filter (fun x => x ∈ f \ {v}) = ∅ := by
                  rw [hs_pq]
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                    Finset.notMem_empty, iff_false]
                  rintro ⟨hx_Ca, rfl | rfl⟩
                  · exact hp_Ca hx_Ca
                  · exact hq_nCa hx_Ca
                rw [hFiltEmpty, Finset.card_empty]
                exact dvd_zero 2
            rw [← hDoubleCount, hSum_odd] at hEven
            omega
          refine ⟨hLkConn_S.1, fun u₁ hu₁ u₂ hu₂ => ?_⟩
          refine Relation.ReflTransGen.head_induction_on (hLkConn_S.2 u₁ hu₁ u₂ hu₂)
            Relation.ReflTransGen.refl fun {x y} hStep _ ih => ?_
          obtain ⟨s, hs_S, hx_s, hy_s⟩ := hStep
          by_cases hxy : x = y
          · subst hxy; exact ih
          · by_cases hs_eq : s = s₀
            · subst hs_eq
              rw [hs₀_eq] at hx_s hy_s
              rcases Finset.mem_insert.mp hx_s with hxa | hxb <;>
              rcases Finset.mem_insert.mp hy_s with hya | hyb
              · rw [hxa, hya] at hxy; exact absurd rfl hxy
              · rw [hxa]; rw [Finset.mem_singleton.mp hyb] at ih
                exact hab_conn.trans ih
              · rw [Finset.mem_singleton.mp hxb]; rw [hya] at ih
                exact (hRT_symm a b hab_conn).trans ih
              · rw [Finset.mem_singleton.mp hxb, Finset.mem_singleton.mp hyb] at hxy
                exact absurd rfl hxy
            · have hs_P : s ∈ lkEdges_P := by
                rw [hLkP_eq]
                exact (List.mem_erase_of_ne hs_eq).mpr hs_S
              exact Relation.ReflTransGen.head ⟨s, hs_P, hx_s, hy_s⟩ ih
        refine ⟨hLkConn_P, ?_, fun hAbs => False.elim (hAbs hv_τ)⟩
        intro _
        rw [hDeg1_set, hs₀_card]
        refine ⟨rfl, fun u hu_P => ?_⟩
        rw [hVerts_lk_eq] at hu_P
        by_cases hus : u ∈ s₀
        · exact Or.inl ((hDeg_P u hu_P).1 hus)
        · exact Or.inr ((hDeg_P u hu_P).2 hus)
      · have hNotMemV : tau_inf ∉ tris_Sig.filter (fun f => decide (v ∈ f)) := by
          intro hMem
          exact hv_τ (of_decide_eq_true (List.mem_filter.mp hMem).2)
        have hLkEq : lkEdges_P = lkEdges_S := by
          dsimp only [lkEdges_P, lkEdges_S]
          rw [hFiltV, List.erase_of_not_mem hNotMemV]
        have hVertsLkEq : lkVerts_P = lkVerts_S := by
          dsimp only [lkVerts_P, lkVerts_S]
          rw [hLkEq]
        rw [hLkEq, hVertsLkEq]
        exact ⟨hLkConn_S, fun hAbs => False.elim (hv_τ hAbs), fun _ => hLkDeg2_S⟩
    exact ⟨cyc_punc,
      ⟨hNe_punc, hNodup_punc, hCard3_punc, hEdge12_punc, hLink_punc, hConn_punc,
        hBdryNe_punc, hBdryConn_punc, hChi_punc⟩,
      hWalk⟩
  have hS2 :
      ∀ (N : ℕ) (tris_Sig : List (Finset (Fin N))),
        IsClosedCombSurf2 N tris_Sig →
        HasTrivialSurf2ZMod2H1 N tris_Sig →
        IsSimpleGraphConn (surf2Verts N tris_Sig) tris_Sig →
        (((surf2Verts N tris_Sig).card : ℤ) - ((surf2Edges N tris_Sig).card : ℤ) +
          (tris_Sig.length : ℤ) = 2) ∧
        (∀ (D tris_A : List (Finset (Fin N))),
          D ≠ [] →
          D.Nodup →
          (∀ f ∈ D, f ∈ tris_Sig) →
          IsSimpleGraphConn (surf2Verts N D) D →
          (∀ f₁ ∈ D, ∀ f₂ ∈ D,
            Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ (a ∩ b).card = 2) f₁ f₂) →
          (surf2BdryEdges N D).Nonempty →
          (∀ v : Fin N, (∃ e ∈ surf2BdryEdges N D, v ∈ e) →
            v ∈ surf2Verts N tris_A ∧ ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card = 2) →
          (∀ f ∈ tris_A, f ∈ tris_Sig ∧ f ∉ D) →
          IsSimpleGraphConn (surf2Verts N tris_A) tris_A →
          (∀ u : Fin N, (∃ e ∈ surf2BdryEdges N D, u ∈ e) →
            ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N D, v ∈ e) →
              Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N D, a ∈ e ∧ b ∈ e) u v) ∧
          (((surf2Verts N D).card : ℤ) - ((surf2Edges N D).card : ℤ) + (D.length : ℤ) = 1)) := by
    intro N tris_Sig hSurf_Sig hH1_Sig hConn_Sig
    let subFilt : List (Finset (Fin N)) → Finset (Fin N) → List (Finset (Fin N)) :=
      fun L e => L.filter (fun f => decide (e ⊆ f))
    have hSubFilt_mem : ∀ L e f, f ∈ subFilt L e ↔ f ∈ L ∧ e ⊆ f := by
      intro L e f; simp [subFilt]
    have hSurfEdges_mem : ∀ (L : List (Finset (Fin N))) (e : Finset (Fin N)),
        e ∈ surf2Edges N L ↔ e.card = 2 ∧ ∃ f ∈ L, e ⊆ f := by
      intro L e; simp [surf2Edges]
    have hSurfVerts_mem : ∀ (L : List (Finset (Fin N))) (v : Fin N),
        v ∈ surf2Verts N L ↔ ∃ f ∈ L, v ∈ f := by
      intro L v; simp [surf2Verts]
    have hBdryEdges_mem : ∀ (L : List (Finset (Fin N))) (e : Finset (Fin N)),
        e ∈ surf2BdryEdges N L ↔ e ∈ surf2Edges N L ∧ (subFilt L e).length = 1 := by
      intro L e; simp [surf2BdryEdges, subFilt]
    obtain ⟨hNe_Sig, hNodup_Sig, hCard3_Sig, hEdge2_raw, hLink_Sig⟩ := hSurf_Sig
    have hEdge2_Sig : ∀ e ∈ surf2Edges N tris_Sig, (subFilt tris_Sig e).length = 2 := hEdge2_raw
    have hDualConn_Sig : ∀ f₁ ∈ tris_Sig, ∀ f₂ ∈ tris_Sig,
        Relation.ReflTransGen (fun a b => a ∈ tris_Sig ∧ b ∈ tris_Sig ∧ (a ∩ b).card = 2) f₁ f₂ :=
      hGenDualConn N tris_Sig hCard3_Sig hConn_Sig (fun v hv => (hLink_Sig v hv).1)
    classical
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hTwoZero : ((2 : ℕ) : ZMod 2) = 0 := rfl
    let V_Sig : Finset (Fin N) := surf2Verts N tris_Sig
    let E_Sig : Finset (Finset (Fin N)) := surf2Edges N tris_Sig
    let F_Sig : Finset (Finset (Fin N)) := tris_Sig.toFinset
    have hCard_FSig : F_Sig.card = tris_Sig.length := List.toFinset_card_of_nodup hNodup_Sig
    have hDim₂ : Module.finrank (ZMod 2) (↥F_Sig → ZMod 2) = tris_Sig.length := by
      rw [Module.finrank_pi (ZMod 2), Fintype.card_coe, hCard_FSig]
    have hDim₁ : Module.finrank (ZMod 2) (↥E_Sig → ZMod 2) = E_Sig.card := by
      rw [Module.finrank_pi (ZMod 2), Fintype.card_coe]
    have hDim₀ : Module.finrank (ZMod 2) (↥V_Sig → ZMod 2) = V_Sig.card := by
      rw [Module.finrank_pi (ZMod 2), Fintype.card_coe]
    let d₂ : (↥F_Sig → ZMod 2) →ₗ[ZMod 2] (↥E_Sig → ZMod 2) := {
      toFun := fun c e => ∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c f else 0
      map_add' := fun c₁ c₂ => by
        ext e
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
      map_smul' := fun r c => by
        ext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
    }
    let d₁ : (↥E_Sig → ZMod 2) →ₗ[ZMod 2] (↥V_Sig → ZMod 2) := {
      toFun := fun z v => ∑ e : ↥E_Sig, if v.1 ∈ e.1 then z e else 0
      map_add' := fun z₁ z₂ => by
        ext v
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun r z => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
    }
    have hRangeLeKer : LinearMap.range d₂ ≤ LinearMap.ker d₁ := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      change (∑ e : ↥E_Sig,
        if v.1 ∈ e.1 then (∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
      have hPush : ∀ e : ↥E_Sig,
          (if v.1 ∈ e.1 then (∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c f else 0) else 0) =
          ∑ f : ↥F_Sig, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        intro e
        by_cases hv : v.1 ∈ e.1 <;> simp [hv]
      simp_rw [hPush]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_mem : f.1 ∈ tris_Sig := List.mem_toFinset.mp f.2
      have hf_card : f.1.card = 3 := hCard3_Sig f.1 hf_mem
      have hCoe : (∑ e : ↥E_Sig, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0) =
          ∑ e ∈ E_Sig.filter (fun e => v.1 ∈ e ∧ e ⊆ f.1), c f := by
        rw [Finset.sum_filter]
        exact Finset.sum_coe_sort E_Sig (fun e => if v.1 ∈ e ∧ e ⊆ f.1 then c f else 0)
      rw [hCoe, Finset.sum_const, nsmul_eq_mul]
      set S := E_Sig.filter (fun e => v.1 ∈ e ∧ e ⊆ f.1)
      by_cases hv_f : v.1 ∈ f.1
      · have hS_eq : S = (f.1.erase v.1).image (fun u => ({v.1, u} : Finset (Fin N))) := by
          ext e
          simp only [S, E_Sig, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, hSurfEdges_mem]
          constructor
          · rintro ⟨⟨he_card, _⟩, hv_e, he_sub⟩
            have hcard1 : (e.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hv_e, he_card]
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
            have hu_mem : u ∈ e.erase v.1 := by rw [hu_eq]; exact Finset.mem_singleton_self u
            obtain ⟨hu_ne, hu_e⟩ := Finset.mem_erase.mp hu_mem
            refine ⟨u, ⟨hu_ne, he_sub hu_e⟩, ?_⟩
            calc ({v.1, u} : Finset (Fin N))
                = insert v.1 ({u} : Finset (Fin N)) := rfl
              _ = insert v.1 (e.erase v.1) := by rw [← hu_eq]
              _ = e := Finset.insert_erase hv_e
          · rintro ⟨u, ⟨hu_ne, hu_f⟩, rfl⟩
            have he_sub : ({v.1, u} : Finset (Fin N)) ⊆ f.1 := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv_f
              · rw [Finset.mem_singleton.mp hx']; exact hu_f
            exact ⟨⟨Finset.card_pair hu_ne.symm, f.1, hf_mem, he_sub⟩,
              Finset.mem_insert_self v.1 {u}, he_sub⟩
        have hInj : Set.InjOn (fun u : Fin N => ({v.1, u} : Finset (Fin N))) (f.1.erase v.1) := by
          intro u₁ hu₁ u₂ _ hEq
          have hEq' : ({v.1, u₁} : Finset (Fin N)) = {v.1, u₂} := hEq
          have hu₁_ne : u₁ ≠ v.1 := (Finset.mem_erase.mp hu₁).1
          have hu₁_in : u₁ ∈ ({v.1, u₂} : Finset (Fin N)) := by
            rw [← hEq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hu₁_in with h1 | h2
          · exact absurd h1 hu₁_ne
          · exact Finset.mem_singleton.mp h2
        have hCardS : S.card = 2 := by
          rw [hS_eq, Finset.card_image_of_injOn hInj, Finset.card_erase_of_mem hv_f, hf_card]
        rw [hCardS, hTwoZero, zero_mul]
      · have hS_empty : S = ∅ := by
          ext e
          simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, hv_e, he_sub⟩
          exact hv_f (he_sub hv_e)
        rw [hS_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    have hKerLeRange : LinearMap.ker d₁ ≤ LinearMap.range d₂ := by
      intro z hz_ker
      by_contra hz_notMem
      obtain ⟨lam, hlam_z, hlam_bot⟩ :=
        Submodule.exists_dual_map_eq_bot_of_notMem hz_notMem inferInstance
      have hlam_d₂ : ∀ c : ↥F_Sig → ZMod 2, lam (d₂ c) = 0 := by
        intro c
        have hmem : lam (d₂ c) ∈ Submodule.map lam (LinearMap.range d₂) :=
          Submodule.mem_map_of_mem ⟨c, rfl⟩
        rw [hlam_bot, Submodule.mem_bot] at hmem
        exact hmem
      let lamEdge : Finset (Fin N) → ZMod 2 :=
        fun s => if hs : s ∈ E_Sig then lam (Pi.single ⟨s, hs⟩ (1 : ZMod 2)) else 0
      let ε : Fin N → Fin N → ZMod 2 := fun u v => lamEdge {u, v}
      have hε_diag : ∀ u : Fin N, ε u u = 0 := by
        intro u
        dsimp only [ε, lamEdge]
        have hnot : ({u, u} : Finset (Fin N)) ∉ E_Sig := by
          intro hmem
          have hc := ((hSurfEdges_mem tris_Sig {u, u}).mp hmem).1
          simp at hc
        simp only [hnot, ↓reduceDIte]
      have hε_symm : ∀ u v : Fin N, ε u v = ε v u := by
        intro u v
        change lamEdge {u, v} = lamEdge {v, u}
        rw [Finset.pair_comm]
      have hε_cocycle : ∀ f ∈ tris_Sig, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f,
          ε u v + ε v w + ε u w = 0 := by
        intro f hf u hu v hv w hw
        by_cases huv : u = v
        · subst huv
          rw [hε_diag u, zero_add, CharTwo.add_self_eq_zero]
        · by_cases hvw : v = w
          · subst hvw
            rw [hε_diag v, add_zero, CharTwo.add_self_eq_zero]
          · by_cases huw : u = w
            · subst huw
              rw [hε_diag u, add_zero, hε_symm u v, CharTwo.add_self_eq_zero]
            · have hf_card : f.card = 3 := hCard3_Sig f hf
              have hSub3 : ({u, v, w} : Finset (Fin N)) ⊆ f := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact hu
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact hv
                  · rw [Finset.mem_singleton.mp hx2]; exact hw
              have hCard3_uvw : ({u, v, w} : Finset (Fin N)).card = 3 := by
                simp [huv, hvw, huw]
              have hf_eq : ({u, v, w} : Finset (Fin N)) = f :=
                Finset.eq_of_subset_of_card_le hSub3 (by omega)
              have huv_E : ({u, v} : Finset (Fin N)) ∈ E_Sig := by
                rw [hSurfEdges_mem]
                refine ⟨Finset.card_pair huv, f, hf, ?_⟩
                rw [← hf_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl <;> simp
              have hvw_E : ({v, w} : Finset (Fin N)) ∈ E_Sig := by
                rw [hSurfEdges_mem]
                refine ⟨Finset.card_pair hvw, f, hf, ?_⟩
                rw [← hf_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl <;> simp
              have huw_E : ({u, w} : Finset (Fin N)) ∈ E_Sig := by
                rw [hSurfEdges_mem]
                refine ⟨Finset.card_pair huw, f, hf, ?_⟩
                rw [← hf_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                rcases hx with rfl | rfl <;> simp
              have hSub2_tri : ∀ s : Finset (Fin N), s.card = 2 → s ⊆ f →
                  s = {u, v} ∨ s = {v, w} ∨ s = {u, w} := by
                intro s hs_card hs_sub
                rw [← hf_eq] at hs_sub
                have hSdiff_card : (({u, v, w} : Finset (Fin N)) \ s).card = 1 := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs_sub, hCard3_uvw, hs_card]
                obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hSdiff_card
                have hx_mem : x ∈ ({u, v, w} : Finset (Fin N)) \ s := by
                  rw [hx_eq]; exact Finset.mem_singleton_self x
                obtain ⟨hx_uvw, _⟩ := Finset.mem_sdiff.mp hx_mem
                have hs_Compl : ∀ y ∈ ({u, v, w} : Finset (Fin N)), y ≠ x → y ∈ s := by
                  intro y hy hyx
                  by_contra hys
                  have hy_in : y ∈ ({u, v, w} : Finset (Fin N)) \ s := Finset.mem_sdiff.mpr ⟨hy, hys⟩
                  rw [hx_eq, Finset.mem_singleton] at hy_in
                  exact hyx hy_in
                rcases Finset.mem_insert.mp hx_uvw with hxu | hx1
                · rw [hxu] at hs_Compl
                  right; left
                  symm
                  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hs_card, Finset.card_pair hvw])
                  intro y hy
                  rcases Finset.mem_insert.mp hy with hy1 | hy2
                  · rw [hy1]; exact hs_Compl v (by simp) (Ne.symm huv)
                  · rw [Finset.mem_singleton.mp hy2]
                    exact hs_Compl w (by simp) (Ne.symm huw)
                · rcases Finset.mem_insert.mp hx1 with hxv | hx2
                  · rw [hxv] at hs_Compl
                    right; right
                    symm
                    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hs_card, Finset.card_pair huw])
                    intro y hy
                    rcases Finset.mem_insert.mp hy with hy1 | hy2
                    · rw [hy1]; exact hs_Compl u (by simp) huv
                    · rw [Finset.mem_singleton.mp hy2]
                      exact hs_Compl w (by simp) (Ne.symm hvw)
                  · rw [Finset.mem_singleton.mp hx2] at hs_Compl
                    left
                    symm
                    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hs_card, Finset.card_pair huv])
                    intro y hy
                    rcases Finset.mem_insert.mp hy with hy1 | hy2
                    · rw [hy1]; exact hs_Compl u (by simp) huw
                    · rw [Finset.mem_singleton.mp hy2]
                      exact hs_Compl v (by simp) hvw
              have hPairNe12 : ({u, v} : Finset (Fin N)) ≠ {v, w} := by
                intro hEq
                have hu_in : u ∈ ({v, w} : Finset (Fin N)) := hEq ▸ Finset.mem_insert_self u {v}
                rcases Finset.mem_insert.mp hu_in with rfl | h2
                · exact huv rfl
                · exact huw (Finset.mem_singleton.mp h2)
              have hPairNe13 : ({u, v} : Finset (Fin N)) ≠ {u, w} := by
                intro hEq
                have hv_in : v ∈ ({u, w} : Finset (Fin N)) :=
                  hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
                rcases Finset.mem_insert.mp hv_in with rfl | h2
                · exact huv rfl
                · exact hvw (Finset.mem_singleton.mp h2)
              have hPairNe23 : ({v, w} : Finset (Fin N)) ≠ {u, w} := by
                intro hEq
                have hv_in : v ∈ ({u, w} : Finset (Fin N)) := hEq ▸ Finset.mem_insert_self v {w}
                rcases Finset.mem_insert.mp hv_in with rfl | h2
                · exact huv rfl
                · exact hvw (Finset.mem_singleton.mp h2)
              have hf_F : f ∈ F_Sig := List.mem_toFinset.mpr hf
              have hd₂_f : d₂ (Pi.single ⟨f, hf_F⟩ (1 : ZMod 2)) =
                  Pi.single ⟨{u, v}, huv_E⟩ 1 + Pi.single ⟨{v, w}, hvw_E⟩ 1 +
                  Pi.single ⟨{u, w}, huw_E⟩ 1 := by
                ext e
                have hLHS : d₂ (Pi.single ⟨f, hf_F⟩ (1 : ZMod 2)) e =
                    if e.1 ⊆ f then 1 else 0 := by
                  change (∑ g : ↥F_Sig,
                    if e.1 ⊆ g.1 then (Pi.single ⟨f, hf_F⟩ (1 : ZMod 2) : ↥F_Sig → ZMod 2) g else 0) =
                    if e.1 ⊆ f then 1 else 0
                  have hTerm : ∀ g : ↥F_Sig,
                      (if e.1 ⊆ g.1 then (Pi.single ⟨f, hf_F⟩ (1 : ZMod 2) : ↥F_Sig → ZMod 2) g else 0) =
                      if g = ⟨f, hf_F⟩ then (if e.1 ⊆ f then 1 else 0) else 0 := by
                    intro g
                    by_cases hg : g = ⟨f, hf_F⟩
                    · subst hg; simp
                    · simp [hg]
                  simp_rw [hTerm]
                  simp
                rw [hLHS]
                simp only [Pi.add_apply, Pi.single_apply, Subtype.ext_iff]
                have he_card : e.1.card = 2 := ((hSurfEdges_mem tris_Sig e.1).mp e.2).1
                by_cases he1 : e.1 = {u, v}
                · have hsub : {u, v} ⊆ f := by
                    rw [← hf_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                    rcases hz with rfl | rfl <;> simp
                  simp [he1, hsub, hPairNe12, hPairNe13]
                · by_cases he2 : e.1 = {v, w}
                  · have hsub : {v, w} ⊆ f := by
                      rw [← hf_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                      rcases hz with rfl | rfl <;> simp
                    simp [he2, hsub, Ne.symm hPairNe12, hPairNe23]
                  · by_cases he3 : e.1 = {u, w}
                    · have hsub : {u, w} ⊆ f := by
                        rw [← hf_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                        rcases hz with rfl | rfl <;> simp
                      simp [he3, hsub, Ne.symm hPairNe13, Ne.symm hPairNe23]
                    · have hnsub : ¬ (e.1 ⊆ f) := by
                        intro hsub
                        rcases hSub2_tri e.1 he_card hsub with h | h | h
                        · exact he1 h
                        · exact he2 h
                        · exact he3 h
                      simp [he1, he2, he3, hnsub]
              have hZero := hlam_d₂ (Pi.single ⟨f, hf_F⟩ (1 : ZMod 2))
              rw [hd₂_f, map_add, map_add] at hZero
              simp only [ε, lamEdge, huv_E, hvw_E, huw_E, ↓reduceDIte]
              exact hZero
      obtain ⟨φ, hφ⟩ := hH1_Sig ε hε_diag hε_symm hε_cocycle
      have hlam_single : ∀ e : ↥E_Sig, lam (Pi.single e (1 : ZMod 2)) = ∑ x ∈ e.1, φ x := by
        intro e
        obtain ⟨he_card, f, hf_mem, he_sub⟩ := (hSurfEdges_mem tris_Sig e.1).mp e.2
        obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp he_card
        have hu_f : u ∈ f := he_sub (he_eq ▸ Finset.mem_insert_self u {v})
        have hv_f : v ∈ f := he_sub (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have h1 : lam (Pi.single e (1 : ZMod 2)) = ε u v := by
          have he_pair_mem : ({u, v} : Finset (Fin N)) ∈ E_Sig := he_eq ▸ e.2
          simp only [ε, lamEdge, he_pair_mem, ↓reduceDIte]
          congr 2
          exact Subtype.ext he_eq
        rw [h1, hφ f hf_mem u hu_f v hv_f, CharTwo.sub_eq_add, add_comm, he_eq, Finset.sum_pair huv]
      have hz_decomp : z = ∑ e : ↥E_Sig, z e • Pi.single e (1 : ZMod 2) := by
        ext e'
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        have hTerm : ∀ e : ↥E_Sig, z e * (if e' = e then (1 : ZMod 2) else 0) =
            if e = e' then z e' else 0 := by
          intro e
          by_cases h : e = e'
          · subst h; simp
          · have h' : e' ≠ e := Ne.symm h
            simp [h, h']
        simp_rw [hTerm]
        simp
      have hlam_zero : lam z = 0 := by
        calc lam z
            = lam (∑ e : ↥E_Sig, z e • Pi.single e (1 : ZMod 2)) := by rw [← hz_decomp]
          _ = ∑ e : ↥E_Sig, z e * lam (Pi.single e (1 : ZMod 2)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [map_smul, smul_eq_mul]
          _ = ∑ e : ↥E_Sig, z e * (∑ x ∈ e.1, φ x) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [hlam_single e]
          _ = ∑ e : ↥E_Sig, ∑ v : ↥V_Sig, if v.1 ∈ e.1 then z e * φ v.1 else 0 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              obtain ⟨_, f, hf_mem, he_sub⟩ := (hSurfEdges_mem tris_Sig e.1).mp e.2
              have he_V : e.1 ⊆ V_Sig := fun x hx =>
                (hSurfVerts_mem tris_Sig x).mpr ⟨f, hf_mem, he_sub hx⟩
              have hCoe : (∑ v : ↥V_Sig, if v.1 ∈ e.1 then φ v.1 else 0) = ∑ x ∈ e.1, φ x := by
                rw [Finset.sum_coe_sort V_Sig (fun v => if v ∈ e.1 then φ v else 0),
                  ← Finset.sum_filter]
                have hFilt : V_Sig.filter (fun v => v ∈ e.1) = e.1 := by
                  ext x
                  simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun hx => ⟨he_V hx, hx⟩⟩
                rw [hFilt]
              rw [← hCoe, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              split_ifs <;> simp
          _ = ∑ v : ↥V_Sig, φ v.1 * (d₁ z v) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              change (∑ e : ↥E_Sig, if v.1 ∈ e.1 then z e * φ v.1 else 0) =
                φ v.1 * (∑ e : ↥E_Sig, if v.1 ∈ e.1 then z e else 0)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs
              · ring
              · simp
          _ = 0 := by
              rw [LinearMap.mem_ker.mp hz_ker]
              simp
      exact hlam_z hlam_zero
    have hKer₁_eq_Range₂ : LinearMap.ker d₁ = LinearMap.range d₂ :=
      le_antisymm hKerLeRange hRangeLeKer
    let delta₀ : Fin N → (↥V_Sig → ZMod 2) :=
      fun a => if ha : a ∈ V_Sig then Pi.single ⟨a, ha⟩ (1 : ZMod 2) else 0
    have hAddSelfC₀ : ∀ y : ↥V_Sig → ZMod 2, y + y = 0 := by
      intro y; ext w; exact CharTwo.add_self_eq_zero (y w)
    let supp₁ : List (Finset (Fin N)) → Submodule (ZMod 2) (↥E_Sig → ZMod 2) := fun S => {
      carrier := {α | ∀ e : ↥E_Sig, e.1 ∉ surf2Edges N S → α e = 0}
      add_mem' := fun {α β} hα hβ e he => by simp [hα e he, hβ e he]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r {α} hα e he => by simp [hα e he]
    }
    have hPathChain : ∀ (S : List (Finset (Fin N))),
        (∀ f ∈ S, f ∈ tris_Sig) →
        IsSimpleGraphConn (surf2Verts N S) S →
        ∀ u ∈ surf2Verts N S, ∀ v ∈ surf2Verts N S,
          delta₀ u + delta₀ v ∈ Submodule.map d₁ (supp₁ S) := by
      intro S hS_sub hS_conn
      have hStepS : ∀ a c : Fin N, (∃ f ∈ S, a ∈ f ∧ c ∈ f) →
          delta₀ a + delta₀ c ∈ Submodule.map d₁ (supp₁ S) := by
        rintro a c ⟨f, hf_S, ha_f, hc_f⟩
        by_cases hac : a = c
        · rw [hac, hAddSelfC₀]
          exact Submodule.zero_mem _
        · have hf_Sig : f ∈ tris_Sig := hS_sub f hf_S
          have ha_V : a ∈ V_Sig := (hSurfVerts_mem tris_Sig a).mpr ⟨f, hf_Sig, ha_f⟩
          have hc_V : c ∈ V_Sig := (hSurfVerts_mem tris_Sig c).mpr ⟨f, hf_Sig, hc_f⟩
          let e : Finset (Fin N) := {a, c}
          have he_sub : e ⊆ f := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ha_f
            · rw [Finset.mem_singleton.mp hx']; exact hc_f
          have he_S : e ∈ surf2Edges N S :=
            (hSurfEdges_mem S e).mpr ⟨Finset.card_pair hac, f, hf_S, he_sub⟩
          have he_Sig : e ∈ E_Sig :=
            (hSurfEdges_mem tris_Sig e).mpr ⟨Finset.card_pair hac, f, hf_Sig, he_sub⟩
          let α_e : ↥E_Sig → ZMod 2 := Pi.single ⟨e, he_Sig⟩ (1 : ZMod 2)
          have hα_supp : α_e ∈ supp₁ S := by
            intro e' he'_not
            by_cases hEq : e' = ⟨e, he_Sig⟩
            · subst hEq; exact False.elim (he'_not he_S)
            · simp [α_e, hEq]
          refine ⟨α_e, hα_supp, ?_⟩
          ext w
          change (∑ e' : ↥E_Sig, if w.1 ∈ e'.1 then α_e e' else 0) = delta₀ a w + delta₀ c w
          have hLHS : (∑ e' : ↥E_Sig, if w.1 ∈ e'.1 then α_e e' else 0) =
              if w.1 ∈ e then (1 : ZMod 2) else 0 := by
            have hSummand : ∀ e' : ↥E_Sig,
                (if w.1 ∈ e'.1 then α_e e' else 0) =
                if e' = ⟨e, he_Sig⟩ then (if w.1 ∈ e then (1 : ZMod 2) else 0) else 0 := by
              intro e'
              by_cases hEq : e' = ⟨e, he_Sig⟩
              · subst hEq; simp [α_e]
              · simp [α_e, hEq]
            simp_rw [hSummand]
            simp
          rw [hLHS]
          simp only [delta₀, ha_V, hc_V, ↓reduceDIte, Pi.single_apply, Subtype.ext_iff, e,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hwa : w.1 = a
          · simp [hwa, hac]
          · by_cases hwc : w.1 = c
            · simp [hwc, Ne.symm hac]
            · simp [hwa, hwc]
      have hWalkS : ∀ a b : Fin N,
          Relation.ReflTransGen (fun x y => ∃ f ∈ S, x ∈ f ∧ y ∈ f) a b →
          delta₀ a + delta₀ b ∈ Submodule.map d₁ (supp₁ S) := by
        intro a b hRel
        refine Relation.ReflTransGen.head_induction_on hRel ?_ fun {a' c'} hStep _ ih => ?_
        · rw [hAddSelfC₀]; exact Submodule.zero_mem _
        · have hSumMem := Submodule.add_mem _ (hStepS a' c' hStep) ih
          have hCancel : (delta₀ a' + delta₀ c') + (delta₀ c' + delta₀ b) = delta₀ a' + delta₀ b := by
            ext w
            simp only [Pi.add_apply]
            calc (delta₀ a' w + delta₀ c' w) + (delta₀ c' w + delta₀ b w)
                = delta₀ a' w + (delta₀ c' w + delta₀ c' w) + delta₀ b w := by ring
              _ = delta₀ a' w + 0 + delta₀ b w := by rw [CharTwo.add_self_eq_zero]
              _ = delta₀ a' w + delta₀ b w := by ring
          rwa [hCancel] at hSumMem
      intro u hu v hv
      exact hWalkS u v (hS_conn.2 u hu v hv)
    have hChi_Sig : ((V_Sig.card : ℤ) - (E_Sig.card : ℤ) + (tris_Sig.length : ℤ) = 2) := by
      let aug₀ : Module.Dual (ZMod 2) (↥V_Sig → ZMod 2) := {
        toFun := fun x => ∑ v : ↥V_Sig, x v
        map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun r x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      }
      obtain ⟨v₀_val, hv₀_mem⟩ := hConn_Sig.1
      let v₀ : ↥V_Sig := ⟨v₀_val, hv₀_mem⟩
      have hAug₀_ne : aug₀ ≠ 0 := by
        intro hZero
        have h1 : aug₀ (Pi.single v₀ (1 : ZMod 2)) = 0 := by rw [hZero]; rfl
        have h2 : aug₀ (Pi.single v₀ (1 : ZMod 2)) = 1 := by
          change (∑ v : ↥V_Sig, (Pi.single v₀ (1 : ZMod 2) : ↥V_Sig → ZMod 2) v) = 1
          simp [Pi.single_apply]
        rw [h2] at h1
        exact one_ne_zero h1
      have hRange₁_le_Ker₀ : LinearMap.range d₁ ≤ LinearMap.ker aug₀ := by
        rintro _ ⟨z, rfl⟩
        rw [LinearMap.mem_ker]
        change (∑ v : ↥V_Sig, ∑ e : ↥E_Sig, if v.1 ∈ e.1 then z e else 0) = 0
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun e _ => ?_
        obtain ⟨he_card, f, hf_mem, he_sub⟩ := (hSurfEdges_mem tris_Sig e.1).mp e.2
        have he_V : e.1 ⊆ V_Sig := fun v hv =>
          (hSurfVerts_mem tris_Sig v).mpr ⟨f, hf_mem, he_sub hv⟩
        have hCoe : (∑ v : ↥V_Sig, if v.1 ∈ e.1 then z e else 0) =
            ∑ v ∈ V_Sig.filter (fun v => v ∈ e.1), z e := by
          rw [Finset.sum_filter]
          exact Finset.sum_coe_sort V_Sig (fun v => if v ∈ e.1 then z e else 0)
        have hFiltEq : V_Sig.filter (fun v => v ∈ e.1) = e.1 := by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hv => ⟨he_V hv, hv⟩⟩
        rw [hCoe, hFiltEq, Finset.sum_const, nsmul_eq_mul, he_card, hTwoZero, zero_mul]
      have hKer₀_le_Range₁ : LinearMap.ker aug₀ ≤ LinearMap.range d₁ := by
        intro x hx
        have hx_sum : ∑ u : ↥V_Sig, x u = 0 := LinearMap.mem_ker.mp hx
        let basis₀ : ↥V_Sig → (↥V_Sig → ZMod 2) := fun u => Pi.single u (1 : ZMod 2)
        have hPairMem : ∀ u : ↥V_Sig, basis₀ u + basis₀ v₀ ∈ LinearMap.range d₁ := by
          intro u
          obtain ⟨α, _, hα⟩ :=
            hPathChain tris_Sig (fun _ h => h) hConn_Sig u.1 u.2 v₀.1 v₀.2
          have hu_eq : delta₀ u.1 = basis₀ u := by simp [delta₀, basis₀, u.2]
          have hv₀_eq : delta₀ v₀.1 = basis₀ v₀ := by simp [delta₀, basis₀, v₀.2]
          exact ⟨α, by rwa [hu_eq, hv₀_eq] at hα⟩
        have hDecomp : x = ∑ u : ↥V_Sig, x u • (basis₀ u + basis₀ v₀) := by
          ext w
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul, hx_sum, zero_mul, add_zero]
          have hTerm : ∀ u : ↥V_Sig, x u * basis₀ u w = if w = u then x u else 0 := by
            intro u; simp only [basis₀, Pi.single_apply]; split_ifs <;> simp
          simp_rw [hTerm]; simp
        rw [hDecomp]
        exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ (x u) (hPairMem u)
      have hRange₁_eq : LinearMap.range d₁ = LinearMap.ker aug₀ :=
        le_antisymm hRange₁_le_Ker₀ hKer₀_le_Range₁
      have hRank₁ : Module.finrank (ZMod 2) (LinearMap.range d₁) + 1 = V_Sig.card := by
        rw [hRange₁_eq, Module.Dual.finrank_ker_add_one_of_ne_zero hAug₀_ne, hDim₀]
      let one₂ : ↥F_Sig → ZMod 2 := fun _ => 1
      obtain ⟨f₀_val, hf₀_mem⟩ := List.exists_mem_of_ne_nil tris_Sig hNe_Sig
      have hf₀_F : f₀_val ∈ F_Sig := List.mem_toFinset.mpr hf₀_mem
      have hone₂_ne : one₂ ≠ 0 := by
        intro h0
        have h1 : one₂ ⟨f₀_val, hf₀_F⟩ = 0 := congr_fun h0 ⟨f₀_val, hf₀_F⟩
        exact one_ne_zero h1
      have hKer₂_eq : LinearMap.ker d₂ = Submodule.span (ZMod 2) {one₂} := by
        apply le_antisymm
        · intro c hc
          rw [LinearMap.mem_ker] at hc
          let cExt : Finset (Fin N) → ZMod 2 := fun f => if hf : f ∈ F_Sig then c ⟨f, hf⟩ else 0
          have hSumZero : ∀ e ∈ E_Sig, ∑ f ∈ F_Sig.filter (fun f => e ⊆ f), cExt f = 0 := by
            intro e he
            have hEval : d₂ c ⟨e, he⟩ = 0 := congr_fun hc ⟨e, he⟩
            rw [Finset.sum_filter, ← Finset.sum_coe_sort F_Sig (fun f => if e ⊆ f then cExt f else 0)]
            calc (∑ f : ↥F_Sig, if e ⊆ f.1 then cExt f.1 else 0)
                = ∑ f : ↥F_Sig, if e ⊆ f.1 then c f else 0 := by
                  refine Finset.sum_congr rfl fun f _ => ?_
                  simp [cExt, f.2]
              _ = d₂ c ⟨e, he⟩ := rfl
              _ = 0 := hEval
          have hDualStep : ∀ a b : Finset (Fin N),
              (a ∈ tris_Sig ∧ b ∈ tris_Sig ∧ (a ∩ b).card = 2) → cExt a = cExt b := by
            rintro a b ⟨ha, hb, hab_card⟩
            by_cases hab : a = b
            · rw [hab]
            · let e := a ∩ b
              have he_a : e ⊆ a := Finset.inter_subset_left
              have he_b : e ⊆ b := Finset.inter_subset_right
              have he : e ∈ E_Sig := (hSurfEdges_mem tris_Sig e).mpr ⟨hab_card, a, ha, he_a⟩
              have hSubPair : ({a, b} : Finset (Finset (Fin N))) ⊆ F_Sig.filter (fun f => e ⊆ f) := by
                intro f hf
                rw [Finset.mem_filter]
                rcases Finset.mem_insert.mp hf with rfl | hf'
                · exact ⟨List.mem_toFinset.mpr ha, he_a⟩
                · rw [Finset.mem_singleton.mp hf']; exact ⟨List.mem_toFinset.mpr hb, he_b⟩
              have hFiltEq : F_Sig.filter (fun f => e ⊆ f) = (subFilt tris_Sig e).toFinset := by
                ext f; simp only [F_Sig, Finset.mem_filter, List.mem_toFinset, hSubFilt_mem]
              have hCardLe2 : (F_Sig.filter (fun f => e ⊆ f)).card ≤ 2 := by
                rw [hFiltEq]
                exact le_trans (List.toFinset_card_le _) (le_of_eq (hEdge2_Sig e he))
              have hSetEq : ({a, b} : Finset (Finset (Fin N))) = F_Sig.filter (fun f => e ⊆ f) :=
                Finset.eq_of_subset_of_card_le hSubPair (by rw [Finset.card_pair hab]; omega)
              have hPairSum : ∑ f ∈ ({a, b} : Finset (Finset (Fin N))), cExt f = 0 := by
                rw [hSetEq]; exact hSumZero e he
              rw [Finset.sum_pair hab] at hPairSum
              exact CharTwo.add_eq_zero.mp hPairSum
          have hDualPath : ∀ a b : Finset (Fin N),
              Relation.ReflTransGen
                (fun x y => x ∈ tris_Sig ∧ y ∈ tris_Sig ∧ (x ∩ y).card = 2) a b →
              cExt a = cExt b := by
            intro a b hRel
            exact Relation.ReflTransGen.head_induction_on hRel rfl
              (fun hStep _ ih => (hDualStep _ _ hStep).trans ih)
          have hc_eq : c = (c ⟨f₀_val, hf₀_F⟩) • one₂ := by
            ext f
            simp only [one₂, Pi.smul_apply, smul_eq_mul, mul_one]
            have h1 : c f = cExt f.1 := by simp [cExt, f.2]
            have h2 : c ⟨f₀_val, hf₀_F⟩ = cExt f₀_val := by simp [cExt, hf₀_F]
            rw [h1, h2]
            exact hDualPath f.1 f₀_val (hDualConn_Sig f.1 (List.mem_toFinset.mp f.2) f₀_val hf₀_mem)
          rw [hc_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton one₂))
        · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
          ext e
          change (∑ f : ↥F_Sig, if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) = 0
          rw [Finset.sum_coe_sort F_Sig (fun f => if e.1 ⊆ f then (1 : ZMod 2) else 0),
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hFiltEq : F_Sig.filter (fun f => e.1 ⊆ f) = (subFilt tris_Sig e.1).toFinset := by
            ext f; simp only [F_Sig, Finset.mem_filter, List.mem_toFinset, hSubFilt_mem]
          have hSubNod : (subFilt tris_Sig e.1).Nodup := hNodup_Sig.filter _
          rw [hFiltEq, List.toFinset_card_of_nodup hSubNod, hEdge2_Sig e.1 e.2, hTwoZero, zero_mul]
      have hKer₂_dim : Module.finrank (ZMod 2) (LinearMap.ker d₂) = 1 := by
        rw [hKer₂_eq, finrank_span_singleton hone₂_ne]
      have hRN₂ : Module.finrank (ZMod 2) (LinearMap.range d₂) +
          Module.finrank (ZMod 2) (LinearMap.ker d₂) = tris_Sig.length := by
        rw [LinearMap.finrank_range_add_finrank_ker d₂, hDim₂]
      have hRN₁ : Module.finrank (ZMod 2) (LinearMap.range d₁) +
          Module.finrank (ZMod 2) (LinearMap.ker d₁) = E_Sig.card := by
        rw [LinearMap.finrank_range_add_finrank_ker d₁, hDim₁]
      have hKerEq : Module.finrank (ZMod 2) (LinearMap.ker d₁) =
          Module.finrank (ZMod 2) (LinearMap.range d₂) := by
        rw [hKer₁_eq_Range₂]
      omega
    refine ⟨hChi_Sig, ?_⟩
    intro D tris_A hD_ne hD_nodup hD_sub hD_conn hD_dual hD_bdryNe hD_bdryV hA_sub hA_conn
    have hIntEdge_allD : ∀ e ∈ surf2Edges N D, e ∉ surf2BdryEdges N D →
        (∀ f ∈ tris_Sig, e ⊆ f → f ∈ D) ∧ e ∉ surf2Edges N tris_A := by
      intro e he_D he_nBdry
      obtain ⟨he_card, f_d, hf_d, he_fd⟩ := (hSurfEdges_mem D e).mp he_D
      have he_Sig : e ∈ E_Sig :=
        (hSurfEdges_mem tris_Sig e).mpr ⟨he_card, f_d, hD_sub f_d hf_d, he_fd⟩
      have hLen_ge1 : 1 ≤ (subFilt D e).length :=
        List.length_pos_of_mem ((hSubFilt_mem D e f_d).mpr ⟨hf_d, he_fd⟩)
      have hLen_ne1 : (subFilt D e).length ≠ 1 := fun h1 =>
        he_nBdry ((hBdryEdges_mem D e).mpr ⟨he_D, h1⟩)
      have hSub_filt : (subFilt D e).toFinset ⊆ (subFilt tris_Sig e).toFinset := by
        intro f hf
        rw [List.mem_toFinset, hSubFilt_mem] at hf ⊢
        exact ⟨hD_sub f hf.1, hf.2⟩
      have hCard_D_filt : (subFilt D e).toFinset.card = (subFilt D e).length :=
        List.toFinset_card_of_nodup (hD_nodup.filter _)
      have hCard_Sig_filt : (subFilt tris_Sig e).toFinset.card = 2 := by
        rw [List.toFinset_card_of_nodup (hNodup_Sig.filter _), hEdge2_Sig e he_Sig]
      have hLen_le2 : (subFilt D e).length ≤ 2 := by
        rw [← hCard_D_filt, ← hCard_Sig_filt]
        exact Finset.card_le_card hSub_filt
      have hLen_eq2 : (subFilt D e).length = 2 := by omega
      have hSetEq : (subFilt D e).toFinset = (subFilt tris_Sig e).toFinset :=
        Finset.eq_of_subset_of_card_le hSub_filt (by omega)
      have hAllInD : ∀ f ∈ tris_Sig, e ⊆ f → f ∈ D := by
        intro f hf_Sig he_f
        have hf_in : f ∈ (subFilt tris_Sig e).toFinset :=
          List.mem_toFinset.mpr ((hSubFilt_mem tris_Sig e f).mpr ⟨hf_Sig, he_f⟩)
        rw [← hSetEq, List.mem_toFinset, hSubFilt_mem] at hf_in
        exact hf_in.1
      refine ⟨hAllInD, ?_⟩
      intro he_A
      obtain ⟨_, f_a, hf_a, he_fa⟩ := (hSurfEdges_mem tris_A e).mp he_A
      obtain ⟨hf_a_Sig, hf_a_nD⟩ := hA_sub f_a hf_a
      exact hf_a_nD (hAllInD f_a hf_a_Sig he_fa)
    have hBdryConn_D : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N D, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N D, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N D, a ∈ e ∧ b ∈ e) u v := by
      intro u₀ hu₀_B v₀ hv₀_B
      by_contra hNotConn
      let R_B : Fin N → Fin N → Prop := fun a b => ∃ e ∈ surf2BdryEdges N D, a ∈ e ∧ b ∈ e
      have hSymmB : ∀ a b, R_B a b → R_B b a := by
        rintro a b ⟨e, he, ha, hb⟩; exact ⟨e, he, hb, ha⟩
      have hBdrySubVertsD : ∀ x : Fin N, (∃ e ∈ surf2BdryEdges N D, x ∈ e) → x ∈ surf2Verts N D := by
        rintro x ⟨e, he_B, hx_e⟩
        have he_D : e ∈ surf2Edges N D := ((hBdryEdges_mem D e).mp he_B).1
        obtain ⟨_, f, hf_D, he_f⟩ := (hSurfEdges_mem D e).mp he_D
        exact (hSurfVerts_mem D x).mpr ⟨f, hf_D, he_f hx_e⟩
      have hu₀_VD : u₀ ∈ surf2Verts N D := hBdrySubVertsD u₀ hu₀_B
      have hv₀_VD : v₀ ∈ surf2Verts N D := hBdrySubVertsD v₀ hv₀_B
      have hu₀_VA : u₀ ∈ surf2Verts N tris_A := (hD_bdryV u₀ hu₀_B).1
      have hv₀_VA : v₀ ∈ surf2Verts N tris_A := (hD_bdryV v₀ hv₀_B).1
      have hu₀_VSig : u₀ ∈ V_Sig := by
        obtain ⟨f, hf, hu⟩ := (hSurfVerts_mem D u₀).mp hu₀_VD
        exact (hSurfVerts_mem tris_Sig u₀).mpr ⟨f, hD_sub f hf, hu⟩
      have hv₀_VSig : v₀ ∈ V_Sig := by
        obtain ⟨f, hf, hv⟩ := (hSurfVerts_mem D v₀).mp hv₀_VD
        exact (hSurfVerts_mem tris_Sig v₀).mpr ⟨f, hD_sub f hf, hv⟩
      obtain ⟨α_D, hα_D_supp, hα_D_bdry⟩ := hPathChain D hD_sub hD_conn u₀ hu₀_VD v₀ hv₀_VD
      obtain ⟨α_A, hα_A_supp, hα_A_bdry⟩ :=
        hPathChain tris_A (fun f hf => (hA_sub f hf).1) hA_conn u₀ hu₀_VA v₀ hv₀_VA
      have hCycle : α_D + α_A ∈ LinearMap.ker d₁ := by
        rw [LinearMap.mem_ker, map_add, hα_D_bdry, hα_A_bdry, hAddSelfC₀]
      rw [hKer₁_eq_Range₂] at hCycle
      obtain ⟨c, hc_eq⟩ := hCycle
      let c_D : ↥F_Sig → ZMod 2 := fun f => if f.1 ∈ D then c f else 0
      let w : ↥E_Sig → ZMod 2 := α_D + d₂ c_D
      have hw_supp_bdry : ∀ e : ↥E_Sig, e.1 ∉ surf2BdryEdges N D → w e = 0 := by
        intro e he_nBdry
        by_cases he_D : e.1 ∈ surf2Edges N D
        · obtain ⟨hAllInD, he_nA⟩ := hIntEdge_allD e.1 he_D he_nBdry
          have hd₂_eq : d₂ c_D e = d₂ c e := by
            change (∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c_D f else 0) =
              ∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c f else 0
            refine Finset.sum_congr rfl fun f _ => ?_
            by_cases hsub : e.1 ⊆ f.1
            · have hf_D : f.1 ∈ D := hAllInD f.1 (List.mem_toFinset.mp f.2) hsub
              simp [c_D, hsub, hf_D]
            · simp [hsub]
          have hα_A_zero : α_A e = 0 := hα_A_supp e he_nA
          have hc_eval : d₂ c e = α_D e + α_A e := congr_fun hc_eq e
          change α_D e + d₂ c_D e = 0
          rw [hd₂_eq, hc_eval, hα_A_zero, add_zero, CharTwo.add_self_eq_zero]
        · have hα_D_zero : α_D e = 0 := hα_D_supp e he_D
          have hd₂_zero : d₂ c_D e = 0 := by
            change (∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c_D f else 0) = 0
            refine Finset.sum_eq_zero fun f _ => ?_
            by_cases hsub : e.1 ⊆ f.1
            · have hf_nD : f.1 ∉ D := fun hf_D =>
                he_D ((hSurfEdges_mem D e.1).mpr
                  ⟨((hSurfEdges_mem tris_Sig e.1).mp e.2).1, f.1, hf_D, hsub⟩)
              simp [c_D, hsub, hf_nD]
            · simp [hsub]
          change α_D e + d₂ c_D e = 0
          rw [hα_D_zero, hd₂_zero, add_zero]
      have hd₁_w : d₁ w = delta₀ u₀ + delta₀ v₀ := by
        have hd₁_cD : d₁ (d₂ c_D) = 0 := LinearMap.mem_ker.mp (hRangeLeKer ⟨c_D, rfl⟩)
        dsimp only [w]
        rw [map_add, hα_D_bdry, hd₁_cD, add_zero]
      let C₁_sub : Finset ↥V_Sig :=
        Finset.univ.filter (fun x : ↥V_Sig => decide (Relation.ReflTransGen R_B u₀ x.1))
      have hu₀_in_C₁ : (⟨u₀, hu₀_VSig⟩ : ↥V_Sig) ∈ C₁_sub := by
        simp only [C₁_sub, Finset.mem_filter, Finset.mem_univ, true_and]
        exact decide_eq_true Relation.ReflTransGen.refl
      have hv₀_not_C₁ : (⟨v₀, hv₀_VSig⟩ : ↥V_Sig) ∉ C₁_sub := by
        intro hmem
        exact hNotConn (of_decide_eq_true (Finset.mem_filter.mp hmem).2)
      have hSum_one : ∑ x ∈ C₁_sub, d₁ w x = 1 := by
        rw [hd₁_w]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        have h1 : ∑ x ∈ C₁_sub, delta₀ u₀ x = 1 := by
          have hTerm : ∀ x ∈ C₁_sub, delta₀ u₀ x =
              if x = ⟨u₀, hu₀_VSig⟩ then (1 : ZMod 2) else 0 := by
            intro x _
            by_cases hxu : x = ⟨u₀, hu₀_VSig⟩
            · subst hxu; simp [delta₀, hu₀_VSig]
            · simp [delta₀, hu₀_VSig, hxu]
          rw [Finset.sum_congr rfl hTerm, Finset.sum_ite_eq' C₁_sub ⟨u₀, hu₀_VSig⟩]
          simp [hu₀_in_C₁]
        have h2 : ∑ x ∈ C₁_sub, delta₀ v₀ x = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxv : x ≠ ⟨v₀, hv₀_VSig⟩ := fun hEq => hv₀_not_C₁ (hEq ▸ hx)
          simp [delta₀, hv₀_VSig, hxv]
        rw [h1, h2, add_zero]
      have hSum_zero : ∑ x ∈ C₁_sub, d₁ w x = 0 := by
        change (∑ x ∈ C₁_sub, ∑ e : ↥E_Sig, if x.1 ∈ e.1 then w e else 0) = 0
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases he_B : e.1 ∈ surf2BdryEdges N D
        · have he_D : e.1 ∈ surf2Edges N D := ((hBdryEdges_mem D e.1).mp he_B).1
          obtain ⟨he_card, f_d, hf_d, he_fd⟩ := (hSurfEdges_mem D e.1).mp he_D
          obtain ⟨a, b, hab, he_ab⟩ := Finset.card_eq_two.mp he_card
          have ha_VSig : a ∈ V_Sig := (hSurfVerts_mem tris_Sig a).mpr
            ⟨f_d, hD_sub f_d hf_d, he_fd (he_ab ▸ Finset.mem_insert_self a {b})⟩
          have hb_VSig : b ∈ V_Sig := (hSurfVerts_mem tris_Sig b).mpr
            ⟨f_d, hD_sub f_d hf_d,
              he_fd (he_ab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
          have hab_RB : R_B a b :=
            ⟨e.1, he_B, he_ab ▸ Finset.mem_insert_self a {b},
              he_ab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          by_cases ha_C₁ : (⟨a, ha_VSig⟩ : ↥V_Sig) ∈ C₁_sub
          · have hb_C₁ : (⟨b, hb_VSig⟩ : ↥V_Sig) ∈ C₁_sub := by
              have ha_rt : Relation.ReflTransGen R_B u₀ a :=
                of_decide_eq_true (Finset.mem_filter.mp ha_C₁).2
              simp only [C₁_sub, Finset.mem_filter, Finset.mem_univ, true_and]
              exact decide_eq_true (Relation.ReflTransGen.tail ha_rt hab_RB)
            have hFiltPair : C₁_sub.filter (fun x : ↥V_Sig => x.1 ∈ e.1) =
                {⟨a, ha_VSig⟩, ⟨b, hb_VSig⟩} := by
              ext x
              simp only [Finset.mem_filter, he_ab, Finset.mem_insert, Finset.mem_singleton,
                Subtype.ext_iff]
              exact ⟨fun h => h.2, fun h => by
                rcases h with hxa | hxb
                · have hx_eq : x = ⟨a, ha_VSig⟩ := Subtype.ext hxa
                  exact ⟨hx_eq ▸ ha_C₁, Or.inl hxa⟩
                · have hx_eq : x = ⟨b, hb_VSig⟩ := Subtype.ext hxb
                  exact ⟨hx_eq ▸ hb_C₁, Or.inr hxb⟩⟩
            have hab_sub_ne : (⟨a, ha_VSig⟩ : ↥V_Sig) ≠ ⟨b, hb_VSig⟩ :=
              fun hEq => hab (congr_arg Subtype.val hEq)
            rw [hFiltPair, Finset.card_pair hab_sub_ne, hTwoZero, zero_mul]
          · have hb_nC₁ : (⟨b, hb_VSig⟩ : ↥V_Sig) ∉ C₁_sub := by
              intro hb_C₁
              have hb_rt : Relation.ReflTransGen R_B u₀ b :=
                of_decide_eq_true (Finset.mem_filter.mp hb_C₁).2
              have ha_in : (⟨a, ha_VSig⟩ : ↥V_Sig) ∈ C₁_sub := by
                simp only [C₁_sub, Finset.mem_filter, Finset.mem_univ, true_and]
                exact decide_eq_true (Relation.ReflTransGen.tail hb_rt (hSymmB a b hab_RB))
              exact ha_C₁ ha_in
            have hFiltEmpty : C₁_sub.filter (fun x : ↥V_Sig => x.1 ∈ e.1) = ∅ := by
              ext x
              simp only [Finset.mem_filter, he_ab, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              rintro ⟨hx_C₁, hxa | hxb⟩
              · have hx_eq : x = ⟨a, ha_VSig⟩ := Subtype.ext hxa
                exact ha_C₁ (hx_eq ▸ hx_C₁)
              · have hx_eq : x = ⟨b, hb_VSig⟩ := Subtype.ext hxb
                exact hb_nC₁ (hx_eq ▸ hx_C₁)
            rw [hFiltEmpty, Finset.card_empty, Nat.cast_zero, zero_mul]
        · have hw0 := hw_supp_bdry e he_B
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hw0, ite_self]
      rw [hSum_one] at hSum_zero
      exact one_ne_zero hSum_zero
    have hChi_D : ((surf2Verts N D).card : ℤ) - ((surf2Edges N D).card : ℤ) + (D.length : ℤ) = 1 := by
      let V_D : Finset (Fin N) := surf2Verts N D
      let E_D : Finset (Finset (Fin N)) := surf2Edges N D
      let F_D : Finset (Finset (Fin N)) := D.toFinset
      have hED_sub_ESig : ∀ e ∈ E_D, e ∈ E_Sig := by
        intro e he
        obtain ⟨hc, f, hf, hsub⟩ := (hSurfEdges_mem D e).mp he
        exact (hSurfEdges_mem tris_Sig e).mpr ⟨hc, f, hD_sub f hf, hsub⟩
      have hVD_sub_VSig : ∀ v ∈ V_D, v ∈ V_Sig := by
        intro v hv
        obtain ⟨f, hf, hv_f⟩ := (hSurfVerts_mem D v).mp hv
        exact (hSurfVerts_mem tris_Sig v).mpr ⟨f, hD_sub f hf, hv_f⟩
      have hFD_sub_FSig : ∀ f ∈ F_D, f ∈ F_Sig := fun f hf =>
        List.mem_toFinset.mpr (hD_sub f (List.mem_toFinset.mp hf))
      have hDim₂_D : Module.finrank (ZMod 2) (↥F_D → ZMod 2) = D.length := by
        rw [Module.finrank_pi (ZMod 2), Fintype.card_coe, List.toFinset_card_of_nodup hD_nodup]
      have hDim₁_D : Module.finrank (ZMod 2) (↥E_D → ZMod 2) = E_D.card := by
        rw [Module.finrank_pi (ZMod 2), Fintype.card_coe]
      have hDim₀_D : Module.finrank (ZMod 2) (↥V_D → ZMod 2) = V_D.card := by
        rw [Module.finrank_pi (ZMod 2), Fintype.card_coe]
      let d₂_D : (↥F_D → ZMod 2) →ₗ[ZMod 2] (↥E_D → ZMod 2) := {
        toFun := fun c e => ∑ f : ↥F_D, if e.1 ⊆ f.1 then c f else 0
        map_add' := fun c₁ c₂ => by
          ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_; split_ifs <;> simp
        map_smul' := fun r c => by
          ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_; split_ifs <;> simp
      }
      let d₁_D : (↥E_D → ZMod 2) →ₗ[ZMod 2] (↥V_D → ZMod 2) := {
        toFun := fun z v => ∑ e : ↥E_D, if v.1 ∈ e.1 then z e else 0
        map_add' := fun z₁ z₂ => by
          ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp
        map_smul' := fun r z => by
          ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp
      }
      let aug₀_D : Module.Dual (ZMod 2) (↥V_D → ZMod 2) := {
        toFun := fun x => ∑ v : ↥V_D, x v
        map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun r x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      }
      obtain ⟨v₀_d, hv₀_d⟩ := hD_conn.1
      have hAugD_ne : aug₀_D ≠ 0 := by
        intro h0
        have h1 : aug₀_D (Pi.single ⟨v₀_d, hv₀_d⟩ (1 : ZMod 2)) = 0 := by rw [h0]; rfl
        have h2 : aug₀_D (Pi.single ⟨v₀_d, hv₀_d⟩ (1 : ZMod 2)) = 1 := by
          change (∑ v : ↥V_D, (Pi.single ⟨v₀_d, hv₀_d⟩ (1 : ZMod 2) : ↥V_D → ZMod 2) v) = 1
          simp [Pi.single_apply]
        rw [h2] at h1
        exact one_ne_zero h1
      have hRange₁D_le : LinearMap.range d₁_D ≤ LinearMap.ker aug₀_D := by
        rintro _ ⟨z, rfl⟩
        rw [LinearMap.mem_ker]
        change (∑ v : ↥V_D, ∑ e : ↥E_D, if v.1 ∈ e.1 then z e else 0) = 0
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun e _ => ?_
        obtain ⟨he_card, f, hf_mem, he_sub⟩ := (hSurfEdges_mem D e.1).mp e.2
        have he_VD : e.1 ⊆ V_D := fun v hv => (hSurfVerts_mem D v).mpr ⟨f, hf_mem, he_sub hv⟩
        rw [Finset.sum_coe_sort V_D (fun v => if v ∈ e.1 then z e else 0), ← Finset.sum_filter]
        have hFilt : V_D.filter (fun v => v ∈ e.1) = e.1 := by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hv => ⟨he_VD hv, hv⟩⟩
        rw [hFilt, Finset.sum_const, nsmul_eq_mul, he_card, hTwoZero, zero_mul]
      have hKer₀D_le_Range₁D : LinearMap.ker aug₀_D ≤ LinearMap.range d₁_D := by
        intro x hx
        have hx_sum : ∑ u : ↥V_D, x u = 0 := LinearMap.mem_ker.mp hx
        let basis₀_D : ↥V_D → (↥V_D → ZMod 2) := fun u => Pi.single u (1 : ZMod 2)
        let v₀_sub : ↥V_D := ⟨v₀_d, hv₀_d⟩
        have hPairMem_D : ∀ u : ↥V_D, basis₀_D u + basis₀_D v₀_sub ∈ LinearMap.range d₁_D := by
          intro u
          obtain ⟨α, hα_supp, hα_bdry⟩ := hPathChain D hD_sub hD_conn u.1 u.2 v₀_d hv₀_d
          let α_res : ↥E_D → ZMod 2 := fun e => α ⟨e.1, hED_sub_ESig e.1 e.2⟩
          refine ⟨α_res, ?_⟩
          ext w
          have hw_VSig : w.1 ∈ V_Sig := hVD_sub_VSig w.1 w.2
          have hu_VSig : u.1 ∈ V_Sig := hVD_sub_VSig u.1 u.2
          have hv₀_VSig : v₀_d ∈ V_Sig := hVD_sub_VSig v₀_d hv₀_d
          have hEqSum : d₁_D α_res w = d₁ α ⟨w.1, hw_VSig⟩ := by
            change (∑ e : ↥E_D, if w.1 ∈ e.1 then α ⟨e.1, hED_sub_ESig e.1 e.2⟩ else 0) =
              ∑ e : ↥E_Sig, if w.1 ∈ e.1 then α e else 0
            have hL : (∑ e : ↥E_D, if w.1 ∈ e.1 then α ⟨e.1, hED_sub_ESig e.1 e.2⟩ else 0) =
                ∑ e ∈ E_D, if w.1 ∈ e then (if he : e ∈ E_Sig then α ⟨e, he⟩ else 0) else 0 := by
              rw [← Finset.sum_coe_sort E_D (fun e =>
                if w.1 ∈ e then (if he : e ∈ E_Sig then α ⟨e, he⟩ else 0) else 0)]
              refine Finset.sum_congr rfl fun e _ => ?_
              simp [hED_sub_ESig e.1 e.2]
            have hR : (∑ e : ↥E_Sig, if w.1 ∈ e.1 then α e else 0) =
                ∑ e ∈ E_Sig, if w.1 ∈ e then (if he : e ∈ E_Sig then α ⟨e, he⟩ else 0) else 0 := by
              rw [← Finset.sum_coe_sort E_Sig (fun e =>
                if w.1 ∈ e then (if he : e ∈ E_Sig then α ⟨e, he⟩ else 0) else 0)]
              refine Finset.sum_congr rfl fun e _ => ?_
              simp [e.2]
            rw [hL, hR]
            refine Finset.sum_subset hED_sub_ESig ?_
            intro e he_Sig he_nED
            have hα0 : α ⟨e, he_Sig⟩ = 0 := hα_supp ⟨e, he_Sig⟩ he_nED
            simp [he_Sig, hα0]
          rw [hEqSum, hα_bdry]
          simp only [Pi.add_apply, delta₀, hu_VSig, hv₀_VSig, ↓reduceDIte, basis₀_D, v₀_sub,
            Pi.single_apply, Subtype.ext_iff]
        have hDecomp : x = ∑ u : ↥V_D, x u • (basis₀_D u + basis₀_D v₀_sub) := by
          ext w
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul, hx_sum, zero_mul, add_zero]
          have hTerm : ∀ u : ↥V_D, x u * basis₀_D u w = if w = u then x u else 0 := by
            intro u; simp only [basis₀_D, Pi.single_apply]; split_ifs <;> simp
          simp_rw [hTerm]; simp
        rw [hDecomp]
        exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ (x u) (hPairMem_D u)
      have hRange₁D_eq : LinearMap.range d₁_D = LinearMap.ker aug₀_D :=
        le_antisymm hRange₁D_le hKer₀D_le_Range₁D
      have hRank₁_D : Module.finrank (ZMod 2) (LinearMap.range d₁_D) + 1 = V_D.card := by
        rw [hRange₁D_eq, Module.Dual.finrank_ker_add_one_of_ne_zero hAugD_ne, hDim₀_D]
      have hd₂_ext_helper : ∀ (c_d : ↥F_D → ZMod 2) (e : ↥E_Sig),
          d₂ (fun f => if hf : f.1 ∈ F_D then c_d ⟨f.1, hf⟩ else 0) e =
            if he : e.1 ∈ E_D then d₂_D c_d ⟨e.1, he⟩ else 0 := by
        intro c_d e
        by_cases he_D : e.1 ∈ E_D
        · simp only [he_D, ↓reduceDIte]
          change (∑ f : ↥F_Sig,
            if e.1 ⊆ f.1 then (if hf : f.1 ∈ F_D then c_d ⟨f.1, hf⟩ else 0) else 0) =
            d₂_D c_d ⟨e.1, he_D⟩
          rw [Finset.sum_coe_sort F_Sig
            (fun f => if e.1 ⊆ f then (if hf : f ∈ F_D then c_d ⟨f, hf⟩ else 0) else 0)]
          have hRHS : d₂_D c_d ⟨e.1, he_D⟩ =
              ∑ f ∈ F_D, if e.1 ⊆ f then (if hf : f ∈ F_D then c_d ⟨f, hf⟩ else 0) else 0 := by
            rw [← Finset.sum_coe_sort F_D
              (fun f => if e.1 ⊆ f then (if hf : f ∈ F_D then c_d ⟨f, hf⟩ else 0) else 0)]
            change (∑ f : ↥F_D, if e.1 ⊆ f.1 then c_d f else 0) = _
            refine Finset.sum_congr rfl fun f _ => ?_
            simp [f.2]
          rw [hRHS]
          symm
          refine Finset.sum_subset hFD_sub_FSig ?_
          intro f _ hf_nFD
          simp [hf_nFD]
        · simp only [he_D, ↓reduceDIte]
          change (∑ f : ↥F_Sig,
            if e.1 ⊆ f.1 then (if hf : f.1 ∈ F_D then c_d ⟨f.1, hf⟩ else 0) else 0) = 0
          refine Finset.sum_eq_zero fun f _ => ?_
          by_cases hsub : e.1 ⊆ f.1
          · have hf_nFD : f.1 ∉ F_D := fun hf_FD =>
              he_D ((hSurfEdges_mem D e.1).mpr
                ⟨((hSurfEdges_mem tris_Sig e.1).mp e.2).1, f.1,
                  List.mem_toFinset.mp hf_FD, hsub⟩)
            simp [hsub, hf_nFD]
          · simp [hsub]
      have hRange₂D_le_Ker₁D : LinearMap.range d₂_D ≤ LinearMap.ker d₁_D := by
        rintro _ ⟨c_d, rfl⟩
        rw [LinearMap.mem_ker]
        ext v
        let c_ext : ↥F_Sig → ZMod 2 := fun f => if hf : f.1 ∈ F_D then c_d ⟨f.1, hf⟩ else 0
        have hv_VSig : v.1 ∈ V_Sig := hVD_sub_VSig v.1 v.2
        have hZero : d₁ (d₂ c_ext) ⟨v.1, hv_VSig⟩ = 0 :=
          congr_fun (LinearMap.mem_ker.mp (hRangeLeKer ⟨c_ext, rfl⟩)) ⟨v.1, hv_VSig⟩
        have hEq : d₁_D (d₂_D c_d) v = d₁ (d₂ c_ext) ⟨v.1, hv_VSig⟩ := by
          change (∑ e : ↥E_D, if v.1 ∈ e.1 then d₂_D c_d e else 0) =
            ∑ e : ↥E_Sig, if v.1 ∈ e.1 then d₂ c_ext e else 0
          have hStep1 : (∑ e : ↥E_Sig, if v.1 ∈ e.1 then d₂ c_ext e else 0) =
              ∑ e ∈ E_Sig, if v.1 ∈ e then (if he : e ∈ E_D then d₂_D c_d ⟨e, he⟩ else 0) else 0 := by
            rw [← Finset.sum_coe_sort E_Sig (fun e =>
              if v.1 ∈ e then (if he : e ∈ E_D then d₂_D c_d ⟨e, he⟩ else 0) else 0)]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hd₂_ext_helper c_d e]
          have hStep2 : (∑ e : ↥E_D, if v.1 ∈ e.1 then d₂_D c_d e else 0) =
              ∑ e ∈ E_D, if v.1 ∈ e then (if he : e ∈ E_D then d₂_D c_d ⟨e, he⟩ else 0) else 0 := by
            rw [← Finset.sum_coe_sort E_D (fun e =>
              if v.1 ∈ e then (if he : e ∈ E_D then d₂_D c_d ⟨e, he⟩ else 0) else 0)]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp [e.2]
          rw [hStep1, hStep2]
          refine Finset.sum_subset hED_sub_ESig ?_
          intro e _ he_nED
          simp [he_nED]
        rw [hEq]
        exact hZero
      have hInj₂_D : Function.Injective d₂_D := by
        intro c₁ c₂ hEq
        suffices hZero : ∀ c_d : ↥F_D → ZMod 2, d₂_D c_d = 0 → c_d = 0 by
          have hSub : d₂_D (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
          exact sub_eq_zero.mp (hZero (c₁ - c₂) hSub)
        intro c_d hc_d
        let cExt : Finset (Fin N) → ZMod 2 := fun f => if hf : f ∈ F_D then c_d ⟨f, hf⟩ else 0
        have hSumZero : ∀ e ∈ E_D, ∑ f ∈ F_D.filter (fun f => e ⊆ f), cExt f = 0 := by
          intro e he
          have hEval : d₂_D c_d ⟨e, he⟩ = 0 := congr_fun hc_d ⟨e, he⟩
          rw [Finset.sum_filter, ← Finset.sum_coe_sort F_D (fun f => if e ⊆ f then cExt f else 0)]
          calc (∑ f : ↥F_D, if e ⊆ f.1 then cExt f.1 else 0)
              = ∑ f : ↥F_D, if e ⊆ f.1 then c_d f else 0 := by
                refine Finset.sum_congr rfl fun f _ => ?_
                simp [cExt, f.2]
            _ = d₂_D c_d ⟨e, he⟩ := rfl
            _ = 0 := hEval
        have hDualStep : ∀ a b : Finset (Fin N),
            (a ∈ D ∧ b ∈ D ∧ (a ∩ b).card = 2) → cExt a = cExt b := by
          rintro a b ⟨ha, hb, hab_card⟩
          by_cases hab : a = b
          · rw [hab]
          · let e := a ∩ b
            have he_a : e ⊆ a := Finset.inter_subset_left
            have he_b : e ⊆ b := Finset.inter_subset_right
            have he : e ∈ E_D := (hSurfEdges_mem D e).mpr ⟨hab_card, a, ha, he_a⟩
            have he_Sig : e ∈ E_Sig := hED_sub_ESig e he
            have hSubPair : ({a, b} : Finset (Finset (Fin N))) ⊆ F_D.filter (fun f => e ⊆ f) := by
              intro f hf
              rw [Finset.mem_filter]
              rcases Finset.mem_insert.mp hf with rfl | hf'
              · exact ⟨List.mem_toFinset.mpr ha, he_a⟩
              · rw [Finset.mem_singleton.mp hf']; exact ⟨List.mem_toFinset.mpr hb, he_b⟩
            have hFiltSub : F_D.filter (fun f => e ⊆ f) ⊆ (subFilt tris_Sig e).toFinset := by
              intro f hf
              rw [Finset.mem_filter, List.mem_toFinset] at hf
              rw [List.mem_toFinset, hSubFilt_mem]
              exact ⟨hD_sub f hf.1, hf.2⟩
            have hCardLe2 : (F_D.filter (fun f => e ⊆ f)).card ≤ 2 := by
              calc (F_D.filter (fun f => e ⊆ f)).card
                  ≤ (subFilt tris_Sig e).toFinset.card := Finset.card_le_card hFiltSub
                _ = (subFilt tris_Sig e).length := List.toFinset_card_of_nodup (hNodup_Sig.filter _)
                _ = 2 := hEdge2_Sig e he_Sig
            have hSetEq : ({a, b} : Finset (Finset (Fin N))) = F_D.filter (fun f => e ⊆ f) :=
              Finset.eq_of_subset_of_card_le hSubPair (by rw [Finset.card_pair hab]; omega)
            have hPairSum : ∑ f ∈ ({a, b} : Finset (Finset (Fin N))), cExt f = 0 := by
              rw [hSetEq]; exact hSumZero e he
            rw [Finset.sum_pair hab] at hPairSum
            exact CharTwo.add_eq_zero.mp hPairSum
        have hDualPath : ∀ a b : Finset (Fin N),
            Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ (x ∩ y).card = 2) a b →
            cExt a = cExt b := by
          intro a b hRel
          exact Relation.ReflTransGen.head_induction_on hRel rfl
            (fun hStep _ ih => (hDualStep _ _ hStep).trans ih)
        obtain ⟨e₀, he₀_B⟩ := hD_bdryNe
        obtain ⟨he₀_ED, he₀_len1⟩ := (hBdryEdges_mem D e₀).mp he₀_B
        obtain ⟨f₀, hf₀_eq⟩ := List.length_eq_one_iff.mp he₀_len1
        have hf₀_in : f₀ ∈ subFilt D e₀ := by rw [hf₀_eq]; simp
        obtain ⟨hf₀_mem, _⟩ := (hSubFilt_mem D e₀ f₀).mp hf₀_in
        have hBdrySetEq : F_D.filter (fun f => e₀ ⊆ f) = {f₀} := by
          ext f
          simp only [F_D, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
          rw [← hSubFilt_mem D e₀ f, hf₀_eq, List.mem_singleton]
        have hcExt_f₀ : cExt f₀ = 0 := by
          have h0 := hSumZero e₀ he₀_ED
          rwa [hBdrySetEq, Finset.sum_singleton] at h0
        ext f
        simp only [Pi.zero_apply]
        have hcf : c_d f = cExt f.1 := by simp [cExt, f.2]
        rw [hcf, hDualPath f.1 f₀ (hD_dual f.1 (List.mem_toFinset.mp f.2) f₀ hf₀_mem), hcExt_f₀]
      have hKer₁D_le_Range₂D : LinearMap.ker d₁_D ≤ LinearMap.range d₂_D := by
        intro z hz_ker
        let z_ext : ↥E_Sig → ZMod 2 := fun e => if he : e.1 ∈ E_D then z ⟨e.1, he⟩ else 0
        have hz_ext_ker : z_ext ∈ LinearMap.ker d₁ := by
          rw [LinearMap.mem_ker]
          ext v
          change (∑ e : ↥E_Sig, if v.1 ∈ e.1 then z_ext e else 0) = 0
          by_cases hv_D : v.1 ∈ V_D
          · have hEqSum : (∑ e : ↥E_Sig, if v.1 ∈ e.1 then z_ext e else 0) =
                d₁_D z ⟨v.1, hv_D⟩ := by
              rw [Finset.sum_coe_sort E_Sig (fun e =>
                if v.1 ∈ e then (if he : e ∈ E_D then z ⟨e, he⟩ else 0) else 0)]
              have hRHS : d₁_D z ⟨v.1, hv_D⟩ =
                  ∑ e ∈ E_D, if v.1 ∈ e then (if he : e ∈ E_D then z ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_coe_sort E_D (fun e =>
                  if v.1 ∈ e then (if he : e ∈ E_D then z ⟨e, he⟩ else 0) else 0)]
                change (∑ e : ↥E_D, if v.1 ∈ e.1 then z e else 0) = _
                refine Finset.sum_congr rfl fun e _ => ?_
                simp [e.2]
              rw [hRHS]
              symm
              refine Finset.sum_subset ?_ ?_
              · intro e he
                obtain ⟨he_card, f, hf_D, he_f⟩ := (hSurfEdges_mem D e).mp he
                exact (hSurfEdges_mem tris_Sig e).mpr ⟨he_card, f, hD_sub f hf_D, he_f⟩
              · intro e _ he_nD
                simp [he_nD]
            rw [hEqSum, LinearMap.mem_ker.mp hz_ker]
            rfl
          · refine Finset.sum_eq_zero fun e _ => ?_
            by_cases hv_e : v.1 ∈ e.1
            · have he_nD : e.1 ∉ E_D := by
                intro he_D
                obtain ⟨_, f, hf_D, he_f⟩ := (hSurfEdges_mem D e.1).mp he_D
                exact hv_D ((hSurfVerts_mem D v.1).mpr ⟨f, hf_D, he_f hv_e⟩)
              simp [z_ext, hv_e, he_nD]
            · simp [hv_e]
        have hz_ext_range : z_ext ∈ LinearMap.range d₂ := hKer₁_eq_Range₂ ▸ hz_ext_ker
        obtain ⟨c, hc_eq⟩ := hz_ext_range
        have hFD_sub : ∀ f ∈ F_D, f ∈ F_Sig := fun f hf =>
          List.mem_toFinset.mpr (hD_sub f (List.mem_toFinset.mp hf))
        let c_D : ↥F_D → ZMod 2 := fun f => c ⟨f.1, hFD_sub f.1 f.2⟩
        let c_D_ext : ↥F_Sig → ZMod 2 := fun f => if hf : f.1 ∈ F_D then c_D ⟨f.1, hf⟩ else 0
        let w_D : ↥E_D → ZMod 2 := z + d₂_D c_D
        let w_ext : ↥E_Sig → ZMod 2 := z_ext + d₂ c_D_ext
        have hd₂_ext_agree : ∀ e : ↥E_Sig,
            d₂ c_D_ext e = if he : e.1 ∈ E_D then d₂_D c_D ⟨e.1, he⟩ else 0 := by
          intro e
          by_cases he_D : e.1 ∈ E_D
          · simp only [he_D, ↓reduceDIte]
            change (∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c_D_ext f else 0) = d₂_D c_D ⟨e.1, he_D⟩
            rw [Finset.sum_coe_sort F_Sig
              (fun f => if e.1 ⊆ f then (if hf : f ∈ F_D then c_D ⟨f, hf⟩ else 0) else 0)]
            have hRHS : d₂_D c_D ⟨e.1, he_D⟩ =
                ∑ f ∈ F_D, if e.1 ⊆ f then (if hf : f ∈ F_D then c_D ⟨f, hf⟩ else 0) else 0 := by
              rw [← Finset.sum_coe_sort F_D
                (fun f => if e.1 ⊆ f then (if hf : f ∈ F_D then c_D ⟨f, hf⟩ else 0) else 0)]
              change (∑ f : ↥F_D, if e.1 ⊆ f.1 then c_D f else 0) = _
              refine Finset.sum_congr rfl fun f _ => ?_
              simp [f.2]
            rw [hRHS]
            symm
            refine Finset.sum_subset hFD_sub ?_
            intro f _ hf_nFD
            simp [hf_nFD]
          · simp only [he_D, ↓reduceDIte]
            change (∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c_D_ext f else 0) = 0
            refine Finset.sum_eq_zero fun f _ => ?_
            by_cases hsub : e.1 ⊆ f.1
            · have hf_nFD : f.1 ∉ F_D := fun hf_FD =>
                he_D ((hSurfEdges_mem D e.1).mpr
                  ⟨((hSurfEdges_mem tris_Sig e.1).mp e.2).1, f.1,
                    List.mem_toFinset.mp hf_FD, hsub⟩)
              simp [c_D_ext, hsub, hf_nFD]
            · simp [hsub]
        have hw_ext_coe : ∀ e : ↥E_Sig,
            w_ext e = if he : e.1 ∈ E_D then w_D ⟨e.1, he⟩ else 0 := by
          intro e
          change z_ext e + d₂ c_D_ext e = if he : e.1 ∈ E_D then w_D ⟨e.1, he⟩ else 0
          rw [hd₂_ext_agree e]
          by_cases he_D : e.1 ∈ E_D
          · simp [z_ext, w_D, he_D]
          · simp [z_ext, he_D]
        have hw_D_int_zero : ∀ e : ↥E_D, e.1 ∉ surf2BdryEdges N D → w_D e = 0 := by
          intro e he_nBdry
          obtain ⟨hAllInD, _⟩ := hIntEdge_allD e.1 e.2 he_nBdry
          have he_Sig : e.1 ∈ E_Sig := by
            obtain ⟨hc, f, hf, hsub⟩ := (hSurfEdges_mem D e.1).mp e.2
            exact (hSurfEdges_mem tris_Sig e.1).mpr ⟨hc, f, hD_sub f hf, hsub⟩
          have hd₂_eq : d₂_D c_D e = d₂ c ⟨e.1, he_Sig⟩ := by
            have h_ag := hd₂_ext_agree ⟨e.1, he_Sig⟩
            simp only [e.2, ↓reduceDIte] at h_ag
            rw [← h_ag]
            change (∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c_D_ext f else 0) =
              ∑ f : ↥F_Sig, if e.1 ⊆ f.1 then c f else 0
            refine Finset.sum_congr rfl fun f _ => ?_
            by_cases hsub : e.1 ⊆ f.1
            · have hf_FD : f.1 ∈ F_D :=
                List.mem_toFinset.mpr (hAllInD f.1 (List.mem_toFinset.mp f.2) hsub)
              simp [c_D_ext, c_D, hsub, hf_FD]
            · simp [hsub]
          have hc_eval : d₂ c ⟨e.1, he_Sig⟩ = z e := by
            have h := congr_fun hc_eq ⟨e.1, he_Sig⟩
            simp only [z_ext, e.2, ↓reduceDIte] at h
            exact h
          change z e + d₂_D c_D e = 0
          rw [hd₂_eq, hc_eval, CharTwo.add_self_eq_zero]
        have hd₁_w_ext : d₁ w_ext = 0 := by
          dsimp only [w_ext]
          rw [map_add, LinearMap.mem_ker.mp hz_ext_ker,
            LinearMap.mem_ker.mp (hRangeLeKer ⟨c_D_ext, rfl⟩), add_zero]
        let w_raw : Finset (Fin N) → ZMod 2 :=
          fun e => if he : e ∈ E_D then w_D ⟨e, he⟩ else 0
        have hSameBdryVert : ∀ (v : Fin N) (e₁ e₂ : Finset (Fin N)),
            e₁ ∈ surf2BdryEdges N D → e₂ ∈ surf2BdryEdges N D →
            v ∈ e₁ → v ∈ e₂ → w_raw e₁ = w_raw e₂ := by
          intro v e₁ e₂ he₁ he₂ hv1 hv2
          by_cases hEq : e₁ = e₂
          · rw [hEq]
          · have he₁_D : e₁ ∈ E_D := ((hBdryEdges_mem D e₁).mp he₁).1
            obtain ⟨_, f₁, hf₁, he₁_f₁⟩ := (hSurfEdges_mem D e₁).mp he₁_D
            have hv_Sig : v ∈ V_Sig :=
              (hSurfVerts_mem tris_Sig v).mpr ⟨f₁, hD_sub f₁ hf₁, he₁_f₁ hv1⟩
            have hCard2 : ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card = 2 :=
              (hD_bdryV v ⟨e₁, he₁, hv1⟩).2
            have hPairEq : ({e₁, e₂} : Finset (Finset (Fin N))) =
                (surf2BdryEdges N D).filter (fun e => v ∈ e) := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [hCard2, Finset.card_pair hEq])
              intro e he
              rw [Finset.mem_filter]
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact ⟨he₁, hv1⟩
              · rw [Finset.mem_singleton.mp he']; exact ⟨he₂, hv2⟩
            have hZero_v : d₁ w_ext ⟨v, hv_Sig⟩ = 0 := congr_fun hd₁_w_ext ⟨v, hv_Sig⟩
            have hSumPair : w_raw e₁ + w_raw e₂ = 0 := by
              rw [← Finset.sum_pair hEq, hPairEq]
              have hSubBdry : (surf2BdryEdges N D).filter (fun e => v ∈ e) ⊆ E_Sig := by
                intro e he
                have he_B : e ∈ surf2BdryEdges N D := (Finset.mem_filter.mp he).1
                have he_ED : e ∈ E_D := ((hBdryEdges_mem D e).mp he_B).1
                obtain ⟨hc, f, hf, hsub⟩ := (hSurfEdges_mem D e).mp he_ED
                exact (hSurfEdges_mem tris_Sig e).mpr ⟨hc, f, hD_sub f hf, hsub⟩
              calc ∑ e ∈ (surf2BdryEdges N D).filter (fun e => v ∈ e), w_raw e
                  = ∑ e ∈ (surf2BdryEdges N D).filter (fun e => v ∈ e),
                      (if v ∈ e then w_raw e else 0) := by
                    refine Finset.sum_congr rfl fun e he => ?_
                    simp [(Finset.mem_filter.mp he).2]
                _ = ∑ e ∈ E_Sig, if v ∈ e then w_raw e else 0 := by
                    refine Finset.sum_subset hSubBdry ?_
                    intro e _ he_not
                    by_cases hve : v ∈ e
                    · have he_nB : e ∉ surf2BdryEdges N D := fun he_B =>
                        he_not (Finset.mem_filter.mpr ⟨he_B, hve⟩)
                      have hw0 : w_raw e = 0 := by
                        by_cases he_ED : e ∈ E_D
                        · simp [w_raw, he_ED, hw_D_int_zero ⟨e, he_ED⟩ he_nB]
                        · simp [w_raw, he_ED]
                      simp [hve, hw0]
                    · simp [hve]
                _ = ∑ e : ↥E_Sig, if v ∈ e.1 then w_ext e else 0 := by
                    rw [← Finset.sum_coe_sort E_Sig (fun e => if v ∈ e then w_raw e else 0)]
                    refine Finset.sum_congr rfl fun e _ => ?_
                    rw [hw_ext_coe e]
                _ = d₁ w_ext ⟨v, hv_Sig⟩ := rfl
                _ = 0 := hZero_v
            exact CharTwo.add_eq_zero.mp hSumPair
        have hWalkConst : ∀ a b : Fin N,
            Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N D, x ∈ e ∧ y ∈ e) a b →
            ∀ ea ∈ surf2BdryEdges N D, a ∈ ea →
            ∀ eb ∈ surf2BdryEdges N D, b ∈ eb →
            w_raw ea = w_raw eb := by
          intro a b hRel
          refine Relation.ReflTransGen.head_induction_on hRel ?_ fun {x y} hStep _ ih => ?_
          · intro ea hea hba eb heb hbb
            exact hSameBdryVert b ea eb hea heb hba hbb
          · intro ea hea hxa eb heb hbb
            obtain ⟨es, hes, hxs, hys⟩ := hStep
            exact (hSameBdryVert x ea es hea hes hxa hxs).trans (ih es hes hys eb heb hbb)
        obtain ⟨e₀, he₀_B⟩ := hD_bdryNe
        have he₀_ED : e₀ ∈ E_D := ((hBdryEdges_mem D e₀).mp he₀_B).1
        obtain ⟨u₀_b, hu₀_b⟩ := Finset.card_pos.mp (show 0 < e₀.card by
          rw [((hSurfEdges_mem D e₀).mp he₀_ED).1]; omega)
        let κ : ZMod 2 := w_raw e₀
        let one_D : ↥F_D → ZMod 2 := fun _ => 1
        have hw_D_eq : w_D = d₂_D (κ • one_D) := by
          ext e
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          have hd₂_one : d₂_D one_D e = ((subFilt D e.1).length : ZMod 2) := by
            change (∑ f : ↥F_D, if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) =
              ((subFilt D e.1).length : ZMod 2)
            rw [Finset.sum_coe_sort F_D (fun f => if e.1 ⊆ f then (1 : ZMod 2) else 0),
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hFilt : F_D.filter (fun f => e.1 ⊆ f) = (subFilt D e.1).toFinset := by
              ext f; simp only [F_D, Finset.mem_filter, List.mem_toFinset, hSubFilt_mem]
            rw [hFilt, List.toFinset_card_of_nodup (hD_nodup.filter _)]
          rw [hd₂_one]
          by_cases he_B : e.1 ∈ surf2BdryEdges N D
          · have hlen1 : (subFilt D e.1).length = 1 := ((hBdryEdges_mem D e.1).mp he_B).2
            obtain ⟨u_e, hu_e⟩ := Finset.card_pos.mp (show 0 < e.1.card by
              rw [((hSurfEdges_mem D e.1).mp e.2).1]; omega)
            have hw_const : w_raw e.1 = κ :=
              hWalkConst u_e u₀_b (hBdryConn_D u_e ⟨e.1, he_B, hu_e⟩ u₀_b ⟨e₀, he₀_B, hu₀_b⟩)
                e.1 he_B hu_e e₀ he₀_B hu₀_b
            have hw_val : w_D e = w_raw e.1 := by simp [w_raw, e.2]
            rw [hlen1, Nat.cast_one, mul_one, hw_val, hw_const]
          · obtain ⟨hAllInD, _⟩ := hIntEdge_allD e.1 e.2 he_B
            have he_Sig : e.1 ∈ E_Sig := by
              obtain ⟨hc, f, hf, hsub⟩ := (hSurfEdges_mem D e.1).mp e.2
              exact (hSurfEdges_mem tris_Sig e.1).mpr ⟨hc, f, hD_sub f hf, hsub⟩
            have hSubEq : (subFilt D e.1).toFinset = (subFilt tris_Sig e.1).toFinset := by
              ext f
              simp only [List.mem_toFinset, hSubFilt_mem]
              exact ⟨fun ⟨hf, hs⟩ => ⟨hD_sub f hf, hs⟩,
                fun ⟨hf_S, hs⟩ => ⟨hAllInD f hf_S hs, hs⟩⟩
            have hlen2 : (subFilt D e.1).length = 2 := by
              rw [← List.toFinset_card_of_nodup (hD_nodup.filter _), hSubEq,
                List.toFinset_card_of_nodup (hNodup_Sig.filter _), hEdge2_Sig e.1 he_Sig]
            rw [hlen2, hTwoZero, mul_zero, hw_D_int_zero e he_B]
        refine ⟨c_D + κ • one_D, ?_⟩
        rw [map_add, ← hw_D_eq]
        dsimp only [w_D]
        ext e
        simp only [Pi.add_apply]
        calc d₂_D c_D e + (z e + d₂_D c_D e)
            = z e + (d₂_D c_D e + d₂_D c_D e) := by ring
          _ = z e + 0 := by rw [CharTwo.add_self_eq_zero]
          _ = z e := by ring
      have hKer₁D_eq_Range₂D : LinearMap.ker d₁_D = LinearMap.range d₂_D :=
        le_antisymm hKer₁D_le_Range₂D hRange₂D_le_Ker₁D
      have hKerDim_eq : Module.finrank (ZMod 2) (LinearMap.ker d₁_D) = D.length := by
        rw [hKer₁D_eq_Range₂D, LinearMap.finrank_range_of_inj hInj₂_D, hDim₂_D]
      have hRN₁_D : Module.finrank (ZMod 2) (LinearMap.range d₁_D) +
          Module.finrank (ZMod 2) (LinearMap.ker d₁_D) = E_D.card := by
        rw [LinearMap.finrank_range_add_finrank_ker d₁_D, hDim₁_D]
      change (V_D.card : ℤ) - (E_D.card : ℤ) + (D.length : ℤ) = 1
      omega
    exact ⟨hBdryConn_D, hChi_D⟩
  have hS1 : ∀ (N : ℕ) (tris_all : List (Finset (Fin N))) (Z_K midVerts : Finset (Fin N))
      (Z_edges : List (Finset (Fin N))),
      IsClosedCombSurf2 N tris_all →
      HasTrivialSurf2ZMod2H1 N tris_all →
      Disjoint Z_K midVerts →
      Z_K ⊆ surf2Verts N tris_all →
      IsSimpleGraphConn Z_K Z_edges →
      (∀ e ∈ Z_edges, e.card = 2 ∧ e ⊆ Z_K ∧ ∃ f ∈ tris_all, e ⊆ f) →
      (∀ f ∈ tris_all, ¬ (f ⊆ Z_K)) →
      (∀ f ∈ tris_all, ∀ a ∈ f, ∀ u ∈ f, a ∈ Z_K → u ∉ Z_K → u ∈ midVerts) →
      (∀ m ∈ midVerts,
        (∃ a ∈ Z_K, ∃ f ∈ tris_all, a ∈ f ∧ m ∈ f) ∧
        (let tris_Dcomp := tris_all.filter (fun f => decide (Disjoint f Z_K))
         m ∈ surf2Verts N tris_Dcomp ∧
         let lkEdges := (tris_Dcomp.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})
         let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
         IsSimpleGraphConn lkVerts lkEdges ∧
         (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
         ∀ u ∈ lkVerts,
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
      ∃ (tris_Sig tris_A : List (Finset (Fin N))) (capTris : List (List (Finset (Fin N)))),
        capTris ≠ [] ∧
        (∀ f ∈ tris_Sig, f ∈ tris_all) ∧
        IsClosedCombSurf2 N tris_Sig ∧
        HasTrivialSurf2ZMod2H1 N tris_Sig ∧
        IsSimpleGraphConn (surf2Verts N tris_Sig) tris_Sig ∧
        (∀ f ∈ tris_A, f ∈ tris_Sig ∧ (f ∩ Z_K).Nonempty) ∧
        IsSimpleGraphConn (surf2Verts N tris_A) tris_A ∧
        (∀ s : Finset (Fin N), s.Nonempty → s ⊆ Z_K → (∃ f ∈ tris_all, s ⊆ f) →
          ∃ f_A ∈ tris_A, s ⊆ f_A) ∧
        surf2Carrier N tris_Sig = surf2Carrier N tris_A ∪ (⋃ D ∈ capTris, surf2Carrier N D) ∧
        (∀ i j : Fin capTris.length, i ≠ j →
          Disjoint (surf2Carrier N capTris[i]) (surf2Carrier N capTris[j])) ∧
        (∀ D ∈ capTris, surf2Carrier N tris_A ∩ surf2Carrier N D ⊆ surf2BdryCarrier N D) ∧
        (∀ D ∈ capTris,
          D ≠ [] ∧
          D.Nodup ∧
          (∀ f ∈ D, f ∈ tris_Sig ∧ Disjoint f Z_K ∧ f.card = 3) ∧
          (∀ e ∈ surf2Edges N D,
            (D.filter (fun f => decide (e ⊆ f))).length = 1 ∨
            (D.filter (fun f => decide (e ⊆ f))).length = 2) ∧
          (∀ v ∈ surf2Verts N D,
            let lkEdges := (D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
            let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
            IsSimpleGraphConn lkVerts lkEdges ∧
            ((∃ e ∈ surf2BdryEdges N D, v ∈ e) →
              (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
              ∀ u ∈ lkVerts,
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
            ((¬ ∃ e ∈ surf2BdryEdges N D, v ∈ e) →
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
          IsSimpleGraphConn (surf2Verts N D) D ∧
          (∀ f₁ ∈ D, ∀ f₂ ∈ D,
            Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ (a ∩ b).card = 2) f₁ f₂) ∧
          (surf2BdryEdges N D).Nonempty ∧
          (∀ v : Fin N, (∃ e ∈ surf2BdryEdges N D, v ∈ e) →
            v ∈ midVerts ∧ v ∈ surf2Verts N tris_A ∧
            ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card = 2)) := by
    intro N tris_all Z_K midVerts Z_edges hClosed hH1 hDisj_ZM hZK_sub hZK_conn
      hZ_edges hNoAllZ hSep_M hMid
    obtain ⟨hNe_all, hNodup_all, hCard3_all, hEdge2_all, hLink_all⟩ := hClosed
    obtain ⟨z₀, hz₀_Z⟩ := hZK_conn.1
    have hz₀_Vall : z₀ ∈ surf2Verts N tris_all := hZK_sub hz₀_Z
    let AdjAll : Fin N → Fin N → Prop := fun a b => ∃ f ∈ tris_all, a ∈ f ∧ b ∈ f
    have hSymmAll : ∀ a b, AdjAll a b → AdjAll b a := by
      rintro a b ⟨f, hf, ha, hb⟩; exact ⟨f, hf, hb, ha⟩
    let V_Sig : Finset (Fin N) :=
      @Finset.filter (Fin N) (fun v => Relation.ReflTransGen AdjAll z₀ v)
        (Classical.decPred _) (surf2Verts N tris_all)
    have hVSig_iff : ∀ v : Fin N,
        v ∈ V_Sig ↔ v ∈ surf2Verts N tris_all ∧ Relation.ReflTransGen AdjAll z₀ v := by
      intro v; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
    let tris_Sig : List (Finset (Fin N)) :=
      tris_all.filter (fun f => decide ((f ∩ V_Sig).Nonempty))
    have hSig_sub_all : ∀ f ∈ tris_Sig, f ∈ tris_all := fun _ hf => (List.mem_filter.mp hf).1
    have hClopen_Sig : ∀ f ∈ tris_all, (f ∩ V_Sig).Nonempty → f ⊆ V_Sig := by
      rintro f hf ⟨x, hx_inter⟩ y hy_f
      obtain ⟨hx_f, hx_VSig⟩ := Finset.mem_inter.mp hx_inter
      obtain ⟨_, hx_rt⟩ := (hVSig_iff x).mp hx_VSig
      have hy_Vall : y ∈ surf2Verts N tris_all := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f, hf, hy_f⟩
      exact (hVSig_iff y).mpr ⟨hy_Vall, Relation.ReflTransGen.tail hx_rt ⟨f, hf, hx_f, hy_f⟩⟩
    have hSig_verts_sub : ∀ f ∈ tris_Sig, f ⊆ V_Sig := by
      intro f hf
      obtain ⟨hf_all, hne_dec⟩ := List.mem_filter.mp hf
      exact hClopen_Sig f hf_all (of_decide_eq_true hne_dec)
    have hVerts_Sig_eq : surf2Verts N tris_Sig = V_Sig := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, hf, hv⟩
        exact hSig_verts_sub f hf hv
      · intro hv_VSig
        obtain ⟨hv_Vall, _⟩ := (hVSig_iff v).mp hv_VSig
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_Vall
        obtain ⟨f, hf_all, hv_f⟩ := hv_Vall
        refine ⟨f, List.mem_filter.mpr ⟨hf_all, decide_eq_true ⟨v, Finset.mem_inter.mpr ⟨hv_f, hv_VSig⟩⟩⟩,
          hv_f⟩
    have hz₀_VSig : z₀ ∈ V_Sig := (hVSig_iff z₀).mpr ⟨hz₀_Vall, Relation.ReflTransGen.refl⟩
    have hNe_Sig : tris_Sig ≠ [] := by
      have hz₀_in : z₀ ∈ surf2Verts N tris_Sig := hVerts_Sig_eq ▸ hz₀_VSig
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hz₀_in
      obtain ⟨f, hf, _⟩ := hz₀_in
      exact List.ne_nil_of_mem hf
    have hNodup_Sig : tris_Sig.Nodup := hNodup_all.filter _
    have hFiltEdge_Sig : ∀ e ∈ surf2Edges N tris_Sig,
        tris_Sig.filter (fun f => decide (e ⊆ f)) = tris_all.filter (fun f => decide (e ⊆ f)) := by
      intro e he
      obtain ⟨he_card, f₀, hf₀_Sig, he_f₀⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨x, hx_e⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
      have hx_VSig : x ∈ V_Sig := hSig_verts_sub f₀ hf₀_Sig (he_f₀ hx_e)
      dsimp only [tris_Sig]
      rw [List.filter_filter]
      refine List.filter_congr fun f _ => ?_
      by_cases hsub : e ⊆ f
      · have hne : (f ∩ V_Sig).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hsub hx_e, hx_VSig⟩⟩
        simp [hsub, hne]
      · simp [hsub]
    have hFiltVert_Sig : ∀ v ∈ V_Sig,
        tris_Sig.filter (fun f => decide (v ∈ f)) = tris_all.filter (fun f => decide (v ∈ f)) := by
      intro v hv_VSig
      dsimp only [tris_Sig]
      rw [List.filter_filter]
      refine List.filter_congr fun f _ => ?_
      by_cases hvf : v ∈ f
      · have hne : (f ∩ V_Sig).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvf, hv_VSig⟩⟩
        simp [hvf, hne]
      · simp [hvf]
    have hClosed_Sig : IsClosedCombSurf2 N tris_Sig := by
      refine ⟨hNe_Sig, hNodup_Sig, fun f hf => hCard3_all f (hSig_sub_all f hf), ?_, ?_⟩
      · intro e he
        obtain ⟨he_card, f, hf_Sig, he_f⟩ := (Finset.mem_filter.mp he).2
        have he_all : e ∈ surf2Edges N tris_all := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he_card, f, hSig_sub_all f hf_Sig, he_f⟩
        rw [hFiltEdge_Sig e he]
        exact hEdge2_all e he_all
      · intro v hv_S
        have hv_VSig : v ∈ V_Sig := hVerts_Sig_eq ▸ hv_S
        have hv_all : v ∈ surf2Verts N tris_all := ((hVSig_iff v).mp hv_VSig).1
        have hLink := hLink_all v hv_all
        dsimp only at hLink ⊢
        rwa [hFiltVert_Sig v hv_VSig]
    have hConn_Sig : IsSimpleGraphConn (surf2Verts N tris_Sig) tris_Sig := by
      rw [hVerts_Sig_eq]
      let AdjSig : Fin N → Fin N → Prop := fun a b => ∃ f ∈ tris_Sig, a ∈ f ∧ b ∈ f
      have hSymmSig : ∀ a b, AdjSig a b → AdjSig b a := by
        rintro a b ⟨f, hf, ha, hb⟩; exact ⟨f, hf, hb, ha⟩
      have hRTSymm : ∀ a b, Relation.ReflTransGen AdjSig a b → Relation.ReflTransGen AdjSig b a := by
        intro a b hRel
        exact Relation.ReflTransGen.head_induction_on hRel Relation.ReflTransGen.refl
          (fun hStep _ ih => Relation.ReflTransGen.tail ih (hSymmSig _ _ hStep))
      have hFromZ₀ : ∀ v : Fin N, Relation.ReflTransGen AdjAll z₀ v →
          Relation.ReflTransGen AdjSig z₀ v ∧ (v ∈ surf2Verts N tris_all → v ∈ V_Sig) := by
        intro v hRel
        have hWalk : ∀ a b : Fin N, Relation.ReflTransGen AdjAll a b →
            a ∈ V_Sig → Relation.ReflTransGen AdjSig a b := by
          intro a b hR
          refine Relation.ReflTransGen.head_induction_on hR
            (fun _ => Relation.ReflTransGen.refl) fun {x y} hStep _ ih hx_VSig => ?_
          obtain ⟨f, hf_all, hx_f, hy_f⟩ := hStep
          have hf_Sig : f ∈ tris_Sig :=
            List.mem_filter.mpr ⟨hf_all, decide_eq_true ⟨x, Finset.mem_inter.mpr ⟨hx_f, hx_VSig⟩⟩⟩
          have hy_VSig : y ∈ V_Sig := hSig_verts_sub f hf_Sig hy_f
          exact Relation.ReflTransGen.head ⟨f, hf_Sig, hx_f, hy_f⟩ (ih hy_VSig)
        exact ⟨hWalk z₀ v hRel hz₀_VSig, fun hv_all => (hVSig_iff v).mpr ⟨hv_all, hRel⟩⟩
      refine ⟨⟨z₀, hz₀_VSig⟩, fun u hu v hv => ?_⟩
      have hu_rt := (hFromZ₀ u ((hVSig_iff u).mp hu).2).1
      have hv_rt := (hFromZ₀ v ((hVSig_iff v).mp hv).2).1
      exact (hRTSymm z₀ u hu_rt).trans hv_rt
    have hH1_Sig : HasTrivialSurf2ZMod2H1 N tris_Sig := by
      intro ε hDiag hSymm hCoc
      let ε' : Fin N → Fin N → ZMod 2 :=
        fun u v => if u ∈ V_Sig ∧ v ∈ V_Sig then ε u v else 0
      have hDiag' : ∀ u : Fin N, ε' u u = 0 := by
        intro u
        dsimp only [ε']
        by_cases hu : u ∈ V_Sig <;> simp [hu, hDiag u]
      have hSymm' : ∀ u v : Fin N, ε' u v = ε' v u := by
        intro u v
        dsimp only [ε']
        by_cases hu : u ∈ V_Sig <;> by_cases hv : v ∈ V_Sig <;> simp [hu, hv, hSymm u v]
      have hCoc' : ∀ f ∈ tris_all, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f,
          ε' u v + ε' v w + ε' u w = 0 := by
        intro f hf_all u hu v hv w hw
        by_cases hne : (f ∩ V_Sig).Nonempty
        · have hf_Sig : f ∈ tris_Sig := List.mem_filter.mpr ⟨hf_all, decide_eq_true hne⟩
          have hf_sub : f ⊆ V_Sig := hClopen_Sig f hf_all hne
          have hu_V : u ∈ V_Sig := hf_sub hu
          have hv_V : v ∈ V_Sig := hf_sub hv
          have hw_V : w ∈ V_Sig := hf_sub hw
          simp only [ε', hu_V, hv_V, hw_V, and_self, ↓reduceIte]
          exact hCoc f hf_Sig u hu v hv w hw
        · have hu_nV : u ∉ V_Sig := fun h => hne ⟨u, Finset.mem_inter.mpr ⟨hu, h⟩⟩
          have hv_nV : v ∉ V_Sig := fun h => hne ⟨v, Finset.mem_inter.mpr ⟨hv, h⟩⟩
          simp [ε', hu_nV, hv_nV]
      obtain ⟨φ, hφ⟩ := hH1 ε' hDiag' hSymm' hCoc'
      refine ⟨φ, fun f hf_Sig u hu v hv => ?_⟩
      have hu_V : u ∈ V_Sig := hSig_verts_sub f hf_Sig hu
      have hv_V : v ∈ V_Sig := hSig_verts_sub f hf_Sig hv
      have hEq := hφ f (hSig_sub_all f hf_Sig) u hu v hv
      simpa only [ε', hu_V, hv_V, and_self, ↓reduceIte] using hEq
    have hZK_sub_VSig : Z_K ⊆ V_Sig := by
      intro u hu_Z
      have hWalkZ : ∀ a b : Fin N,
          Relation.ReflTransGen (fun x y => ∃ e ∈ Z_edges, x ∈ e ∧ y ∈ e) a b →
          Relation.ReflTransGen AdjAll a b := by
        intro a b hRel
        refine Relation.ReflTransGen.head_induction_on hRel Relation.ReflTransGen.refl
          fun {x y} hStep _ ih => ?_
        obtain ⟨e, he_Z, hx_e, hy_e⟩ := hStep
        obtain ⟨_, _, f, hf_all, he_f⟩ := hZ_edges e he_Z
        exact Relation.ReflTransGen.head ⟨f, hf_all, he_f hx_e, he_f hy_e⟩ ih
      exact (hVSig_iff u).mpr ⟨hZK_sub hu_Z, hWalkZ z₀ u (hZK_conn.2 z₀ hz₀_Z u hu_Z)⟩
    let tris_A : List (Finset (Fin N)) :=
      tris_Sig.filter (fun f => decide ((f ∩ Z_K).Nonempty))
    let tris_DSig : List (Finset (Fin N)) :=
      tris_Sig.filter (fun f => decide (Disjoint f Z_K))
    have hA_props : ∀ f ∈ tris_A, f ∈ tris_Sig ∧ (f ∩ Z_K).Nonempty := by
      intro f hf
      obtain ⟨hf_Sig, hne⟩ := List.mem_filter.mp hf
      exact ⟨hf_Sig, of_decide_eq_true hne⟩
    have hSimplex_Z : ∀ s : Finset (Fin N), s.Nonempty → s ⊆ Z_K → (∃ f ∈ tris_all, s ⊆ f) →
        ∃ f_A ∈ tris_A, s ⊆ f_A := by
      rintro s ⟨a, ha_s⟩ hs_Z ⟨f, hf_all, hs_f⟩
      have ha_Z : a ∈ Z_K := hs_Z ha_s
      have ha_VSig : a ∈ V_Sig := hZK_sub_VSig ha_Z
      have hf_Sig : f ∈ tris_Sig :=
        List.mem_filter.mpr ⟨hf_all, decide_eq_true ⟨a, Finset.mem_inter.mpr ⟨hs_f ha_s, ha_VSig⟩⟩⟩
      have hf_A : f ∈ tris_A :=
        List.mem_filter.mpr ⟨hf_Sig, decide_eq_true ⟨a, Finset.mem_inter.mpr ⟨hs_f ha_s, ha_Z⟩⟩⟩
      exact ⟨f, hf_A, hs_f⟩
    have hZK_sub_VA : Z_K ⊆ surf2Verts N tris_A := by
      intro a ha_Z
      have ha_all : a ∈ surf2Verts N tris_all := hZK_sub ha_Z
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at ha_all ⊢
      obtain ⟨f, hf_all, ha_f⟩ := ha_all
      obtain ⟨f_A, hf_A, hsub⟩ :=
        hSimplex_Z {a} (Finset.singleton_nonempty a) (Finset.singleton_subset_iff.mpr ha_Z)
          ⟨f, hf_all, Finset.singleton_subset_iff.mpr ha_f⟩
      exact ⟨f_A, hf_A, hsub (Finset.mem_singleton_self a)⟩
    have hMid_sub_VA_VSig : ∀ m ∈ midVerts, m ∈ surf2Verts N tris_A ∧ m ∈ V_Sig := by
      intro m hm
      obtain ⟨⟨a, ha_Z, f, hf_all, ha_f, hm_f⟩, _⟩ := hMid m hm
      have hf_Sig : f ∈ tris_Sig :=
        List.mem_filter.mpr ⟨hf_all, decide_eq_true ⟨a, Finset.mem_inter.mpr ⟨ha_f, hZK_sub_VSig ha_Z⟩⟩⟩
      have hf_A : f ∈ tris_A :=
        List.mem_filter.mpr ⟨hf_Sig, decide_eq_true ⟨a, Finset.mem_inter.mpr ⟨ha_f, ha_Z⟩⟩⟩
      refine ⟨?_, hSig_verts_sub f hf_Sig hm_f⟩
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f, hf_A, hm_f⟩
    have hConn_A : IsSimpleGraphConn (surf2Verts N tris_A) tris_A := by
      let AdjA : Fin N → Fin N → Prop := fun a b => ∃ f ∈ tris_A, a ∈ f ∧ b ∈ f
      have hSymmA : ∀ a b, AdjA a b → AdjA b a := by
        rintro a b ⟨f, hf, ha, hb⟩; exact ⟨f, hf, hb, ha⟩
      have hRTSymmA : ∀ a b, Relation.ReflTransGen AdjA a b → Relation.ReflTransGen AdjA b a := by
        intro a b hRel
        exact Relation.ReflTransGen.head_induction_on hRel Relation.ReflTransGen.refl
          (fun hStep _ ih => Relation.ReflTransGen.tail ih (hSymmA _ _ hStep))
      have hZK_walkA : ∀ a ∈ Z_K, ∀ b ∈ Z_K, Relation.ReflTransGen AdjA a b := by
        intro a ha b hb
        refine Relation.ReflTransGen.head_induction_on (hZK_conn.2 a ha b hb)
          Relation.ReflTransGen.refl fun {x y} hStep _ ih => ?_
        obtain ⟨e, he_Z, hx_e, hy_e⟩ := hStep
        obtain ⟨he_card, he_subZ, f, hf_all, he_f⟩ := hZ_edges e he_Z
        have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨f_A, hf_A, he_fA⟩ := hSimplex_Z e he_ne he_subZ ⟨f, hf_all, he_f⟩
        exact Relation.ReflTransGen.head ⟨f_A, hf_A, he_fA hx_e, he_fA hy_e⟩ ih
      have hToZ₀ : ∀ u ∈ surf2Verts N tris_A, Relation.ReflTransGen AdjA u z₀ := by
        intro u hu
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨f, hf_A, hu_f⟩ := hu
        obtain ⟨_, a, ha_inter⟩ := hA_props f hf_A
        obtain ⟨ha_f, ha_Z⟩ := Finset.mem_inter.mp ha_inter
        exact Relation.ReflTransGen.head ⟨f, hf_A, hu_f, ha_f⟩ (hZK_walkA a ha_Z z₀ hz₀_Z)
      exact ⟨⟨z₀, hZK_sub_VA hz₀_Z⟩, fun u hu v hv =>
        (hToZ₀ u hu).trans (hRTSymmA v z₀ (hToZ₀ v hv))⟩
    let V_D : Finset (Fin N) := surf2Verts N tris_DSig
    have hVD_disj_ZK : Disjoint V_D Z_K := by
      rw [Finset.disjoint_left]
      intro v hv_VD hv_Z
      simp only [V_D, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_VD
      obtain ⟨f, hf_DS, hv_f⟩ := hv_VD
      have hDisj : Disjoint f Z_K := of_decide_eq_true (List.mem_filter.mp hf_DS).2
      exact Finset.disjoint_left.mp hDisj hv_f hv_Z
    have hVD_ne : V_D.Nonempty := by
      have hz₀_VA : z₀ ∈ surf2Verts N tris_A := hZK_sub_VA hz₀_Z
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hz₀_VA
      obtain ⟨f₀, hf₀_A, hz₀_f₀⟩ := hz₀_VA
      have hf₀_all : f₀ ∈ tris_all := hSig_sub_all f₀ (hA_props f₀ hf₀_A).1
      have hNotSub : ¬ (f₀ ⊆ Z_K) := hNoAllZ f₀ hf₀_all
      obtain ⟨m₀, hm₀_f₀, hm₀_nZ⟩ := Finset.not_subset.mp hNotSub
      have hm₀_mid : m₀ ∈ midVerts := hSep_M f₀ hf₀_all z₀ hz₀_f₀ m₀ hm₀_f₀ hz₀_Z hm₀_nZ
      have hm₀_VSig : m₀ ∈ V_Sig := (hMid_sub_VA_VSig m₀ hm₀_mid).2
      have hm₀_Dcomp : m₀ ∈ surf2Verts N (tris_all.filter (fun f => decide (Disjoint f Z_K))) :=
        (hMid m₀ hm₀_mid).2.1
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
        decide_eq_true_eq] at hm₀_Dcomp
      obtain ⟨f_d, ⟨hf_d_all, hf_d_disj⟩, hm₀_fd⟩ := hm₀_Dcomp
      have hf_d_Sig : f_d ∈ tris_Sig :=
        List.mem_filter.mpr ⟨hf_d_all, decide_eq_true ⟨m₀, Finset.mem_inter.mpr ⟨hm₀_fd, hm₀_VSig⟩⟩⟩
      have hf_d_DS : f_d ∈ tris_DSig :=
        List.mem_filter.mpr ⟨hf_d_Sig, decide_eq_true hf_d_disj⟩
      refine ⟨m₀, ?_⟩
      simp only [V_D, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f_d, hf_d_DS, hm₀_fd⟩
    let AdjD : Fin N → Fin N → Prop := fun a b => ∃ f ∈ tris_DSig, a ∈ f ∧ b ∈ f
    have hSymmD : ∀ a b, AdjD a b → AdjD b a := by
      rintro a b ⟨f, hf, ha, hb⟩; exact ⟨f, hf, hb, ha⟩
    have hRTSymmD : ∀ a b, Relation.ReflTransGen AdjD a b → Relation.ReflTransGen AdjD b a := by
      intro a b hRel
      exact Relation.ReflTransGen.head_induction_on hRel Relation.ReflTransGen.refl
        (fun hStep _ ih => Relation.ReflTransGen.tail ih (hSymmD _ _ hStep))
    let compOf : Fin N → Finset (Fin N) := fun v =>
      @Finset.filter (Fin N) (fun u => Relation.ReflTransGen AdjD v u)
        (Classical.decPred _) V_D
    have hCompOf_iff : ∀ v u : Fin N,
        u ∈ compOf v ↔ u ∈ V_D ∧ Relation.ReflTransGen AdjD v u := by
      intro v u; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
    let compList : List (Finset (Fin N)) := (V_D.image compOf).toList
    let capOf : Finset (Fin N) → List (Finset (Fin N)) :=
      fun W => tris_DSig.filter (fun f => decide ((f ∩ W).Nonempty))
    let capTris : List (List (Finset (Fin N))) := compList.map capOf
    have hCompList_nodup : compList.Nodup := Finset.nodup_toList _
    have hCompList_ne : compList ≠ [] := by
      obtain ⟨v_d, hv_d⟩ := hVD_ne
      have hmem : compOf v_d ∈ compList :=
        Finset.mem_toList.mpr (Finset.mem_image_of_mem compOf hv_d)
      exact List.ne_nil_of_mem hmem
    have hCapTris_ne : capTris ≠ [] := by
      dsimp only [capTris]
      intro hNil
      exact hCompList_ne (List.map_eq_nil_iff.mp hNil)
    have hComp_clopen : ∀ v₀ ∈ V_D,
        let W := compOf v₀
        let D := capOf W
        v₀ ∈ W ∧
        W ⊆ V_D ∧
        (∀ f ∈ tris_DSig, (f ∩ W).Nonempty → f ⊆ W) ∧
        surf2Verts N D = W ∧
        D ≠ [] ∧
        D.Nodup ∧
        IsSimpleGraphConn W D := by
      intro v₀ hv₀_VD W D
      have hv₀_W : v₀ ∈ W := (hCompOf_iff v₀ v₀).mpr ⟨hv₀_VD, Relation.ReflTransGen.refl⟩
      have hW_sub : W ⊆ V_D := fun u hu => ((hCompOf_iff v₀ u).mp hu).1
      have hClopenW : ∀ f ∈ tris_DSig, (f ∩ W).Nonempty → f ⊆ W := by
        rintro f hf_DS ⟨x, hx_inter⟩ y hy_f
        obtain ⟨hx_f, hx_W⟩ := Finset.mem_inter.mp hx_inter
        have hy_VD : y ∈ V_D := by
          simp only [V_D, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f, hf_DS, hy_f⟩
        exact (hCompOf_iff v₀ y).mpr
          ⟨hy_VD, Relation.ReflTransGen.tail ((hCompOf_iff v₀ x).mp hx_W).2 ⟨f, hf_DS, hx_f, hy_f⟩⟩
      have hVertsD : surf2Verts N D = W := by
        ext u
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨f, hf_D, hu_f⟩
          obtain ⟨hf_DS, hne_dec⟩ := List.mem_filter.mp hf_D
          exact hClopenW f hf_DS (of_decide_eq_true hne_dec) hu_f
        · intro hu_W
          have hu_VD : u ∈ V_D := hW_sub hu_W
          simp only [V_D, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu_VD
          obtain ⟨f, hf_DS, hu_f⟩ := hu_VD
          exact ⟨f, List.mem_filter.mpr ⟨hf_DS,
            decide_eq_true ⟨u, Finset.mem_inter.mpr ⟨hu_f, hu_W⟩⟩⟩, hu_f⟩
      have hD_ne : D ≠ [] := by
        have hv₀_in : v₀ ∈ surf2Verts N D := hVertsD ▸ hv₀_W
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀_in
        obtain ⟨f, hf_D, _⟩ := hv₀_in
        exact List.ne_nil_of_mem hf_D
      have hD_nodup : D.Nodup := (hNodup_Sig.filter _).filter _
      have hConnW : IsSimpleGraphConn W D := by
        let AdjCap : Fin N → Fin N → Prop := fun a b => ∃ f ∈ D, a ∈ f ∧ b ∈ f
        have hSymmCap : ∀ a b, AdjCap a b → AdjCap b a := by
          rintro a b ⟨f, hf, ha, hb⟩; exact ⟨f, hf, hb, ha⟩
        have hRTSymmCap : ∀ a b,
            Relation.ReflTransGen AdjCap a b → Relation.ReflTransGen AdjCap b a := by
          intro a b hRel
          exact Relation.ReflTransGen.head_induction_on hRel Relation.ReflTransGen.refl
            (fun hStep _ ih => Relation.ReflTransGen.tail ih (hSymmCap _ _ hStep))
        have hWalkCap : ∀ a b : Fin N, Relation.ReflTransGen AdjD a b →
            a ∈ W → Relation.ReflTransGen AdjCap a b := by
          intro a b hRel
          refine Relation.ReflTransGen.head_induction_on hRel
            (fun _ => Relation.ReflTransGen.refl) fun {x y} hStep _ ih hx_W => ?_
          obtain ⟨f, hf_DS, hx_f, hy_f⟩ := hStep
          have hf_D : f ∈ D :=
            List.mem_filter.mpr ⟨hf_DS, decide_eq_true ⟨x, Finset.mem_inter.mpr ⟨hx_f, hx_W⟩⟩⟩
          have hy_W : y ∈ W := hClopenW f hf_DS ⟨x, Finset.mem_inter.mpr ⟨hx_f, hx_W⟩⟩ hy_f
          exact Relation.ReflTransGen.head ⟨f, hf_D, hx_f, hy_f⟩ (ih hy_W)
        refine ⟨⟨v₀, hv₀_W⟩, fun u hu v hv => ?_⟩
        have hu_rt := hWalkCap v₀ u ((hCompOf_iff v₀ u).mp hu).2 hv₀_W
        have hv_rt := hWalkCap v₀ v ((hCompOf_iff v₀ v).mp hv).2 hv₀_W
        exact (hRTSymmCap v₀ u hu_rt).trans hv_rt
      exact ⟨hv₀_W, hW_sub, hClopenW, hVertsD, hD_ne, hD_nodup, hConnW⟩
    have hCar_union :
        surf2Carrier N tris_Sig = surf2Carrier N tris_A ∪ (⋃ D ∈ capTris, surf2Carrier N D) := by
      ext w
      simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨f, hf_Sig, hw_f⟩
        by_cases hDisj : Disjoint f Z_K
        · right
          have hf_DS : f ∈ tris_DSig := List.mem_filter.mpr ⟨hf_Sig, decide_eq_true hDisj⟩
          obtain ⟨v, hv_f⟩ := Finset.card_pos.mp (show 0 < f.card by
            rw [hCard3_all f (hSig_sub_all f hf_Sig)]; omega)
          have hv_VD : v ∈ V_D := by
            simp only [V_D, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨f, hf_DS, hv_f⟩
          have hComp_mem : compOf v ∈ compList :=
            Finset.mem_toList.mpr (Finset.mem_image_of_mem compOf hv_VD)
          have hv_comp : v ∈ compOf v := (hComp_clopen v hv_VD).1
          have hf_cap : f ∈ capOf (compOf v) :=
            List.mem_filter.mpr ⟨hf_DS, decide_eq_true ⟨v, Finset.mem_inter.mpr ⟨hv_f, hv_comp⟩⟩⟩
          exact ⟨capOf (compOf v), List.mem_map.mpr ⟨compOf v, hComp_mem, rfl⟩, f, hf_cap, hw_f⟩
        · left
          rw [Finset.not_disjoint_iff] at hDisj
          obtain ⟨a, ha_f, ha_Z⟩ := hDisj
          exact ⟨f, List.mem_filter.mpr ⟨hf_Sig,
            decide_eq_true ⟨a, Finset.mem_inter.mpr ⟨ha_f, ha_Z⟩⟩⟩, hw_f⟩
      · rintro (⟨f, hf_A, hw_f⟩ | ⟨D, hD_mem, f, hf_D, hw_f⟩)
        · exact ⟨f, (hA_props f hf_A).1, hw_f⟩
        · obtain ⟨W, _, rfl⟩ := List.mem_map.mp hD_mem
          have hf_DS : f ∈ tris_DSig := (List.mem_filter.mp hf_D).1
          exact ⟨f, (List.mem_filter.mp hf_DS).1, hw_f⟩
    have hCar_disj : ∀ i j : Fin capTris.length, i ≠ j →
        Disjoint (surf2Carrier N capTris[i]) (surf2Carrier N capTris[j]) := by
      intro i j hij
      have hi_c : i.val < compList.length := by simpa [capTris] using i.isLt
      have hj_c : j.val < compList.length := by simpa [capTris] using j.isLt
      let W_i := compList[i.val]'hi_c
      let W_j := compList[j.val]'hj_c
      have hWi_ne_Wj : W_i ≠ W_j := by
        intro hEq
        have hIdx := (List.Nodup.getElem_inj_iff hCompList_nodup).mp hEq
        exact hij (Fin.ext hIdx)
      have hWi_mem : W_i ∈ V_D.image compOf := Finset.mem_toList.mp (List.getElem_mem hi_c)
      have hWj_mem : W_j ∈ V_D.image compOf := Finset.mem_toList.mp (List.getElem_mem hj_c)
      obtain ⟨v_i, hvi_VD, hvi_eq⟩ := Finset.mem_image.mp hWi_mem
      obtain ⟨v_j, hvj_VD, hvj_eq⟩ := Finset.mem_image.mp hWj_mem
      have hDisj_W : Disjoint W_i W_j := by
        rw [Finset.disjoint_left]
        intro u hu_i hu_j
        rw [← hvi_eq] at hu_i
        rw [← hvj_eq] at hu_j
        have hrt_i := ((hCompOf_iff v_i u).mp hu_i).2
        have hrt_j := ((hCompOf_iff v_j u).mp hu_j).2
        have hrt_ij : Relation.ReflTransGen AdjD v_i v_j := hrt_i.trans (hRTSymmD v_j u hrt_j)
        have hEqComp : compOf v_i = compOf v_j := by
          ext x
          rw [hCompOf_iff, hCompOf_iff]
          exact ⟨fun ⟨hx, hr⟩ => ⟨hx, (hRTSymmD v_i v_j hrt_ij).trans hr⟩,
            fun ⟨hx, hr⟩ => ⟨hx, hrt_ij.trans hr⟩⟩
        exact hWi_ne_Wj (hvi_eq ▸ hvj_eq ▸ hEqComp)
      rw [Set.disjoint_left]
      rintro w ⟨f_i, hfi_mem, hw_i⟩ ⟨f_j, hfj_mem, hw_j⟩
      have hget_i : capTris[i] = capOf W_i := by simp [capTris, W_i]
      have hget_j : capTris[j] = capOf W_j := by simp [capTris, W_j]
      rw [hget_i] at hfi_mem
      rw [hget_j] at hfj_mem
      have hSum1 : ∑ x : Fin N, w x = 1 := hw_i.2.1
      have hex_nz : ∃ x : Fin N, w x ≠ 0 := by
        by_contra hall
        have hall0 : ∀ x : Fin N, w x = 0 := fun x => Classical.not_not.mp (not_exists.mp hall x)
        have h0 : ∑ x : Fin N, w x = 0 := Finset.sum_eq_zero fun x _ => hall0 x
        linarith
      obtain ⟨x, hx_nz⟩ := hex_nz
      have hx_fi : x ∈ f_i := by by_contra hnot; exact hx_nz (hw_i.2.2 x hnot)
      have hx_fj : x ∈ f_j := by by_contra hnot; exact hx_nz (hw_j.2.2 x hnot)
      have hx_Wi : x ∈ W_i := by
        rw [← hvi_eq]
        have hVerts := (hComp_clopen v_i hvi_VD).2.2.2.1
        rw [← hVerts]
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f_i, hvi_eq ▸ hfi_mem, hx_fi⟩
      have hx_Wj : x ∈ W_j := by
        rw [← hvj_eq]
        have hVerts := (hComp_clopen v_j hvj_VD).2.2.2.1
        rw [← hVerts]
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f_j, hvj_eq ▸ hfj_mem, hx_fj⟩
      exact Finset.disjoint_left.mp hDisj_W hx_Wi hx_Wj
    have hPerCap : ∀ D ∈ capTris,
        (surf2Carrier N tris_A ∩ surf2Carrier N D ⊆ surf2BdryCarrier N D) ∧
        D ≠ [] ∧
        D.Nodup ∧
        (∀ f ∈ D, f ∈ tris_Sig ∧ Disjoint f Z_K ∧ f.card = 3) ∧
        (∀ e ∈ surf2Edges N D,
          (D.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (D.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ v ∈ surf2Verts N D,
          let lkEdges := (D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N D, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N D, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
        IsSimpleGraphConn (surf2Verts N D) D ∧
        (∀ f₁ ∈ D, ∀ f₂ ∈ D,
          Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ (a ∩ b).card = 2) f₁ f₂) ∧
        (surf2BdryEdges N D).Nonempty ∧
        (∀ v : Fin N, (∃ e ∈ surf2BdryEdges N D, v ∈ e) →
          v ∈ midVerts ∧ v ∈ surf2Verts N tris_A ∧
          ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card = 2) := by
      intro D hD_mem
      obtain ⟨W, hW_list, rfl⟩ := List.mem_map.mp hD_mem
      obtain ⟨v_star, hv_star_VD, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hW_list)
      let W := compOf v_star
      let D := capOf W
      obtain ⟨hv_star_W, hW_sub_VD, hClopenW, hVertsD, hD_ne, hD_nodup, hConnW⟩ :=
        hComp_clopen v_star hv_star_VD
      have hW_sub_VSig : W ⊆ V_Sig := by
        intro u hu_W
        have hu_VD : u ∈ V_D := hW_sub_VD hu_W
        simp only [V_D, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu_VD
        obtain ⟨f, hf_DS, hu_f⟩ := hu_VD
        exact hSig_verts_sub f (List.mem_filter.mp hf_DS).1 hu_f
      have hW_disj_ZK : Disjoint W Z_K :=
        Finset.disjoint_of_subset_left hW_sub_VD hVD_disj_ZK
      have hD_tri_props : ∀ f ∈ D, f ∈ tris_Sig ∧ Disjoint f Z_K ∧ f.card = 3 := by
        intro f hf_D
        obtain ⟨hf_DS, _⟩ := List.mem_filter.mp hf_D
        obtain ⟨hf_Sig, hDisj_dec⟩ := List.mem_filter.mp hf_DS
        exact ⟨hf_Sig, of_decide_eq_true hDisj_dec, hCard3_all f (hSig_sub_all f hf_Sig)⟩
      have hD_verts_sub : ∀ f ∈ D, f ⊆ W := by
        intro f hf_D
        obtain ⟨hf_DS, hne_dec⟩ := List.mem_filter.mp hf_D
        exact hClopenW f hf_DS (of_decide_eq_true hne_dec)
      have hEdge12_D : ∀ e ∈ surf2Edges N D,
          (D.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (D.filter (fun f => decide (e ⊆ f))).length = 2 := by
        intro e he_ED
        obtain ⟨he_card, f₀, hf₀_D, he_f₀⟩ := (Finset.mem_filter.mp he_ED).2
        have hPos : 1 ≤ (D.filter (fun f => decide (e ⊆ f))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₀_D, decide_eq_true he_f₀⟩)
        have he_Sig : e ∈ surf2Edges N tris_Sig := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he_card, f₀, (hD_tri_props f₀ hf₀_D).1, he_f₀⟩
        have hSubFilt : (D.filter (fun f => decide (e ⊆ f))).toFinset ⊆
            (tris_Sig.filter (fun f => decide (e ⊆ f))).toFinset := by
          intro f hf
          rw [List.mem_toFinset, List.mem_filter] at hf ⊢
          exact ⟨(hD_tri_props f hf.1).1, hf.2⟩
        have hLe2 : (D.filter (fun f => decide (e ⊆ f))).length ≤ 2 := by
          rw [← List.toFinset_card_of_nodup (hD_nodup.filter _),
            ← hClosed_Sig.2.2.2.1 e he_Sig,
            ← List.toFinset_card_of_nodup (hNodup_Sig.filter _)]
          exact Finset.card_le_card hSubFilt
        omega
      have hFiltV_notMid : ∀ v ∈ W, v ∉ midVerts →
          D.filter (fun f => decide (v ∈ f)) = tris_all.filter (fun f => decide (v ∈ f)) := by
        intro v hv_W hv_nMid
        have hv_VSig : v ∈ V_Sig := hW_sub_VSig hv_W
        have hv_nZ : v ∉ Z_K := Finset.disjoint_left.mp hW_disj_ZK hv_W
        dsimp only [D, capOf, tris_DSig, tris_Sig]
        rw [List.filter_filter, List.filter_filter, List.filter_filter]
        refine List.filter_congr fun f hf_all => ?_
        by_cases hvf : v ∈ f
        · have hne_Sig : (f ∩ V_Sig).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvf, hv_VSig⟩⟩
          have hne_W : (f ∩ W).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvf, hv_W⟩⟩
          have hDisjZ : Disjoint f Z_K := by
            rw [Finset.disjoint_left]
            intro a ha_f ha_Z
            exact hv_nMid (hSep_M f hf_all a ha_f v hvf ha_Z hv_nZ)
          simp [hvf, hne_Sig, hne_W, hDisjZ]
        · simp [hvf]
      have hFiltV_Mid : ∀ v ∈ W, v ∈ midVerts →
          D.filter (fun f => decide (v ∈ f)) =
            (tris_all.filter (fun f => decide (Disjoint f Z_K))).filter (fun f => decide (v ∈ f)) := by
        intro v hv_W _
        have hv_VSig : v ∈ V_Sig := hW_sub_VSig hv_W
        dsimp only [D, capOf, tris_DSig, tris_Sig]
        rw [List.filter_filter, List.filter_filter, List.filter_filter, List.filter_filter]
        refine List.filter_congr fun f _ => ?_
        by_cases hvf : v ∈ f
        · have hne_Sig : (f ∩ V_Sig).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvf, hv_VSig⟩⟩
          have hne_W : (f ∩ W).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvf, hv_W⟩⟩
          by_cases hDisjZ : Disjoint f Z_K <;> simp [hvf, hne_Sig, hne_W, hDisjZ]
        · simp [hvf]
      have hVertexLink_and_Bdry : ∀ v ∈ W,
          let lkEdges := (D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          (v ∈ midVerts →
            ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card = 2 ∧
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          (v ∉ midVerts →
            ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card = 0 ∧
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
        intro v hv_W lkEdges lkVerts
        have hCardBdryEq := hGenLinkDeg N D v
        dsimp only at hCardBdryEq
        change ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card =
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card
          at hCardBdryEq
        by_cases hv_mid : v ∈ midVerts
        · have hMid_v := (hMid v hv_mid).2
          dsimp only at hMid_v
          obtain ⟨_, hConn_m, hDeg1_m, hDeg12_m⟩ := hMid_v
          let lkE_m := ((tris_all.filter (fun f => decide (Disjoint f Z_K))).filter
            (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkV_m := Finset.univ.filter (fun u => ∃ s ∈ lkE_m, u ∈ s)
          have hConn_m' : IsSimpleGraphConn lkV_m lkE_m := hConn_m
          have hDeg1_m' : (lkV_m.filter (fun u =>
              (lkE_m.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := hDeg1_m
          have hDeg12_m' : ∀ u ∈ lkV_m,
              (lkE_m.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkE_m.filter (fun s => decide (u ∈ s))).length = 2 := hDeg12_m
          have hLkEq : lkEdges = lkE_m := by
            dsimp only [lkEdges, lkE_m]
            rw [hFiltV_Mid v hv_W hv_mid]
          have hVertsEq : lkVerts = lkV_m := by
            ext u
            simp [lkVerts, lkV_m, hLkEq]
          refine ⟨by rwa [hLkEq, hVertsEq], fun _ => ?_, fun hAbs => False.elim (hAbs hv_mid)⟩
          have hCard2 : (lkVerts.filter (fun u =>
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
            have hFEq : lkVerts.filter (fun u =>
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
                lkV_m.filter (fun u =>
                  (lkE_m.filter (fun s => decide (u ∈ s))).length = 1) := by
              ext u
              simp [hVertsEq, hLkEq]
            rw [hFEq]
            exact hDeg1_m'
          refine ⟨by rw [hCardBdryEq, hCard2], hCard2, ?_⟩
          intro u hu
          rw [hLkEq]
          rw [hVertsEq] at hu
          exact hDeg12_m' u hu
        · have hv_Vall : v ∈ surf2Verts N tris_all := ((hVSig_iff v).mp (hW_sub_VSig hv_W)).1
          have hAll_v := hLink_all v hv_Vall
          dsimp only at hAll_v
          obtain ⟨hConn_a, hDeg2_a⟩ := hAll_v
          let lkE_a := (tris_all.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkV_a := Finset.univ.filter (fun u => ∃ s ∈ lkE_a, u ∈ s)
          have hConn_a' : IsSimpleGraphConn lkV_a lkE_a := hConn_a
          have hDeg2_a' : ∀ u ∈ lkV_a,
              (lkE_a.filter (fun s => decide (u ∈ s))).length = 2 := hDeg2_a
          have hLkEq : lkEdges = lkE_a := by
            dsimp only [lkEdges, lkE_a]
            rw [hFiltV_notMid v hv_W hv_mid]
          have hVertsEq : lkVerts = lkV_a := by
            ext u
            simp [lkVerts, lkV_a, hLkEq]
          have hDeg2_D : ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
            intro u hu
            rw [hLkEq]
            rw [hVertsEq] at hu
            exact hDeg2_a' u hu
          have hFiltEmpty : lkVerts.filter (fun u =>
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨hu, h1⟩
            have h2 := hDeg2_D u hu
            omega
          refine ⟨by rwa [hLkEq, hVertsEq], fun hAbs => False.elim (hv_mid hAbs), fun _ => ?_⟩
          exact ⟨by rw [hCardBdryEq, hFiltEmpty, Finset.card_empty], hDeg2_D⟩
      have hBdryV_D : ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N D, v ∈ e) →
          v ∈ midVerts ∧ v ∈ surf2Verts N tris_A ∧
          ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card = 2 := by
        rintro v ⟨e, he_B, hv_e⟩
        have he_ED : e ∈ surf2Edges N D := (Finset.mem_filter.mp he_B).1
        obtain ⟨_, f, hf_D, he_f⟩ := (Finset.mem_filter.mp he_ED).2
        have hv_W : v ∈ W := hD_verts_sub f hf_D (he_f hv_e)
        have hv_mid : v ∈ midVerts := by
          by_contra hv_nMid
          have hc0 := ((hVertexLink_and_Bdry v hv_W).2.2 hv_nMid).1
          have hmem_filt : e ∈ (surf2BdryEdges N D).filter (fun e' => v ∈ e') :=
            Finset.mem_filter.mpr ⟨he_B, hv_e⟩
          have hpos : 0 < ((surf2BdryEdges N D).filter (fun e' => v ∈ e')).card :=
            Finset.card_pos.mpr ⟨e, hmem_filt⟩
          omega
        exact ⟨hv_mid, (hMid_sub_VA_VSig v hv_mid).1, ((hVertexLink_and_Bdry v hv_W).2.1 hv_mid).1⟩
      have hLink_D : ∀ v ∈ surf2Verts N D,
          let lkEdges := (D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N D, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N D, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
        intro v hv_VD
        have hv_W : v ∈ W := by
          change v ∈ compOf v_star
          rw [← hVertsD]
          exact hv_VD
        obtain ⟨hLC, hMidBranch, hNotMidBranch⟩ := hVertexLink_and_Bdry v hv_W
        refine ⟨hLC, ?_, ?_⟩
        · intro hEx
          have hv_mid : v ∈ midVerts := (hBdryV_D v hEx).1
          exact ⟨(hMidBranch hv_mid).2.1, (hMidBranch hv_mid).2.2⟩
        · intro hNotEx
          have hv_nMid : v ∉ midVerts := by
            intro hv_mid
            have hc2 := (hMidBranch hv_mid).1
            obtain ⟨e, he_filt⟩ := Finset.card_pos.mp (show 0 <
              ((surf2BdryEdges N D).filter (fun e => v ∈ e)).card by omega)
            obtain ⟨he_B, hv_e⟩ := Finset.mem_filter.mp he_filt
            exact hNotEx ⟨e, he_B, hv_e⟩
          exact (hNotMidBranch hv_nMid).2
      have hBdryNe_D : (surf2BdryEdges N D).Nonempty := by
        have hW_mid_ne : (W ∩ midVerts).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hEmpty
          have hTrap : ∀ a b : Fin N,
              Relation.ReflTransGen (fun x y => ∃ f ∈ tris_Sig, x ∈ f ∧ y ∈ f) a b →
              a ∈ W → b ∈ W := by
            intro a b hRel
            refine Relation.ReflTransGen.head_induction_on hRel (fun h => h)
              fun {x y} hStep _ ih hx_W => ?_
            obtain ⟨f, hf_Sig, hx_f, hy_f⟩ := hStep
            have hx_nZ : x ∉ Z_K := Finset.disjoint_left.mp hW_disj_ZK hx_W
            have hx_nMid : x ∉ midVerts := Finset.disjoint_left.mp hEmpty hx_W
            have hDisj_fZ : Disjoint f Z_K := by
              rw [Finset.disjoint_left]
              intro z hz_f hz_Z
              exact hx_nMid (hSep_M f (hSig_sub_all f hf_Sig) z hz_f x hx_f hz_Z hx_nZ)
            have hf_DS : f ∈ tris_DSig := List.mem_filter.mpr ⟨hf_Sig, decide_eq_true hDisj_fZ⟩
            have hy_W : y ∈ W := hClopenW f hf_DS ⟨x, Finset.mem_inter.mpr ⟨hx_f, hx_W⟩⟩ hy_f
            exact ih hy_W
          have hv_star_VSig : v_star ∈ surf2Verts N tris_Sig := hVerts_Sig_eq ▸ hW_sub_VSig hv_star_W
          have hz₀_VSig' : z₀ ∈ surf2Verts N tris_Sig := hVerts_Sig_eq ▸ hz₀_VSig
          have hz₀_W : z₀ ∈ W :=
            hTrap v_star z₀ (hConn_Sig.2 v_star hv_star_VSig z₀ hz₀_VSig') hv_star_W
          exact Finset.disjoint_left.mp hW_disj_ZK hz₀_W hz₀_Z
        obtain ⟨m, hm_inter⟩ := hW_mid_ne
        obtain ⟨hm_W, hm_mid⟩ := Finset.mem_inter.mp hm_inter
        have hc2 := ((hVertexLink_and_Bdry m hm_W).2.1 hm_mid).1
        obtain ⟨e, he_filt⟩ := Finset.card_pos.mp (show 0 <
          ((surf2BdryEdges N D).filter (fun e => m ∈ e)).card by omega)
        exact ⟨e, (Finset.mem_filter.mp he_filt).1⟩
      have hConn_VD : IsSimpleGraphConn (surf2Verts N D) D := hVertsD ▸ hConnW
      have hDual_D : ∀ f₁ ∈ D, ∀ f₂ ∈ D,
          Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ (a ∩ b).card = 2) f₁ f₂ :=
        hGenDualConn N D (fun f hf => (hD_tri_props f hf).2.2) hConn_VD
          (fun v hv => (hLink_D v hv).1)
      have hCar_overlap : surf2Carrier N tris_A ∩ surf2Carrier N D ⊆ surf2BdryCarrier N D := by
        rintro w ⟨⟨f_A, hf_A, hw_A⟩, ⟨f_D, hf_D, hw_D⟩⟩
        let σ : Finset (Fin N) :=
          @Finset.filter (Fin N) (fun i : Fin N => w i ≠ 0) (Classical.decPred _) Finset.univ
        have hσ_iff : ∀ i : Fin N, i ∈ σ ↔ w i ≠ 0 := by
          intro i
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans
            (and_iff_right (Finset.mem_univ i))
        have hσ_sub : σ ⊆ f_A ∩ f_D := by
          intro i hi
          have hnz : w i ≠ 0 := (hσ_iff i).mp hi
          rw [Finset.mem_inter]
          refine ⟨?_, ?_⟩
          · by_contra hnot; exact hnz (hw_A.2.2 i hnot)
          · by_contra hnot; exact hnz (hw_D.2.2 i hnot)
        have hσ_ne : σ.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have hall0 : ∀ i : Fin N, w i = 0 := by
            intro i
            by_contra hnz
            have hi : i ∈ σ := (hσ_iff i).mpr hnz
            rw [hEmpty] at hi
            exact Finset.notMem_empty i hi
          have h0 : ∑ i : Fin N, w i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
          linarith [hw_A.2.1]
        have hw_in_car : ∀ s' : Finset (Fin N), σ ⊆ s' → w ∈ simplexCarrier N s' := by
          intro s' hs'
          refine ⟨hw_A.1, hw_A.2.1, fun i hi_ns => ?_⟩
          by_contra hnz
          exact hi_ns (hs' ((hσ_iff i).mpr hnz))
        obtain ⟨hf_A_Sig, ⟨a_z, ha_z_inter⟩⟩ := hA_props f_A hf_A
        obtain ⟨ha_z_fA, ha_z_Z⟩ := Finset.mem_inter.mp ha_z_inter
        obtain ⟨hf_D_Sig, hf_D_disj, hf_D_card⟩ := hD_tri_props f_D hf_D
        have hf_A_ne_f_D : f_A ≠ f_D := by
          intro hEq
          rw [hEq] at ha_z_fA
          exact Finset.disjoint_left.mp hf_D_disj ha_z_fA ha_z_Z
        have hσ_W_mid : σ ⊆ W ∩ midVerts := by
          intro u hu_σ
          obtain ⟨hu_fA, hu_fD⟩ := Finset.mem_inter.mp (hσ_sub hu_σ)
          have hu_W : u ∈ W := hD_verts_sub f_D hf_D hu_fD
          have hu_nZ : u ∉ Z_K := Finset.disjoint_left.mp hf_D_disj hu_fD
          have hu_mid : u ∈ midVerts :=
            hSep_M f_A (hSig_sub_all f_A hf_A_Sig) a_z ha_z_fA u hu_fA ha_z_Z hu_nZ
          exact Finset.mem_inter.mpr ⟨hu_W, hu_mid⟩
        have hσ_le2 : σ.card ≤ 2 := by
          have hle3 : (f_A ∩ f_D).card ≤ 3 := by
            calc (f_A ∩ f_D).card ≤ f_D.card := Finset.card_le_card Finset.inter_subset_right
              _ = 3 := hf_D_card
          have hne3 : (f_A ∩ f_D).card ≠ 3 := by
            intro hc3
            have hf_A_card : f_A.card = 3 := hCard3_all f_A (hSig_sub_all f_A hf_A_Sig)
            have h1 : f_A ∩ f_D = f_A :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2 : f_A ⊆ f_D := h1 ▸ Finset.inter_subset_right
            exact hf_A_ne_f_D (Finset.eq_of_subset_of_card_le h2 (by omega))
          have hle_inter : σ.card ≤ (f_A ∩ f_D).card := Finset.card_le_card hσ_sub
          omega
        have hσ_12 : σ.card = 1 ∨ σ.card = 2 := by
          have hpos : 1 ≤ σ.card := Finset.card_pos.mpr hσ_ne
          omega
        rcases hσ_12 with hc1 | hc2
        · obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hc1
          have hm_in : m ∈ W ∩ midVerts := hσ_W_mid (hm_eq ▸ Finset.mem_singleton_self m)
          obtain ⟨hm_W, hm_mid⟩ := Finset.mem_inter.mp hm_in
          have hc2_m := ((hVertexLink_and_Bdry m hm_W).2.1 hm_mid).1
          obtain ⟨e, he_filt⟩ := Finset.card_pos.mp (show 0 <
            ((surf2BdryEdges N D).filter (fun e => m ∈ e)).card by omega)
          obtain ⟨he_B, hm_e⟩ := Finset.mem_filter.mp he_filt
          exact ⟨e, he_B, hw_in_car e (hm_eq ▸ Finset.singleton_subset_iff.mpr hm_e)⟩
        · have hσ_fA : σ ⊆ f_A := fun x hx => (Finset.mem_inter.mp (hσ_sub hx)).1
          have hσ_fD : σ ⊆ f_D := fun x hx => (Finset.mem_inter.mp (hσ_sub hx)).2
          have hσ_ED : σ ∈ surf2Edges N D := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hc2, f_D, hf_D, hσ_fD⟩
          have hσ_ESig : σ ∈ surf2Edges N tris_Sig := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hc2, f_D, hf_D_Sig, hσ_fD⟩
          have hPairSig : ({f_A, f_D} : Finset (Finset (Fin N))) =
              (tris_Sig.filter (fun f => decide (σ ⊆ f))).toFinset := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro f hf
              rw [List.mem_toFinset, List.mem_filter]
              rcases Finset.mem_insert.mp hf with rfl | hf'
              · exact ⟨hf_A_Sig, decide_eq_true hσ_fA⟩
              · rw [Finset.mem_singleton.mp hf']
                exact ⟨hf_D_Sig, decide_eq_true hσ_fD⟩
            · rw [List.toFinset_card_of_nodup (hNodup_Sig.filter _),
                hClosed_Sig.2.2.2.1 σ hσ_ESig, Finset.card_pair hf_A_ne_f_D]
          have hf_A_nD : f_A ∉ D := by
            intro hf_A_inD
            have hDisjA := (hD_tri_props f_A hf_A_inD).2.1
            exact Finset.disjoint_left.mp hDisjA ha_z_fA ha_z_Z
          have hSetD : (D.filter (fun f => decide (σ ⊆ f))).toFinset = {f_D} := by
            ext f
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
            constructor
            · rintro ⟨hf_inD, hsub⟩
              have hf_inPair : f ∈ ({f_A, f_D} : Finset (Finset (Fin N))) := by
                rw [hPairSig, List.mem_toFinset, List.mem_filter]
                exact ⟨(hD_tri_props f hf_inD).1, decide_eq_true hsub⟩
              rcases Finset.mem_insert.mp hf_inPair with rfl | hf'
              · exact False.elim (hf_A_nD hf_inD)
              · exact Finset.mem_singleton.mp hf'
            · rintro rfl
              exact ⟨hf_D, hσ_fD⟩
          have hLen1 : (D.filter (fun f => decide (σ ⊆ f))).length = 1 := by
            rw [← List.toFinset_card_of_nodup (hD_nodup.filter _), hSetD, Finset.card_singleton]
          have hσ_Bdry : σ ∈ surf2BdryEdges N D :=
            Finset.mem_filter.mpr ⟨hσ_ED, hLen1⟩
          exact ⟨σ, hσ_Bdry, hw_in_car σ Finset.Subset.rfl⟩
      exact ⟨hCar_overlap, hD_ne, hD_nodup, hD_tri_props, hEdge12_D, hLink_D, hConn_VD,
        hDual_D, hBdryNe_D, hBdryV_D⟩
    exact ⟨tris_Sig, tris_A, capTris, hCapTris_ne, hSig_sub_all, hClosed_Sig, hH1_Sig, hConn_Sig,
      hA_props, hConn_A, hSimplex_Z, hCar_union, hCar_disj,
      fun D hD => (hPerCap D hD).1, fun D hD => (hPerCap D hD).2⟩
  intro N tris_all Z_K midVerts Z_edges hClosed hH1 hDisj_ZM hZK_sub hZK_conn
    hZ_edges hNoAllZ hSep_M hMid
  obtain ⟨tris_Sig, tris_A, capTris, hCapNe, hSig_sub, hClosed_Sig, hH1_Sig, hConn_Sig,
      hA_props, hConn_A, hSimplex_Z, hCar_union, hCar_disj, hCar_overlap, hPerCap⟩ :=
    hS1 N tris_all Z_K midVerts Z_edges hClosed hH1 hDisj_ZM hZK_sub hZK_conn
      hZ_edges hNoAllZ hSep_M hMid
  obtain ⟨hChi_Sig, hCapHom⟩ := hS2 N tris_Sig hClosed_Sig hH1_Sig hConn_Sig
  have hCapFull : ∀ D ∈ capTris,
      IsCombDisk2 N D ∧
      ∃ cyc : List (Fin N), IsBdryCycleWalk2 N D cyc ∧ ∀ v ∈ cyc, v ∈ midVerts := by
    intro D hD_mem
    obtain ⟨hD_ne, hD_nod, hD_tri, hD_e12, hD_lk, hD_conn, hD_dual, hD_bNe, hD_bV⟩ :=
      hPerCap D hD_mem
    have hA_notD : ∀ f ∈ tris_A, f ∈ tris_Sig ∧ f ∉ D := by
      intro f hf_A
      obtain ⟨hf_Sig, a, ha_inter⟩ := hA_props f hf_A
      obtain ⟨ha_f, ha_Z⟩ := Finset.mem_inter.mp ha_inter
      refine ⟨hf_Sig, fun hf_D => ?_⟩
      exact Finset.disjoint_left.mp (hD_tri f hf_D).2.1 ha_f ha_Z
    obtain ⟨hBdryConn_D, hChi_D⟩ :=
      hCapHom D tris_A hD_ne hD_nod (fun f hf => (hD_tri f hf).1) hD_conn hD_dual hD_bNe
        (fun v hv => ⟨(hD_bV v hv).2.1, (hD_bV v hv).2.2⟩) hA_notD hConn_A
    have hDisk_D : IsCombDisk2 N D :=
      ⟨hD_ne, hD_nod, fun f hf => (hD_tri f hf).2.2, hD_e12, hD_lk, hD_conn,
        hD_bNe, hBdryConn_D, hChi_D⟩
    obtain ⟨cyc, hWalk⟩ :=
      hS3 N D hD_bNe hBdryConn_D (fun v hv => (hD_bV v hv).2.2)
    refine ⟨hDisk_D, cyc, hWalk, fun v hv_cyc => ?_⟩
    exact (hD_bV v (hWalk.2.2.1 v |>.mp hv_cyc)).1
  let cycOf : List (Finset (Fin N)) → List (Fin N) := fun D =>
    @dite (List (Fin N)) (D ∈ capTris) (Classical.propDecidable _)
      (fun h => Classical.choose (hCapFull D h).2) (fun _ => [])
  have hCycOf_spec : ∀ D (h : D ∈ capTris),
      IsBdryCycleWalk2 N D (cycOf D) ∧ ∀ v ∈ cycOf D, v ∈ midVerts := by
    intro D h
    have hEq : cycOf D = Classical.choose (hCapFull D h).2 := by
      simp [cycOf, h]
    rw [hEq]
    exact Classical.choose_spec (hCapFull D h).2
  let caps : List (List (Finset (Fin N)) × List (Fin N)) :=
    capTris.map (fun D => (D, cycOf D))
  have hCaps_ne : caps ≠ [] := by
    dsimp only [caps]
    intro hNil
    exact hCapNe (List.map_eq_nil_iff.mp hNil)
  obtain ⟨D₁, hD₁_mem⟩ := List.exists_mem_of_ne_nil capTris hCapNe
  obtain ⟨hD₁_ne, _, hD₁_tri, _, _, _, _, _, _⟩ := hPerCap D₁ hD₁_mem
  obtain ⟨tau_inf, hτ_D₁⟩ := List.exists_mem_of_ne_nil D₁ hD₁_ne
  obtain ⟨hτ_Sig, hτ_disjZ, _⟩ := hD₁_tri tau_inf hτ_D₁
  obtain ⟨cyc_punc, hDisk_punc, hWalk_punc⟩ :=
    hS4 N tris_Sig tau_inf hClosed_Sig hConn_Sig hChi_Sig hτ_Sig
  let tris_punc : List (Finset (Fin N)) := tris_Sig.erase tau_inf
  refine ⟨tris_Sig, tris_A, caps, tris_punc, cyc_punc,
    hCaps_ne, hSig_sub, hA_props, hSimplex_Z, ?_, ?_, ?_, ?_,
    hDisk_punc, hWalk_punc, ?_, ?_⟩
  · rw [hCar_union]
    congr 1
    ext w
    simp only [caps, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨D, hD, hw⟩
      exact ⟨(D, cycOf D), ⟨D, hD, rfl⟩, hw⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, hw⟩
      exact ⟨D, hD, hw⟩
  · intro i j hij
    have hi : i.val < capTris.length := by simpa [caps] using i.isLt
    have hj : j.val < capTris.length := by simpa [caps] using j.isLt
    have hij' : (⟨i.val, hi⟩ : Fin capTris.length) ≠ ⟨j.val, hj⟩ :=
      fun hEq => hij (Fin.ext (Fin.mk.inj hEq))
    have hgi : caps[i].1 = capTris[i.val]'hi := by simp [caps]
    have hgj : caps[j].1 = capTris[j.val]'hj := by simp [caps]
    rw [hgi, hgj]
    exact hCar_disj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij'
  · intro dc hdc
    obtain ⟨D, hD_mem, rfl⟩ := List.mem_map.mp hdc
    exact hCar_overlap D hD_mem
  · intro dc hdc
    obtain ⟨D, hD_mem, rfl⟩ := List.mem_map.mp hdc
    obtain ⟨_, _, hD_tri, _, _, _, _, _, _⟩ := hPerCap D hD_mem
    obtain ⟨hWalk_D, hMid_D⟩ := hCycOf_spec D hD_mem
    exact ⟨fun f hf => hSig_sub f (hD_tri f hf).1, (hCapFull D hD_mem).1, hWalk_D, hMid_D⟩
  · rintro w ⟨f, hf_punc, hw_f⟩
    exact ⟨f, List.mem_of_mem_erase hf_punc, hw_f⟩
  · rintro w ⟨f, hf_A, hw_f⟩
    obtain ⟨hf_Sig, a, ha_inter⟩ := hA_props f hf_A
    obtain ⟨ha_f, ha_Z⟩ := Finset.mem_inter.mp ha_inter
    have hf_ne_τ : f ≠ tau_inf := by
      intro hEq
      rw [hEq] at ha_f
      exact Finset.disjoint_left.mp hτ_disjZ ha_f ha_Z
    exact ⟨f, (List.mem_erase_of_ne hf_ne_τ).mpr hf_Sig, hw_f⟩


theorem pa_open_image_and_sub_partition : PAOpenAndSubPartitionProp :=
by
  classical
  
  
  
  have hSurj2D : ∀ ψ : ℝ × ℝ → ℝ × ℝ,
      Continuous ψ →
      Function.Injective ψ →
      (∀ t : ℝ, 0 ≤ t → ∀ z : ℝ × ℝ, ψ (t • z) = t • ψ z) →
      Function.Surjective ψ := by
    intro ψ hContψ hInjψ hHomψ
    have hψ0 : ψ 0 = 0 := by
      have h := hHomψ 0 le_rfl 0
      simpa using h
    have hψ_ne : ∀ {z : ℝ × ℝ}, z ≠ 0 → ψ z ≠ 0 :=
      fun hz h => hz (hInjψ (h.trans hψ0.symm))
    let n2 : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 + q.2 ^ 2
    let r2 : ℝ × ℝ → ℝ := fun q => Real.sqrt (n2 q)
    have hn2_pos : ∀ {q : ℝ × ℝ}, q ≠ 0 → 0 < n2 q := by
      intro q hq
      by_contra hle
      have h0 : q.1 ^ 2 + q.2 ^ 2 ≤ 0 := not_lt.mp hle
      have h1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      have h2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      exact hq (Prod.ext h1 h2)
    have hr2_pos : ∀ {q : ℝ × ℝ}, q ≠ 0 → 0 < r2 q :=
      fun hq => Real.sqrt_pos.mpr (hn2_pos hq)
    have hnrm_unit : ∀ {q : ℝ × ℝ}, q ≠ 0 → n2 ((r2 q)⁻¹ • q) = 1 := by
      intro q hq
      have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := hn2_pos hq
      change ((r2 q)⁻¹ * q.1) ^ 2 + ((r2 q)⁻¹ * q.2) ^ 2 = 1
      dsimp only [r2, n2]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
      field_simp [ne_of_gt hpos]

    let γ_sq : ℝ → ℝ × ℝ := fun t =>
      (max (-1) (min 1 (2 * |t - 5 / 2| - 2)),
       max (-1) (min 1 (2 - 2 * |t - 3 / 2|)))
    have hCont_γ : Continuous γ_sq :=
      Continuous.prodMk
        (continuous_const.max
          (continuous_const.min
            ((continuous_const.mul (continuous_id.sub continuous_const).abs).sub continuous_const)))
        (continuous_const.max
          (continuous_const.min
            (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))))
    have hγ_seg0 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → γ_sq t = (1, 2 * t - 1) := by
      intro t ht0 ht1
      dsimp only [γ_sq]
      rw [abs_of_nonpos (by linarith : t - 5 / 2 ≤ 0),
          abs_of_nonpos (by linarith : t - 3 / 2 ≤ 0)]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    have hγ_seg1 : ∀ {t : ℝ}, 1 ≤ t → t ≤ 2 → γ_sq t = (3 - 2 * t, 1) := by
      intro t ht1 ht2
      have habs : |t - 3 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp only [γ_sq]
      rw [abs_of_nonpos (by linarith : t - 5 / 2 ≤ 0)]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have hγ_seg2 : ∀ {t : ℝ}, 2 ≤ t → t ≤ 3 → γ_sq t = (-1, 5 - 2 * t) := by
      intro t ht2 ht3
      have habs : |t - 5 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp only [γ_sq]
      rw [abs_of_nonneg (by linarith : 0 ≤ t - 3 / 2)]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    have hγ_seg3 : ∀ {t : ℝ}, 3 ≤ t → t ≤ 4 → γ_sq t = (2 * t - 7, -1) := by
      intro t ht3 ht4
      dsimp only [γ_sq]
      rw [abs_of_nonneg (by linarith : 0 ≤ t - 5 / 2),
          abs_of_nonneg (by linarith : 0 ≤ t - 3 / 2)]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]

    have hγ_end : γ_sq 0 = γ_sq 4 := by
      rw [hγ_seg0 le_rfl (by norm_num), hγ_seg3 (by norm_num) le_rfl]
      norm_num
    have hγ_max : ∀ t ∈ Set.Icc (0 : ℝ) 4, max |(γ_sq t).1| |(γ_sq t).2| = 1 := by
      intro t ⟨ht0, ht4⟩
      by_cases h1 : t ≤ 1
      · rw [hγ_seg0 ht0 h1]; dsimp only
        rw [abs_one]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      · by_cases h2 : t ≤ 2
        · rw [hγ_seg1 (le_of_not_ge h1) h2]; dsimp only
          rw [abs_one]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · by_cases h3 : t ≤ 3
          · rw [hγ_seg2 (le_of_not_ge h2) h3]; dsimp only
            rw [abs_neg, abs_one]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          · rw [hγ_seg3 (le_of_not_ge h3) ht4]; dsimp only
            rw [abs_neg, abs_one]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 4, γ_sq t ≠ 0 := by
      intro t ht h0
      have hm := hγ_max t ht
      rw [h0] at hm
      norm_num at hm
    have hγ_tag : ∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) 4 →
        ((γ_sq t).1 = 1 ∧ (γ_sq t).2 < 1 ∧ (γ_sq t).2 = 2 * t - 1) ∨
        (-1 < (γ_sq t).1 ∧ (γ_sq t).2 = 1 ∧ (γ_sq t).1 = 3 - 2 * t) ∨
        ((γ_sq t).1 = -1 ∧ -1 < (γ_sq t).2 ∧ (γ_sq t).2 = 5 - 2 * t) ∨
        ((γ_sq t).1 < 1 ∧ (γ_sq t).2 = -1 ∧ (γ_sq t).1 = 2 * t - 7) := by
      intro t ⟨ht0, ht4⟩
      by_cases h1 : t < 1
      · left; rw [hγ_seg0 ht0 (le_of_lt h1)]; exact ⟨rfl, by linarith, rfl⟩
      · by_cases h2 : t < 2
        · right; left; rw [hγ_seg1 (not_lt.mp h1) (le_of_lt h2)]; exact ⟨by linarith, rfl, rfl⟩
        · by_cases h3 : t < 3
          · right; right; left
            rw [hγ_seg2 (not_lt.mp h2) (le_of_lt h3)]; exact ⟨rfl, by linarith, rfl⟩
          · right; right; right
            rw [hγ_seg3 (not_lt.mp h3) (le_of_lt ht4)]; exact ⟨by linarith, rfl, rfl⟩
    have hγ_inj : Set.InjOn γ_sq (Set.Ico (0 : ℝ) 4) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      rcases hγ_tag ht₁ with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        rcases hγ_tag ht₂ with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        linarith

    let h : ℝ → ℝ × ℝ := fun t => (r2 (ψ (γ_sq t)))⁻¹ • ψ (γ_sq t)
    have hCont_ψγ : Continuous (fun t => ψ (γ_sq t)) := hContψ.comp hCont_γ
    have hCont_r2 : Continuous (fun t => r2 (ψ (γ_sq t))) :=
      Real.continuous_sqrt.comp
        (((continuous_fst.comp hCont_ψγ).pow 2).add ((continuous_snd.comp hCont_ψγ).pow 2))
    have hCont_h : ContinuousOn h (Set.Icc (0 : ℝ) 4) :=
      (hCont_r2.continuousOn.inv₀
        (fun t ht => ne_of_gt (hr2_pos (hψ_ne (hγ_ne t ht))))).smul hCont_ψγ.continuousOn
    have hh_end : h 0 = h 4 := by
      dsimp only [h]
      rw [hγ_end]
    have hh_unit : ∀ t ∈ Set.Icc (0 : ℝ) 4, n2 (h t) = 1 :=
      fun t ht => hnrm_unit (hψ_ne (hγ_ne t ht))
    have hh_inj : Set.InjOn h (Set.Ico (0 : ℝ) 4) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have ht₁_c : t₁ ∈ Set.Icc (0 : ℝ) 4 := ⟨ht₁.1, le_of_lt ht₁.2⟩
      have ht₂_c : t₂ ∈ Set.Icc (0 : ℝ) 4 := ⟨ht₂.1, le_of_lt ht₂.2⟩
      let z₁ := γ_sq t₁
      let z₂ := γ_sq t₂
      let ρ₁ := r2 (ψ z₁)
      let ρ₂ := r2 (ψ z₂)
      have hρ₁ : 0 < ρ₁ := hr2_pos (hψ_ne (hγ_ne t₁ ht₁_c))
      have hρ₂ : 0 < ρ₂ := hr2_pos (hψ_ne (hγ_ne t₂ ht₂_c))
      let lam : ℝ := ρ₁ / ρ₂
      have hlam_pos : 0 < lam := div_pos hρ₁ hρ₂
      have hψ_eq : ψ z₁ = ψ (lam • z₂) := by
        have hsc : ρ₁ • (ρ₁⁻¹ • ψ z₁) = ρ₁ • (ρ₂⁻¹ • ψ z₂) := congrArg (ρ₁ • ·) hEq
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hρ₁), one_smul, smul_smul,
            show ρ₁ * ρ₂⁻¹ = lam from div_eq_mul_inv ρ₁ ρ₂,
            ← hHomψ lam (le_of_lt hlam_pos) z₂] at hsc
        exact hsc
      have hz_eq : z₁ = lam • z₂ := hInjψ hψ_eq
      have hlam_one : lam = 1 := by
        have hm₁ : max |z₁.1| |z₁.2| = 1 := hγ_max t₁ ht₁_c
        have hm₂ : max |z₂.1| |z₂.2| = 1 := hγ_max t₂ ht₂_c
        rw [hz_eq] at hm₁
        change max |lam * z₂.1| |lam * z₂.2| = 1 at hm₁
        rw [abs_mul, abs_mul, abs_of_pos hlam_pos,
            ← mul_max_of_nonneg _ _ (le_of_lt hlam_pos), hm₂, mul_one] at hm₁
        exact hm₁
      rw [hlam_one, one_smul] at hz_eq
      exact hγ_inj ht₁ ht₂ hz_eq

    have hh_surj_S1 : ∀ p₀ : ℝ × ℝ, n2 p₀ = 1 → ∃ t ∈ Set.Icc (0 : ℝ) 4, h t = p₀ := by
      intro p₀ hp₀
      by_contra hMiss_ex
      have hMiss : ∀ t ∈ Set.Icc (0 : ℝ) 4, h t ≠ p₀ := fun t ht heq => hMiss_ex ⟨t, ht, heq⟩
      let a₀ := p₀.1
      let b₀ := p₀.2
      have hab₀ : a₀ ^ 2 + b₀ ^ 2 = 1 := hp₀
      let X_fn : ℝ × ℝ → ℝ := fun q => a₀ * q.1 + b₀ * q.2
      let Y_fn : ℝ × ℝ → ℝ := fun q => -b₀ * q.1 + a₀ * q.2
      have hLag : ∀ q : ℝ × ℝ, X_fn q ^ 2 + Y_fn q ^ 2 = n2 q := by
        intro q
        calc X_fn q ^ 2 + Y_fn q ^ 2
            = (a₀ ^ 2 + b₀ ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by dsimp [X_fn, Y_fn]; ring
          _ = n2 q := by rw [hab₀, one_mul]
      have hRec : ∀ q : ℝ × ℝ,
          q.1 = a₀ * X_fn q - b₀ * Y_fn q ∧ q.2 = b₀ * X_fn q + a₀ * Y_fn q := by
        intro q
        constructor
        · calc q.1 = (a₀ ^ 2 + b₀ ^ 2) * q.1 := by rw [hab₀, one_mul]
            _ = a₀ * X_fn q - b₀ * Y_fn q := by dsimp [X_fn, Y_fn]; ring
        · calc q.2 = (a₀ ^ 2 + b₀ ^ 2) * q.2 := by rw [hab₀, one_mul]
            _ = b₀ * X_fn q + a₀ * Y_fn q := by dsimp [X_fn, Y_fn]; ring
      have hDen_pos : ∀ {q : ℝ × ℝ}, n2 q = 1 → q ≠ p₀ → 0 < 1 - X_fn q := by
        intro q hq1 hqne
        have hsum : X_fn q ^ 2 + Y_fn q ^ 2 = 1 := (hLag q).trans hq1
        have hle : X_fn q ≤ 1 := by nlinarith [sq_nonneg (Y_fn q), sq_nonneg (X_fn q - 1)]
        rcases lt_or_eq_of_le hle with hlt | heq
        · linarith
        · exfalso
          have hy0 : Y_fn q = 0 := by nlinarith [sq_nonneg (Y_fn q)]
          obtain ⟨hr1, hr2⟩ := hRec q
          rw [heq, hy0] at hr1 hr2
          exact hqne (Prod.ext (by linarith) (by linarith))
      let σ : ℝ × ℝ → ℝ := fun q => Y_fn q / (1 - X_fn q)
      have hσ_inj : ∀ {q₁ q₂ : ℝ × ℝ},
          n2 q₁ = 1 → q₁ ≠ p₀ → n2 q₂ = 1 → q₂ ≠ p₀ → σ q₁ = σ q₂ → q₁ = q₂ := by
        intro q₁ q₂ h1_1 hne1 h1_2 hne2 hσeq
        let s := σ q₁
        have hForm : ∀ {q : ℝ × ℝ}, n2 q = 1 → q ≠ p₀ → σ q = s →
            X_fn q = (s ^ 2 - 1) / (s ^ 2 + 1) ∧ Y_fn q = s * (1 - X_fn q) := by
          intro q hq1 hqne hqs
          have hd_pos : 0 < 1 - X_fn q := hDen_pos hq1 hqne
          have hd_ne : 1 - X_fn q ≠ 0 := ne_of_gt hd_pos
          have hy_eq : Y_fn q = s * (1 - X_fn q) := by
            have : Y_fn q / (1 - X_fn q) = s := hqs
            exact (div_eq_iff hd_ne).mp this
          have hsum : X_fn q ^ 2 + Y_fn q ^ 2 = 1 := (hLag q).trans hq1
          have hlin : (1 - X_fn q) * (1 + X_fn q - s ^ 2 * (1 - X_fn q)) = 0 := by
            rw [hy_eq] at hsum
            nlinarith
          have hzero : 1 + X_fn q - s ^ 2 * (1 - X_fn q) = 0 :=
            (mul_eq_zero.mp hlin).resolve_left hd_ne
          have hs2_ne : s ^ 2 + 1 ≠ 0 := by positivity
          refine ⟨(eq_div_iff hs2_ne).mpr (by linarith), hy_eq⟩
        obtain ⟨hx1, hy1⟩ := hForm h1_1 hne1 rfl
        obtain ⟨hx2, hy2⟩ := hForm h1_2 hne2 hσeq.symm
        have hXeq : X_fn q₁ = X_fn q₂ := hx1.trans hx2.symm
        have hYeq : Y_fn q₁ = Y_fn q₂ := by rw [hy1, hy2, hXeq]
        obtain ⟨hr1_1, hr1_2⟩ := hRec q₁
        obtain ⟨hr2_1, hr2_2⟩ := hRec q₂
        rw [hXeq, hYeq] at hr1_1 hr1_2
        exact Prod.ext (hr1_1.trans hr2_1.symm) (hr1_2.trans hr2_2.symm)

      let f : ℝ → ℝ := fun t => σ (h t)
      have hCont_X : ContinuousOn (fun t => X_fn (h t)) (Set.Icc (0 : ℝ) 4) :=
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).comp_continuousOn hCont_h
      have hCont_Y : ContinuousOn (fun t => Y_fn (h t)) (Set.Icc (0 : ℝ) 4) :=
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).comp_continuousOn hCont_h
      have hCont_f : ContinuousOn f (Set.Icc (0 : ℝ) 4) :=
        hCont_Y.div (continuousOn_const.sub hCont_X)
          (fun t ht => ne_of_gt (hDen_pos (hh_unit t ht) (hMiss t ht)))
      have hf_end : f 0 = f 4 := by dsimp only [f]; rw [hh_end]
      have hf_inj : Set.InjOn f (Set.Ico (0 : ℝ) 4) := by
        intro t₁ ht₁ t₂ ht₂ hfeq
        have ht₁_c : t₁ ∈ Set.Icc (0 : ℝ) 4 := ⟨ht₁.1, le_of_lt ht₁.2⟩
        have ht₂_c : t₂ ∈ Set.Icc (0 : ℝ) 4 := ⟨ht₂.1, le_of_lt ht₂.2⟩
        exact hh_inj ht₁ ht₂
          (hσ_inj (hh_unit t₁ ht₁_c) (hMiss t₁ ht₁_c)
            (hh_unit t₂ ht₂_c) (hMiss t₂ ht₂_c) hfeq)
      have hf02_ne : f 0 ≠ f 2 := fun hEq => by
        have : (0 : ℝ) = 2 := hf_inj ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hEq
        norm_num at this
      let m : ℝ := (f 0 + f 2) / 2
      have hSub02 : Set.Icc (0 : ℝ) 2 ⊆ Set.Icc (0 : ℝ) 4 :=
        fun _ ht => ⟨ht.1, by linarith [ht.2]⟩
      have hSub24 : Set.Icc (2 : ℝ) 4 ⊆ Set.Icc (0 : ℝ) 4 :=
        fun _ ht => ⟨by linarith [ht.1], ht.2⟩
      rcases lt_or_gt_of_ne hf02_ne with hlt | hgt
      · obtain ⟨t₁, ht₁, hft₁⟩ :=
          intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) (hCont_f.mono hSub02)
            (show m ∈ Set.Icc (f 0) (f 2) from ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩)
        obtain ⟨t₂, ht₂, hft₂⟩ :=
          intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 4) (hCont_f.mono hSub24)
            (show m ∈ Set.Icc (f 4) (f 2) from ⟨by dsimp [m]; linarith [hf_end], by dsimp [m]; linarith⟩)
        have ht₁_lt2 : t₁ < 2 := lt_of_le_of_ne ht₁.2 (fun he => by rw [he] at hft₁; dsimp [m] at hft₁; linarith)
        have ht₂_gt2 : 2 < t₂ := lt_of_le_of_ne ht₂.1 (fun he => by rw [← he] at hft₂; dsimp [m] at hft₂; linarith)
        have ht₂_lt4 : t₂ < 4 := lt_of_le_of_ne ht₂.2 (fun he => by rw [he, ← hf_end] at hft₂; dsimp [m] at hft₂; linarith)
        have hEq_t : t₁ = t₂ :=
          hf_inj ⟨ht₁.1, by linarith⟩ ⟨by linarith, ht₂_lt4⟩ (hft₁.trans hft₂.symm)
        linarith
      · obtain ⟨t₁, ht₁, hft₁⟩ :=
          intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) (hCont_f.mono hSub02)
            (show m ∈ Set.Icc (f 2) (f 0) from ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩)
        obtain ⟨t₂, ht₂, hft₂⟩ :=
          intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 4) (hCont_f.mono hSub24)
            (show m ∈ Set.Icc (f 2) (f 4) from ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [hf_end]⟩)
        have ht₁_lt2 : t₁ < 2 := lt_of_le_of_ne ht₁.2 (fun he => by rw [he] at hft₁; dsimp [m] at hft₁; linarith)
        have ht₂_gt2 : 2 < t₂ := lt_of_le_of_ne ht₂.1 (fun he => by rw [← he] at hft₂; dsimp [m] at hft₂; linarith)
        have ht₂_lt4 : t₂ < 4 := lt_of_le_of_ne ht₂.2 (fun he => by rw [he, ← hf_end] at hft₂; dsimp [m] at hft₂; linarith)
        have hEq_t : t₁ = t₂ :=
          hf_inj ⟨ht₁.1, by linarith⟩ ⟨by linarith, ht₂_lt4⟩ (hft₁.trans hft₂.symm)
        linarith

    intro w
    by_cases hw0 : w = 0
    · exact ⟨0, hw0 ▸ hψ0⟩
    · let ρ := r2 w
      have hρ_pos : 0 < ρ := hr2_pos hw0
      obtain ⟨t, ht, hht⟩ := hh_surj_S1 (ρ⁻¹ • w) (hnrm_unit hw0)
      let z := γ_sq t
      let ρ_z := r2 (ψ z)
      have hρz_pos : 0 < ρ_z := hr2_pos (hψ_ne (hγ_ne t ht))
      let s := ρ / ρ_z
      refine ⟨s • z, ?_⟩
      rw [hHomψ s (le_of_lt (div_pos hρ_pos hρz_pos)) z]
      calc s • ψ z
          = ρ • (ρ_z⁻¹ • ψ z) := by dsimp only [s]; rw [div_eq_mul_inv, smul_smul]
        _ = ρ • h t := rfl
        _ = ρ • (ρ⁻¹ • w) := by rw [hht]
        _ = w := by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hρ_pos), one_smul]

  
  
  
  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hUnionClosed : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons H Hs ih =>
      have hEq : {x : R3 | ∃ H' ∈ (H :: Hs), x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
        ext x; simp
      rw [hEq]
      exact (hCellClosed H).union ih

  have hOpenInt : ∀ (X : Set R3) (F : R3 → R3),
      IsPiecewiseAffineMapOn X F → Set.InjOn F X → IsOpen (F '' interior X) := by
    have hAffSub : ∀ (A : R3 →ᵃ[ℝ] R3) (x v : R3), A (x + v) - A x = A.linear v := by
      intro A x v
      have h := A.map_vadd x v
      simpa [vadd_eq_add, add_comm] using sub_eq_iff_eq_add.mpr h

    have hLocalCone : ∀ (cells : List PolyCell3) (G : R3 → R3) (x₀ : R3) (R₀ : ℝ),
        0 < R₀ →
        Metric.closedBall x₀ R₀ ⊆ {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} →
        (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn G A (polyCellSet H)) →
        ∃ (r : ℝ) (G_tan : R3 → R3) (cones : List PolyCell3),
          0 < r ∧ r ≤ R₀ ∧
          Continuous G_tan ∧
          (∀ t : ℝ, 0 ≤ t → ∀ v : R3, G_tan (t • v) = t • G_tan v) ∧
          (∀ v ∈ Metric.closedBall (0 : R3) r, G (x₀ + v) = G x₀ + G_tan v) ∧
          Set.univ = {v : R3 | ∃ C ∈ cones, v ∈ polyCellSet C} ∧
          (∀ C ∈ cones, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn G_tan B (polyCellSet C)) := by
      intro cells G x₀ R₀ hR₀ hCov hAff
      let slackHalf : PolyCell3 → Set R3 := fun H =>
        H.foldr (fun p acc =>
          (if inner ℝ p.1 x₀ < p.2 then {x : R3 | inner ℝ p.1 x < p.2} else Set.univ) ∩ acc)
          Set.univ
      have hSlackHalfProps : ∀ H : PolyCell3,
          IsOpen (slackHalf H) ∧
          x₀ ∈ slackHalf H ∧
          (∀ x ∈ slackHalf H, ∀ p ∈ H, inner ℝ p.1 x₀ < p.2 → inner ℝ p.1 x < p.2) := by
        intro H
        induction H with
        | nil =>
          refine ⟨isOpen_univ, trivial, fun _ _ _ hp => nomatch hp⟩
        | cons p ps ih =>
          obtain ⟨ih_op, ih_x0, ih_mem⟩ := ih
          dsimp only [slackHalf, List.foldr_cons]
          split_ifs with hlt
          · refine ⟨(isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih_op,
              ⟨hlt, ih_x0⟩, ?_⟩
            intro x hx q hq hq_lt
            rcases List.mem_cons.mp hq with rfl | hq_ps
            · exact hx.1
            · exact ih_mem x hx.2 q hq_ps hq_lt
          · refine ⟨isOpen_univ.inter ih_op, ⟨trivial, ih_x0⟩, ?_⟩
            intro x hx q hq hq_lt
            rcases List.mem_cons.mp hq with rfl | hq_ps
            · exact absurd hq_lt hlt
            · exact ih_mem x hx.2 q hq_ps hq_lt
      let slackSet : PolyCell3 → Set R3 := fun H =>
        if x₀ ∈ polyCellSet H then slackHalf H else (polyCellSet H)ᶜ
      have hSlackSetProps : ∀ H : PolyCell3, IsOpen (slackSet H) ∧ x₀ ∈ slackSet H := by
        intro H
        dsimp only [slackSet]
        split_ifs with hx0
        · exact ⟨(hSlackHalfProps H).1, (hSlackHalfProps H).2.1⟩
        · exact ⟨(hCellClosed H).isOpen_compl, hx0⟩
      let U_all : Set R3 := cells.foldr (fun H acc => slackSet H ∩ acc) Set.univ
      have hUallAux : ∀ L : List PolyCell3,
          let U := L.foldr (fun H acc => slackSet H ∩ acc) Set.univ
          IsOpen U ∧ x₀ ∈ U ∧ (∀ x ∈ U, ∀ H ∈ L, x ∈ slackSet H) := by
        intro L
        induction L with
        | nil => exact ⟨isOpen_univ, trivial, fun _ _ _ hH => nomatch hH⟩
        | cons H Hs ih =>
          obtain ⟨ih_op, ih_x0, ih_mem⟩ := ih
          obtain ⟨hOpH, hx0H⟩ := hSlackSetProps H
          refine ⟨hOpH.inter ih_op, ⟨hx0H, ih_x0⟩, ?_⟩
          intro x hx H' hH'
          rcases List.mem_cons.mp hH' with rfl | hHs
          · exact hx.1
          · exact ih_mem x hx.2 H' hHs
      have hUallProps : IsOpen U_all ∧ x₀ ∈ U_all ∧
          (∀ x ∈ U_all, ∀ H ∈ cells, x ∈ slackSet H) := hUallAux cells
      obtain ⟨ε, hε, hBall_U⟩ := Metric.isOpen_iff.mp hUallProps.1 x₀ hUallProps.2.1
      let r : ℝ := min R₀ (ε / 2)
      have hr_pos : 0 < r := lt_min hR₀ (by linarith)
      have hr_le : r ≤ R₀ := min_le_left _ _
      have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hShift_in_U : ∀ {v : R3}, ‖v‖ ≤ r → x₀ + v ∈ U_all := by
        intro v hv
        apply hBall_U
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt hv hr_lt_ε
      have hShift_in_cov : ∀ {v : R3}, ‖v‖ ≤ r →
          x₀ + v ∈ {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} := by
        intro v hv
        apply hCov
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact le_trans hv hr_le

      let cells₀ : List PolyCell3 :=
        cells.filter (fun H => decide (x₀ ∈ polyCellSet H))
      let coneOf : PolyCell3 → PolyCell3 := fun H =>
        (H.filter (fun p => decide (inner ℝ p.1 x₀ = p.2))).map (fun p => (p.1, (0 : ℝ)))
      have hConeScale : ∀ (H : PolyCell3) {t : ℝ} {v : R3},
          0 ≤ t → v ∈ polyCellSet (coneOf H) → t • v ∈ polyCellSet (coneOf H) := by
        intro H t v ht hv q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        have hpv : inner ℝ p.1 v ≤ 0 := hv (p.1, 0) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        dsimp only
        rw [inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos ht hpv
      have hConeZero : ∀ H : PolyCell3, (0 : R3) ∈ polyCellSet (coneOf H) := by
        intro H q hq
        rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
        simp
      have hConeIff : ∀ {H : PolyCell3} {v : R3},
          H ∈ cells₀ → ‖v‖ ≤ r → (x₀ + v ∈ polyCellSet H ↔ v ∈ polyCellSet (coneOf H)) := by
        intro H v hH₀ hv
        have hH_mem : H ∈ cells := List.mem_of_mem_filter hH₀
        have hx0_H : x₀ ∈ polyCellSet H := of_decide_eq_true (List.mem_filter.mp hH₀).2
        have hSlack_xv : x₀ + v ∈ slackHalf H := by
          have h := hUallProps.2.2 (x₀ + v) (hShift_in_U hv) H hH_mem
          dsimp only [slackSet] at h
          split_ifs at h
          exact h
        constructor
        · intro hxv q hq
          rcases List.mem_map.mp hq with ⟨p, hp_filt, rfl⟩
          have hp_H : p ∈ H := List.mem_of_mem_filter hp_filt
          have hp_eq : inner ℝ p.1 x₀ = p.2 := of_decide_eq_true (List.mem_filter.mp hp_filt).2
          have hp_le : inner ℝ p.1 (x₀ + v) ≤ p.2 := hxv p hp_H
          rw [inner_add_right, hp_eq] at hp_le
          dsimp only
          linarith
        · intro hv_cone p hp
          rcases lt_or_eq_of_le (hx0_H p hp) with hlt | heq
          · exact le_of_lt ((hSlackHalfProps H).2.2 (x₀ + v) hSlack_xv p hp hlt)
          · have hmem_c : (p.1, (0 : ℝ)) ∈ coneOf H :=
              List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true heq⟩, rfl⟩
            have hpv : inner ℝ p.1 v ≤ 0 := hv_cone (p.1, 0) hmem_c
            rw [inner_add_right, heq]
            linarith
      have hBallConeCov : ∀ {v : R3}, ‖v‖ ≤ r → ∃ H ∈ cells₀, v ∈ polyCellSet (coneOf H) := by
        intro v hv
        obtain ⟨H, hH, hxv_H⟩ := hShift_in_cov hv
        have hx0_H : x₀ ∈ polyCellSet H := by
          by_contra hnx0
          have h := hUallProps.2.2 (x₀ + v) (hShift_in_U hv) H hH
          dsimp only [slackSet] at h
          split_ifs at h
          exact h hxv_H
        have hH₀ : H ∈ cells₀ := List.mem_filter.mpr ⟨hH, decide_eq_true hx0_H⟩
        exact ⟨H, hH₀, (hConeIff hH₀ hv).mp hxv_H⟩

      let G_tan : R3 → R3 := fun v =>
        if v = 0 then 0 else (‖v‖ / r) • (G (x₀ + (r / ‖v‖) • v) - G x₀)
      have hGtan_eq : ∀ {H : PolyCell3} (A : R3 →ᵃ[ℝ] R3),
          H ∈ cells₀ → Set.EqOn G A (polyCellSet H) →
          Set.EqOn G_tan A.linear.toAffineMap (polyCellSet (coneOf H)) := by
        intro H A hH₀ hEqA v hv
        have hx0_H : x₀ ∈ polyCellSet H := of_decide_eq_true (List.mem_filter.mp hH₀).2
        change (if v = 0 then 0 else (‖v‖ / r) • (G (x₀ + (r / ‖v‖) • v) - G x₀)) = A.linear v
        split_ifs with hv0
        · subst hv0; simp
        · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          have hnv_ne : ‖v‖ ≠ 0 := ne_of_gt hnv_pos
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          let w : R3 := (r / ‖v‖) • v
          have hw_norm : ‖w‖ ≤ r := by
            dsimp only [w]
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt (div_pos hr_pos hnv_pos)),
                div_mul_cancel₀ r hnv_ne]
          have hw_cone : w ∈ polyCellSet (coneOf H) :=
            hConeScale H (le_of_lt (div_pos hr_pos hnv_pos)) hv
          have hxw_H : x₀ + w ∈ polyCellSet H := (hConeIff hH₀ hw_norm).mpr hw_cone
          change (‖v‖ / r) • (G (x₀ + w) - G x₀) = A.linear v
          rw [hEqA hxw_H, hEqA hx0_H, hAffSub A x₀ w]
          dsimp only [w]
          rw [map_smul, smul_smul, div_mul_div_cancel₀ hr_ne, div_self hnv_ne, one_smul]

      let cones : List PolyCell3 := cells₀.map coneOf
      have hConesUniv : Set.univ = {v : R3 | ∃ C ∈ cones, v ∈ polyCellSet C} := by
        ext v
        simp only [Set.mem_univ, true_iff, Set.mem_ofPred_eq, cones, List.mem_map]
        by_cases hv0 : v = 0
        · obtain ⟨H, hH₀, _⟩ := hBallConeCov (show ‖(0 : R3)‖ ≤ r by simp [le_of_lt hr_pos])
          exact ⟨coneOf H, ⟨H, hH₀, rfl⟩, hv0 ▸ hConeZero H⟩
        · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let w : R3 := (r / ‖v‖) • v
          have hw_norm : ‖w‖ ≤ r := by
            dsimp only [w]
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt (div_pos hr_pos hnv_pos)),
                div_mul_cancel₀ r (ne_of_gt hnv_pos)]
          obtain ⟨H, hH₀, hw_c⟩ := hBallConeCov hw_norm
          refine ⟨coneOf H, ⟨H, hH₀, rfl⟩, ?_⟩
          have hv_rec : (‖v‖ / r) • w = v := by
            dsimp only [w]
            rw [smul_smul, div_mul_div_cancel₀ (ne_of_gt hr_pos), div_self (ne_of_gt hnv_pos), one_smul]
          rw [← hv_rec]
          exact hConeScale H (le_of_lt (div_pos hnv_pos hr_pos)) hw_c

      have hConesAff : ∀ C ∈ cones, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn G_tan B (polyCellSet C) := by
        intro C hC
        rcases List.mem_map.mp hC with ⟨H, hH₀, rfl⟩
        obtain ⟨A, hEqA⟩ := hAff H (List.mem_of_mem_filter hH₀)
        exact ⟨A.linear.toAffineMap, hGtan_eq A hH₀ hEqA⟩

      have hContUnion : ∀ L : List PolyCell3,
          (∀ C ∈ L, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn G_tan B (polyCellSet C)) →
          ContinuousOn G_tan {v : R3 | ∃ C ∈ L, v ∈ polyCellSet C} := by
        intro L
        induction L with
        | nil =>
          intro _
          have hEq : {v : R3 | ∃ C ∈ ([] : List PolyCell3), v ∈ polyCellSet C} = ∅ := by
            ext v; simp
          rw [hEq]; exact continuousOn_empty G_tan
        | cons C Cs ih =>
          intro hL
          obtain ⟨B, hEqB⟩ := hL C List.mem_cons_self
          have hContC : ContinuousOn G_tan (polyCellSet C) :=
            B.continuous_of_finiteDimensional.continuousOn.congr hEqB
          have hContCs := ih (fun C' hC' => hL C' (List.mem_cons_of_mem _ hC'))
          have hEq : {v : R3 | ∃ C' ∈ (C :: Cs), v ∈ polyCellSet C'} =
              polyCellSet C ∪ {v : R3 | ∃ C' ∈ Cs, v ∈ polyCellSet C'} := by
            ext v; simp
          rw [hEq]
          exact hContC.union_of_isClosed hContCs (hCellClosed C) (hUnionClosed Cs)

      have hContGtan : Continuous G_tan := by
        rw [← continuousOn_univ, hConesUniv]
        exact hContUnion cones hConesAff

      have hHomGtan : ∀ t : ℝ, 0 ≤ t → ∀ v : R3, G_tan (t • v) = t • G_tan v := by
        intro t ht v
        have hv_mem : v ∈ {z : R3 | ∃ C ∈ cones, z ∈ polyCellSet C} := hConesUniv ▸ trivial
        rcases hv_mem with ⟨_, hC_mem, hv_c⟩
        rcases List.mem_map.mp hC_mem with ⟨H, hH₀, rfl⟩
        obtain ⟨A, hEqA⟩ := hAff H (List.mem_of_mem_filter hH₀)
        have hLin := hGtan_eq A hH₀ hEqA
        have htv_c : t • v ∈ polyCellSet (coneOf H) := hConeScale H ht hv_c
        change G_tan (t • v) = t • G_tan v
        rw [hLin htv_c, hLin hv_c]
        exact map_smul A.linear t v

      have hBallGtan : ∀ v ∈ Metric.closedBall (0 : R3) r, G (x₀ + v) = G x₀ + G_tan v := by
        intro v hv_ball
        have hv : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
        obtain ⟨H, hH₀, hv_c⟩ := hBallConeCov hv
        have hx0_H : x₀ ∈ polyCellSet H := of_decide_eq_true (List.mem_filter.mp hH₀).2
        have hxv_H : x₀ + v ∈ polyCellSet H := (hConeIff hH₀ hv).mpr hv_c
        obtain ⟨A, hEqA⟩ := hAff H (List.mem_of_mem_filter hH₀)
        have hLin : G_tan v = A.linear v := hGtan_eq A hH₀ hEqA hv_c
        rw [hLin, hEqA hxv_H, hEqA hx0_H, ← hAffSub A x₀ v, add_sub_cancel]

      exact ⟨r, G_tan, cones, hr_pos, hr_le, hContGtan, hHomGtan, hBallGtan, hConesUniv, hConesAff⟩

    have hR3_ext : ∀ {a b : R3}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
      intro a b h0 h1 h2; ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hInnerApply : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
      intro a b
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hNormSqApply : ∀ a : R3, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
      intro a
      rw [← real_inner_self_eq_norm_sq, hInnerApply]
      ring
    have hOrthoCoord : ∀ (u₀ u₁ u₂ a₀ a₁ a₂ x₀ x₁ x₂ : ℝ),
        u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1 →
        a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1 →
        u₀ * a₀ + u₁ * a₁ + u₂ * a₂ = 0 →
        let b₀ := u₁ * a₂ - u₂ * a₁
        let b₁ := u₂ * a₀ - u₀ * a₂
        let b₂ := u₀ * a₁ - u₁ * a₀
        (u₀ * x₀ + u₁ * x₁ + u₂ * x₂) * u₀ +
        (a₀ * x₀ + a₁ * x₁ + a₂ * x₂) * a₀ +
        (b₀ * x₀ + b₁ * x₁ + b₂ * x₂) * b₀ = x₀ := by
      intro u₀ u₁ u₂ a₀ a₁ a₂ x₀ x₁ x₂ hu ha hua b₀ b₁ b₂
      have hc0 : u₀ ^ 2 + a₀ ^ 2 + b₀ ^ 2 = 1 := by
        have hlag : b₀ ^ 2 = (u₁ ^ 2 + u₂ ^ 2) * (a₁ ^ 2 + a₂ ^ 2) - (u₁ * a₁ + u₂ * a₂) ^ 2 := by
          dsimp [b₀]; ring
        rw [hlag, show u₁ ^ 2 + u₂ ^ 2 = 1 - u₀ ^ 2 by linarith,
            show a₁ ^ 2 + a₂ ^ 2 = 1 - a₀ ^ 2 by linarith,
            show u₁ * a₁ + u₂ * a₂ = -u₀ * a₀ by linarith]
        ring
      have hc1 : u₀ * u₁ + a₀ * a₁ + b₀ * b₁ = 0 := by
        calc u₀ * u₁ + a₀ * a₁ + b₀ * b₁
            = u₀ * u₁ * (1 - a₂ ^ 2) + a₀ * a₁ * (1 - u₂ ^ 2) + u₂ * a₂ * (u₁ * a₀ + u₀ * a₁) := by
              dsimp [b₀, b₁]; ring
          _ = u₀ * u₁ * (a₀ ^ 2 + a₁ ^ 2) + a₀ * a₁ * (u₀ ^ 2 + u₁ ^ 2) +
                (-u₀ * a₀ - u₁ * a₁) * (u₁ * a₀ + u₀ * a₁) := by
              rw [show 1 - a₂ ^ 2 = a₀ ^ 2 + a₁ ^ 2 by linarith,
                  show 1 - u₂ ^ 2 = u₀ ^ 2 + u₁ ^ 2 by linarith,
                  show u₂ * a₂ = -u₀ * a₀ - u₁ * a₁ by linarith]
          _ = 0 := by ring
      have hc2 : u₀ * u₂ + a₀ * a₂ + b₀ * b₂ = 0 := by
        calc u₀ * u₂ + a₀ * a₂ + b₀ * b₂
            = u₀ * u₂ * (1 - a₁ ^ 2) + a₀ * a₂ * (1 - u₁ ^ 2) + u₁ * a₁ * (u₂ * a₀ + u₀ * a₂) := by
              dsimp [b₀, b₂]; ring
          _ = u₀ * u₂ * (a₀ ^ 2 + a₂ ^ 2) + a₀ * a₂ * (u₀ ^ 2 + u₂ ^ 2) +
                (-u₀ * a₀ - u₂ * a₂) * (u₂ * a₀ + u₀ * a₂) := by
              rw [show 1 - a₁ ^ 2 = a₀ ^ 2 + a₂ ^ 2 by linarith,
                  show 1 - u₁ ^ 2 = u₀ ^ 2 + u₂ ^ 2 by linarith,
                  show u₁ * a₁ = -u₀ * a₀ - u₂ * a₂ by linarith]
          _ = 0 := by ring
      calc (u₀ * x₀ + u₁ * x₁ + u₂ * x₂) * u₀ +
            (a₀ * x₀ + a₁ * x₁ + a₂ * x₂) * a₀ +
            (b₀ * x₀ + b₁ * x₁ + b₂ * x₂) * b₀
          = (u₀ ^ 2 + a₀ ^ 2 + b₀ ^ 2) * x₀ +
            (u₀ * u₁ + a₀ * a₁ + b₀ * b₁) * x₁ +
            (u₀ * u₂ + a₀ * a₂ + b₀ * b₂) * x₂ := by ring
        _ = x₀ := by rw [hc0, hc1, hc2]; ring

    have hONFrame : ∀ u : R3, ‖u‖ = 1 →
        ∃ e₁ e₂ : R3,
          ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
          inner ℝ u e₁ = 0 ∧ inner ℝ u e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
          ∀ x : R3, x = (inner ℝ u x) • u + (inner ℝ e₁ x) • e₁ + (inner ℝ e₂ x) • e₂ := by
      intro u hu
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        have h := hNormSqApply u; rw [hu] at h; linarith
      have hu_in : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      let b₀ : R3 := if |u 0| ≤ 3 / 4 then BraidClosure.mkR3 1 0 0 else BraidClosure.mkR3 0 1 0
      have hb₀_props : ‖b₀‖ ^ 2 = 1 ∧ (inner ℝ u b₀) ^ 2 ≤ 9 / 16 := by
        dsimp only [b₀]
        split_ifs with h0
        · refine ⟨?_, ?_⟩
          · rw [hNormSqApply]; simp [BraidClosure.mkR3]
          · rw [hInnerApply]; simp [BraidClosure.mkR3]
            have hsq : |u 0| ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 0)]
            rw [sq_abs] at hsq; linarith
        · have hgt : 3 / 4 < |u 0| := not_le.mp h0
          have hu0_sq : (9 / 16 : ℝ) < u 0 ^ 2 := by
            have : (3 / 4 : ℝ) ^ 2 < |u 0| ^ 2 := by nlinarith
            rw [sq_abs] at this; linarith
          refine ⟨?_, ?_⟩
          · rw [hNormSqApply]; simp [BraidClosure.mkR3]
          · rw [hInnerApply]; simp [BraidClosure.mkR3]
            nlinarith [sq_nonneg (u 2)]
      let w_p : R3 := b₀ - (inner ℝ u b₀) • u
      have hwp_orth : inner ℝ u w_p = 0 := by
        dsimp only [w_p]
        rw [inner_sub_right, inner_smul_right, hu_in, mul_one, sub_self]
      have hwp_sq : 7 / 16 ≤ ‖w_p‖ ^ 2 := by
        have hexp : ‖w_p‖ ^ 2 = ‖b₀‖ ^ 2 - (inner ℝ u b₀) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          dsimp only [w_p]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
              inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
              real_inner_comm b₀ u, hu_in, real_inner_self_eq_norm_sq]
          ring
        linarith [hb₀_props.1, hb₀_props.2]
      have hwp_pos : 0 < ‖w_p‖ := by nlinarith [norm_nonneg w_p]
      let e₁ : R3 := ‖w_p‖⁻¹ • w_p
      have he₁_norm : ‖e₁‖ = 1 := by
        dsimp only [e₁]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hwp_pos)),
            inv_mul_cancel₀ (ne_of_gt hwp_pos)]
      have hue₁ : inner ℝ u e₁ = 0 := by
        dsimp only [e₁]
        rw [inner_smul_right, hwp_orth, mul_zero]
      have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
        have h := hNormSqApply e₁; rw [he₁_norm] at h; linarith
      have hue₁_coord : u 0 * e₁ 0 + u 1 * e₁ 1 + u 2 * e₁ 2 = 0 := by
        rw [← hInnerApply]; exact hue₁
      let e₂ : R3 := crossR3 u e₁
      have he₂_0 : e₂ 0 = u 1 * e₁ 2 - u 2 * e₁ 1 := rfl
      have he₂_1 : e₂ 1 = u 2 * e₁ 0 - u 0 * e₁ 2 := rfl
      have he₂_2 : e₂ 2 = u 0 * e₁ 1 - u 1 * e₁ 0 := rfl
      have hue₂ : inner ℝ u e₂ = 0 := by
        rw [hInnerApply, he₂_0, he₂_1, he₂_2]; ring
      have he₁e₂ : inner ℝ e₁ e₂ = 0 := by
        rw [hInnerApply, he₂_0, he₂_1, he₂_2]; ring
      have he₂_norm : ‖e₂‖ = 1 := by
        have hsq : ‖e₂‖ ^ 2 = 1 := by
          rw [hNormSqApply, he₂_0, he₂_1, he₂_2]
          calc (u 1 * e₁ 2 - u 2 * e₁ 1) ^ 2 +
                (u 2 * e₁ 0 - u 0 * e₁ 2) ^ 2 +
                (u 0 * e₁ 1 - u 1 * e₁ 0) ^ 2
              = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) -
                (u 0 * e₁ 0 + u 1 * e₁ 1 + u 2 * e₁ 2) ^ 2 := by ring
            _ = 1 := by rw [hu_sq, he₁_sq, hue₁_coord]; ring
        nlinarith [norm_nonneg e₂]
      refine ⟨e₁, e₂, he₁_norm, he₂_norm, hue₁, hue₂, he₁e₂, ?_⟩
      intro x
      apply hR3_ext
      · symm
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hInnerApply, he₂_0, he₂_1, he₂_2]
          using hOrthoCoord (u 0) (u 1) (u 2) (e₁ 0) (e₁ 1) (e₁ 2) (x 0) (x 1) (x 2)
            hu_sq he₁_sq hue₁_coord
      · symm
        have hu' : u 1 ^ 2 + u 2 ^ 2 + u 0 ^ 2 = 1 := by linarith
        have he₁' : e₁ 1 ^ 2 + e₁ 2 ^ 2 + e₁ 0 ^ 2 = 1 := by linarith
        have hue₁' : u 1 * e₁ 1 + u 2 * e₁ 2 + u 0 * e₁ 0 = 0 := by linarith
        have h := hOrthoCoord (u 1) (u 2) (u 0) (e₁ 1) (e₁ 2) (e₁ 0) (x 1) (x 2) (x 0)
          hu' he₁' hue₁'
        dsimp only at h
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hInnerApply, he₂_0, he₂_1, he₂_2]
        linarith
      · symm
        have hu' : u 2 ^ 2 + u 0 ^ 2 + u 1 ^ 2 = 1 := by linarith
        have he₁' : e₁ 2 ^ 2 + e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by linarith
        have hue₁' : u 2 * e₁ 2 + u 0 * e₁ 0 + u 1 * e₁ 1 = 0 := by linarith
        have h := hOrthoCoord (u 2) (u 0) (u 1) (e₁ 2) (e₁ 0) (e₁ 1) (x 2) (x 0) (x 1)
          hu' he₁' hue₁'
        dsimp only at h
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hInnerApply, he₂_0, he₂_1, he₂_2]
        linarith

    intro X F ⟨_, cells, hPart, hAff⟩ hInjF
    rw [Metric.isOpen_iff]
    rintro y₀ ⟨x₀, hx₀_int, rfl⟩
    obtain ⟨R₀_raw, hR₀_raw, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    let R₀ : ℝ := R₀_raw / 2
    have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
    have hCB_int : Metric.closedBall x₀ R₀ ⊆ interior X :=
      (Metric.closedBall_subset_ball (by dsimp [R₀]; linarith)).trans hBall_int
    have hCB_cov : Metric.closedBall x₀ R₀ ⊆ {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} :=
      hPart.2.2 ▸ hCB_int.trans interior_subset

    obtain ⟨r, F_til, cones₀, hr_pos, hr_le, hCont_Ftil, hHom_Ftil, hBall_Ftil,
        hConesUniv, hConesAff⟩ :=
      hLocalCone cells F x₀ R₀ hR₀_pos hCB_cov hAff

    have hFtil_0 : F_til 0 = 0 := by simpa using hHom_Ftil 0 le_rfl 0
    have hInj_Ftil : Function.Injective F_til := by
      intro v₁ v₂ hEq
      let s : ℝ := r / (max ‖v₁‖ ‖v₂‖ + 1)
      have hden_pos : 0 < max ‖v₁‖ ‖v₂‖ + 1 := by positivity
      have hs_pos : 0 < s := div_pos hr_pos hden_pos
      have hv₁_cb : s • v₁ ∈ Metric.closedBall (0 : R3) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs_pos)]
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        have hle : ‖v₁‖ ≤ max ‖v₁‖ ‖v₂‖ := le_max_left _ _
        nlinarith
      have hv₂_cb : s • v₂ ∈ Metric.closedBall (0 : R3) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs_pos)]
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        have hle : ‖v₂‖ ≤ max ‖v₁‖ ‖v₂‖ := le_max_right _ _
        nlinarith
      have hx₁_X : x₀ + s • v₁ ∈ X := by
        refine interior_subset (hCB_int ?_)
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hv₁_cb) hr_le
      have hx₂_X : x₀ + s • v₂ ∈ X := by
        refine interior_subset (hCB_int ?_)
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hv₂_cb) hr_le
      have hF_eq : F (x₀ + s • v₁) = F (x₀ + s • v₂) := by
        rw [hBall_Ftil (s • v₁) hv₁_cb, hBall_Ftil (s • v₂) hv₂_cb,
            hHom_Ftil s (le_of_lt hs_pos) v₁, hHom_Ftil s (le_of_lt hs_pos) v₂, hEq]
      have hadd_eq : x₀ + s • v₁ = x₀ + s • v₂ := hInjF hx₁_X hx₂_X hF_eq
      exact smul_right_injective R3 (ne_of_gt hs_pos) (add_left_cancel hadd_eq)

    have hFtil_ne : ∀ {v : R3}, v ≠ 0 → F_til v ≠ 0 :=
      fun hv h => hv (hInj_Ftil (h.trans hFtil_0.symm))

    let S2 : Set R3 := Metric.sphere (0 : R3) 1
    let nrm : R3 → R3 := fun z => ‖z‖⁻¹ • z
    have hnrm_S2 : ∀ {z : R3}, z ≠ 0 → nrm z ∈ S2 := by
      intro z hz
      rw [mem_sphere_zero_iff_norm]
      dsimp only [nrm]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hnrm_scale : ∀ {z : R3} {c : ℝ}, 0 < c → nrm (c • z) = nrm z := by
      intro z c hc
      by_cases hz : z = 0
      · subst hz; simp [nrm]
      · dsimp only [nrm]
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hc), mul_inv, smul_smul]
        congr 1; field_simp [ne_of_gt hc]
    have hnrm_unit : ∀ {z : R3}, z ∈ S2 → nrm z = z := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      dsimp only [nrm]; rw [hz, inv_one, one_smul]

    let g : R3 → R3 := fun u => nrm (F_til u)
    have hCont_g : ContinuousOn g S2 := by
      refine ((continuous_norm.comp hCont_Ftil).continuousOn.inv₀ ?_).smul hCont_Ftil.continuousOn
      intro u hu
      rw [mem_sphere_zero_iff_norm] at hu
      refine norm_ne_zero_iff.mpr (hFtil_ne ?_)
      intro hu0; rw [hu0, norm_zero] at hu; norm_num at hu
    have hg_S2 : ∀ u ∈ S2, g u ∈ S2 := by
      intro u hu
      rw [mem_sphere_zero_iff_norm] at hu
      exact hnrm_S2 (hFtil_ne (fun h0 => by rw [h0, norm_zero] at hu; norm_num at hu))
    have hg_nrm : ∀ {z : R3}, z ≠ 0 → g (nrm z) = nrm (F_til z) := by
      intro z hz
      have hinv_pos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
      dsimp only [g, nrm]
      rw [hHom_Ftil ‖z‖⁻¹ (le_of_lt hinv_pos) z]
      exact hnrm_scale hinv_pos
    have hInj_g : Set.InjOn g S2 := by
      intro u₁ hu₁ u₂ hu₂ hEq
      rw [mem_sphere_zero_iff_norm] at hu₁ hu₂
      have hu₁_ne : u₁ ≠ 0 := fun h => by rw [h, norm_zero] at hu₁; norm_num at hu₁
      have hu₂_ne : u₂ ≠ 0 := fun h => by rw [h, norm_zero] at hu₂; norm_num at hu₂
      have hn₁ : 0 < ‖F_til u₁‖ := norm_pos_iff.mpr (hFtil_ne hu₁_ne)
      have hn₂ : 0 < ‖F_til u₂‖ := norm_pos_iff.mpr (hFtil_ne hu₂_ne)
      let lam : ℝ := ‖F_til u₁‖ / ‖F_til u₂‖
      have hlam_pos : 0 < lam := div_pos hn₁ hn₂
      have hF_eq : F_til u₁ = F_til (lam • u₂) := by
        have hsc := congrArg (‖F_til u₁‖ • ·) hEq
        dsimp only [g, nrm] at hsc
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hn₁), one_smul, smul_smul,
            show ‖F_til u₁‖ * ‖F_til u₂‖⁻¹ = lam from div_eq_mul_inv _ _,
            ← hHom_Ftil lam (le_of_lt hlam_pos) u₂] at hsc
        exact hsc
      have hu_eq : u₁ = lam • u₂ := hInj_Ftil hF_eq
      have hlam1 : lam = 1 := by
        have hn_eq := congrArg norm hu_eq
        rw [hu₁, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos), hu₂, mul_one] at hn_eq
        exact hn_eq.symm
      rw [hlam1, one_smul] at hu_eq
      exact hu_eq

    let A : Set R3 := g '' S2
    have hComp_S2 : IsCompact S2 := isCompact_sphere (0 : R3) 1
    have hClosed_A : IsClosed A := (hComp_S2.image_of_continuousOn hCont_g).isClosed

    have hRelOpen_A : ∀ v₁ ∈ A, ∃ η₁ > 0, S2 ∩ Metric.ball v₁ η₁ ⊆ A := by
      rintro v₁ ⟨u₁, hu₁_S2, rfl⟩
      have hu₁_norm : ‖u₁‖ = 1 := mem_sphere_zero_iff_norm.mp hu₁_S2
      have hu₁_ne : u₁ ≠ 0 := fun h => by rw [h, norm_zero] at hu₁_norm; norm_num at hu₁_norm
      let w₁ : R3 := F_til u₁
      have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr (hFtil_ne hu₁_ne)
      have hw₁_ne : ‖w₁‖ ≠ 0 := ne_of_gt hw₁_pos
      let v₁ : R3 := g u₁
      have hv₁_norm : ‖v₁‖ = 1 := mem_sphere_zero_iff_norm.mp (hg_S2 u₁ hu₁_S2)
      have hw₁_eq : w₁ = ‖w₁‖ • v₁ := by
        dsimp only [v₁, g, nrm, w₁]
        rw [smul_smul, mul_inv_cancel₀ hw₁_ne, one_smul]

      obtain ⟨e₁, e₂, he₁_n, he₂_n, hue₁, hue₂, he₁e₂, _⟩ := hONFrame u₁ hu₁_norm
      obtain ⟨f₁, f₂, hf₁_n, hf₂_n, hvf₁, hvf₂, hf₁f₂, hParseval_v⟩ := hONFrame v₁ hv₁_norm
      have hv₁_in : inner ℝ v₁ v₁ = 1 := by rw [real_inner_self_eq_norm_sq, hv₁_norm, one_pow]
      have hu₁_in : inner ℝ u₁ u₁ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁_norm, one_pow]
      have he₁_in : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_n, one_pow]
      have he₂_in : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_n, one_pow]

      let ι : ℝ × ℝ → R3 := fun c => c.1 • e₁ + c.2 • e₂
      have hCont_ι : Continuous ι :=
        (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
      have hι_smul : ∀ (t : ℝ) (c : ℝ × ℝ), ι (t • c) = t • ι c := by
        intro t c
        change (t * c.1) • e₁ + (t * c.2) • e₂ = t • (c.1 • e₁ + c.2 • e₂)
        rw [smul_add, smul_smul, smul_smul]
      have hι_orth : ∀ c : ℝ × ℝ, inner ℝ u₁ (ι c) = 0 := by
        intro c; dsimp only [ι]; rw [inner_add_right, inner_smul_right, inner_smul_right, hue₁, hue₂]
        ring
      have hι_norm_sq : ∀ c : ℝ × ℝ, ‖ι c‖ ^ 2 = c.1 ^ 2 + c.2 ^ 2 := by
        intro c
        rw [← real_inner_self_eq_norm_sq]
        simp only [ι, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_comm e₁ e₂, he₁_in, he₂_in, he₁e₂]
        ring
      have hι_bound : ∀ c : ℝ × ℝ, ‖c‖ ≤ ‖ι c‖ ∧ ‖ι c‖ ≤ 2 * ‖c‖ := by
        intro c
        rw [Prod.norm_def]
        simp only [Real.norm_eq_abs]
        have hsq := hι_norm_sq c
        have hm_nonneg : 0 ≤ max |c.1| |c.2| := le_trans (abs_nonneg c.1) (le_max_left _ _)
        have hm1 : |c.1| ^ 2 ≤ ‖ι c‖ ^ 2 := by rw [sq_abs]; linarith [sq_nonneg c.2]
        have hm2 : |c.2| ^ 2 ≤ ‖ι c‖ ^ 2 := by rw [sq_abs]; linarith [sq_nonneg c.1]
        have hc1_le : |c.1| ≤ ‖ι c‖ := by nlinarith [norm_nonneg (ι c), abs_nonneg c.1]
        have hc2_le : |c.2| ≤ ‖ι c‖ := by nlinarith [norm_nonneg (ι c), abs_nonneg c.2]
        have hm_le : max |c.1| |c.2| ≤ ‖ι c‖ := max_le hc1_le hc2_le
        have hc1_sq : c.1 ^ 2 ≤ (max |c.1| |c.2|) ^ 2 := by
          rw [← sq_abs c.1]; nlinarith [le_max_left |c.1| |c.2|, abs_nonneg c.1]
        have hc2_sq : c.2 ^ 2 ≤ (max |c.1| |c.2|) ^ 2 := by
          rw [← sq_abs c.2]; nlinarith [le_max_right |c.1| |c.2|, abs_nonneg c.2]
        refine ⟨hm_le, ?_⟩
        have hsq_4 : ‖ι c‖ ^ 2 ≤ (2 * max |c.1| |c.2|) ^ 2 := by
          nlinarith [sq_nonneg (max |c.1| |c.2|)]
        nlinarith [norm_nonneg (ι c), hm_nonneg]
      have huι_ne : ∀ c : ℝ × ℝ, u₁ + ι c ≠ 0 := by
        intro c hc0
        have h := congrArg (inner ℝ u₁) hc0
        rw [inner_add_right, hu₁_in, hι_orth c, inner_zero_right] at h
        norm_num at h
      have huι_nrm_inj : ∀ {c₁ c₂ : ℝ × ℝ},
          nrm (u₁ + ι c₁) = nrm (u₁ + ι c₂) → c₁ = c₂ := by
        intro c₁ c₂ hEq
        have hn1_pos : 0 < ‖u₁ + ι c₁‖ := norm_pos_iff.mpr (huι_ne c₁)
        have hn2_pos : 0 < ‖u₁ + ι c₂‖ := norm_pos_iff.mpr (huι_ne c₂)
        have huι_in : ∀ c : ℝ × ℝ, inner ℝ u₁ (u₁ + ι c) = 1 :=
          fun c => by rw [inner_add_right, hu₁_in, hι_orth c, add_zero]
        have hin := congrArg (inner ℝ u₁) hEq
        dsimp only [nrm] at hin
        rw [inner_smul_right, inner_smul_right, huι_in c₁, huι_in c₂, mul_one, mul_one] at hin
        have hn_eq : ‖u₁ + ι c₁‖ = ‖u₁ + ι c₂‖ := inv_injective hin
        have hvec_eq : u₁ + ι c₁ = u₁ + ι c₂ := by
          have hsc := congrArg (‖u₁ + ι c₁‖ • ·) hEq
          dsimp only [nrm] at hsc
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hn1_pos), one_smul, hn_eq,
              smul_smul, mul_inv_cancel₀ (ne_of_gt hn2_pos), one_smul] at hsc
          exact hsc
        have hι_eq : ι c₁ = ι c₂ := add_left_cancel hvec_eq
        have h1 := congrArg (inner ℝ e₁) hι_eq
        have h2 := congrArg (inner ℝ e₂) hι_eq
        simp only [ι, inner_add_right, inner_smul_right, real_inner_comm e₁ e₂,
          he₁_in, he₂_in, he₁e₂] at h1 h2
        exact Prod.ext (by linarith) (by linarith)

      obtain ⟨δ₀, Φ₃, _, hδ₀_pos, _, hCont_Φ₃, hHom_Φ₃, hBall_Φ₃, _, _⟩ :=
        hLocalCone cones₀ F_til u₁ 1 zero_lt_one
          (by rw [← hConesUniv]; exact Set.subset_univ _) hConesAff
      let Φ : ℝ × ℝ → R3 := fun c => Φ₃ (ι c)
      have hCont_Φ : Continuous Φ := hCont_Φ₃.comp hCont_ι
      have hHom_Φ : ∀ t : ℝ, 0 ≤ t → ∀ c : ℝ × ℝ, Φ (t • c) = t • Φ c := by
        intro t ht c; dsimp only [Φ]; rw [hι_smul, hHom_Φ₃ t ht]
      have hΦ_0 : Φ 0 = 0 := by simpa using hHom_Φ 0 le_rfl 0
      have hΦ_eq : ∀ {c : ℝ × ℝ}, ‖ι c‖ ≤ δ₀ → F_til (u₁ + ι c) = w₁ + Φ c := by
        intro c hc
        exact hBall_Φ₃ (ι c) (by simpa [Metric.mem_closedBall, dist_zero_right] using hc)

      have hCont_vΦ : Continuous (fun c : ℝ × ℝ => inner ℝ v₁ (Φ c)) :=
        continuous_const.inner hCont_Φ
      have hvΦ_0 : inner ℝ v₁ (Φ 0) = 0 := by rw [hΦ_0, inner_zero_right]
      obtain ⟨δ₁, hδ₁_pos, hBall_δ₁⟩ :=
        Metric.isOpen_iff.mp
          (isOpen_lt (hCont_vΦ.abs) continuous_const)
          (0 : ℝ × ℝ)
          (show |inner ℝ v₁ (Φ 0)| < ‖w₁‖ / 2 by rw [hvΦ_0, abs_zero]; linarith)
      let δ : ℝ := min δ₀ (δ₁ / 2)
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
      have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
      have hδ_vΦ : ∀ {c : ℝ × ℝ}, ‖ι c‖ ≤ δ → |inner ℝ v₁ (Φ c)| ≤ ‖w₁‖ / 2 := by
        intro c hc
        have hdist : dist c 0 < δ₁ := by
          rw [dist_zero_right]
          exact lt_of_le_of_lt ((hι_bound c).1.trans hc)
            (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        exact le_of_lt (hBall_δ₁ hdist)

      let ψ : ℝ × ℝ → ℝ × ℝ := fun c => (inner ℝ f₁ (Φ c), inner ℝ f₂ (Φ c))
      have hCont_ψ : Continuous ψ :=
        (continuous_const.inner hCont_Φ).prodMk (continuous_const.inner hCont_Φ)
      have hHom_ψ : ∀ t : ℝ, 0 ≤ t → ∀ c : ℝ × ℝ, ψ (t • c) = t • ψ c := by
        intro t ht c
        dsimp only [ψ, Prod.smul_mk, smul_eq_mul]
        rw [hHom_Φ t ht c, inner_smul_right, inner_smul_right]
      have hDecomp_wΦ : ∀ (s : ℝ) (c : ℝ × ℝ), 0 ≤ s →
          w₁ + Φ (s • c) =
            (‖w₁‖ + s * inner ℝ v₁ (Φ c)) • v₁ +
            (s * (ψ c).1) • f₁ +
            (s * (ψ c).2) • f₂ := by
        intro s c hs
        have hw₁_v₁ : inner ℝ v₁ w₁ = ‖w₁‖ := by
          calc inner ℝ v₁ w₁ = inner ℝ v₁ (‖w₁‖ • v₁) := congrArg (inner ℝ v₁) hw₁_eq
            _ = ‖w₁‖ := by rw [inner_smul_right, hv₁_in, mul_one]
        have hw₁_f₁ : inner ℝ f₁ w₁ = 0 := by
          calc inner ℝ f₁ w₁ = inner ℝ f₁ (‖w₁‖ • v₁) := congrArg (inner ℝ f₁) hw₁_eq
            _ = 0 := by rw [inner_smul_right, real_inner_comm v₁ f₁, hvf₁, mul_zero]
        have hw₁_f₂ : inner ℝ f₂ w₁ = 0 := by
          calc inner ℝ f₂ w₁ = inner ℝ f₂ (‖w₁‖ • v₁) := congrArg (inner ℝ f₂) hw₁_eq
            _ = 0 := by rw [inner_smul_right, real_inner_comm v₁ f₂, hvf₂, mul_zero]
        have hp := hParseval_v (w₁ + Φ (s • c))
        rw [inner_add_right, inner_add_right, inner_add_right,
            hw₁_v₁, hw₁_f₁, hw₁_f₂, zero_add, zero_add] at hp
        conv_rhs at hp =>
          rw [hHom_Φ s hs c, inner_smul_right, inner_smul_right, inner_smul_right]
        exact hp

      have hScaledEq : ∀ c₁ c₂ : ℝ × ℝ, ψ c₁ = ψ c₂ →
          ∃ s₁ : ℝ, 0 < s₁ ∧ ∃ s₂ : ℝ, 0 < s₂ ∧ s₁ • c₁ = s₂ • c₂ := by
        intro c₁ c₂ hψeq
        let q := ψ c₁
        let a₁ := inner ℝ v₁ (Φ c₁)
        let a₂ := inner ℝ v₁ (Φ c₂)
        let B_den : ℝ := max (max ((‖ι c₁‖ + 1) / δ) ((2 * ‖ι c₂‖ + 1) / δ))
          (2 * |a₁ - a₂| / ‖w₁‖ + 1)
        have hB_pos : 0 < B_den :=
          lt_of_lt_of_le (by positivity : 0 < 2 * |a₁ - a₂| / ‖w₁‖ + 1) (le_max_right _ _)
        let s₁ : ℝ := 1 / B_den
        have hs₁_pos : 0 < s₁ := div_pos one_pos hB_pos
        have hs₁_B1 : (‖ι c₁‖ + 1) / δ ≤ B_den :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have hs₁_B2 : (2 * ‖ι c₂‖ + 1) / δ ≤ B_den :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        have hs₁_B3 : 2 * |a₁ - a₂| / ‖w₁‖ + 1 ≤ B_den := le_max_right _ _
        have hs₁_c₁ : s₁ * ‖ι c₁‖ ≤ δ := by
          have h1 : s₁ * ((‖ι c₁‖ + 1) / δ) ≤ 1 := by
            dsimp only [s₁]; rw [one_div_mul_eq_div]; exact (div_le_one hB_pos).mpr hs₁_B1
          have h2 : s₁ * ((‖ι c₁‖ + 1) / δ) * δ ≤ 1 * δ :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
          rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hδ_pos), one_mul] at h2
          linarith
        have hs₁_2c₂ : 2 * s₁ * ‖ι c₂‖ ≤ δ := by
          have h1 : s₁ * ((2 * ‖ι c₂‖ + 1) / δ) ≤ 1 := by
            dsimp only [s₁]; rw [one_div_mul_eq_div]; exact (div_le_one hB_pos).mpr hs₁_B2
          have h2 : s₁ * ((2 * ‖ι c₂‖ + 1) / δ) * δ ≤ 1 * δ :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
          rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hδ_pos), one_mul] at h2
          linarith
        have hs₁_diff : s₁ * |a₁ - a₂| ≤ ‖w₁‖ / 2 := by
          have h1 : s₁ * (2 * |a₁ - a₂| / ‖w₁‖) ≤ 1 := by
            dsimp only [s₁]; rw [one_div_mul_eq_div]
            exact (div_le_one hB_pos).mpr (by linarith)
          have h2 : s₁ * (2 * |a₁ - a₂| / ‖w₁‖) * ‖w₁‖ ≤ 1 * ‖w₁‖ :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hw₁_pos)
          rw [mul_assoc, div_mul_cancel₀ _ hw₁_ne, one_mul] at h2
          linarith
        let D : ℝ := ‖w₁‖ + s₁ * (a₁ - a₂)
        have hD_ge : ‖w₁‖ / 2 ≤ D := by
          have habs : -(a₁ - a₂) ≤ |a₁ - a₂| := neg_le_abs _
          dsimp only [D]; nlinarith
        have hD_pos : 0 < D := by linarith
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        let s₂ : ℝ := s₁ * ‖w₁‖ / D
        have hs₂_pos : 0 < s₂ := div_pos (mul_pos hs₁_pos hw₁_pos) hD_pos
        have hs₂_le : s₂ ≤ 2 * s₁ := by
          dsimp only [s₂]
          rw [div_le_iff₀ hD_pos]
          nlinarith
        have hs₂_c₂ : s₂ * ‖ι c₂‖ ≤ δ :=
          le_trans (mul_le_mul_of_nonneg_right hs₂_le (norm_nonneg _)) hs₁_2c₂
        have hι1_le : ‖ι (s₁ • c₁)‖ ≤ δ := by
          rw [hι_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hs₁_pos)]; exact hs₁_c₁
        have hι2_le : ‖ι (s₂ • c₂)‖ ≤ δ := by
          rw [hι_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hs₂_pos)]; exact hs₂_c₂
        let M₁ : ℝ := ‖w₁‖ + s₁ * a₁
        let M₂ : ℝ := ‖w₁‖ + s₂ * a₂
        have hM₁_pos : 0 < M₁ := by
          have h := (abs_le.mp (hδ_vΦ hι1_le)).1
          rw [hHom_Φ s₁ (le_of_lt hs₁_pos) c₁, inner_smul_right] at h
          dsimp only [M₁, a₁]; linarith
        have hM₂_pos : 0 < M₂ := by
          have h := (abs_le.mp (hδ_vΦ hι2_le)).1
          rw [hHom_Φ s₂ (le_of_lt hs₂_pos) c₂, inner_smul_right] at h
          dsimp only [M₂, a₂]; linarith
        have hCross : M₂ * s₁ = M₁ * s₂ := by
          have hs₂D : s₂ * D = s₁ * ‖w₁‖ := div_mul_cancel₀ _ hD_ne
          have hEqD : M₂ * s₁ * D = M₁ * s₂ * D := by
            dsimp only [M₁, M₂, D] at hs₂D ⊢
            nlinarith
          exact mul_right_cancel₀ hD_ne hEqD
        have hF_col : M₂ • F_til (u₁ + ι (s₁ • c₁)) = M₁ • F_til (u₁ + ι (s₂ • c₂)) := by
          rw [hΦ_eq (le_trans hι1_le hδ_le0), hΦ_eq (le_trans hι2_le hδ_le0),
              hDecomp_wΦ s₁ c₁ (le_of_lt hs₁_pos), hDecomp_wΦ s₂ c₂ (le_of_lt hs₂_pos),
              ← hψeq]
          change M₂ • (M₁ • v₁ + (s₁ * q.1) • f₁ + (s₁ * q.2) • f₂) =
                 M₁ • (M₂ • v₁ + (s₂ * q.1) • f₁ + (s₂ * q.2) • f₂)
          simp only [smul_add, smul_smul]
          have hq1 : M₂ * (s₁ * q.1) = M₁ * (s₂ * q.1) := by
            rw [← mul_assoc, hCross, mul_assoc]
          have hq2 : M₂ * (s₁ * q.2) = M₁ * (s₂ * q.2) := by
            rw [← mul_assoc, hCross, mul_assoc]
          rw [mul_comm M₂ M₁, hq1, hq2]
        have hnrmF : nrm (F_til (u₁ + ι (s₁ • c₁))) = nrm (F_til (u₁ + ι (s₂ • c₂))) := by
          rw [← hnrm_scale hM₂_pos, hF_col, hnrm_scale hM₁_pos]
        have hg_eq : g (nrm (u₁ + ι (s₁ • c₁))) = g (nrm (u₁ + ι (s₂ • c₂))) := by
          rw [hg_nrm (huι_ne _), hg_nrm (huι_ne _), hnrmF]
        have hnrm_u : nrm (u₁ + ι (s₁ • c₁)) = nrm (u₁ + ι (s₂ • c₂)) :=
          hInj_g (hnrm_S2 (huι_ne _)) (hnrm_S2 (huι_ne _)) hg_eq
        exact ⟨s₁, hs₁_pos, s₂, hs₂_pos, huι_nrm_inj hnrm_u⟩

      have hψ_zero_iff : ∀ {c : ℝ × ℝ}, ψ c = 0 → c = 0 := by
        intro c hc0
        have h0 : ψ 0 = 0 := by simpa using hHom_ψ 0 le_rfl 0
        obtain ⟨s₁, hs₁, s₂, _, hsc⟩ := hScaledEq c 0 (hc0.trans h0.symm)
        rw [smul_zero] at hsc
        exact (smul_eq_zero.mp hsc).resolve_left (ne_of_gt hs₁)
      have hInj_ψ : Function.Injective ψ := by
        intro c₁ c₂ hψeq
        by_cases hc₁ : c₁ = 0
        · subst hc₁
          have h0 : ψ 0 = 0 := by simpa using hHom_ψ 0 le_rfl 0
          exact (hψ_zero_iff (hψeq.symm.trans h0)).symm
        · have hq_ne : ψ c₁ ≠ 0 := fun h0 => hc₁ (hψ_zero_iff h0)
          obtain ⟨s₁, hs₁, s₂, hs₂, hsc⟩ := hScaledEq c₁ c₂ hψeq
          have hψsc : s₁ • ψ c₁ = s₂ • ψ c₁ := by
            calc s₁ • ψ c₁ = ψ (s₁ • c₁) := (hHom_ψ s₁ (le_of_lt hs₁) c₁).symm
              _ = ψ (s₂ • c₂) := by rw [hsc]
              _ = s₂ • ψ c₂ := hHom_ψ s₂ (le_of_lt hs₂) c₂
              _ = s₂ • ψ c₁ := by rw [hψeq]
          have hs_eq : s₁ = s₂ := by
            have h1 : (s₁ - s₂) * (ψ c₁).1 = 0 := by
              have := congrArg Prod.fst hψsc; dsimp at this; linarith
            have h2 : (s₁ - s₂) * (ψ c₁).2 = 0 := by
              have := congrArg Prod.snd hψsc; dsimp at this; linarith
            rcases mul_eq_zero.mp h1 with hd | hq1
            · linarith
            · rcases mul_eq_zero.mp h2 with hd | hq2
              · linarith
              · exact False.elim (hq_ne (Prod.ext hq1 hq2))
          rw [hs_eq] at hsc
          exact smul_right_injective (ℝ × ℝ) (ne_of_gt hs₂) hsc

      have hSurj_ψ : Function.Surjective ψ := hSurj2D ψ hCont_ψ hInj_ψ hHom_ψ

      let S_sq : Set (ℝ × ℝ) := Metric.sphere (0 : ℝ × ℝ) 1
      have hComp_Ssq : IsCompact S_sq := isCompact_sphere (0 : ℝ × ℝ) 1
      have hNe_Ssq : S_sq.Nonempty := ⟨(1, 0), by simp [S_sq]⟩
      obtain ⟨c_min, hc_min_S, hMin_ψ⟩ :=
        hComp_Ssq.exists_isMinOn hNe_Ssq (continuous_norm.comp hCont_ψ).continuousOn
      let μ₁ : ℝ := ‖ψ c_min‖
      have hμ₁_pos : 0 < μ₁ := by
        have hc_ne : c_min ≠ 0 := by
          intro h0; rw [h0] at hc_min_S; simp [S_sq] at hc_min_S
        exact norm_pos_iff.mpr (fun h0 => hc_ne (hInj_ψ (h0.trans (by simpa using (hHom_ψ 0 le_rfl 0).symm))))
      have hμ₁_bound : ∀ c : ℝ × ℝ, μ₁ * ‖c‖ ≤ ‖ψ c‖ := by
        intro c
        by_cases hc : c = 0
        · subst hc; simp [show ψ 0 = 0 by simpa using hHom_ψ 0 le_rfl 0]
        · have hnc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          have hunit : ‖c‖⁻¹ • c ∈ S_sq := by
            rw [mem_sphere_zero_iff_norm, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnc_pos)),
                inv_mul_cancel₀ (ne_of_gt hnc_pos)]
          have hle : μ₁ ≤ ‖ψ (‖c‖⁻¹ • c)‖ := isMinOn_iff.mp hMin_ψ _ hunit
          rw [hHom_ψ ‖c‖⁻¹ (inv_nonneg.mpr (le_of_lt hnc_pos)) c, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnc_pos))] at hle
          have hle' : ‖c‖ * μ₁ ≤ ‖ψ c‖ := (le_inv_mul_iff₀ hnc_pos).mp hle
          linarith

      let η₁ : ℝ := min (1 / 2) (μ₁ * δ / (8 * ‖w₁‖))
      have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (div_pos (mul_pos hμ₁_pos hδ_pos) (by positivity))
      refine ⟨η₁, hη₁_pos, ?_⟩
      rintro v ⟨hv_S2, hv_ball⟩
      have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_S2
      have hdist_lt : ‖v - v₁‖ < η₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hv_ball
      have hη₁_le1 : η₁ ≤ 1 / 2 := min_le_left _ _
      have hη₁_le2 : η₁ ≤ μ₁ * δ / (8 * ‖w₁‖) := min_le_right _ _

      let α : ℝ := inner ℝ v₁ v
      let β₁ : ℝ := inner ℝ f₁ v
      let β₂ : ℝ := inner ℝ f₂ v
      have hα_gt : 1 / 2 < α := by
        have h1 : α = 1 + inner ℝ v₁ (v - v₁) := by
          dsimp only [α]
          calc inner ℝ v₁ v = inner ℝ v₁ (v₁ + (v - v₁)) := by rw [add_sub_cancel]
            _ = 1 + inner ℝ v₁ (v - v₁) := by rw [inner_add_right, hv₁_in]
        have hcs : |inner ℝ v₁ (v - v₁)| ≤ ‖v - v₁‖ := by
          calc |inner ℝ v₁ (v - v₁)| ≤ ‖v₁‖ * ‖v - v₁‖ := abs_real_inner_le_norm v₁ (v - v₁)
            _ = ‖v - v₁‖ := by rw [hv₁_norm, one_mul]
        linarith [(abs_le.mp hcs).1]
      have hα_pos : 0 < α := by linarith
      have hβ₁_le : |β₁| ≤ η₁ := by
        have h1 : β₁ = inner ℝ f₁ (v - v₁) := by
          dsimp only [β₁]; rw [inner_sub_right, real_inner_comm v₁ f₁, hvf₁, sub_zero]
        rw [h1]
        calc |inner ℝ f₁ (v - v₁)| ≤ ‖f₁‖ * ‖v - v₁‖ := abs_real_inner_le_norm _ _
          _ = ‖v - v₁‖ := by rw [hf₁_n, one_mul]
          _ ≤ η₁ := le_of_lt hdist_lt
      have hβ₂_le : |β₂| ≤ η₁ := by
        have h1 : β₂ = inner ℝ f₂ (v - v₁) := by
          dsimp only [β₂]; rw [inner_sub_right, real_inner_comm v₁ f₂, hvf₂, sub_zero]
        rw [h1]
        calc |inner ℝ f₂ (v - v₁)| ≤ ‖f₂‖ * ‖v - v₁‖ := abs_real_inner_le_norm _ _
          _ = ‖v - v₁‖ := by rw [hf₂_n, one_mul]
          _ ≤ η₁ := le_of_lt hdist_lt

      let y : ℝ × ℝ := (β₁ / α, β₂ / α)
      have hy_norm : ‖y‖ ≤ 2 * η₁ := by
        rw [Prod.norm_def]
        simp only [Real.norm_eq_abs, y]
        refine max_le ?_ ?_
        · rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]; nlinarith
        · rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]; nlinarith
      obtain ⟨c₀, hc₀_ψ⟩ := hSurj_ψ y
      have hc₀_ι : ‖ι c₀‖ ≤ δ / (2 * ‖w₁‖) := by
        have h1 : μ₁ * ‖c₀‖ ≤ 2 * η₁ := (hμ₁_bound c₀).trans (hc₀_ψ ▸ hy_norm)
        have h2 : 2 * ‖c₀‖ ≤ 4 * η₁ / μ₁ := (le_div_iff₀ hμ₁_pos).mpr (by linarith)
        calc ‖ι c₀‖ ≤ 2 * ‖c₀‖ := (hι_bound c₀).2
          _ ≤ 4 * η₁ / μ₁ := h2
          _ ≤ 4 * (μ₁ * δ / (8 * ‖w₁‖)) / μ₁ := by gcongr
          _ = δ / (2 * ‖w₁‖) := by field_simp [ne_of_gt hμ₁_pos, hw₁_ne]; ring

      let a₀ : ℝ := inner ℝ v₁ (Φ c₀)
      have ha₀_abs : |a₀| ≤ 1 / 4 := by
        have htest_ι : ‖ι ((2 * ‖w₁‖) • c₀)‖ ≤ δ := by
          rw [hι_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
          calc 2 * ‖w₁‖ * ‖ι c₀‖ ≤ 2 * ‖w₁‖ * (δ / (2 * ‖w₁‖)) :=
                mul_le_mul_of_nonneg_left hc₀_ι (by positivity)
            _ = δ := by field_simp [hw₁_ne]
        have hv_test := hδ_vΦ htest_ι
        rw [hHom_Φ (2 * ‖w₁‖) (by positivity) c₀, inner_smul_right,
            abs_mul, abs_of_pos (by positivity : 0 < 2 * ‖w₁‖)] at hv_test
        have : 2 * ‖w₁‖ * |a₀| ≤ ‖w₁‖ / 2 := hv_test
        nlinarith
      have h1a₀_pos : 0 < 1 - a₀ := by linarith [(abs_le.mp ha₀_abs).2]
      have h1a₀_ge : 1 / 2 ≤ 1 - a₀ := by linarith [(abs_le.mp ha₀_abs).2]
      let s : ℝ := ‖w₁‖ / (1 - a₀)
      have hs_pos : 0 < s := div_pos hw₁_pos h1a₀_pos
      have hs_le : s ≤ 2 * ‖w₁‖ := by
        dsimp only [s]; rw [div_le_iff₀ h1a₀_pos]; nlinarith
      have hs_ι : ‖ι (s • c₀)‖ ≤ δ := by
        rw [hι_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        calc s * ‖ι c₀‖ ≤ 2 * ‖w₁‖ * (δ / (2 * ‖w₁‖)) :=
              mul_le_mul hs_le hc₀_ι (norm_nonneg _) (by positivity)
          _ = δ := by field_simp [hw₁_ne]
      have hs_eq : ‖w₁‖ + s * a₀ = s := by
        dsimp only [s]; field_simp [ne_of_gt h1a₀_pos]; ring
      have hF_dir : F_til (u₁ + ι (s • c₀)) = (s / α) • v := by
        rw [hΦ_eq (le_trans hs_ι hδ_le0), hDecomp_wΦ s c₀ (le_of_lt hs_pos), hc₀_ψ]
        change (‖w₁‖ + s * a₀) • v₁ + (s * (β₁ / α)) • f₁ + (s * (β₂ / α)) • f₂ = (s / α) • v
        rw [hs_eq]
        conv_rhs => rw [hParseval_v v]
        change s • v₁ + (s * (β₁ / α)) • f₁ + (s * (β₂ / α)) • f₂ =
               (s / α) • (α • v₁ + β₁ • f₁ + β₂ • f₂)
        simp only [smul_add, smul_smul]
        have hα_ne : α ≠ 0 := ne_of_gt hα_pos
        have h1 : s = s / α * α := (div_mul_cancel₀ s hα_ne).symm
        have h2 : s * (β₁ / α) = s / α * β₁ := by ring
        have h3 : s * (β₂ / α) = s / α * β₂ := by ring
        rw [← h1, h2, h3]
      refine ⟨nrm (u₁ + ι (s • c₀)), hnrm_S2 (huι_ne _), ?_⟩
      rw [hg_nrm (huι_ne _), hF_dir, hnrm_scale (div_pos hs_pos hα_pos), hnrm_unit hv_S2]

    have hPreconn_S2 : IsPreconnected S2 := by
      refine isPreconnected_sphere ?_ (0 : R3) 1
      rw [← Module.finrank_eq_rank ℝ R3, finrank_euclideanSpace_fin]
      norm_num
    let η_fn : R3 → ℝ := fun v =>
      if hv : v ∈ A then Classical.choose (hRelOpen_A v hv) else 0
    have hη_spec : ∀ v (hv : v ∈ A),
        0 < η_fn v ∧ S2 ∩ Metric.ball v (η_fn v) ⊆ A := by
      intro v hv
      dsimp only [η_fn]
      simp only [hv, ↓reduceDIte]
      exact Classical.choose_spec (hRelOpen_A v hv)
    let U_amb : Set R3 := ⋃ v ∈ A, Metric.ball v (η_fn v)
    have hOpen_Uamb : IsOpen U_amb :=
      isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    have hUnion_S2 : S2 ⊆ U_amb ∪ Aᶜ := by
      intro u hu
      by_cases huA : u ∈ A
      · exact Or.inl (Set.mem_biUnion huA (Metric.mem_ball_self (hη_spec u huA).1))
      · exact Or.inr huA
    have hEmpty_S2 : S2 ∩ (U_amb ∩ Aᶜ) = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨huS, huU, huAc⟩
      rcases Set.mem_iUnion₂.mp huU with ⟨v, hvA, huv⟩
      exact huAc ((hη_spec v hvA).2 ⟨huS, huv⟩)
    let e_north : R3 := BraidClosure.mkR3 1 0 0
    have he_north_S2 : e_north ∈ S2 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖e_north‖ ^ 2 = 1 := by rw [hNormSqApply]; simp [e_north, BraidClosure.mkR3]
      nlinarith [norm_nonneg e_north]
    have hA_eq_S2 : A = S2 := by
      refine Set.Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact hg_S2 u hu) ?_
      rcases isPreconnected_iff_subset_of_disjoint.mp hPreconn_S2
          U_amb Aᶜ hOpen_Uamb hClosed_A.isOpen_compl hUnion_S2 hEmpty_S2 with hSubU | hSubAc
      · intro u hu
        rcases Set.mem_iUnion₂.mp (hSubU hu) with ⟨v, hvA, huv⟩
        exact (hη_spec v hvA).2 ⟨hu, huv⟩
      · exfalso
        have hg_in_A : g e_north ∈ A := Set.mem_image_of_mem g he_north_S2
        exact hSubAc (hg_S2 e_north he_north_S2) hg_in_A

    obtain ⟨u_min, hu_min_S2, hMin_Ftil⟩ :=
      hComp_S2.exists_isMinOn ⟨e_north, he_north_S2⟩
        (continuous_norm.comp hCont_Ftil).continuousOn
    let m₀ : ℝ := ‖F_til u_min‖
    have hm₀_pos : 0 < m₀ := by
      have hu_n : ‖u_min‖ = 1 := mem_sphere_zero_iff_norm.mp hu_min_S2
      exact norm_pos_iff.mpr (hFtil_ne (fun h0 => by rw [h0, norm_zero] at hu_n; norm_num at hu_n))
    refine ⟨r * m₀, mul_pos hr_pos hm₀_pos, ?_⟩
    intro y hy_ball
    by_cases hy0 : y = F x₀
    · exact hy0 ▸ Set.mem_image_of_mem F hx₀_int
    · have hdy_ne : y - F x₀ ≠ 0 := sub_ne_zero.mpr hy0
      have hdy_pos : 0 < ‖y - F x₀‖ := norm_pos_iff.mpr hdy_ne
      have hdy_lt : ‖y - F x₀‖ < r * m₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      have hw_hat_A : nrm (y - F x₀) ∈ A := hA_eq_S2.symm ▸ hnrm_S2 hdy_ne
      rcases hw_hat_A with ⟨u_star, hu_star_S2, hg_star⟩
      have hu_star_n : ‖u_star‖ = 1 := mem_sphere_zero_iff_norm.mp hu_star_S2
      have hm₀_le : m₀ ≤ ‖F_til u_star‖ := isMinOn_iff.mp hMin_Ftil u_star hu_star_S2
      have hFu_pos : 0 < ‖F_til u_star‖ := lt_of_lt_of_le hm₀_pos hm₀_le
      let t : ℝ := ‖y - F x₀‖ / ‖F_til u_star‖
      have ht_pos : 0 < t := div_pos hdy_pos hFu_pos
      have ht_lt_r : t < r := by
        dsimp only [t]
        rw [div_lt_iff₀ hFu_pos]
        exact lt_of_lt_of_le hdy_lt (mul_le_mul_of_nonneg_left hm₀_le (le_of_lt hr_pos))
      have htu_cb : t • u_star ∈ Metric.closedBall (0 : R3) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos), hu_star_n, mul_one]
        exact le_of_lt ht_lt_r
      have hx_int : x₀ + t • u_star ∈ interior X := by
        refine hCB_int ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using htu_cb) hr_le
      refine ⟨x₀ + t • u_star, hx_int, ?_⟩
      rw [hBall_Ftil (t • u_star) htu_cb, hHom_Ftil t (le_of_lt ht_pos) u_star]
      have hF_dir : t • F_til u_star = y - F x₀ := by
        calc t • F_til u_star
            = ‖y - F x₀‖ • (‖F_til u_star‖⁻¹ • F_til u_star) := by
                dsimp only [t]; rw [div_eq_mul_inv, smul_smul]
          _ = ‖y - F x₀‖ • g u_star := rfl
          _ = ‖y - F x₀‖ • nrm (y - F x₀) := by rw [hg_star]
          _ = y - F x₀ := by
                dsimp only [nrm]
                rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hdy_pos), one_smul]
      rw [hF_dir, add_sub_cancel]

  clear hSurj2D

  
  
  
  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab q hq
    dsimp only [polyCellSet, Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ q.1 x + b * inner ℝ q.1 y
        ≤ a * q.2 + b * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx q hq) ha)
            (mul_le_mul_of_nonneg_left (hy q hq) hb)
      _ = (a + b) * q.2 := by ring
      _ = q.2 := by rw [hab, one_mul]

  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

  have hEmptyCellsUnion : ∀ L : List PolyCell3,
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq, interior_empty]
    | cons H Hs ih =>
      intro hEmp
      have hH0 : interior (polyCellSet H) = ∅ := hEmp H List.mem_cons_self
      have hHs0 : interior {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} = ∅ :=
        ih (fun H' hH' => hEmp H' (List.mem_cons_of_mem _ hH'))
      have hEq : {x : R3 | ∃ H' ∈ (H :: Hs), x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
        ext x; simp
      rw [hEq]
      let U := interior (polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'})
      have hSubH : U ⊆ polyCellSet H := by
        intro z hz
        by_contra hz_not
        have hSubHs : U \ polyCellSet H ⊆ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
          intro w ⟨hwU, hw_not⟩
          rcases interior_subset hwU with hwH | hwHs
          · exact absurd hwH hw_not
          · exact hwHs
        have hz_Hs : z ∈ interior {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} :=
          interior_maximal hSubHs (isOpen_interior.sdiff (hCellClosed H)) ⟨hz, hz_not⟩
        rw [hHs0] at hz_Hs
        exact hz_Hs
      exact Set.Subset.antisymm (hH0 ▸ interior_maximal hSubH isOpen_interior) (Set.empty_subset _)

  have hCellRegClosed : ∀ {H : PolyCell3},
      (interior (polyCellSet H)).Nonempty →
      polyCellSet H ⊆ closure (interior (polyCellSet H)) := by
    intro H hne
    rw [(hCellConvex H).closure_interior_eq_closure_of_nonempty_interior hne,
        (hCellClosed H).closure_eq]

  have hFilterNonemptyEq : ∀ {S : Set R3} (L : List PolyCell3),
      S ⊆ closure (interior S) →
      S = {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} →
      S = {x : R3 | ∃ H ∈ L.filter (fun H => decide (interior (polyCellSet H)).Nonempty),
            x ∈ polyCellSet H} := by
    intro S L hReg hSEq
    let L_pos := L.filter (fun H => decide (interior (polyCellSet H)).Nonempty)
    let L_zero := L.filter (fun H => !decide (interior (polyCellSet H)).Nonempty)
    let U_pos : Set R3 := {x : R3 | ∃ H ∈ L_pos, x ∈ polyCellSet H}
    let U_zero : Set R3 := {x : R3 | ∃ H ∈ L_zero, x ∈ polyCellSet H}
    have hClosedPos : IsClosed U_pos := hUnionClosed L_pos
    have hZeroInt : interior U_zero = ∅ := by
      refine hEmptyCellsUnion L_zero ?_
      intro H hH
      have hNot : ¬ (interior (polyCellSet H)).Nonempty := by
        simpa [L_zero] using (List.mem_filter.mp hH).2
      exact Set.not_nonempty_iff_eq_empty.mp hNot
    have hPosSubS : U_pos ⊆ S := by
      rintro x ⟨H, hH, hxH⟩
      rw [hSEq]
      exact ⟨H, List.mem_of_mem_filter hH, hxH⟩
    have hIntSubPos : interior S ⊆ U_pos := by
      intro z hz
      by_contra hz_not
      have hG_sub : interior S \ U_pos ⊆ U_zero := by
        intro u ⟨hu_int, hu_not⟩
        have huS : u ∈ {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := hSEq ▸ interior_subset hu_int
        rcases huS with ⟨H, hH, huH⟩
        by_cases hne : (interior (polyCellSet H)).Nonempty
        · exact False.elim (hu_not ⟨H, List.mem_filter.mpr ⟨hH, decide_eq_true hne⟩, huH⟩)
        · exact ⟨H, List.mem_filter.mpr ⟨hH, by simp [hne]⟩, huH⟩
      have hz_zero : z ∈ interior U_zero :=
        interior_maximal hG_sub (isOpen_interior.sdiff hClosedPos) ⟨hz, hz_not⟩
      rw [hZeroInt] at hz_zero
      exact hz_zero
    exact Set.Subset.antisymm (hReg.trans (closure_minimal hIntSubPos hClosedPos)) hPosSubS

  have hPairwiseToFin : ∀ {L : List PolyCell3},
      L.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      ∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L hPW i j hij
    have hGet := List.pairwise_iff_getElem.mp hPW
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hGet i.val j.val i.isLt j.isLt hlt
    · exact (hGet j.val i.val j.isLt i.isLt hgt).symm

  have hStrictOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2} := by
    intro H
    induction H with
    | nil =>
      have hEq : {x : R3 | ∀ q ∈ ([] : PolyCell3), inner ℝ q.1 x < q.2} = Set.univ := by
        ext x; simp
      rw [hEq]; exact isOpen_univ
    | cons p ps ih =>
      have hEq : {x : R3 | ∀ q ∈ (p :: ps), inner ℝ q.1 x < q.2} =
          {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x < q.2} := by
        ext x; simp
      rw [hEq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  have hStrictIntEq : ∀ H : PolyCell3, (∀ q ∈ H, q.1 ≠ 0) →
      interior (polyCellSet H) = {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2} := by
    intro H hNz
    refine Set.Subset.antisymm ?_
      (interior_maximal (fun x hx q hq => le_of_lt (hx q hq)) (hStrictOpen H))
    intro x hx q hq
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hnorm : 0 < ‖q.1‖ := norm_pos_iff.mpr (hNz q hq)
    have hnorm_ne : ‖q.1‖ ≠ 0 := ne_of_gt hnorm
    let t : ℝ := ε / (2 * ‖q.1‖)
    have ht : 0 < t := div_pos hε (by linarith)
    have hInBall : x + t • q.1 ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht)]
      have hmul : t * ‖q.1‖ = ε / 2 := by dsimp only [t]; field_simp [hnorm_ne]
      linarith
    have hle : inner ℝ q.1 (x + t • q.1) ≤ q.2 := interior_subset (hBall hInBall) q hq
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < t * ‖q.1‖ ^ 2 := mul_pos ht (sq_pos_of_pos hnorm)
    linarith

  have hSepDisj : ∀ (n : R3) (c : ℝ) (S₁ S₂ : Set R3),
      n ≠ 0 →
      (∀ x ∈ S₁, inner ℝ n x ≤ c) →
      (∀ x ∈ S₂, c ≤ inner ℝ n x) →
      Disjoint (interior S₁) (interior S₂) := by
    intro n c S₁ S₂ hn hS₁ hS₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
    obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₂
    have hnorm : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hnorm_ne : ‖n‖ ≠ 0 := ne_of_gt hnorm
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    let t : ℝ := ε / (2 * ‖n‖)
    have ht : 0 < t := div_pos hε (by linarith)
    have htn : t * ‖n‖ = ε / 2 := by dsimp only [t]; field_simp [hnorm_ne]
    have hIn₁ : x + t • n ∈ Metric.ball x ε₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht), htn]
      linarith [min_le_left ε₁ ε₂]
    have hIn₂ : x - t • n ∈ Metric.ball x ε₂ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht), htn]
      linarith [min_le_right ε₁ ε₂]
    have h1 : inner ℝ n (x + t • n) ≤ c := hS₁ _ (interior_subset (hB₁ hIn₁))
    have h2 : c ≤ inner ℝ n (x - t • n) := hS₂ _ (interior_subset (hB₂ hIn₂))
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have hpos : 0 < t * ‖n‖ ^ 2 := mul_pos ht (sq_pos_of_pos hnorm)
    linarith

  let planesOfCells : List PolyCell3 → List (R3 × ℝ) := fun cells =>
    cells.flatten.filter (fun p => decide (p.1 ≠ 0))

  have hPlanesOfCells : ∀ (K : Set R3) (cells_K : List PolyCell3),
      IsPolyCellPartition K cells_K →
      (∀ p ∈ planesOfCells cells_K, p.1 ≠ 0) ∧
      (∀ y ∈ K \ interior K, ∃ p ∈ planesOfCells cells_K, inner ℝ p.1 y = p.2) := by
    intro K cells_K hPart
    refine ⟨fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2, ?_⟩
    rintro y ⟨hyK, hy_not_int⟩
    have hy' : y ∈ {z : R3 | ∃ H ∈ cells_K, z ∈ polyCellSet H} := hPart.2.2 ▸ hyK
    rcases hy' with ⟨H, hH, hyH⟩
    let H_nz : PolyCell3 := H.filter (fun p => decide (p.1 ≠ 0))
    have hEqCell : polyCellSet H_nz = polyCellSet H := by
      ext x
      constructor
      · intro hx p hp
        by_cases hp0 : p.1 = 0
        · have hy_p : inner ℝ p.1 y ≤ p.2 := hyH p hp
          rw [hp0, inner_zero_left] at hy_p ⊢
          exact hy_p
        · exact hx p (List.mem_filter.mpr ⟨hp, decide_eq_true hp0⟩)
      · intro hx p hp
        exact hx p (List.mem_of_mem_filter hp)
    have hSubK : polyCellSet H ⊆ K := fun z hz => hPart.2.2 ▸ ⟨H, hH, hz⟩
    have hy_not_Hnz : y ∉ interior (polyCellSet H_nz) := by
      intro hy_int
      rw [hEqCell] at hy_int
      exact hy_not_int (interior_mono hSubK hy_int)
    have hNzH : ∀ q ∈ H_nz, q.1 ≠ 0 :=
      fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2
    rw [hStrictIntEq H_nz hNzH] at hy_not_Hnz
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hy_not_Hnz
    rcases hy_not_Hnz with ⟨p, hp_nz, hp_ge⟩
    have hp_H : p ∈ H := List.mem_of_mem_filter hp_nz
    have hp_le : inner ℝ p.1 y ≤ p.2 := hyH p hp_H
    exact ⟨p, List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H, hH, hp_H⟩,
      (List.mem_filter.mp hp_nz).2⟩, le_antisymm hp_le hp_ge⟩

  let splitPlanes : List (R3 × ℝ) → List PolyCell3 := fun ps =>
    ps.foldr
      (fun p acc => acc.map (fun H => (p.1, p.2) :: H) ++ acc.map (fun H => (-p.1, -p.2) :: H))
      [[]]

  have hSplitProps : ∀ (ps : List (R3 × ℝ)), (∀ p ∈ ps, p.1 ≠ 0) →
      (∀ H ∈ splitPlanes ps, ∀ q ∈ H, q.1 ≠ 0) ∧
      (splitPlanes ps).Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) ∧
      (∀ H ∈ splitPlanes ps, ∀ p ∈ ps, (p.1, p.2) ∈ H ∨ (-p.1, -p.2) ∈ H) ∧
      (∀ z : R3, (∀ p ∈ ps, inner ℝ p.1 z ≠ p.2) →
        ∃ H ∈ splitPlanes ps, ∀ q ∈ H, inner ℝ q.1 z < q.2) ∧
      Set.univ = {x : R3 | ∃ H ∈ splitPlanes ps, x ∈ polyCellSet H} := by
    intro ps hNz
    induction ps with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro H hH q hq
        simp only [splitPlanes, List.foldr_nil, List.mem_singleton] at hH
        subst hH; nomatch hq
      · simp [splitPlanes]
      · intro _ _ _ hp; nomatch hp
      · intro z _
        exact ⟨[], by simp [splitPlanes], fun _ hq => nomatch hq⟩
      · ext x; simp [splitPlanes, polyCellSet]
    | cons p ps ih =>
      have hp_nz : p.1 ≠ 0 := hNz p List.mem_cons_self
      obtain ⟨ih_nz, ih_pw, ih_mem, ih_cov, ih_univ⟩ :=
        ih (fun q hq => hNz q (List.mem_cons_of_mem _ hq))
      have hSubCons : ∀ (r : R3 × ℝ) (H₀ : PolyCell3),
          polyCellSet (r :: H₀) ⊆ polyCellSet H₀ :=
        fun r H₀ x hx q hq => hx q (List.mem_cons_of_mem _ hq)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro H hH q hq
        simp only [splitPlanes, List.foldr_cons, List.mem_append, List.mem_map] at hH
        rcases hH with ⟨H₀, hH₀, rfl⟩ | ⟨H₀, hH₀, rfl⟩
        · rcases List.mem_cons.mp hq with rfl | hq₀
          · exact hp_nz
          · exact ih_nz H₀ hH₀ q hq₀
        · rcases List.mem_cons.mp hq with rfl | hq₀
          · exact neg_ne_zero.mpr hp_nz
          · exact ih_nz H₀ hH₀ q hq₀
      · change List.Pairwise _
          ((splitPlanes ps).map (fun H => (p.1, p.2) :: H) ++
           (splitPlanes ps).map (fun H => (-p.1, -p.2) :: H))
        refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
        · exact ih_pw.map _ (fun A B hD =>
            hD.mono (interior_mono (hSubCons _ A)) (interior_mono (hSubCons _ B)))
        · exact ih_pw.map _ (fun A B hD =>
            hD.mono (interior_mono (hSubCons _ A)) (interior_mono (hSubCons _ B)))
        · intro H₁ hH₁ H₂ hH₂
          rcases List.mem_map.mp hH₁ with ⟨A, _, rfl⟩
          rcases List.mem_map.mp hH₂ with ⟨B, _, rfl⟩
          refine hSepDisj p.1 p.2 _ _ hp_nz
            (fun x hx => hx (p.1, p.2) List.mem_cons_self) ?_
          intro x hx
          have hneg : inner ℝ (-p.1) x ≤ -p.2 := hx (-p.1, -p.2) List.mem_cons_self
          rw [inner_neg_left] at hneg
          linarith
      · intro H hH r hr
        simp only [splitPlanes, List.foldr_cons, List.mem_append, List.mem_map] at hH
        rcases hH with ⟨H₀, hH₀, rfl⟩ | ⟨H₀, hH₀, rfl⟩
        · rcases List.mem_cons.mp hr with rfl | hr₀
          · exact Or.inl List.mem_cons_self
          · exact (ih_mem H₀ hH₀ r hr₀).imp
              (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
        · rcases List.mem_cons.mp hr with rfl | hr₀
          · exact Or.inr List.mem_cons_self
          · exact (ih_mem H₀ hH₀ r hr₀).imp
              (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · intro z hz
        obtain ⟨H₀, hH₀, hz₀⟩ := ih_cov z (fun q hq => hz q (List.mem_cons_of_mem _ hq))
        rcases lt_or_gt_of_ne (hz p List.mem_cons_self) with hlt | hgt
        · refine ⟨(p.1, p.2) :: H₀, ?_, ?_⟩
          · simp only [splitPlanes, List.foldr_cons, List.mem_append, List.mem_map]
            exact Or.inl ⟨H₀, hH₀, rfl⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq₀
            · exact hlt
            · exact hz₀ q hq₀
        · refine ⟨(-p.1, -p.2) :: H₀, ?_, ?_⟩
          · simp only [splitPlanes, List.foldr_cons, List.mem_append, List.mem_map]
            exact Or.inr ⟨H₀, hH₀, rfl⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq₀
            · rw [inner_neg_left]; linarith
            · exact hz₀ q hq₀
      · ext x
        simp only [Set.mem_univ, true_iff, Set.mem_ofPred_eq, splitPlanes,
          List.foldr_cons, List.mem_append, List.mem_map]
        have hx₀ : x ∈ {y : R3 | ∃ H ∈ splitPlanes ps, y ∈ polyCellSet H} := ih_univ ▸ trivial
        rcases hx₀ with ⟨H₀, hH₀, hxH₀⟩
        rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
        · refine ⟨(p.1, p.2) :: H₀, Or.inl ⟨H₀, hH₀, rfl⟩, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq₀
          · exact hle
          · exact hxH₀ q hq₀
        · refine ⟨(-p.1, -p.2) :: H₀, Or.inr ⟨H₀, hH₀, rfl⟩, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq₀
          · rw [inner_neg_left]; linarith
          · exact hxH₀ q hq₀

  have hChamberPartition : ∀ (W : Set R3) (planes : List (R3 × ℝ)),
      IsClosed W →
      W ⊆ closure (interior W) →
      (∀ p ∈ planes, p.1 ≠ 0) →
      (∀ y ∈ frontier W, ∃ p ∈ planes, inner ℝ p.1 y = p.2) →
      ∃ cells_W : List PolyCell3, IsPolyCellPartition W cells_W := by
    intro W planes hClosedW hRegW hNz hFront
    obtain ⟨hChNz, hChPW, hChMem, hChCov, _⟩ := hSplitProps planes hNz
    let cells_W : List PolyCell3 :=
      (splitPlanes planes).filter
        (fun H => decide (interior (polyCellSet H) ∩ interior W).Nonempty)
    refine ⟨cells_W, ?_, hPairwiseToFin (hChPW.filter _), ?_⟩
    · intro H hH
      have hInter : (interior (polyCellSet H) ∩ interior W).Nonempty :=
        of_decide_eq_true (List.mem_filter.mp hH).2
      exact hInter.mono Set.inter_subset_left
    · let U_keep : Set R3 := {x : R3 | ∃ H ∈ cells_W, x ∈ polyCellSet H}
      have hSubW : U_keep ⊆ W := by
        rintro x ⟨H, hH, hxH⟩
        have hH_all : H ∈ splitPlanes planes := List.mem_of_mem_filter hH
        have hInter : (interior (polyCellSet H) ∩ interior W).Nonempty :=
          of_decide_eq_true (List.mem_filter.mp hH).2
        let U_H : Set R3 := interior (polyCellSet H)
        have hPreconn : IsPreconnected U_H := (hCellConvex H).interior.isPreconnected
        have hAvoidFront : ∀ z ∈ U_H, z ∉ frontier W := by
          intro z hz hzf
          obtain ⟨p, hp, hp_eq⟩ := hFront z hzf
          have hz_strict : ∀ q ∈ H, inner ℝ q.1 z < q.2 := by
            have hz' : z ∈ interior (polyCellSet H) := hz
            rwa [hStrictIntEq H (hChNz H hH_all)] at hz'
          rcases hChMem H hH_all p hp with hp_pos | hp_neg
          · linarith [hz_strict (p.1, p.2) hp_pos]
          · have hneg := hz_strict (-p.1, -p.2) hp_neg
            rw [inner_neg_left] at hneg
            linarith
        have hUnion : U_H ⊆ interior W ∪ (closure W)ᶜ := by
          intro z hz
          by_cases hcl : z ∈ closure W
          · left; by_contra hnint; exact hAvoidFront z hz ⟨hcl, hnint⟩
          · exact Or.inr hcl
        have hDisjW : Disjoint (interior W) (closure W)ᶜ := by
          rw [Set.disjoint_left]
          intro z hz hnc
          exact hnc (subset_closure (interior_subset hz))
        have hUH_sub : U_H ⊆ W :=
          (hPreconn.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
            hDisjW hUnion hInter).trans interior_subset
        exact closure_minimal hUH_sub hClosedW
          (hCellRegClosed (hInter.mono Set.inter_subset_left) hxH)
      have hClosedKeep : IsClosed U_keep := hUnionClosed cells_W
      let planeCells : List PolyCell3 :=
        planes.map (fun p => [(p.1, p.2), (-p.1, -p.2)])
      have hPlaneIntEmpty : interior {x : R3 | ∃ H ∈ planeCells, x ∈ polyCellSet H} = ∅ := by
        refine hEmptyCellsUnion planeCells ?_
        intro H hH
        rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
        have hp_nz : p.1 ≠ 0 := hNz p hp
        have hNz2 : ∀ q ∈ ([(p.1, p.2), (-p.1, -p.2)] : PolyCell3), q.1 ≠ 0 := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq2
          · exact hp_nz
          · rcases List.mem_singleton.mp hq2 with rfl
            exact neg_ne_zero.mpr hp_nz
        rw [hStrictIntEq _ hNz2]
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        have h1 : inner ℝ p.1 z < p.2 := hz (p.1, p.2) List.mem_cons_self
        have h2 : inner ℝ (-p.1) z < -p.2 :=
          hz (-p.1, -p.2) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        rw [inner_neg_left] at h2
        linarith
      have hIntW_sub : interior W ⊆ U_keep := by
        intro z hz
        by_contra hz_not
        let G_open : Set R3 := interior W \ U_keep
        have hOpenG : IsOpen G_open := isOpen_interior.sdiff hClosedKeep
        have hzG : z ∈ G_open := ⟨hz, hz_not⟩
        have hNotSubPlanes : ¬ G_open ⊆ {x : R3 | ∃ H ∈ planeCells, x ∈ polyCellSet H} := by
          intro hSubP
          have hzP : z ∈ interior {x : R3 | ∃ H ∈ planeCells, x ∈ polyCellSet H} :=
            interior_maximal hSubP hOpenG hzG
          rw [hPlaneIntEmpty] at hzP
          exact hzP
        rcases Set.not_subset.mp hNotSubPlanes with ⟨z', hz'G, hz'notP⟩
        have hz'off : ∀ p ∈ planes, inner ℝ p.1 z' ≠ p.2 := by
          intro p hp hp_eq
          refine hz'notP ⟨[(p.1, p.2), (-p.1, -p.2)], List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq2
          · exact le_of_eq hp_eq
          · rcases List.mem_singleton.mp hq2 with rfl
            rw [inner_neg_left]; linarith
        obtain ⟨H, hH_all, hz'strict⟩ := hChCov z' hz'off
        have hz'intH : z' ∈ interior (polyCellSet H) := by
          rw [hStrictIntEq H (hChNz H hH_all)]
          exact hz'strict
        have hInter_ne : (interior (polyCellSet H) ∩ interior W).Nonempty := ⟨z', hz'intH, hz'G.1⟩
        have hH_keep : H ∈ cells_W := List.mem_filter.mpr ⟨hH_all, decide_eq_true hInter_ne⟩
        exact hz'G.2 ⟨H, hH_keep, interior_subset hz'intH⟩
      exact Set.Subset.antisymm (hRegW.trans (closure_minimal hIntW_sub hClosedKeep)) hSubW

  have hContOnCellUnion : ∀ (g : R3 → R3) (L : List PolyCell3),
      (∀ H ∈ L, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn g B (polyCellSet H)) →
      ContinuousOn g {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro g L
    induction L with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact continuousOn_empty g
    | cons H Hs ih =>
      intro hL
      obtain ⟨B, hEqB⟩ := hL H List.mem_cons_self
      have hContH : ContinuousOn g (polyCellSet H) :=
        B.continuous_of_finiteDimensional.continuousOn.congr hEqB
      have hContHs := ih (fun H' hH' => hL H' (List.mem_cons_of_mem _ hH'))
      have hEq : {x : R3 | ∃ H' ∈ (H :: Hs), x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
        ext x; simp
      rw [hEq]
      exact hContH.union_of_isClosed hContHs (hCellClosed H) (hUnionClosed Hs)

  let pullPlane : (R3 →ᵃ[ℝ] R3) → R3 × ℝ → R3 × ℝ := fun B p =>
    (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0))

  have hPullPlaneIff : ∀ (B : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
      inner ℝ (pullPlane B p).1 x = inner ℝ p.1 (B x) - inner ℝ p.1 (B 0) ∧
      (inner ℝ (pullPlane B p).1 x ≤ (pullPlane B p).2 ↔ inner ℝ p.1 (B x) ≤ p.2) := by
    intro B p x
    have hBx : B x = B.linear x + B 0 := by simpa using B.map_vadd 0 x
    have h1 : inner ℝ (pullPlane B p).1 x = inner ℝ p.1 (B x) - inner ℝ p.1 (B 0) := by
      dsimp only [pullPlane]
      rw [LinearMap.adjoint_inner_left, hBx, inner_add_right]
      ring
    refine ⟨h1, ?_⟩
    dsimp only [pullPlane]
    rw [LinearMap.adjoint_inner_left, hBx, inner_add_right]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

  let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 := fun B K =>
    K.map (pullPlane B)

  have hPullbackCellSet : ∀ (B : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
      polyCellSet (pullbackCell B K) = B ⁻¹' polyCellSet K := by
    intro B K
    ext x
    simp only [polyCellSet, pullbackCell, List.mem_map, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h p hp
      exact (hPullPlaneIff B p x).2.mp (h (pullPlane B p) ⟨p, hp, rfl⟩)
    · rintro h _ ⟨p, hp, rfl⟩
      exact (hPullPlaneIff B p x).2.mpr (h p hp)

  have hAffineUpgrade : ∀ (S : Set R3) (A : R3 →ᵃ[ℝ] R3),
      (interior S).Nonempty →
      Set.InjOn A S →
      ∃ (A_inv : R3 →ᵃ[ℝ] R3) (h_hom : R3 ≃ₜ R3),
        (∀ x, h_hom x = A x) ∧
        (∀ y, h_hom.symm y = A_inv y) ∧
        (∀ x, A_inv (A x) = x) ∧
        (∀ y, A (A_inv y) = y) := by
    intro S A ⟨x₀, hx₀⟩ hInjA
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hInjLin : Function.Injective A.linear := by
      intro v₁ v₂ hLv
      by_contra hne
      let v : R3 := v₁ - v₂
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hv_norm_ne : ‖v‖ ≠ 0 := ne_of_gt hv_norm
      let t : ℝ := δ / (2 * ‖v‖)
      have ht : 0 < t := div_pos hδ (by linarith)
      have hx₀_S : x₀ ∈ S := interior_subset (hBall (Metric.mem_ball_self hδ))
      have hx₁_S : t • v + x₀ ∈ S := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht)]
        have htv : t * ‖v‖ = δ / 2 := by dsimp only [t]; field_simp [hv_norm_ne]
        linarith
      have hA_eq : A (t • v + x₀) = A x₀ := by
        have h1 : A (t • v + x₀) = A.linear (t • v) + A x₀ := by
          simpa using A.map_vadd x₀ (t • v)
        have h2 : A.linear (t • v) = 0 := by
          rw [map_smul, show v = v₁ - v₂ from rfl, map_sub, hLv, sub_self, smul_zero]
        rw [h1, h2, zero_add]
      have hEqPts : t • v + x₀ = x₀ := hInjA hx₁_S hx₀_S hA_eq
      have htv0 : t • v = 0 := by
        calc t • v = (t • v + x₀) - x₀ := (add_sub_cancel_right _ _).symm
          _ = x₀ - x₀ := by rw [hEqPts]
          _ = 0 := sub_self x₀
      rcases smul_eq_zero.mp htv0 with ht0 | hv0
      · linarith
      · exact hv_ne hv0
    let e_lin : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInjLin
    have he : ∀ x : R3, e_lin x = A.linear x := fun _ => rfl
    let A_inv : R3 →ᵃ[ℝ] R3 :=
      e_lin.symm.toAffineMap - AffineMap.const ℝ R3 (e_lin.symm (A 0))
    have hA_eq : ∀ x : R3, A x = e_lin x + A 0 := by
      intro x; simpa [he] using A.map_vadd 0 x
    have hAinv_eq : ∀ y : R3, A_inv y = e_lin.symm (y - A 0) := by
      intro y
      change e_lin.symm y - e_lin.symm (A 0) = e_lin.symm (y - A 0)
      rw [map_sub]
    have hLeft : Function.LeftInverse A_inv A := by
      intro x; rw [hAinv_eq, hA_eq, add_sub_cancel_right, e_lin.symm_apply_apply]
    have hRight : Function.RightInverse A_inv A := by
      intro y; rw [hA_eq, hAinv_eq, e_lin.apply_symm_apply, sub_add_cancel]
    exact ⟨A_inv, {
      toFun := A
      invFun := A_inv
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := A.continuous_of_finiteDimensional
      continuous_invFun := A_inv.continuous_of_finiteDimensional
    }, fun _ => rfl, fun _ => rfl, hLeft, hRight⟩

  have hPAInvAndImgPart : ∀ (X : Set R3) (F : R3 → R3),
      IsPiecewiseAffineMapOn X F →
      Set.InjOn F X →
      (∃ F_inv : R3 → R3, IsPLHomeoOn X (F '' X) F F_inv) ∧
      (∃ cells_img : List PolyCell3, IsPolyCellPartition (F '' X) cells_img) := by
    intro X F hPA_F hInjF
    have ⟨_, cells_X, hPart_X, hAff_X⟩ := hPA_F
    have hSubX : ∀ i : Fin cells_X.length, polyCellSet cells_X[i] ⊆ X :=
      fun i x hx => hPart_X.2.2 ▸ ⟨cells_X[i], List.getElem_mem _, hx⟩
    let A : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) := fun i =>
      Classical.choose (hAff_X cells_X[i] (List.getElem_mem _))
    have hEqA : ∀ i : Fin cells_X.length, Set.EqOn F (A i) (polyCellSet cells_X[i]) :=
      fun i => Classical.choose_spec (hAff_X cells_X[i] (List.getElem_mem _))
    have hUpg : ∀ i : Fin cells_X.length,
        ∃ (A_inv : R3 →ᵃ[ℝ] R3) (h_hom : R3 ≃ₜ R3),
          (∀ x, h_hom x = A i x) ∧
          (∀ y, h_hom.symm y = A_inv y) ∧
          (∀ x, A_inv (A i x) = x) ∧
          (∀ y, A i (A_inv y) = y) := by
      intro i
      exact hAffineUpgrade (polyCellSet cells_X[i]) (A i)
        (hPart_X.1 cells_X[i] (List.getElem_mem _))
        ((hInjF.mono (hSubX i)).congr (hEqA i))
    let A_inv : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hUpg i)
    let h_hom : Fin cells_X.length → (R3 ≃ₜ R3) :=
      fun i => Classical.choose (Classical.choose_spec (hUpg i))
    have hh_eq : ∀ (i : Fin cells_X.length) (x : R3), h_hom i x = A i x :=
      fun i => (Classical.choose_spec (Classical.choose_spec (hUpg i))).1
    have hh_symm : ∀ (i : Fin cells_X.length) (y : R3), (h_hom i).symm y = A_inv i y :=
      fun i => (Classical.choose_spec (Classical.choose_spec (hUpg i))).2.1
    have hA_left : ∀ (i : Fin cells_X.length) (x : R3), A_inv i (A i x) = x :=
      fun i => (Classical.choose_spec (Classical.choose_spec (hUpg i))).2.2.1
    let imgCell : Fin cells_X.length → PolyCell3 :=
      fun i => pullbackCell (A_inv i) cells_X[i]
    have hImgSet : ∀ i : Fin cells_X.length,
        polyCellSet (imgCell i) = F '' polyCellSet cells_X[i] := by
      intro i
      rw [hPullbackCellSet]
      have hPre : (A_inv i) ⁻¹' polyCellSet cells_X[i] = (h_hom i) '' polyCellSet cells_X[i] := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image, ← hh_symm i y]
        exact ⟨fun hy => ⟨(h_hom i).symm y, hy, (h_hom i).apply_symm_apply y⟩,
          by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
      have hEqHom : Set.EqOn (h_hom i) F (polyCellSet cells_X[i]) :=
        fun x hx => (hh_eq i x).trans (hEqA i hx).symm
      rw [hPre, hEqHom.image_eq]
    have hImgInt : ∀ i : Fin cells_X.length,
        interior (polyCellSet (imgCell i)) = F '' interior (polyCellSet cells_X[i]) := by
      intro i
      have hEqHom : Set.EqOn F (h_hom i) (polyCellSet cells_X[i]) :=
        fun x hx => (hEqA i hx).trans (hh_eq i x).symm
      rw [hImgSet i, hEqHom.image_eq, ← (h_hom i).image_interior,
          (hEqHom.symm.mono interior_subset).image_eq]
    let cells_img : List PolyCell3 := List.ofFn imgCell
    have hPart_img : IsPolyCellPartition (F '' X) cells_img := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_ofFn.mp hH with ⟨i, rfl⟩
        rw [hImgInt i]
        exact (hPart_X.1 cells_X[i] (List.getElem_mem _)).image F
      · intro i j hij
        have hi_len : i.val < cells_X.length := by simpa [cells_img] using i.isLt
        have hj_len : j.val < cells_X.length := by simpa [cells_img] using j.isLt
        let i' : Fin cells_X.length := ⟨i.val, hi_len⟩
        let j' : Fin cells_X.length := ⟨j.val, hj_len⟩
        have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
        change Disjoint (interior (polyCellSet (cells_img[i.val]'i.isLt)))
          (interior (polyCellSet (cells_img[j.val]'j.isLt)))
        simp only [cells_img, List.getElem_ofFn]
        rw [hImgInt i', hImgInt j', Set.disjoint_left]
        rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEqF⟩
        have hx_eq : x₁ = x₂ :=
          hInjF (hSubX i' (interior_subset hx₁)) (hSubX j' (interior_subset hx₂)) hEqF.symm
        exact Set.disjoint_left.mp (hPart_X.2.1 i' j' hij') hx₁ (hx_eq ▸ hx₂)
      · ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, cells_img, List.mem_ofFn]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx' : x ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := hPart_X.2.2 ▸ hx
          rcases hx' with ⟨H, hH, hxH⟩
          obtain ⟨i_val, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH
          let i : Fin cells_X.length := ⟨i_val, hi_lt⟩
          exact ⟨imgCell i, ⟨i, rfl⟩, (hImgSet i).symm ▸ Set.mem_image_of_mem F hxH⟩
        · rintro ⟨_, ⟨i, rfl⟩, hy⟩
          rw [hImgSet i] at hy
          rcases hy with ⟨x, hx, rfl⟩
          exact ⟨x, hSubX i hx, rfl⟩

    let F_inv : R3 → R3 := fun y =>
      if hy : y ∈ F '' X then Classical.choose hy else 0
    have hMaps_inv : Set.MapsTo F_inv (F '' X) X := by
      intro y hy
      dsimp only [F_inv]
      simp only [hy, ↓reduceDIte]
      exact (Classical.choose_spec hy).1
    have hRight_inv : ∀ y ∈ F '' X, F (F_inv y) = y := by
      intro y hy
      dsimp only [F_inv]
      simp only [hy, ↓reduceDIte]
      exact (Classical.choose_spec hy).2
    have hLeft_inv : ∀ x ∈ X, F_inv (F x) = x := by
      intro x hx
      have hy : F x ∈ F '' X := Set.mem_image_of_mem F hx
      exact hInjF (hMaps_inv hy) hx (hRight_inv (F x) hy)
    have hAff_inv : ∀ H ∈ cells_img, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn F_inv B (polyCellSet H) := by
      intro H hH
      rcases List.mem_ofFn.mp hH with ⟨i, rfl⟩
      refine ⟨A_inv i, ?_⟩
      intro y hy
      rw [hImgSet i] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [hLeft_inv x (hSubX i hx), hEqA i hx, hA_left i x]
    have hCont_inv : ContinuousOn F_inv (F '' X) := by
      rw [hPart_img.2.2]
      exact hContOnCellUnion F_inv cells_img hAff_inv
    have hPA_inv : IsPiecewiseAffineMapOn (F '' X) F_inv :=
      ⟨hCont_inv, cells_img, hPart_img, hAff_inv⟩
    exact ⟨⟨F_inv, hPA_F, hPA_inv, Set.mapsTo_image F X, hMaps_inv, hLeft_inv, hRight_inv⟩,
      ⟨cells_img, hPart_img⟩⟩

  have hPANonInjComp : ∀ (X Y : Set R3) (F G : R3 → R3),
      Set.MapsTo F X Y →
      IsPiecewiseAffineMapOn X F →
      IsPiecewiseAffineMapOn Y G →
      IsPiecewiseAffineMapOn X (fun x => G (F x)) := by
    intro X Y F G hMaps ⟨hContF, cells_X, hPart_X, hAff_X⟩ ⟨hContG, cells_Y, hPart_Y, hAff_Y⟩
    have hSubX : ∀ i : Fin cells_X.length, polyCellSet cells_X[i] ⊆ X :=
      fun i x hx => hPart_X.2.2 ▸ ⟨cells_X[i], List.getElem_mem _, hx⟩
    let A : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) := fun i =>
      Classical.choose (hAff_X cells_X[i] (List.getElem_mem _))
    have hEqA : ∀ i : Fin cells_X.length, Set.EqOn F (A i) (polyCellSet cells_X[i]) :=
      fun i => Classical.choose_spec (hAff_X cells_X[i] (List.getElem_mem _))

    let H_nz : Fin cells_X.length → PolyCell3 := fun i =>
      cells_X[i].filter (fun q => decide (q.1 ≠ 0))
    have hHnz_eq : ∀ i : Fin cells_X.length, polyCellSet (H_nz i) = polyCellSet cells_X[i] := by
      intro i
      obtain ⟨x₀, hx₀_int⟩ := hPart_X.1 cells_X[i] (List.getElem_mem _)
      have hx₀ : x₀ ∈ polyCellSet cells_X[i] := interior_subset hx₀_int
      ext x
      constructor
      · intro hx p hp
        by_cases hp0 : p.1 = 0
        · have hp_x0 : inner ℝ p.1 x₀ ≤ p.2 := hx₀ p hp
          rw [hp0, inner_zero_left] at hp_x0 ⊢
          exact hp_x0
        · exact hx p (List.mem_filter.mpr ⟨hp, decide_eq_true hp0⟩)
      · intro hx p hp
        exact hx p (List.mem_of_mem_filter hp)
    have hHnz_nz : ∀ (i : Fin cells_X.length), ∀ q ∈ H_nz i, q.1 ≠ 0 :=
      fun i q hq => of_decide_eq_true (List.mem_filter.mp hq).2

    let ps : Fin cells_X.length → List (R3 × ℝ) := fun i =>
      (cells_Y.flatten.map (pullPlane (A i))).filter (fun q => decide (q.1 ≠ 0))
    have hps_nz : ∀ i : Fin cells_X.length, ∀ q ∈ ps i, q.1 ≠ 0 :=
      fun i q hq => of_decide_eq_true (List.mem_filter.mp hq).2

    let raw : Fin cells_X.length → List PolyCell3 := fun i =>
      (splitPlanes (ps i)).map (fun S => S ++ H_nz i)
    let keepPred : PolyCell3 → Bool := fun Q => decide (interior (polyCellSet Q)).Nonempty
    let valid : Fin cells_X.length → List PolyCell3 := fun i =>
      (raw i).filter keepPred

    have hValidProps : ∀ i : Fin cells_X.length,
        (∀ Q ∈ valid i, (interior (polyCellSet Q)).Nonempty) ∧
        (∀ Q ∈ valid i, polyCellSet Q ⊆ polyCellSet cells_X[i]) ∧
        (valid i).Pairwise
          (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) ∧
        polyCellSet cells_X[i] = {x : R3 | ∃ Q ∈ valid i, x ∈ polyCellSet Q} ∧
        (∀ Q ∈ valid i, ∃ M : R3 →ᵃ[ℝ] R3, Set.EqOn (fun x => G (F x)) M (polyCellSet Q)) := by
      intro i
      obtain ⟨hSpNz, hSpPW, hSpMem, _, hSpUniv⟩ := hSplitProps (ps i) (hps_nz i)
      have hSubCell : ∀ Q ∈ raw i, polyCellSet Q ⊆ polyCellSet cells_X[i] := by
        intro Q hQ
        rcases List.mem_map.mp hQ with ⟨S, _, rfl⟩
        rw [hCellAppend, hHnz_eq i]
        exact Set.inter_subset_right
      have hRawPW : (raw i).Pairwise
          (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
        refine hSpPW.map _ ?_
        intro S₁ S₂ hD
        exact hD.mono
          (interior_mono (by rw [hCellAppend]; exact Set.inter_subset_left))
          (interior_mono (by rw [hCellAppend]; exact Set.inter_subset_left))
      have hRawUnion : polyCellSet cells_X[i] = {x : R3 | ∃ Q ∈ raw i, x ∈ polyCellSet Q} := by
        ext x
        simp only [Set.mem_ofPred_eq, raw, List.mem_map]
        constructor
        · intro hx
          have hxS : x ∈ {y : R3 | ∃ S ∈ splitPlanes (ps i), y ∈ polyCellSet S} :=
            hSpUniv ▸ trivial
          rcases hxS with ⟨S, hS, hx_S⟩
          refine ⟨S ++ H_nz i, ⟨S, hS, rfl⟩, ?_⟩
          rw [hCellAppend, hHnz_eq i]
          exact ⟨hx_S, hx⟩
        · rintro ⟨_, ⟨S, _, rfl⟩, hx⟩
          rw [hCellAppend, hHnz_eq i] at hx
          exact hx.2
      have hValUnion : polyCellSet cells_X[i] = {x : R3 | ∃ Q ∈ valid i, x ∈ polyCellSet Q} :=
        hFilterNonemptyEq (raw i)
          (hCellRegClosed (hPart_X.1 cells_X[i] (List.getElem_mem _)))
          hRawUnion
      refine ⟨fun Q hQ => of_decide_eq_true (List.mem_filter.mp hQ).2,
        fun Q hQ => hSubCell Q (List.mem_of_mem_filter hQ),
        hRawPW.filter _,
        hValUnion,
        ?_⟩
      intro Q hQ
      have hQ_raw : Q ∈ raw i := List.mem_of_mem_filter hQ
      have hQ_ne : (interior (polyCellSet Q)).Nonempty :=
        of_decide_eq_true (List.mem_filter.mp hQ).2
      rcases List.mem_map.mp hQ_raw with ⟨S, hS_mem, rfl⟩
      have hNzQ : ∀ q ∈ S ++ H_nz i, q.1 ≠ 0 := by
        intro q hq
        rcases List.mem_append.mp hq with hqS | hqH
        · exact hSpNz S hS_mem q hqS
        · exact hHnz_nz i q hqH
      obtain ⟨x₀, hx₀_int⟩ := hQ_ne
      have hx₀_Q : x₀ ∈ polyCellSet (S ++ H_nz i) := interior_subset hx₀_int
      have hx₀_strict : ∀ q ∈ S ++ H_nz i, inner ℝ q.1 x₀ < q.2 := by
        rwa [hStrictIntEq (S ++ H_nz i) hNzQ] at hx₀_int
      have hx₀_cell : x₀ ∈ polyCellSet cells_X[i] :=
        hSubCell (S ++ H_nz i) hQ_raw hx₀_Q
      have hAx₀_Y : A i x₀ ∈ Y := by
        rw [← hEqA i hx₀_cell]
        exact hMaps (hSubX i hx₀_cell)
      have hAx₀_cov : A i x₀ ∈ {y : R3 | ∃ K ∈ cells_Y, y ∈ polyCellSet K} :=
        hPart_Y.2.2 ▸ hAx₀_Y
      rcases hAx₀_cov with ⟨K₀, hK₀_mem, hAx₀_K₀⟩
      obtain ⟨B₀, hEqB₀⟩ := hAff_Y K₀ hK₀_mem
      refine ⟨B₀.comp (A i), ?_⟩
      intro x hx_Q
      have hx_cell : x ∈ polyCellSet cells_X[i] :=
        hSubCell (S ++ H_nz i) hQ_raw hx_Q
      have hAx_K₀ : A i x ∈ polyCellSet K₀ := by
        intro p hp
        let q : R3 × ℝ := pullPlane (A i) p
        have hqx₀ : inner ℝ q.1 x₀ ≤ q.2 :=
          (hPullPlaneIff (A i) p x₀).2.mpr (hAx₀_K₀ p hp)
        refine (hPullPlaneIff (A i) p x).2.mp ?_
        by_cases hq0 : q.1 = 0
        · rw [hq0, inner_zero_left] at hqx₀ ⊢
          exact hqx₀
        · have hq_ps : q ∈ ps i :=
            List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨K₀, hK₀_mem, hp⟩, rfl⟩,
               decide_eq_true hq0⟩
          rcases hSpMem S hS_mem q hq_ps with hq_pos | hq_neg
          · exact hx_Q (q.1, q.2) (List.mem_append_left _ hq_pos)
          · exfalso
            have hlt := hx₀_strict (-q.1, -q.2) (List.mem_append_left _ hq_neg)
            rw [inner_neg_left] at hlt
            linarith
      change G (F x) = B₀ (A i x)
      rw [hEqA i hx_cell, hEqB₀ hAx_K₀]

    let cells_comp : List PolyCell3 := (List.finRange cells_X.length).flatMap valid
    have hCompPW : cells_comp.Pairwise
        (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
      have hAux : ∀ (L : List (Fin cells_X.length)), L.Pairwise (· ≠ ·) →
          (L.flatMap valid).Pairwise
            (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
        intro L hLPW
        induction L with
        | nil => simp
        | cons i Ls ih =>
          rcases List.pairwise_cons.mp hLPW with ⟨hi_ne, hLsPW⟩
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨(hValidProps i).2.2.1, ih hLsPW, ?_⟩
          intro Q₁ hQ₁ Q₂ hQ₂
          rcases List.mem_flatMap.mp hQ₂ with ⟨j, hj_Ls, hQ₂_j⟩
          exact (hPart_X.2.1 i j (hi_ne j hj_Ls)).mono
            (interior_mono ((hValidProps i).2.1 Q₁ hQ₁))
            (interior_mono ((hValidProps j).2.1 Q₂ hQ₂_j))
      exact hAux (List.finRange cells_X.length)
        (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange cells_X.length))

    refine ⟨hContG.comp hContF hMaps, cells_comp, ⟨?_, hPairwiseToFin hCompPW, ?_⟩, ?_⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
      exact (hValidProps i).1 Q hQi
    · ext x
      simp only [Set.mem_ofPred_eq, cells_comp, List.mem_flatMap, List.mem_finRange, true_and]
      constructor
      · intro hx
        have hx' : x ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := hPart_X.2.2 ▸ hx
        rcases hx' with ⟨H, hH, hxH⟩
        obtain ⟨i_val, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hH
        let i : Fin cells_X.length := ⟨i_val, hi_lt⟩
        have hx_val : x ∈ {z : R3 | ∃ Q ∈ valid i, z ∈ polyCellSet Q} :=
          (hValidProps i).2.2.2.1 ▸ hxH
        rcases hx_val with ⟨Q, hQ, hxQ⟩
        exact ⟨Q, ⟨i, hQ⟩, hxQ⟩
      · rintro ⟨Q, ⟨i, hQi⟩, hxQ⟩
        exact hSubX i ((hValidProps i).2.1 Q hQi hxQ)
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
      exact (hValidProps i).2.2.2.2 Q hQi

  have hRestrictPA : ∀ (X Y : Set R3) (cells_Y : List PolyCell3) (F : R3 → R3),
      IsPiecewiseAffineMapOn X F → Y ⊆ X → IsPolyCellPartition Y cells_Y →
      IsPiecewiseAffineMapOn Y F := by
    intro X Y cells_Y F hPA_F hSub hPart_Y
    have hPA_id : IsPiecewiseAffineMapOn Y (fun x => x) :=
      ⟨continuousOn_id, cells_Y, hPart_Y, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩
    exact hPANonInjComp Y X (fun x => x) F (fun _ hy => hSub hy) hPA_id hPA_F

  
  
  
  refine ⟨?_, ?_, hRestrictPA, ?_⟩
  · intro X F _ hPA_F hInj_F
    exact ⟨hOpenInt X F hPA_F hInj_F, (hPAInvAndImgPart X F hPA_F hInj_F).1⟩
  · intro X Y F G _ _ hMaps hPA_F hPA_G
    exact hPANonInjComp X Y F G hMaps hPA_F hPA_G
  · intro M X K₀ cells_M cells_K₀ F hComp_M hPart_M _ hPA_F hInj_F
        hComp_K₀ hSub_K₀ hPart_K₀ hReg_sub
    have hPA_K₀ : IsPiecewiseAffineMapOn K₀ F :=
      hRestrictPA X K₀ cells_K₀ F hPA_F hSub_K₀ hPart_K₀
    have hInj_K₀ : Set.InjOn F K₀ := hInj_F.mono hSub_K₀
    obtain ⟨⟨F_inv, hHomeo_K₀⟩, ⟨cells_img, hPart_img⟩⟩ :=
      hPAInvAndImgPart K₀ F hPA_K₀ hInj_K₀
    let K_img : Set R3 := F '' K₀
    let O₀ : Set R3 := F '' interior K₀
    have hOpen_O₀ : IsOpen O₀ := hOpenInt K₀ F hPA_K₀ hInj_K₀
    have hInj_Finv : Set.InjOn F_inv K_img := by
      intro y₁ hy₁ y₂ hy₂ hEq
      calc y₁ = F (F_inv y₁) := (hHomeo_K₀.2.2.2.2.2 y₁ hy₁).symm
        _ = F (F_inv y₂) := by rw [hEq]
        _ = y₂ := hHomeo_K₀.2.2.2.2.2 y₂ hy₂
    have hOpen_invInt : IsOpen (F_inv '' interior K_img) :=
      hOpenInt K_img F_inv hHomeo_K₀.2.1 hInj_Finv
    have hInvInt_sub : F_inv '' interior K_img ⊆ interior K₀ := by
      refine interior_maximal ?_ hOpen_invInt
      rintro _ ⟨y, hy, rfl⟩
      exact hHomeo_K₀.2.2.2.1 (interior_subset hy)
    have hInt_Kimg : interior K_img = O₀ := by
      refine Set.Subset.antisymm ?_
        (interior_maximal (Set.image_mono interior_subset) hOpen_O₀)
      intro y hy
      have hx_int : F_inv y ∈ interior K₀ := hInvInt_sub (Set.mem_image_of_mem F_inv hy)
      have hy_eq : F (F_inv y) = y := hHomeo_K₀.2.2.2.2.2 y (interior_subset hy)
      exact hy_eq ▸ Set.mem_image_of_mem F hx_int

    let W : Set R3 := M \ O₀
    have hComp_W : IsCompact W := hComp_M.diff hOpen_O₀
    have hClosed_W : IsClosed W := hComp_W.isClosed
    have hClosed_Kimg : IsClosed K_img :=
      (hComp_K₀.image_of_continuousOn hPA_K₀.1).isClosed
    obtain ⟨hNz_M, hCov_M⟩ := hPlanesOfCells M cells_M hPart_M
    obtain ⟨hNz_img, hCov_img⟩ := hPlanesOfCells K_img cells_img hPart_img
    refine ⟨hComp_W, ?_⟩
    refine hChamberPartition W (planesOfCells cells_M ++ planesOfCells cells_img)
      hClosed_W hReg_sub
      (fun p hp => (List.mem_append.mp hp).elim (hNz_M p) (hNz_img p)) ?_
    intro y hy
    change y ∈ closure W \ interior W at hy
    rw [hClosed_W.closure_eq] at hy
    rcases hy with ⟨⟨hyM, hy_not_O₀⟩, hy_not_intW⟩
    by_cases hy_intM : y ∈ interior M
    · have hy_Kimg : y ∈ K_img := by
        by_contra hy_not_K
        have hOpenSub : interior M \ K_img ⊆ W :=
          fun z ⟨hzM, hzK⟩ => ⟨interior_subset hzM, fun hzO => hzK (Set.image_mono interior_subset hzO)⟩
        exact hy_not_intW
          (interior_maximal hOpenSub (isOpen_interior.sdiff hClosed_Kimg) ⟨hy_intM, hy_not_K⟩)
      have hy_bdry_img : y ∈ K_img \ interior K_img := ⟨hy_Kimg, hInt_Kimg.symm ▸ hy_not_O₀⟩
      obtain ⟨p, hp, hpeq⟩ := hCov_img y hy_bdry_img
      exact ⟨p, List.mem_append_right _ hp, hpeq⟩
    · obtain ⟨p, hp, hpeq⟩ := hCov_M y ⟨hyM, hy_intM⟩
      exact ⟨p, List.mem_append_left _ hp, hpeq⟩

