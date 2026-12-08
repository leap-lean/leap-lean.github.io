import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part39
import Submission.ConwayDiagram.SharedPL.Part40

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem trunc_nhd_midpoint_vertex_links : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
    IsValidCombMan3 M K' →
    let V := truncNhdCombMan m K' f'
    ∀ v : Fin V.n, (truncNhdVertSupp m K' f' v).card = 2 →
      let lkTris := (V.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin V.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      IsSimpleGraphConn lkVerts lkTris ∧
      (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) ∧
      (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 :=
by
  intro M m K' f' hValid
  dsimp only [truncNhdCombMan]
  intro v hv_card
  let nV : ℕ := truncNhdVertCard m K' f'
  let lkTris : List (Finset (Fin nV)) :=
    ((truncNhdTets m K' f').filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
  let lkEdgesSet : Finset (Finset (Fin nV)) :=
    (Finset.univ : Finset (Finset (Fin nV))).filter (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
  let lkVerts : Finset (Fin nV) := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
  let X₀ : Finset (Fin K'.n) := truncNhdX0 m K' f'
  let VF : Finset (Finset (Fin K'.n)) := truncNhdVertFinset m K' f'
  let vSupp : Fin nV → Finset (Fin K'.n) := truncNhdVertSupp m K' f'
  let mk : Finset (Fin K'.n) → Fin nV := truncNhdMkVert m K' f'
  let posV : Fin nV → R3 := truncNhdPos m K' f'

  
  have hvSupp_inj : Function.Injective vSupp := by
    intro u₁ u₂ hEq
    exact (truncNhdVertEquiv m K' f').symm.injective (Subtype.ext hEq)

  have hvSupp_mk : ∀ s : Finset (Fin K'.n), s ∈ VF → vSupp (mk s) = s := by
    intro s hs
    change truncNhdVertSupp m K' f' (truncNhdMkVert m K' f' s) = s
    unfold truncNhdMkVert truncNhdVertSupp
    rw [dite_cond_eq_true (eq_true hs), Equiv.symm_apply_apply]

  have hmk_vSupp : ∀ u : Fin nV, mk (vSupp u) = u := by
    intro u
    change truncNhdMkVert m K' f' (truncNhdVertSupp m K' f' u) = u
    unfold truncNhdMkVert truncNhdVertSupp
    rw [dite_cond_eq_true (eq_true ((truncNhdVertEquiv m K' f').symm u).2)]
    exact Equiv.apply_symm_apply (truncNhdVertEquiv m K' f') u

  have hSing_mem : ∀ x : Fin K'.n, x ∈ X₀ → ({x} : Finset (Fin K'.n)) ∈ VF := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)

  have hPair_mem : ∀ x y : Fin K'.n, x ∈ X₀ → y ∉ X₀ →
      (∃ t ∈ K'.tets, x ∈ tetFinset t ∧ y ∈ tetFinset t) →
      ({x, y} : Finset (Fin K'.n)) ∈ VF := by
    intro x y hx hy hEx
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩,
      decide_eq_true hEx⟩

  have hSing_ne_pair : ∀ x x' y' : Fin K'.n, x ∈ X₀ → x' ∈ X₀ → y' ∉ X₀ →
      (∃ t ∈ K'.tets, x' ∈ tetFinset t ∧ y' ∈ tetFinset t) →
      mk {x} ≠ mk {x', y'} := by
    intro x x' y' hx hx' hy' hEx hEq
    have hSuppEq : ({x} : Finset (Fin K'.n)) = {x', y'} := by
      calc ({x} : Finset (Fin K'.n))
          = vSupp (mk {x}) := (hvSupp_mk {x} (hSing_mem x hx)).symm
        _ = vSupp (mk {x', y'}) := by rw [hEq]
        _ = {x', y'} := hvSupp_mk {x', y'} (hPair_mem x' y' hx' hy' hEx)
    have hne : x' ≠ y' := fun h => hy' (h ▸ hx')
    have hc := congrArg Finset.card hSuppEq
    rw [Finset.card_singleton, Finset.card_pair hne] at hc
    omega

  have hSing_inj : ∀ x₁ x₂ : Fin K'.n, x₁ ∈ X₀ → x₂ ∈ X₀ →
      (mk {x₁} = mk {x₂} ↔ x₁ = x₂) := by
    intro x₁ x₂ hx₁ hx₂
    constructor
    · intro hEq
      have hSuppEq : ({x₁} : Finset (Fin K'.n)) = {x₂} := by
        calc ({x₁} : Finset (Fin K'.n))
            = vSupp (mk {x₁}) := (hvSupp_mk {x₁} (hSing_mem x₁ hx₁)).symm
          _ = vSupp (mk {x₂}) := by rw [hEq]
          _ = {x₂} := hvSupp_mk {x₂} (hSing_mem x₂ hx₂)
      exact Finset.singleton_inj.mp hSuppEq
    · rintro rfl; rfl

  have hPair_inj : ∀ x₁ y₁ x₂ y₂ : Fin K'.n,
      x₁ ∈ X₀ → y₁ ∉ X₀ → x₂ ∈ X₀ → y₂ ∉ X₀ →
      (∃ t ∈ K'.tets, x₁ ∈ tetFinset t ∧ y₁ ∈ tetFinset t) →
      (∃ t ∈ K'.tets, x₂ ∈ tetFinset t ∧ y₂ ∈ tetFinset t) →
      (mk {x₁, y₁} = mk {x₂, y₂} ↔ x₁ = x₂ ∧ y₁ = y₂) := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hEx₁ hEx₂
    constructor
    · intro hEq
      have hSuppEq : ({x₁, y₁} : Finset (Fin K'.n)) = {x₂, y₂} := by
        calc ({x₁, y₁} : Finset (Fin K'.n))
            = vSupp (mk {x₁, y₁}) := (hvSupp_mk _ (hPair_mem x₁ y₁ hx₁ hy₁ hEx₁)).symm
          _ = vSupp (mk {x₂, y₂}) := by rw [hEq]
          _ = {x₂, y₂} := hvSupp_mk _ (hPair_mem x₂ y₂ hx₂ hy₂ hEx₂)
      have hx_mem : x₁ = x₂ ∨ x₁ = y₂ := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (Finset.ext_iff.mp hSuppEq x₁).mp (by simp)
      have hy_mem : y₁ = x₂ ∨ y₁ = y₂ := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (Finset.ext_iff.mp hSuppEq y₁).mp (by simp)
      refine ⟨?_, ?_⟩
      · rcases hx_mem with h1 | h2
        · exact h1
        · exact absurd (h2 ▸ hx₁) hy₂
      · rcases hy_mem with h1 | h2
        · exact absurd (h1.symm ▸ hx₂) hy₁
        · exact h2
    · rintro ⟨rfl, rfl⟩; rfl

  have hActive_v : ∃ a b : Fin K'.n, a ∈ X₀ ∧ b ∉ X₀ ∧
      (∃ t₀ ∈ K'.tets, a ∈ tetFinset t₀ ∧ b ∈ tetFinset t₀) ∧
      vSupp v = {a, b} ∧ v = mk {a, b} := by
    have hv_mem : vSupp v ∈ VF := ((truncNhdVertEquiv m K' f').symm v).2
    dsimp only [VF, truncNhdVertFinset] at hv_mem
    rcases Finset.mem_union.mp hv_mem with hSing | hPair
    · rcases Finset.mem_image.mp hSing with ⟨x, _, hx_eq⟩
      have hc : (vSupp v).card = 1 := by rw [← hx_eq, Finset.card_singleton]
      change (vSupp v).card = 2 at hv_card
      omega
    · rcases Finset.mem_image.mp hPair with ⟨⟨a, b⟩, hp, hp_eq⟩
      rw [Finset.mem_filter] at hp
      rcases Finset.mem_product.mp hp.1 with ⟨ha, hb_sdiff⟩
      have hb : b ∉ X₀ := (Finset.mem_sdiff.mp hb_sdiff).2
      have ht₀ : ∃ t₀ ∈ K'.tets, a ∈ tetFinset t₀ ∧ b ∈ tetFinset t₀ := of_decide_eq_true hp.2
      refine ⟨a, b, ha, hb, ht₀, hp_eq.symm, ?_⟩
      calc v = mk (vSupp v) := (hmk_vSupp v).symm
        _ = mk {a, b} := by rw [hp_eq]

  obtain ⟨a, b, ha, hb, ht₀_ex, hv_supp, hv_mk⟩ := hActive_v
  have hab_ne : a ≠ b := fun h => hb (h ▸ ha)

  have htet_card4 : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet : 0 < det3Vec (K'.pos t.2.1 - K'.pos t.1)
        (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) :=
      hValid.2.2.2.1 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet
      dsimp only [det3Vec] at hdet
      simp only [PiLp.zero_apply] at hdet; linarith
    have h13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet
      dsimp only [det3Vec] at hdet
      simp only [PiLp.zero_apply] at hdet; linarith
    have h14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet
      dsimp only [det3Vec] at hdet
      simp only [PiLp.zero_apply] at hdet; linarith
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        dsimp only [det3Vec]; ring
      linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K'.pos t.2.2.2 - K'.pos t.1)
          (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        dsimp only [det3Vec]; ring
      linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K'.pos t.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        dsimp only [det3Vec]; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]

  have htetFinset_orient : ∀ (pos : Fin nV → R3)
      (q : Fin nV × Fin nV × Fin nV × Fin nV),
      tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
    intro pos q
    unfold truncNhdOrientTet
    split_ifs
    · rfl
    · ext u
      clear *-
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      tauto

  let LA_of : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
    fun t => (List.finRange K'.n).filter (fun u => decide (u ∈ tetFinset t ∧ u ∈ X₀))
  let LB_of : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
    fun t => (List.finRange K'.n).filter (fun u => decide (u ∈ tetFinset t ∧ u ∉ X₀))
  let raw_of : List (Fin K'.n) → List (Fin K'.n) →
      List (Fin nV × Fin nV × Fin nV × Fin nV) :=
    fun L_A L_B =>
      match L_A, L_B with
      | [a₀, a₁, a₂, a₃], [] =>
          [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
      | [a₀], [b₀, b₁, b₂] =>
          [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
      | [a₀, a₁, a₂], [b₀] =>
          let m₀ := mk {a₀, b₀}
          let m₁ := mk {a₁, b₀}
          let m₂ := mk {a₂, b₀}
          [(mk {a₀}, mk {a₁}, mk {a₂}, m₂),
           (mk {a₀}, mk {a₁}, m₁, m₂),
           (mk {a₀}, m₀, m₁, m₂)]
      | [a₀, a₁], [b₀, b₁] =>
          let m₀₀ := mk {a₀, b₀}
          let m₀₁ := mk {a₀, b₁}
          let m₁₀ := mk {a₁, b₀}
          let m₁₁ := mk {a₁, b₁}
          [(mk {a₀}, m₀₀, m₀₁, m₁₁),
           (mk {a₀}, m₀₀, m₁₀, m₁₁),
           (mk {a₀}, mk {a₁}, m₁₀, m₁₁)]
      | _, _ => []

  have hEmit_eq : ∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
      truncNhdTetEmit m K' f' t = (raw_of (LA_of t) (LB_of t)).map (truncNhdOrientTet posV) :=
    fun _ => rfl

  have hFilter_orient_len : ∀ (L : List (Fin nV × Fin nV × Fin nV × Fin nV))
      (f_cut : Finset (Fin nV)),
      ((L.map (truncNhdOrientTet posV)).filter (fun q => decide (f_cut ⊆ tetFinset q))).length =
        (L.filter (fun r => decide (f_cut ⊆ tetFinset r))).length := by
    intro L f_cut
    rw [List.filter_map, List.length_map]
    have hcomp : ((fun q => decide (f_cut ⊆ tetFinset q)) ∘ truncNhdOrientTet posV) =
        (fun r => decide (f_cut ⊆ tetFinset r)) := by
      funext r; dsimp only [Function.comp_apply]; rw [htetFinset_orient]
    rw [hcomp]

  have hMem_LA : ∀ t u, u ∈ LA_of t ↔ u ∈ tetFinset t ∧ u ∈ X₀ := by
    intro t u
    simp only [LA_of, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

  have hMem_LB : ∀ t u, u ∈ LB_of t ↔ u ∈ tetFinset t ∧ u ∉ X₀ := by
    intro t u
    simp only [LB_of, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

  have hLen_AB : ∀ t ∈ K'.tets,
      (LA_of t).length + (LB_of t).length = 4 ∧
      tetFinset t = (LA_of t).toFinset ∪ (LB_of t).toFinset := by
    intro t ht
    have hNodA : (LA_of t).Nodup := (List.nodup_finRange K'.n).filter _
    have hNodB : (LB_of t).Nodup := (List.nodup_finRange K'.n).filter _
    have hSetA : (LA_of t).toFinset = tetFinset t ∩ X₀ := by
      ext u; simp only [List.mem_toFinset, hMem_LA, Finset.mem_inter]
    have hSetB : (LB_of t).toFinset = tetFinset t \ X₀ := by
      ext u; simp only [List.mem_toFinset, hMem_LB, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rw [← List.toFinset_card_of_nodup hNodA, ← List.toFinset_card_of_nodup hNodB,
          hSetA, hSetB, Finset.card_inter_add_card_sdiff, htet_card4 t ht]
    · rw [hSetA, hSetB, Finset.union_comm, Finset.sdiff_union_inter]

  have hRaw_supp : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (ht : t ∈ K'.tets)
      (LA LB : List (Fin K'.n)),
      (∀ x ∈ LA, x ∈ tetFinset t ∧ x ∈ X₀) →
      (∀ y ∈ LB, y ∈ tetFinset t ∧ y ∉ X₀) →
      ∀ r ∈ raw_of LA LB, ∀ u ∈ tetFinset r, vSupp u ⊆ tetFinset t := by
    intro t ht LA LB hA hB
    have hSingSub : ∀ x : Fin K'.n, x ∈ tetFinset t ∧ x ∈ X₀ →
        vSupp (mk {x}) ⊆ tetFinset t := by
      rintro x ⟨hxt, hxX⟩
      rw [hvSupp_mk {x} (hSing_mem x hxX)]
      exact Finset.singleton_subset_iff.mpr hxt
    have hPairSub : ∀ x y : Fin K'.n,
        (x ∈ tetFinset t ∧ x ∈ X₀) → (y ∈ tetFinset t ∧ y ∉ X₀) →
        vSupp (mk {x, y}) ⊆ tetFinset t := by
      rintro x y ⟨hxt, hxX⟩ ⟨hyt, hyX⟩
      rw [hvSupp_mk {x, y} (hPair_mem x y hxX hyX ⟨t, ht, hxt, hyt⟩)]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rcases LA with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;>
      rcases LB with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;>
      simp only [raw_of, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        List.mem_cons, forall_eq_or_imp, and_true]
    · have hx0 := hA x0 (by simp)
      have hy0 := hB y0 (by simp); have hy1 := hB y1 (by simp); have hy2 := hB y2 (by simp)
      intro u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub x0 hx0
      · exact hPairSub x0 y0 hx0 hy0
      · exact hPairSub x0 y1 hx0 hy1
      · exact hPairSub x0 y2 hx0 hy2
    · have hx0 := hA x0 (by simp); have hx1 := hA x1 (by simp)
      have hy0 := hB y0 (by simp); have hy1 := hB y1 (by simp)
      refine ⟨?_, ?_, ?_⟩ <;> intro u hu <;>
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu <;>
        rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub x0 hx0
      · exact hPairSub x0 y0 hx0 hy0
      · exact hPairSub x0 y1 hx0 hy1
      · exact hPairSub x1 y1 hx1 hy1
      · exact hSingSub x0 hx0
      · exact hPairSub x0 y0 hx0 hy0
      · exact hPairSub x1 y0 hx1 hy0
      · exact hPairSub x1 y1 hx1 hy1
      · exact hSingSub x0 hx0
      · exact hSingSub x1 hx1
      · exact hPairSub x1 y0 hx1 hy0
      · exact hPairSub x1 y1 hx1 hy1
    · have hx0 := hA x0 (by simp); have hx1 := hA x1 (by simp); have hx2 := hA x2 (by simp)
      have hy0 := hB y0 (by simp)
      refine ⟨?_, ?_, ?_⟩ <;> intro u hu <;>
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu <;>
        rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub x0 hx0
      · exact hSingSub x1 hx1
      · exact hSingSub x2 hx2
      · exact hPairSub x2 y0 hx2 hy0
      · exact hSingSub x0 hx0
      · exact hSingSub x1 hx1
      · exact hPairSub x1 y0 hx1 hy0
      · exact hPairSub x2 y0 hx2 hy0
      · exact hSingSub x0 hx0
      · exact hPairSub x0 y0 hx0 hy0
      · exact hPairSub x1 y0 hx1 hy0
      · exact hPairSub x2 y0 hx2 hy0
    · have hx0 := hA x0 (by simp); have hx1 := hA x1 (by simp)
      have hx2 := hA x2 (by simp); have hx3 := hA x3 (by simp)
      intro u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub x0 hx0
      · exact hSingSub x1 hx1
      · exact hSingSub x2 hx2
      · exact hSingSub x3 hx3

  have hEmit_supp : ∀ t ∈ K'.tets, ∀ q ∈ truncNhdTetEmit m K' f' t,
      ∀ u ∈ tetFinset q, vSupp u ⊆ tetFinset t := by
    intro t ht q hq u hu
    rw [hEmit_eq t, List.mem_map] at hq
    rcases hq with ⟨r, hr, rfl⟩
    rw [htetFinset_orient] at hu
    exact hRaw_supp t ht (LA_of t) (LB_of t)
      (fun x hx => (hMem_LA t x).mp hx) (fun y hy => (hMem_LB t y).mp hy) r hr u hu

  have hActiveArms : ∀ t ∈ K'.tets, a ∈ tetFinset t → b ∈ tetFinset t →
      (∃ a₀ b₀ b₁ b₂, LA_of t = [a₀] ∧ LB_of t = [b₀, b₁, b₂] ∧ b₀ < b₁ ∧ b₁ < b₂) ∨
      (∃ a₀ a₁ a₂ b₀, LA_of t = [a₀, a₁, a₂] ∧ LB_of t = [b₀] ∧ a₀ < a₁ ∧ a₁ < a₂) ∨
      (∃ a₀ a₁ b₀ b₁, LA_of t = [a₀, a₁] ∧ LB_of t = [b₀, b₁] ∧ a₀ < a₁ ∧ b₀ < b₁) := by
    intro t ht hat hbt
    have ha_mem : a ∈ LA_of t := (hMem_LA t a).mpr ⟨hat, ha⟩
    have hb_mem : b ∈ LB_of t := (hMem_LB t b).mpr ⟨hbt, hb⟩
    have hA_pos : 1 ≤ (LA_of t).length := List.length_pos_of_mem ha_mem
    have hB_pos : 1 ≤ (LB_of t).length := List.length_pos_of_mem hb_mem
    have hSum : (LA_of t).length + (LB_of t).length = 4 := (hLen_AB t ht).1
    have hPairA : List.Pairwise (· < ·) (LA_of t) := (List.pairwise_lt_finRange K'.n).filter _
    have hPairB : List.Pairwise (· < ·) (LB_of t) := (List.pairwise_lt_finRange K'.n).filter _
    have hCases : (LA_of t).length = 1 ∨ (LA_of t).length = 3 ∨ (LA_of t).length = 2 := by omega
    rcases hCases with h1 | h3 | h2
    · left
      have hB3 : (LB_of t).length = 3 := by omega
      rcases hEqA : LA_of t with _ | ⟨a₀, _ | _⟩
      · rw [hEqA] at h1; simp at h1
      · rcases hEqB : LB_of t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
        · rw [hEqB] at hB3; simp at hB3
        · rw [hEqB] at hB3; simp at hB3
        · rw [hEqB] at hB3; simp at hB3
        · rw [hEqB] at hPairB
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            IsEmpty.forall_iff, implies_true, forall_eq_or_imp, forall_eq,
            List.Pairwise.nil, and_true] at hPairB
          exact ⟨a₀, b₀, b₁, b₂, rfl, rfl, hPairB.1.1, hPairB.2⟩
        · rw [hEqB] at hB3; simp at hB3
      · rw [hEqA] at h1; simp at h1
    · right; left
      have hB1 : (LB_of t).length = 1 := by omega
      rcases hEqA : LA_of t with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩⟩
      · rw [hEqA] at h3; simp at h3
      · rw [hEqA] at h3; simp at h3
      · rw [hEqA] at h3; simp at h3
      · rcases hEqB : LB_of t with _ | ⟨b₀, _ | _⟩
        · rw [hEqB] at hB1; simp at hB1
        · rw [hEqA] at hPairA
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            IsEmpty.forall_iff, implies_true, forall_eq_or_imp, forall_eq,
            List.Pairwise.nil, and_true] at hPairA
          exact ⟨a₀, a₁, a₂, b₀, rfl, rfl, hPairA.1.1, hPairA.2⟩
        · rw [hEqB] at hB1; simp at hB1
      · rw [hEqA] at h3; simp at h3
    · right; right
      have hB2 : (LB_of t).length = 2 := by omega
      rcases hEqA : LA_of t with _ | ⟨a₀, _ | ⟨a₁, _ | _⟩⟩
      · rw [hEqA] at h2; simp at h2
      · rw [hEqA] at h2; simp at h2
      · rcases hEqB : LB_of t with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩
        · rw [hEqB] at hB2; simp at hB2
        · rw [hEqB] at hB2; simp at hB2
        · rw [hEqA] at hPairA; rw [hEqB] at hPairB
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            IsEmpty.forall_iff, implies_true, forall_eq, List.Pairwise.nil,
            and_true] at hPairA hPairB
          exact ⟨a₀, a₁, b₀, b₁, rfl, rfl, hPairA, hPairB⟩
        · rw [hEqB] at hB2; simp at hB2
      · rw [hEqA] at h2; simp at h2

  
  let c_ap : Fin nV := mk {a}
  have hc_ap_ne_v : c_ap ≠ v := by
    rw [hv_mk]
    exact hSing_ne_pair a a b ha ha hb ht₀_ex

  have hHubAndComp : ∀ t ∈ K'.tets, a ∈ tetFinset t → b ∈ tetFinset t →
      ∃ u₀ : Fin nV, u₀ ≠ v ∧
        (∀ r ∈ raw_of (LA_of t) (LB_of t), u₀ ∈ tetFinset r) ∧
        (∃ rStar ∈ raw_of (LA_of t) (LB_of t),
          v ∈ tetFinset rStar ∧ u₀ ∈ tetFinset rStar ∧ c_ap ∈ tetFinset rStar) := by
    intro t ht hat hbt
    have ha_LA : a ∈ LA_of t := (hMem_LA t a).mpr ⟨hat, ha⟩
    have hb_LB : b ∈ LB_of t := (hMem_LB t b).mpr ⟨hbt, hb⟩
    rcases hActiveArms t ht hat hbt with
      ⟨a₀, b₀, b₁, b₂, hLA, hLB, _, _⟩ |
      ⟨a₀, a₁, a₂, b₀, hLA, hLB, _, _⟩ |
      ⟨a₀, a₁, b₀, b₁, hLA, hLB, _, _⟩
    · have ha₀X : a₀ ∈ X₀ := ((hMem_LA t a₀).mp (by rw [hLA]; simp)).2
      have ha_eq : a = a₀ := by rw [hLA] at ha_LA; simpa using ha_LA
      have hb_eq : b = b₀ ∨ b = b₁ ∨ b = b₂ := by rw [hLB] at hb_LB; simpa using hb_LB
      refine ⟨mk {a₀}, ?_, ?_, ?_⟩
      · rw [hv_mk]; exact hSing_ne_pair a₀ a b ha₀X ha hb ht₀_ex
      · intro r hr
        rw [hLA, hLB] at hr
        simp only [raw_of, List.mem_singleton] at hr
        rw [hr]; simp [tetFinset]
      · rw [hLA, hLB]
        refine ⟨(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}), by simp [raw_of],
          ?_, by simp [tetFinset], ?_⟩
        · rw [hv_mk, ha_eq]
          rcases hb_eq with rfl | rfl | rfl <;> simp [tetFinset]
        · dsimp only [c_ap]; rw [ha_eq]; simp [tetFinset]
    · have ha₀X : a₀ ∈ X₀ := ((hMem_LA t a₀).mp (by rw [hLA]; simp)).2
      have ha_eq : a = a₀ ∨ a = a₁ ∨ a = a₂ := by rw [hLA] at ha_LA; simpa using ha_LA
      have hb_eq : b = b₀ := by rw [hLB] at hb_LB; simpa using hb_LB
      refine ⟨mk {a₀}, ?_, ?_, ?_⟩
      · rw [hv_mk]; exact hSing_ne_pair a₀ a b ha₀X ha hb ht₀_ex
      · intro r hr
        rw [hLA, hLB] at hr
        simp only [raw_of, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [tetFinset]
      · rw [hLA, hLB]
        rcases ha_eq with rfl | rfl | rfl
        · refine ⟨(mk {a}, mk {a, b₀}, mk {a₁, b₀}, mk {a₂, b₀}), by simp [raw_of],
            by rw [hv_mk, hb_eq]; simp [tetFinset], by simp [tetFinset], by simp [c_ap, tetFinset]⟩
        · refine ⟨(mk {a₀}, mk {a}, mk {a, b₀}, mk {a₂, b₀}), by simp [raw_of],
            by rw [hv_mk, hb_eq]; simp [tetFinset], by simp [tetFinset], by simp [c_ap, tetFinset]⟩
        · refine ⟨(mk {a₀}, mk {a₁}, mk {a}, mk {a, b₀}), by simp [raw_of],
            by rw [hv_mk, hb_eq]; simp [tetFinset], by simp [tetFinset], by simp [c_ap, tetFinset]⟩
    · have ha₀X : a₀ ∈ X₀ := ((hMem_LA t a₀).mp (by rw [hLA]; simp)).2
      have ha_eq : a = a₀ ∨ a = a₁ := by rw [hLA] at ha_LA; simpa using ha_LA
      have hb_eq : b = b₀ ∨ b = b₁ := by rw [hLB] at hb_LB; simpa using hb_LB
      refine ⟨mk {a₀}, ?_, ?_, ?_⟩
      · rw [hv_mk]; exact hSing_ne_pair a₀ a b ha₀X ha hb ht₀_ex
      · intro r hr
        rw [hLA, hLB] at hr
        simp only [raw_of, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [tetFinset]
      · rw [hLA, hLB]
        rcases ha_eq with rfl | rfl
        · refine ⟨(mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a₁, b₁}), by simp [raw_of],
            ?_, by simp [tetFinset], by simp [c_ap, tetFinset]⟩
          rw [hv_mk]; rcases hb_eq with rfl | rfl <;> simp [tetFinset]
        · refine ⟨(mk {a₀}, mk {a}, mk {a, b₀}, mk {a, b₁}), by simp [raw_of],
            ?_, by simp [tetFinset], by simp [c_ap, tetFinset]⟩
          rw [hv_mk]; rcases hb_eq with rfl | rfl <;> simp [tetFinset]

  have hRaw_to_lkTris : ∀ t ∈ K'.tets, ∀ r ∈ raw_of (LA_of t) (LB_of t),
      v ∈ tetFinset r → tetFinset r \ {v} ∈ lkTris := by
    intro t ht r hr hvr
    let q := truncNhdOrientTet posV r
    have hq_emit : q ∈ truncNhdTetEmit m K' f' t := by
      rw [hEmit_eq t]
      exact List.mem_map_of_mem hr
    have hq_V : q ∈ truncNhdTets m K' f' := List.mem_flatMap.mpr ⟨t, ht, hq_emit⟩
    have hvq : v ∈ tetFinset q := by rwa [htetFinset_orient]
    have hq_filt : q ∈ (truncNhdTets m K' f').filter (fun x => decide (v ∈ tetFinset x)) :=
      List.mem_filter.mpr ⟨hq_V, decide_eq_true hvq⟩
    have hmap := List.mem_map_of_mem (f := fun x => tetFinset x \ {v}) hq_filt
    rwa [htetFinset_orient] at hmap

  have hConn : IsSimpleGraphConn lkVerts lkTris := by
    let Adj : Fin nV → Fin nV → Prop := fun x y => ∃ f ∈ lkTris, x ∈ f ∧ y ∈ f
    have hAdj_symm : ∀ {x y : Fin nV}, Adj x y → Adj y x := by
      rintro x y ⟨f, hf, hx, hy⟩
      exact ⟨f, hf, hy, hx⟩
    have hRTG_symm : ∀ {x y : Fin nV},
        Relation.ReflTransGen Adj x y → Relation.ReflTransGen Adj y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (hAdj_symm hstep) ih
    obtain ⟨t₀, ht₀, hat₀, hbt₀⟩ := ht₀_ex
    obtain ⟨u₀_init, _, _, rStar₀, hrStar₀, hvr₀, _, hcap₀⟩ := hHubAndComp t₀ ht₀ hat₀ hbt₀
    have hf₀_mem : tetFinset rStar₀ \ {v} ∈ lkTris := hRaw_to_lkTris t₀ ht₀ rStar₀ hrStar₀ hvr₀
    have hcap_lk : c_ap ∈ lkVerts := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, tetFinset rStar₀ \ {v}, hf₀_mem,
        Finset.mem_sdiff.mpr ⟨hcap₀, Finset.notMem_singleton.mpr hc_ap_ne_v⟩⟩
    have hToApex : ∀ u ∈ lkVerts, Relation.ReflTransGen Adj u c_ap := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨f, hf, huf⟩
      rcases List.mem_map.mp hf with ⟨q, hq_filt, rfl⟩
      rw [List.mem_filter] at hq_filt
      have hq_V : q ∈ truncNhdTets m K' f' := hq_filt.1
      have hvq : v ∈ tetFinset q := of_decide_eq_true hq_filt.2
      rcases List.mem_flatMap.mp hq_V with ⟨t, ht, hq_emit⟩
      have hv_sub_t : vSupp v ⊆ tetFinset t := hEmit_supp t ht q hq_emit v hvq
      rw [hv_supp] at hv_sub_t
      have hat : a ∈ tetFinset t := hv_sub_t (by simp)
      have hbt : b ∈ tetFinset t := hv_sub_t (by simp)
      rw [hEmit_eq t, List.mem_map] at hq_emit
      rcases hq_emit with ⟨r, hr, rfl⟩
      rw [htetFinset_orient] at hvq huf
      obtain ⟨u₀, hu₀_ne, hHub, rStar, hrStar, hvrS, hu₀S, hcapS⟩ := hHubAndComp t ht hat hbt
      have hf_r : tetFinset r \ {v} ∈ lkTris := hRaw_to_lkTris t ht r hr hvq
      have hu₀_in_fr : u₀ ∈ tetFinset r \ {v} :=
        Finset.mem_sdiff.mpr ⟨hHub r hr, Finset.notMem_singleton.mpr hu₀_ne⟩
      have hStep1 : Adj u u₀ := ⟨tetFinset r \ {v}, hf_r, huf, hu₀_in_fr⟩
      have hf_S : tetFinset rStar \ {v} ∈ lkTris := hRaw_to_lkTris t ht rStar hrStar hvrS
      have hu₀_in_fS : u₀ ∈ tetFinset rStar \ {v} :=
        Finset.mem_sdiff.mpr ⟨hu₀S, Finset.notMem_singleton.mpr hu₀_ne⟩
      have hcap_in_fS : c_ap ∈ tetFinset rStar \ {v} :=
        Finset.mem_sdiff.mpr ⟨hcapS, Finset.notMem_singleton.mpr hc_ap_ne_v⟩
      have hStep2 : Adj u₀ c_ap := ⟨tetFinset rStar \ {v}, hf_S, hu₀_in_fS, hcap_in_fS⟩
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hStep1) hStep2
    exact ⟨⟨c_ap, hcap_lk⟩, fun u hu w hw =>
      Relation.ReflTransGen.trans (hToApex u hu) (hRTG_symm (hToApex w hw))⟩

  
  have hBdry : ∃ f : Finset (Fin nV),
      (truncNhdCombMan m K' f').isBdryFace f ∧ v ∈ f := by
    obtain ⟨t₀, ht₀, hat₀, hbt₀⟩ := ht₀_ex
    have ha_LA₀ : a ∈ LA_of t₀ := (hMem_LA t₀ a).mpr ⟨hat₀, ha⟩
    have hb_LB₀ : b ∈ LB_of t₀ := (hMem_LB t₀ b).mpr ⟨hbt₀, hb⟩
    have hLocalCut : ∃ f_cut : Finset (Fin nV),
        f_cut.card = 3 ∧
        v ∈ f_cut ∧
        f_cut.biUnion vSupp = tetFinset t₀ ∧
        ((truncNhdTetEmit m K' f' t₀).filter (fun q => decide (f_cut ⊆ tetFinset q))).length = 1 := by
      rcases hActiveArms t₀ ht₀ hat₀ hbt₀ with
        ⟨a₀, b₀, b₁, b₂, hLA, hLB, hb01, hb12⟩ |
        ⟨a₀, a₁, a₂, b₀, hLA, hLB, ha01, ha12⟩ |
        ⟨a₀, a₁, b₀, b₁, hLA, hLB, ha01, hb01⟩
      · have ha₀ : a₀ ∈ tetFinset t₀ ∧ a₀ ∈ X₀ := (hMem_LA t₀ a₀).mp (by rw [hLA]; simp)
        have hb₀ : b₀ ∈ tetFinset t₀ ∧ b₀ ∉ X₀ := (hMem_LB t₀ b₀).mp (by rw [hLB]; simp)
        have hb₁ : b₁ ∈ tetFinset t₀ ∧ b₁ ∉ X₀ := (hMem_LB t₀ b₁).mp (by rw [hLB]; simp)
        have hb₂ : b₂ ∈ tetFinset t₀ ∧ b₂ ∉ X₀ := (hMem_LB t₀ b₂).mp (by rw [hLB]; simp)
        have hEx0 : ∃ t ∈ K'.tets, a₀ ∈ tetFinset t ∧ b₀ ∈ tetFinset t := ⟨t₀, ht₀, ha₀.1, hb₀.1⟩
        have hEx1 : ∃ t ∈ K'.tets, a₀ ∈ tetFinset t ∧ b₁ ∈ tetFinset t := ⟨t₀, ht₀, ha₀.1, hb₁.1⟩
        have hEx2 : ∃ t ∈ K'.tets, a₀ ∈ tetFinset t ∧ b₂ ∈ tetFinset t := ⟨t₀, ht₀, ha₀.1, hb₂.1⟩
        have hm01 : mk {a₀, b₀} ≠ mk {a₀, b₁} := fun h =>
          ne_of_lt hb01 ((hPair_inj a₀ b₀ a₀ b₁ ha₀.2 hb₀.2 ha₀.2 hb₁.2 hEx0 hEx1).mp h).2
        have hm02 : mk {a₀, b₀} ≠ mk {a₀, b₂} := fun h =>
          ne_of_lt (lt_trans hb01 hb12)
            ((hPair_inj a₀ b₀ a₀ b₂ ha₀.2 hb₀.2 ha₀.2 hb₂.2 hEx0 hEx2).mp h).2
        have hm12 : mk {a₀, b₁} ≠ mk {a₀, b₂} := fun h =>
          ne_of_lt hb12 ((hPair_inj a₀ b₁ a₀ b₂ ha₀.2 hb₁.2 ha₀.2 hb₂.2 hEx1 hEx2).mp h).2
        let f_cut : Finset (Fin nV) := {mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}}
        refine ⟨f_cut, ?_, ?_, ?_, ?_⟩
        · dsimp only [f_cut]
          rw [Finset.card_insert_of_notMem (by simp [hm01, hm02]),
              Finset.card_insert_of_notMem (by simp [hm12]),
              Finset.card_singleton]
        · have ha_eq : a = a₀ := by rw [hLA] at ha_LA₀; simpa using ha_LA₀
          have hb_eq : b = b₀ ∨ b = b₁ ∨ b = b₂ := by rw [hLB] at hb_LB₀; simpa using hb_LB₀
          rw [hv_mk, ha_eq]
          rcases hb_eq with rfl | rfl | rfl <;> simp [f_cut]
        · dsimp only [f_cut]
          rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
              hvSupp_mk _ (hPair_mem a₀ b₀ ha₀.2 hb₀.2 hEx0),
              hvSupp_mk _ (hPair_mem a₀ b₁ ha₀.2 hb₁.2 hEx1),
              hvSupp_mk _ (hPair_mem a₀ b₂ ha₀.2 hb₂.2 hEx2),
              (hLen_AB t₀ ht₀).2, hLA, hLB]
          ext z; clear *-
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; tauto
        · rw [hEmit_eq t₀, hFilter_orient_len, hLA, hLB]
          dsimp only [raw_of]
          have hSub : f_cut ⊆ tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}) := by
            intro z hz
            simp only [f_cut, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl <;> simp
          rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hSub)),
              List.filter_nil, List.length_singleton]
      · have ha₀ : a₀ ∈ tetFinset t₀ ∧ a₀ ∈ X₀ := (hMem_LA t₀ a₀).mp (by rw [hLA]; simp)
        have ha₁ : a₁ ∈ tetFinset t₀ ∧ a₁ ∈ X₀ := (hMem_LA t₀ a₁).mp (by rw [hLA]; simp)
        have ha₂ : a₂ ∈ tetFinset t₀ ∧ a₂ ∈ X₀ := (hMem_LA t₀ a₂).mp (by rw [hLA]; simp)
        have hb₀ : b₀ ∈ tetFinset t₀ ∧ b₀ ∉ X₀ := (hMem_LB t₀ b₀).mp (by rw [hLB]; simp)
        have hEx0 : ∃ t ∈ K'.tets, a₀ ∈ tetFinset t ∧ b₀ ∈ tetFinset t := ⟨t₀, ht₀, ha₀.1, hb₀.1⟩
        have hEx1 : ∃ t ∈ K'.tets, a₁ ∈ tetFinset t ∧ b₀ ∈ tetFinset t := ⟨t₀, ht₀, ha₁.1, hb₀.1⟩
        have hEx2 : ∃ t ∈ K'.tets, a₂ ∈ tetFinset t ∧ b₀ ∈ tetFinset t := ⟨t₀, ht₀, ha₂.1, hb₀.1⟩
        have hm01 : mk {a₀, b₀} ≠ mk {a₁, b₀} := fun h =>
          ne_of_lt ha01 ((hPair_inj a₀ b₀ a₁ b₀ ha₀.2 hb₀.2 ha₁.2 hb₀.2 hEx0 hEx1).mp h).1
        have hm02 : mk {a₀, b₀} ≠ mk {a₂, b₀} := fun h =>
          ne_of_lt (lt_trans ha01 ha12)
            ((hPair_inj a₀ b₀ a₂ b₀ ha₀.2 hb₀.2 ha₂.2 hb₀.2 hEx0 hEx2).mp h).1
        have hm12 : mk {a₁, b₀} ≠ mk {a₂, b₀} := fun h =>
          ne_of_lt ha12 ((hPair_inj a₁ b₀ a₂ b₀ ha₁.2 hb₀.2 ha₂.2 hb₀.2 hEx1 hEx2).mp h).1
        let f_cut : Finset (Fin nV) := {mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀}}
        refine ⟨f_cut, ?_, ?_, ?_, ?_⟩
        · dsimp only [f_cut]
          rw [Finset.card_insert_of_notMem (by simp [hm01, hm02]),
              Finset.card_insert_of_notMem (by simp [hm12]),
              Finset.card_singleton]
        · have ha_eq : a = a₀ ∨ a = a₁ ∨ a = a₂ := by rw [hLA] at ha_LA₀; simpa using ha_LA₀
          have hb_eq : b = b₀ := by rw [hLB] at hb_LB₀; simpa using hb_LB₀
          rw [hv_mk, hb_eq]
          rcases ha_eq with rfl | rfl | rfl <;> simp [f_cut]
        · dsimp only [f_cut]
          rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
              hvSupp_mk _ (hPair_mem a₀ b₀ ha₀.2 hb₀.2 hEx0),
              hvSupp_mk _ (hPair_mem a₁ b₀ ha₁.2 hb₀.2 hEx1),
              hvSupp_mk _ (hPair_mem a₂ b₀ ha₂.2 hb₀.2 hEx2),
              (hLen_AB t₀ ht₀).2, hLA, hLB]
          ext z; clear *-
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; tauto
        · rw [hEmit_eq t₀, hFilter_orient_len, hLA, hLB]
          dsimp only [raw_of]
          have hNot1 : ¬ (f_cut ⊆ tetFinset (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀})) := by
            intro hSub
            have hm₀_in := hSub (show mk {a₀, b₀} ∈ f_cut by simp [f_cut])
            simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm₀_in
            rcases hm₀_in with h | h | h | h
            · exact hSing_ne_pair a₀ a₀ b₀ ha₀.2 ha₀.2 hb₀.2 hEx0 h.symm
            · exact hSing_ne_pair a₁ a₀ b₀ ha₁.2 ha₀.2 hb₀.2 hEx0 h.symm
            · exact hSing_ne_pair a₂ a₀ b₀ ha₂.2 ha₀.2 hb₀.2 hEx0 h.symm
            · exact hm02 h
          have hNot2 : ¬ (f_cut ⊆ tetFinset (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀})) := by
            intro hSub
            have hm₀_in := hSub (show mk {a₀, b₀} ∈ f_cut by simp [f_cut])
            simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm₀_in
            rcases hm₀_in with h | h | h | h
            · exact hSing_ne_pair a₀ a₀ b₀ ha₀.2 ha₀.2 hb₀.2 hEx0 h.symm
            · exact hSing_ne_pair a₁ a₀ b₀ ha₁.2 ha₀.2 hb₀.2 hEx0 h.symm
            · exact hm01 h
            · exact hm02 h
          have hSub3 : f_cut ⊆ tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀}) := by
            intro z hz
            simp only [f_cut, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl <;> simp
          rw [List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hNot1])),
              List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hNot2])),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hSub3)),
              List.filter_nil, List.length_singleton]
      · have ha₀ : a₀ ∈ tetFinset t₀ ∧ a₀ ∈ X₀ := (hMem_LA t₀ a₀).mp (by rw [hLA]; simp)
        have ha₁ : a₁ ∈ tetFinset t₀ ∧ a₁ ∈ X₀ := (hMem_LA t₀ a₁).mp (by rw [hLA]; simp)
        have hb₀ : b₀ ∈ tetFinset t₀ ∧ b₀ ∉ X₀ := (hMem_LB t₀ b₀).mp (by rw [hLB]; simp)
        have hb₁ : b₁ ∈ tetFinset t₀ ∧ b₁ ∉ X₀ := (hMem_LB t₀ b₁).mp (by rw [hLB]; simp)
        have hEx00 : ∃ t ∈ K'.tets, a₀ ∈ tetFinset t ∧ b₀ ∈ tetFinset t := ⟨t₀, ht₀, ha₀.1, hb₀.1⟩
        have hEx01 : ∃ t ∈ K'.tets, a₀ ∈ tetFinset t ∧ b₁ ∈ tetFinset t := ⟨t₀, ht₀, ha₀.1, hb₁.1⟩
        have hEx10 : ∃ t ∈ K'.tets, a₁ ∈ tetFinset t ∧ b₀ ∈ tetFinset t := ⟨t₀, ht₀, ha₁.1, hb₀.1⟩
        have hEx11 : ∃ t ∈ K'.tets, a₁ ∈ tetFinset t ∧ b₁ ∈ tetFinset t := ⟨t₀, ht₀, ha₁.1, hb₁.1⟩
        have h00_01 : mk {a₀, b₀} ≠ mk {a₀, b₁} := fun h =>
          ne_of_lt hb01 ((hPair_inj a₀ b₀ a₀ b₁ ha₀.2 hb₀.2 ha₀.2 hb₁.2 hEx00 hEx01).mp h).2
        have h00_10 : mk {a₀, b₀} ≠ mk {a₁, b₀} := fun h =>
          ne_of_lt ha01 ((hPair_inj a₀ b₀ a₁ b₀ ha₀.2 hb₀.2 ha₁.2 hb₀.2 hEx00 hEx10).mp h).1
        have h00_11 : mk {a₀, b₀} ≠ mk {a₁, b₁} := fun h =>
          ne_of_lt ha01 ((hPair_inj a₀ b₀ a₁ b₁ ha₀.2 hb₀.2 ha₁.2 hb₁.2 hEx00 hEx11).mp h).1
        have h01_10 : mk {a₀, b₁} ≠ mk {a₁, b₀} := fun h =>
          ne_of_lt ha01 ((hPair_inj a₀ b₁ a₁ b₀ ha₀.2 hb₁.2 ha₁.2 hb₀.2 hEx01 hEx10).mp h).1
        have h01_11 : mk {a₀, b₁} ≠ mk {a₁, b₁} := fun h =>
          ne_of_lt ha01 ((hPair_inj a₀ b₁ a₁ b₁ ha₀.2 hb₁.2 ha₁.2 hb₁.2 hEx01 hEx11).mp h).1
        have h10_11 : mk {a₁, b₀} ≠ mk {a₁, b₁} := fun h =>
          ne_of_lt hb01 ((hPair_inj a₁ b₀ a₁ b₁ ha₁.2 hb₀.2 ha₁.2 hb₁.2 hEx10 hEx11).mp h).2
        have ha_eq : a = a₀ ∨ a = a₁ := by rw [hLA] at ha_LA₀; simpa using ha_LA₀
        have hb_eq : b = b₀ ∨ b = b₁ := by rw [hLB] at hb_LB₀; simpa using hb_LB₀
        by_cases hCase01 : a = a₀ ∧ b = b₁
        · let f_cut : Finset (Fin nV) := {mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}}
          refine ⟨f_cut, ?_, ?_, ?_, ?_⟩
          · dsimp only [f_cut]
            rw [Finset.card_insert_of_notMem (by simp [h00_01, h00_11]),
                Finset.card_insert_of_notMem (by simp [h01_11]),
                Finset.card_singleton]
          · rw [hv_mk, hCase01.1, hCase01.2]; simp [f_cut]
          · dsimp only [f_cut]
            rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
                hvSupp_mk _ (hPair_mem a₀ b₀ ha₀.2 hb₀.2 hEx00),
                hvSupp_mk _ (hPair_mem a₀ b₁ ha₀.2 hb₁.2 hEx01),
                hvSupp_mk _ (hPair_mem a₁ b₁ ha₁.2 hb₁.2 hEx11),
                (hLen_AB t₀ ht₀).2, hLA, hLB]
            ext z; clear *-
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; tauto
          · rw [hEmit_eq t₀, hFilter_orient_len, hLA, hLB]
            dsimp only [raw_of]
            have hSub1 : f_cut ⊆ tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}) := by
              intro z hz
              simp only [f_cut, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl <;> simp
            have hNot2 : ¬ (f_cut ⊆ tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁})) := by
              intro hSub
              have hm_in := hSub (show mk {a₀, b₁} ∈ f_cut by simp [f_cut])
              simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm_in
              rcases hm_in with h | h | h | h
              · exact hSing_ne_pair a₀ a₀ b₁ ha₀.2 ha₀.2 hb₁.2 hEx01 h.symm
              · exact h00_01 h.symm
              · exact h01_10 h
              · exact h01_11 h
            have hNot3 : ¬ (f_cut ⊆ tetFinset (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})) := by
              intro hSub
              have hm_in := hSub (show mk {a₀, b₁} ∈ f_cut by simp [f_cut])
              simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm_in
              rcases hm_in with h | h | h | h
              · exact hSing_ne_pair a₀ a₀ b₁ ha₀.2 ha₀.2 hb₁.2 hEx01 h.symm
              · exact hSing_ne_pair a₁ a₀ b₁ ha₁.2 ha₀.2 hb₁.2 hEx01 h.symm
              · exact h01_10 h
              · exact h01_11 h
            rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hSub1)),
                List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hNot2])),
                List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hNot3])),
                List.filter_nil, List.length_singleton]
        · let f_cut : Finset (Fin nV) := {mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}}
          refine ⟨f_cut, ?_, ?_, ?_, ?_⟩
          · dsimp only [f_cut]
            rw [Finset.card_insert_of_notMem (by simp [h00_10, h00_11]),
                Finset.card_insert_of_notMem (by simp [h10_11]),
                Finset.card_singleton]
          · rw [hv_mk]
            rcases ha_eq with rfl | rfl <;> rcases hb_eq with rfl | rfl
            · simp [f_cut]
            · exact absurd ⟨rfl, rfl⟩ hCase01
            · simp [f_cut]
            · simp [f_cut]
          · dsimp only [f_cut]
            rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
                hvSupp_mk _ (hPair_mem a₀ b₀ ha₀.2 hb₀.2 hEx00),
                hvSupp_mk _ (hPair_mem a₁ b₀ ha₁.2 hb₀.2 hEx10),
                hvSupp_mk _ (hPair_mem a₁ b₁ ha₁.2 hb₁.2 hEx11),
                (hLen_AB t₀ ht₀).2, hLA, hLB]
            ext z; clear *-
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; tauto
          · rw [hEmit_eq t₀, hFilter_orient_len, hLA, hLB]
            dsimp only [raw_of]
            have hNot1 : ¬ (f_cut ⊆ tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁})) := by
              intro hSub
              have hm_in := hSub (show mk {a₁, b₀} ∈ f_cut by simp [f_cut])
              simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm_in
              rcases hm_in with h | h | h | h
              · exact hSing_ne_pair a₀ a₁ b₀ ha₀.2 ha₁.2 hb₀.2 hEx10 h.symm
              · exact h00_10 h.symm
              · exact h01_10 h.symm
              · exact h10_11 h
            have hSub2 : f_cut ⊆ tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}) := by
              intro z hz
              simp only [f_cut, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl <;> simp
            have hNot3 : ¬ (f_cut ⊆ tetFinset (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})) := by
              intro hSub
              have hm_in := hSub (show mk {a₀, b₀} ∈ f_cut by simp [f_cut])
              simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm_in
              rcases hm_in with h | h | h | h
              · exact hSing_ne_pair a₀ a₀ b₀ ha₀.2 ha₀.2 hb₀.2 hEx00 h.symm
              · exact hSing_ne_pair a₁ a₀ b₀ ha₁.2 ha₀.2 hb₀.2 hEx00 h.symm
              · exact h00_10 h
              · exact h00_11 h
            rw [List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hNot1])),
                List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hSub2)),
                List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hNot3])),
                List.filter_nil, List.length_singleton]
    obtain ⟨f_cut, hf_card, hv_f, hf_supp, hf_len₀⟩ := hLocalCut
    have hNodup_tets : K'.tets.Nodup := List.Nodup.of_map tetFinset hValid.2.1
    have hInj_tet : ∀ t₁ ∈ K'.tets, ∀ t₂ ∈ K'.tets, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
      (List.nodup_map_iff_inj_on hNodup_tets).mp hValid.2.1
    have hOtherZero : ∀ t ∈ K'.tets, t ≠ t₀ →
        ((truncNhdTetEmit m K' f' t).filter (fun q => decide (f_cut ⊆ tetFinset q))).length = 0 := by
      intro t ht hne
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq hdec
      have hSub : f_cut ⊆ tetFinset q := of_decide_eq_true hdec
      have hSuppSub : tetFinset t₀ ⊆ tetFinset t := by
        rw [← hf_supp]
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨u, hu_f, hz_u⟩
        exact hEmit_supp t ht q hq u (hSub hu_f) hz_u
      have hTetEq : tetFinset t₀ = tetFinset t :=
        Finset.eq_of_subset_of_card_le hSuppSub (by rw [htet_card4 t ht, htet_card4 t₀ ht₀])
      exact hne (hInj_tet t ht t₀ ht₀ hTetEq.symm)
    refine ⟨f_cut, ⟨hf_card, ?_⟩, hv_f⟩
    change ((K'.tets.flatMap (truncNhdTetEmit m K' f')).filter
      (fun q => decide (f_cut ⊆ tetFinset q))).length = 1
    rw [List.filter_flatMap, List.length_flatMap, ← List.sum_toFinset _ hNodup_tets]
    rw [Finset.sum_eq_single t₀]
    · exact hf_len₀
    · intro t ht hne
      exact hOtherZero t (List.mem_toFinset.mp ht) hne
    · intro hNotMem
      exact absurd (List.mem_toFinset.mpr ht₀) hNotMem

  
  have hPairEqIff : ∀ {α : Type} [DecidableEq α] (x₁ y₁ x₂ y₂ : α),
      ({x₁, y₁} : Finset α) = {x₂, y₂} ↔ (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
    clear *-
    intro α _ x₁ y₁ x₂ y₂
    constructor
    · intro h
      have hx₁ : x₁ = x₂ ∨ x₁ = y₂ := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (Finset.ext_iff.mp h x₁).mp (by simp)
      have hy₁ : y₁ = x₂ ∨ y₁ = y₂ := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (Finset.ext_iff.mp h y₁).mp (by simp)
      have hx₂ : x₂ = x₁ ∨ x₂ = y₁ := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (Finset.ext_iff.mp h.symm x₂).mp (by simp)
      have hy₂ : y₂ = x₁ ∨ y₂ = y₁ := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (Finset.ext_iff.mp h.symm y₂).mp (by simp)
      rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl <;>
        rcases hx₂ with h1 | h1 <;> rcases hy₂ with h2 | h2 <;> tauto
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact Finset.pair_comm _ _

  have hTriEdges : ∀ {α : Type} [DecidableEq α] (x y z : α),
      x ≠ y → x ≠ z → y ≠ z → ∀ c : Finset α,
      (c.card = 2 ∧ c ⊆ ({x, y, z} : Finset α)) ↔
        c ∈ ({{x, y}, {x, z}, {y, z}} : Finset (Finset α)) := by
    clear *-
    intro α _ x y z hxy hxz hyz c
    constructor
    · rintro ⟨hc2, hsub⟩
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hc2
      have hu : u = x ∨ u = y ∨ u = z := by
        simpa using hsub (Finset.mem_insert_self u {w})
      have hw : w = x ∨ w = y ∨ w = z := by
        simpa using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · exact absurd rfl huw
      · simp
      · simp
      · simp [Finset.pair_comm]
      · exact absurd rfl huw
      · simp
      · simp [Finset.pair_comm]
      · simp [Finset.pair_comm]
      · exact absurd rfl huw
    · intro hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨Finset.card_pair hxy, by intro a ha; simp at ha ⊢; tauto⟩
      · exact ⟨Finset.card_pair hxz, by intro a ha; simp at ha ⊢; tauto⟩
      · exact ⟨Finset.card_pair hyz, by intro a ha; simp at ha ⊢; tauto⟩

  have hStrDist : ∀ {β : Type} [DecidableEq β] (w₁ w₂ : β), w₁ ≠ w₂ →
      (∅ : Finset β) ≠ {w₁} ∧ (∅ : Finset β) ≠ {w₂} ∧ (∅ : Finset β) ≠ {w₁, w₂} ∧
      ({w₁} : Finset β) ≠ ∅ ∧ ({w₂} : Finset β) ≠ ∅ ∧ ({w₁, w₂} : Finset β) ≠ ∅ ∧
      ({w₁} : Finset β) ≠ {w₂} ∧ ({w₂} : Finset β) ≠ {w₁} ∧
      ({w₁} : Finset β) ≠ {w₁, w₂} ∧ ({w₁, w₂} : Finset β) ≠ {w₁} ∧
      ({w₂} : Finset β) ≠ {w₁, w₂} ∧ ({w₁, w₂} : Finset β) ≠ {w₂} := by
    clear *-
    intro β _ w₁ w₂ hw
    have h12 : ({w₁} : Finset β) ≠ {w₁, w₂} := by
      intro h; have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair hw] at this; omega
    have h21 : ({w₂} : Finset β) ≠ {w₁, w₂} := by
      intro h; have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair hw] at this; omega
    exact ⟨by simp, by simp, (Finset.insert_ne_empty w₁ {w₂}).symm,
      by simp, by simp, Finset.insert_ne_empty w₁ {w₂},
      by simp [hw], by simp [hw.symm], h12, h12.symm, h21, h21.symm⟩

  have hTpl1 : ∀ (nK nV₀ : ℕ)
      (ψ_V : Fin nV₀ → Finset (Fin nK)) (ψ_E : Finset (Fin nV₀) → Finset (Fin nK)),
      (∀ x y : Fin nV₀, ψ_E {x, y} = ψ_V x ∪ ψ_V y) →
      ∀ (w₁ w₂ : Fin nK), w₁ ≠ w₂ →
      ∀ (cap m₁ m₂ : Fin nV₀),
        cap ≠ m₁ → cap ≠ m₂ → m₁ ≠ m₂ →
        ψ_V cap = ∅ → ψ_V m₁ = {w₁} → ψ_V m₂ = {w₂} →
        let L : List (Finset (Fin nV₀)) := [{cap, m₁, m₂}]
        let Vt := (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ L, u ∈ f)
        let Et := (Finset.univ : Finset (Finset (Fin nV₀))).filter
          (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
        (∀ u ∈ Vt, ψ_V u ⊆ {w₁, w₂}) ∧
        (∀ c ∈ Et, ψ_E c ⊆ {w₁, w₂}) ∧
        Vt.filter (fun u => ψ_V u = ∅) = {cap} ∧
        Et.filter (fun c => ψ_E c = ∅) = ∅ ∧
        Vt.filter (fun u => ψ_V u = {w₁}) = {m₁} ∧
        Vt.filter (fun u => ψ_V u = {w₂}) = {m₂} ∧
        Et.filter (fun c => ψ_E c = {w₁}) = {{cap, m₁}} ∧
        Et.filter (fun c => ψ_E c = {w₂}) = {{cap, m₂}} ∧
        ((Vt.filter (fun u => ψ_V u = {w₁, w₂})).card : ℤ) -
          ((Et.filter (fun c => ψ_E c = {w₁, w₂})).card : ℤ) + (L.length : ℤ) = 0 := by
    clear *- hTriEdges hStrDist
    intro nK nV₀ ψ_V ψ_E hPsiPair w₁ w₂ hw cap m₁ m₂ h_ap_m1 h_ap_m2 h_m1_m2 hψ_ap hψ_m1 hψ_m2
    dsimp only
    obtain ⟨d01, d02, d0η, d10, d20, dη0, d12, d21, d1η, dη1, d2η, dη2⟩ := hStrDist w₁ w₂ hw
    have hV : (Finset.univ : Finset (Fin nV₀)).filter
        (fun u => ∃ f ∈ ([{cap, m₁, m₂}] : List (Finset (Fin nV₀))), u ∈ f) =
        {cap, m₁, m₂} := by ext u; simp
    have hE : (Finset.univ : Finset (Finset (Fin nV₀))).filter
        (fun c => c.card = 2 ∧ ∃ f ∈ ([{cap, m₁, m₂}] : List (Finset (Fin nV₀))), c ⊆ f) =
        {{cap, m₁}, {cap, m₂}, {m₁, m₂}} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton, exists_eq_left,
        hTriEdges cap m₁ m₂ h_ap_m1 h_ap_m2 h_m1_m2]
    have he1 : ψ_E {cap, m₁} = {w₁} := by rw [hPsiPair, hψ_ap, hψ_m1, Finset.empty_union]
    have he2 : ψ_E {cap, m₂} = {w₂} := by rw [hPsiPair, hψ_ap, hψ_m2, Finset.empty_union]
    have he3 : ψ_E {m₁, m₂} = {w₁, w₂} := by rw [hPsiPair, hψ_m1, hψ_m2]; rfl
    rw [hV, hE]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [hψ_ap]; exact Finset.empty_subset _
      · rw [hψ_m1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [hψ_m2]; intro z hz; simp at hz ⊢; right; exact hz
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · rw [he1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [he2]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [he3]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_m1, hψ_m2, d10, d20, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, d10, d20, dη0, ↓reduceIte]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_m1, hψ_m2, d01, d21, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_m1, hψ_m2, d02, d12, ↓reduceIte]
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, d21, dη1, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, d12, dη2, ↓reduceIte]; rfl
    · have hVf : ({cap, m₁, m₂} : Finset (Fin nV₀)).filter (fun u => ψ_V u = {w₁, w₂}) = ∅ := by
        simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_m1, hψ_m2, d0η, d1η, d2η, ↓reduceIte]
      have hEf : ({{cap, m₁}, {cap, m₂}, {m₁, m₂}} : Finset (Finset (Fin nV₀))).filter
          (fun c => ψ_E c = {w₁, w₂}) = {{m₁, m₂}} := by
        simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, d1η, d2η, ↓reduceIte]
      rw [hVf, hEf, Finset.card_empty, Finset.card_singleton, List.length_singleton]
      norm_num

  have hTpl2 : ∀ (nK nV₀ : ℕ)
      (ψ_V : Fin nV₀ → Finset (Fin nK)) (ψ_E : Finset (Fin nV₀) → Finset (Fin nK)),
      (∀ x y : Fin nV₀, ψ_E {x, y} = ψ_V x ∪ ψ_V y) →
      ∀ (w₁ w₂ : Fin nK), w₁ ≠ w₂ →
      ∀ (cap s₁ m₁ m₂ : Fin nV₀),
        cap ≠ s₁ → cap ≠ m₁ → cap ≠ m₂ → s₁ ≠ m₁ → s₁ ≠ m₂ → m₁ ≠ m₂ →
        ψ_V cap = ∅ → ψ_V s₁ = {w₁} → ψ_V m₁ = {w₁} → ψ_V m₂ = {w₂} →
        ∀ (L : List (Finset (Fin nV₀))), L.length = 2 →
        (∀ f, f ∈ L ↔ f = {s₁, cap, m₂} ∨ f = {s₁, m₁, m₂}) →
        let Vt := (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ L, u ∈ f)
        let Et := (Finset.univ : Finset (Finset (Fin nV₀))).filter
          (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
        (∀ u ∈ Vt, ψ_V u ⊆ {w₁, w₂}) ∧
        (∀ c ∈ Et, ψ_E c ⊆ {w₁, w₂}) ∧
        Vt.filter (fun u => ψ_V u = ∅) = {cap} ∧
        Et.filter (fun c => ψ_E c = ∅) = ∅ ∧
        Vt.filter (fun u => ψ_V u = {w₁}) = {s₁, m₁} ∧
        Vt.filter (fun u => ψ_V u = {w₂}) = {m₂} ∧
        Et.filter (fun c => ψ_E c = {w₁}) = {{cap, s₁}, {s₁, m₁}} ∧
        Et.filter (fun c => ψ_E c = {w₂}) = {{cap, m₂}} ∧
        ((Vt.filter (fun u => ψ_V u = {w₁, w₂})).card : ℤ) -
          ((Et.filter (fun c => ψ_E c = {w₁, w₂})).card : ℤ) + (L.length : ℤ) = 0 := by
    clear *- hPairEqIff hTriEdges hStrDist
    intro nK nV₀ ψ_V ψ_E hPsiPair w₁ w₂ hw cap s₁ m₁ m₂
      h_ap_s1 h_ap_m1 h_ap_m2 h_s1_m1 h_s1_m2 h_m1_m2
      hψ_ap hψ_s1 hψ_m1 hψ_m2 L hL_len hL_mem
    dsimp only
    obtain ⟨d01, d02, d0η, d10, d20, dη0, d12, d21, d1η, dη1, d2η, dη2⟩ := hStrDist w₁ w₂ hw
    have hV : (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ L, u ∈ f) =
        {cap, s₁, m₁, m₂} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL_mem,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨f, rfl | rfl, huf⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at huf <;>
          rcases huf with hu | hu | hu <;> rw [hu] <;> simp
      · intro h; rcases h with hu | hu | hu | hu <;> rw [hu]
        · exact ⟨{s₁, cap, m₂}, Or.inl rfl, by simp⟩
        · exact ⟨{s₁, cap, m₂}, Or.inl rfl, by simp⟩
        · exact ⟨{s₁, m₁, m₂}, Or.inr rfl, by simp⟩
        · exact ⟨{s₁, m₁, m₂}, Or.inr rfl, by simp⟩
    have hE : (Finset.univ : Finset (Finset (Fin nV₀))).filter
        (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f) =
        {{cap, s₁}, {s₁, m₁}, {cap, m₂}, {s₁, m₂}, {m₁, m₂}} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL_mem]
      have hSplit : (c.card = 2 ∧ ∃ f, (f = {s₁, cap, m₂} ∨ f = {s₁, m₁, m₂}) ∧ c ⊆ f) ↔
          (c.card = 2 ∧ c ⊆ {s₁, cap, m₂}) ∨ (c.card = 2 ∧ c ⊆ {s₁, m₁, m₂}) := by
        constructor
        · rintro ⟨hc2, f, rfl | rfl, hcf⟩
          · exact Or.inl ⟨hc2, hcf⟩
          · exact Or.inr ⟨hc2, hcf⟩
        · rintro (⟨hc2, hcf⟩ | ⟨hc2, hcf⟩)
          · exact ⟨hc2, {s₁, cap, m₂}, Or.inl rfl, hcf⟩
          · exact ⟨hc2, {s₁, m₁, m₂}, Or.inr rfl, hcf⟩
      rw [hSplit, hTriEdges s₁ cap m₂ h_ap_s1.symm h_s1_m2 h_ap_m2,
          hTriEdges s₁ m₁ m₂ h_s1_m1 h_s1_m2 h_m1_m2]
      have hcomm : ({s₁, cap} : Finset (Fin nV₀)) = {cap, s₁} := Finset.pair_comm _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hcomm]
      constructor
      · rintro ((hc | hc | hc) | (hc | hc | hc)) <;> rw [hc] <;> simp
      · rintro (hc | hc | hc | hc | hc) <;> rw [hc] <;> simp
    have he1 : ψ_E {cap, s₁} = {w₁} := by rw [hPsiPair, hψ_ap, hψ_s1, Finset.empty_union]
    have he2 : ψ_E {s₁, m₁} = {w₁} := by rw [hPsiPair, hψ_s1, hψ_m1, Finset.union_idempotent]
    have he3 : ψ_E {cap, m₂} = {w₂} := by rw [hPsiPair, hψ_ap, hψ_m2, Finset.empty_union]
    have he4 : ψ_E {s₁, m₂} = {w₁, w₂} := by rw [hPsiPair, hψ_s1, hψ_m2]; rfl
    have he5 : ψ_E {m₁, m₂} = {w₁, w₂} := by rw [hPsiPair, hψ_m1, hψ_m2]; rfl
    rw [hV, hE]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [hψ_ap]; exact Finset.empty_subset _
      · rw [hψ_s1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [hψ_m1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [hψ_m2]; intro z hz; simp at hz ⊢; right; exact hz
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [he1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [he2]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [he3]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [he4]
      · rw [he5]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_m2, d10, d20, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, d10, d20, dη0, ↓reduceIte]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_m2, d01, d21, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_m2, d02, d12, ↓reduceIte]
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, d21, dη1, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, d12, dη2, ↓reduceIte]; rfl
    · have hVf : ({cap, s₁, m₁, m₂} : Finset (Fin nV₀)).filter (fun u => ψ_V u = {w₁, w₂}) = ∅ := by
        simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_m2, d0η, d1η, d2η, ↓reduceIte]
      have hEf : ({{cap, s₁}, {s₁, m₁}, {cap, m₂}, {s₁, m₂}, {m₁, m₂}} : Finset (Finset (Fin nV₀))).filter
          (fun c => ψ_E c = {w₁, w₂}) = {{s₁, m₂}, {m₁, m₂}} := by
        simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, d1η, d2η, ↓reduceIte]
      have hPairNe : ({s₁, m₂} : Finset (Fin nV₀)) ≠ {m₁, m₂} := by
        rw [Ne, hPairEqIff]; clear *- h_s1_m1 h_s1_m2; tauto
      rw [hVf, hEf, hL_len, Finset.card_empty, Finset.card_pair hPairNe]
      norm_num

  have hTpl3 : ∀ (nK nV₀ : ℕ)
      (ψ_V : Fin nV₀ → Finset (Fin nK)) (ψ_E : Finset (Fin nV₀) → Finset (Fin nK)),
      (∀ x y : Fin nV₀, ψ_E {x, y} = ψ_V x ∪ ψ_V y) →
      ∀ (w₁ w₂ : Fin nK), w₁ ≠ w₂ →
      ∀ (cap m₁ m₂ r : Fin nV₀),
        cap ≠ m₁ → cap ≠ m₂ → cap ≠ r → m₁ ≠ m₂ → m₁ ≠ r → m₂ ≠ r →
        ψ_V cap = ∅ → ψ_V m₁ = {w₁} → ψ_V m₂ = {w₂} → ψ_V r = {w₁, w₂} →
        let L : List (Finset (Fin nV₀)) := [{cap, m₂, r}, {cap, m₁, r}]
        let Vt := (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ L, u ∈ f)
        let Et := (Finset.univ : Finset (Finset (Fin nV₀))).filter
          (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
        (∀ u ∈ Vt, ψ_V u ⊆ {w₁, w₂}) ∧
        (∀ c ∈ Et, ψ_E c ⊆ {w₁, w₂}) ∧
        Vt.filter (fun u => ψ_V u = ∅) = {cap} ∧
        Et.filter (fun c => ψ_E c = ∅) = ∅ ∧
        Vt.filter (fun u => ψ_V u = {w₁}) = {m₁} ∧
        Vt.filter (fun u => ψ_V u = {w₂}) = {m₂} ∧
        Et.filter (fun c => ψ_E c = {w₁}) = {{cap, m₁}} ∧
        Et.filter (fun c => ψ_E c = {w₂}) = {{cap, m₂}} ∧
        ((Vt.filter (fun u => ψ_V u = {w₁, w₂})).card : ℤ) -
          ((Et.filter (fun c => ψ_E c = {w₁, w₂})).card : ℤ) + (L.length : ℤ) = 0 := by
    clear *- hPairEqIff hTriEdges hStrDist
    intro nK nV₀ ψ_V ψ_E hPsiPair w₁ w₂ hw cap m₁ m₂ r
      h_ap_m1 h_ap_m2 h_ap_r h_m1_m2 h_m1_r h_m2_r
      hψ_ap hψ_m1 hψ_m2 hψ_r
    dsimp only
    obtain ⟨d01, d02, d0η, d10, d20, dη0, d12, d21, d1η, dη1, d2η, dη2⟩ := hStrDist w₁ w₂ hw
    have hV : (Finset.univ : Finset (Fin nV₀)).filter
        (fun u => ∃ f ∈ ([{cap, m₂, r}, {cap, m₁, r}] : List (Finset (Fin nV₀))), u ∈ f) =
        {cap, m₁, m₂, r} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨f, rfl | rfl, huf⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at huf <;>
          rcases huf with hu | hu | hu <;> rw [hu] <;> simp
      · intro h; rcases h with hu | hu | hu | hu <;> rw [hu]
        · exact ⟨{cap, m₂, r}, Or.inl rfl, by simp⟩
        · exact ⟨{cap, m₁, r}, Or.inr rfl, by simp⟩
        · exact ⟨{cap, m₂, r}, Or.inl rfl, by simp⟩
        · exact ⟨{cap, m₂, r}, Or.inl rfl, by simp⟩
    have hE : (Finset.univ : Finset (Finset (Fin nV₀))).filter
        (fun c => c.card = 2 ∧ ∃ f ∈ ([{cap, m₂, r}, {cap, m₁, r}] : List (Finset (Fin nV₀))), c ⊆ f) =
        {{cap, m₁}, {cap, m₂}, {cap, r}, {m₁, r}, {m₂, r}} := by
      ext c
      have hSplit : (c.card = 2 ∧ ∃ f ∈ ([{cap, m₂, r}, {cap, m₁, r}] : List (Finset (Fin nV₀))), c ⊆ f) ↔
          (c.card = 2 ∧ c ⊆ {cap, m₂, r}) ∨ (c.card = 2 ∧ c ⊆ {cap, m₁, r}) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨hc2, f, rfl | rfl, hcf⟩
          · exact Or.inl ⟨hc2, hcf⟩
          · exact Or.inr ⟨hc2, hcf⟩
        · rintro (⟨hc2, hcf⟩ | ⟨hc2, hcf⟩)
          · exact ⟨hc2, {cap, m₂, r}, Or.inl rfl, hcf⟩
          · exact ⟨hc2, {cap, m₁, r}, Or.inr rfl, hcf⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hSplit, hTriEdges cap m₂ r h_ap_m2 h_ap_r h_m2_r,
          hTriEdges cap m₁ r h_ap_m1 h_ap_r h_m1_r]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((hc | hc | hc) | (hc | hc | hc)) <;> rw [hc] <;> simp
      · rintro (hc | hc | hc | hc | hc) <;> rw [hc] <;> simp
    have he1 : ψ_E {cap, m₁} = {w₁} := by rw [hPsiPair, hψ_ap, hψ_m1, Finset.empty_union]
    have he2 : ψ_E {cap, m₂} = {w₂} := by rw [hPsiPair, hψ_ap, hψ_m2, Finset.empty_union]
    have he3 : ψ_E {cap, r} = {w₁, w₂} := by rw [hPsiPair, hψ_ap, hψ_r, Finset.empty_union]
    have he4 : ψ_E {m₁, r} = {w₁, w₂} := by rw [hPsiPair, hψ_m1, hψ_r]; ext z; simp
    have he5 : ψ_E {m₂, r} = {w₁, w₂} := by rw [hPsiPair, hψ_m2, hψ_r]; ext z; simp
    rw [hV, hE]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [hψ_ap]; exact Finset.empty_subset _
      · rw [hψ_m1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [hψ_m2]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [hψ_r]
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [he1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [he2]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [he3]
      · rw [he4]
      · rw [he5]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_m1, hψ_m2, hψ_r, d10, d20, dη0, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, d10, d20, dη0, ↓reduceIte]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_m1, hψ_m2, hψ_r, d01, d21, dη1, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_m1, hψ_m2, hψ_r, d02, d12, dη2, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, d21, dη1, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, d12, dη2, ↓reduceIte]; rfl
    · have hVf : ({cap, m₁, m₂, r} : Finset (Fin nV₀)).filter (fun u => ψ_V u = {w₁, w₂}) = {r} := by
        simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_m1, hψ_m2, hψ_r, d0η, d1η, d2η, ↓reduceIte]
      have hEf : ({{cap, m₁}, {cap, m₂}, {cap, r}, {m₁, r}, {m₂, r}} : Finset (Finset (Fin nV₀))).filter
          (fun c => ψ_E c = {w₁, w₂}) = {{cap, r}, {m₁, r}, {m₂, r}} := by
        simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, d1η, d2η, ↓reduceIte]
      have hN1 : ({cap, r} : Finset (Fin nV₀)) ∉ ({{m₁, r}, {m₂, r}} : Finset (Finset (Fin nV₀))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hPairEqIff]
        clear *- h_ap_m1 h_ap_m2 h_ap_r; tauto
      have hN2 : ({m₁, r} : Finset (Fin nV₀)) ≠ {m₂, r} := by
        rw [Ne, hPairEqIff]; clear *- h_m1_m2 h_m1_r; tauto
      rw [hVf, hEf, Finset.card_singleton,
          Finset.card_insert_of_notMem hN1, Finset.card_pair hN2]
      norm_num

  have hTpl4 : ∀ (nK nV₀ : ℕ)
      (ψ_V : Fin nV₀ → Finset (Fin nK)) (ψ_E : Finset (Fin nV₀) → Finset (Fin nK)),
      (∀ x y : Fin nV₀, ψ_E {x, y} = ψ_V x ∪ ψ_V y) →
      ∀ (w₁ w₂ : Fin nK), w₁ ≠ w₂ →
      ∀ (cap s₁ m₁ s₂ m₂ : Fin nV₀),
        cap ≠ s₁ → cap ≠ m₁ → cap ≠ s₂ → cap ≠ m₂ →
        s₁ ≠ m₁ → s₁ ≠ s₂ → s₁ ≠ m₂ → m₁ ≠ s₂ → m₁ ≠ m₂ → s₂ ≠ m₂ →
        ψ_V cap = ∅ → ψ_V s₁ = {w₁} → ψ_V m₁ = {w₁} → ψ_V s₂ = {w₂} → ψ_V m₂ = {w₂} →
        let L : List (Finset (Fin nV₀)) := [{s₁, s₂, cap}, {s₁, s₂, m₂}, {s₁, m₁, m₂}]
        let Vt := (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ L, u ∈ f)
        let Et := (Finset.univ : Finset (Finset (Fin nV₀))).filter
          (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
        (∀ u ∈ Vt, ψ_V u ⊆ {w₁, w₂}) ∧
        (∀ c ∈ Et, ψ_E c ⊆ {w₁, w₂}) ∧
        Vt.filter (fun u => ψ_V u = ∅) = {cap} ∧
        Et.filter (fun c => ψ_E c = ∅) = ∅ ∧
        Vt.filter (fun u => ψ_V u = {w₁}) = {s₁, m₁} ∧
        Vt.filter (fun u => ψ_V u = {w₂}) = {s₂, m₂} ∧
        Et.filter (fun c => ψ_E c = {w₁}) = {{cap, s₁}, {s₁, m₁}} ∧
        Et.filter (fun c => ψ_E c = {w₂}) = {{cap, s₂}, {s₂, m₂}} ∧
        ((Vt.filter (fun u => ψ_V u = {w₁, w₂})).card : ℤ) -
          ((Et.filter (fun c => ψ_E c = {w₁, w₂})).card : ℤ) + (L.length : ℤ) = 0 := by
    clear *- hPairEqIff hTriEdges hStrDist
    intro nK nV₀ ψ_V ψ_E hPsiPair w₁ w₂ hw cap s₁ m₁ s₂ m₂
      h_ap_s1 h_ap_m1 h_ap_s2 h_ap_m2 h_s1_m1 h_s1_s2 h_s1_m2 h_m1_s2 h_m1_m2 h_s2_m2
      hψ_ap hψ_s1 hψ_m1 hψ_s2 hψ_m2
    dsimp only
    obtain ⟨d01, d02, d0η, d10, d20, dη0, d12, d21, d1η, dη1, d2η, dη2⟩ := hStrDist w₁ w₂ hw
    have hV : (Finset.univ : Finset (Fin nV₀)).filter
        (fun u => ∃ f ∈ ([{s₁, s₂, cap}, {s₁, s₂, m₂}, {s₁, m₁, m₂}] : List (Finset (Fin nV₀))), u ∈ f) =
        {cap, s₁, m₁, s₂, m₂} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨f, rfl | rfl | rfl, huf⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at huf <;>
          rcases huf with hu | hu | hu <;> rw [hu] <;> simp
      · intro h; rcases h with hu | hu | hu | hu | hu <;> rw [hu]
        · exact ⟨{s₁, s₂, cap}, Or.inl rfl, by simp⟩
        · exact ⟨{s₁, s₂, cap}, Or.inl rfl, by simp⟩
        · exact ⟨{s₁, m₁, m₂}, Or.inr (Or.inr rfl), by simp⟩
        · exact ⟨{s₁, s₂, cap}, Or.inl rfl, by simp⟩
        · exact ⟨{s₁, s₂, m₂}, Or.inr (Or.inl rfl), by simp⟩
    have hE : (Finset.univ : Finset (Finset (Fin nV₀))).filter
        (fun c => c.card = 2 ∧ ∃ f ∈ ([{s₁, s₂, cap}, {s₁, s₂, m₂}, {s₁, m₁, m₂}] : List (Finset (Fin nV₀))), c ⊆ f) =
        {{cap, s₁}, {s₁, m₁}, {cap, s₂}, {s₂, m₂}, {s₁, s₂}, {s₁, m₂}, {m₁, m₂}} := by
      ext c
      have hSplit : (c.card = 2 ∧ ∃ f ∈ ([{s₁, s₂, cap}, {s₁, s₂, m₂}, {s₁, m₁, m₂}] : List (Finset (Fin nV₀))), c ⊆ f) ↔
          (c.card = 2 ∧ c ⊆ {s₁, s₂, cap}) ∨ (c.card = 2 ∧ c ⊆ {s₁, s₂, m₂}) ∨
          (c.card = 2 ∧ c ⊆ {s₁, m₁, m₂}) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨hc2, f, rfl | rfl | rfl, hcf⟩
          · exact Or.inl ⟨hc2, hcf⟩
          · exact Or.inr (Or.inl ⟨hc2, hcf⟩)
          · exact Or.inr (Or.inr ⟨hc2, hcf⟩)
        · rintro (⟨hc2, hcf⟩ | ⟨hc2, hcf⟩ | ⟨hc2, hcf⟩)
          · exact ⟨hc2, {s₁, s₂, cap}, Or.inl rfl, hcf⟩
          · exact ⟨hc2, {s₁, s₂, m₂}, Or.inr (Or.inl rfl), hcf⟩
          · exact ⟨hc2, {s₁, m₁, m₂}, Or.inr (Or.inr rfl), hcf⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hSplit, hTriEdges s₁ s₂ cap h_s1_s2 h_ap_s1.symm h_ap_s2.symm,
          hTriEdges s₁ s₂ m₂ h_s1_s2 h_s1_m2 h_s2_m2,
          hTriEdges s₁ m₁ m₂ h_s1_m1 h_s1_m2 h_m1_m2]
      have hc1 : ({s₁, cap} : Finset (Fin nV₀)) = {cap, s₁} := Finset.pair_comm _ _
      have hc2 : ({s₂, cap} : Finset (Fin nV₀)) = {cap, s₂} := Finset.pair_comm _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hc1, hc2]
      constructor
      · rintro ((hc | hc | hc) | (hc | hc | hc) | (hc | hc | hc)) <;> rw [hc] <;> simp
      · rintro (hc | hc | hc | hc | hc | hc | hc) <;> rw [hc] <;> simp
    have he1 : ψ_E {cap, s₁} = {w₁} := by rw [hPsiPair, hψ_ap, hψ_s1, Finset.empty_union]
    have he2 : ψ_E {s₁, m₁} = {w₁} := by rw [hPsiPair, hψ_s1, hψ_m1, Finset.union_idempotent]
    have he3 : ψ_E {cap, s₂} = {w₂} := by rw [hPsiPair, hψ_ap, hψ_s2, Finset.empty_union]
    have he4 : ψ_E {s₂, m₂} = {w₂} := by rw [hPsiPair, hψ_s2, hψ_m2, Finset.union_idempotent]
    have he5 : ψ_E {s₁, s₂} = {w₁, w₂} := by rw [hPsiPair, hψ_s1, hψ_s2]; rfl
    have he6 : ψ_E {s₁, m₂} = {w₁, w₂} := by rw [hPsiPair, hψ_s1, hψ_m2]; rfl
    have he7 : ψ_E {m₁, m₂} = {w₁, w₂} := by rw [hPsiPair, hψ_m1, hψ_m2]; rfl
    rw [hV, hE]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · rw [hψ_ap]; exact Finset.empty_subset _
      · rw [hψ_s1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [hψ_m1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [hψ_s2]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [hψ_m2]; intro z hz; simp at hz ⊢; right; exact hz
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [he1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [he2]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [he3]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [he4]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [he5]
      · rw [he6]
      · rw [he7]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_s2, hψ_m2, d10, d20, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, he6, he7, d10, d20, dη0, ↓reduceIte]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_s2, hψ_m2, d01, d21, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_s2, hψ_m2, d02, d12, ↓reduceIte]
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, he6, he7, d21, dη1, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, he6, he7, d12, dη2, ↓reduceIte]; rfl
    · have hVf : ({cap, s₁, m₁, s₂, m₂} : Finset (Fin nV₀)).filter (fun u => ψ_V u = {w₁, w₂}) = ∅ := by
        simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_s2, hψ_m2, d0η, d1η, d2η, ↓reduceIte]
      have hEf : ({{cap, s₁}, {s₁, m₁}, {cap, s₂}, {s₂, m₂}, {s₁, s₂}, {s₁, m₂}, {m₁, m₂}} :
          Finset (Finset (Fin nV₀))).filter (fun c => ψ_E c = {w₁, w₂}) =
          {{s₁, s₂}, {s₁, m₂}, {m₁, m₂}} := by
        simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, he6, he7, d1η, d2η, ↓reduceIte]
      have hN1 : ({s₁, s₂} : Finset (Fin nV₀)) ∉ ({{s₁, m₂}, {m₁, m₂}} : Finset (Finset (Fin nV₀))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hPairEqIff]
        clear *- h_s1_s2 h_s2_m2 h_s1_m1 h_s1_m2; tauto
      have hN2 : ({s₁, m₂} : Finset (Fin nV₀)) ≠ {m₁, m₂} := by
        rw [Ne, hPairEqIff]; clear *- h_s1_m1 h_s1_m2; tauto
      rw [hVf, hEf, Finset.card_empty, Finset.card_insert_of_notMem hN1, Finset.card_pair hN2]
      norm_num

  have hTpl5 : ∀ (nK nV₀ : ℕ)
      (ψ_V : Fin nV₀ → Finset (Fin nK)) (ψ_E : Finset (Fin nV₀) → Finset (Fin nK)),
      (∀ x y : Fin nV₀, ψ_E {x, y} = ψ_V x ∪ ψ_V y) →
      ∀ (w₁ w₂ : Fin nK), w₁ ≠ w₂ →
      ∀ (cap s₁ m₁ m₂ r : Fin nV₀),
        cap ≠ s₁ → cap ≠ m₁ → cap ≠ m₂ → cap ≠ r →
        s₁ ≠ m₁ → s₁ ≠ m₂ → s₁ ≠ r → m₁ ≠ m₂ → m₁ ≠ r → m₂ ≠ r →
        ψ_V cap = ∅ → ψ_V s₁ = {w₁} → ψ_V m₁ = {w₁} → ψ_V m₂ = {w₂} → ψ_V r = {w₁, w₂} →
        let L : List (Finset (Fin nV₀)) := [{s₁, r, m₁}, {s₁, r, m₂}, {s₁, cap, m₂}]
        let Vt := (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ L, u ∈ f)
        let Et := (Finset.univ : Finset (Finset (Fin nV₀))).filter
          (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
        (∀ u ∈ Vt, ψ_V u ⊆ {w₁, w₂}) ∧
        (∀ c ∈ Et, ψ_E c ⊆ {w₁, w₂}) ∧
        Vt.filter (fun u => ψ_V u = ∅) = {cap} ∧
        Et.filter (fun c => ψ_E c = ∅) = ∅ ∧
        Vt.filter (fun u => ψ_V u = {w₁}) = {s₁, m₁} ∧
        Vt.filter (fun u => ψ_V u = {w₂}) = {m₂} ∧
        Et.filter (fun c => ψ_E c = {w₁}) = {{cap, s₁}, {s₁, m₁}} ∧
        Et.filter (fun c => ψ_E c = {w₂}) = {{cap, m₂}} ∧
        ((Vt.filter (fun u => ψ_V u = {w₁, w₂})).card : ℤ) -
          ((Et.filter (fun c => ψ_E c = {w₁, w₂})).card : ℤ) + (L.length : ℤ) = 0 := by
    clear *- hPairEqIff hTriEdges hStrDist
    intro nK nV₀ ψ_V ψ_E hPsiPair w₁ w₂ hw cap s₁ m₁ m₂ r
      h_ap_s1 h_ap_m1 h_ap_m2 h_ap_r h_s1_m1 h_s1_m2 h_s1_r h_m1_m2 h_m1_r h_m2_r
      hψ_ap hψ_s1 hψ_m1 hψ_m2 hψ_r
    dsimp only
    obtain ⟨d01, d02, d0η, d10, d20, dη0, d12, d21, d1η, dη1, d2η, dη2⟩ := hStrDist w₁ w₂ hw
    have hV : (Finset.univ : Finset (Fin nV₀)).filter
        (fun u => ∃ f ∈ ([{s₁, r, m₁}, {s₁, r, m₂}, {s₁, cap, m₂}] : List (Finset (Fin nV₀))), u ∈ f) =
        {cap, s₁, m₁, m₂, r} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨f, rfl | rfl | rfl, huf⟩ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at huf <;>
          rcases huf with hu | hu | hu <;> rw [hu] <;> simp
      · intro h; rcases h with hu | hu | hu | hu | hu <;> rw [hu]
        · exact ⟨{s₁, cap, m₂}, Or.inr (Or.inr rfl), by simp⟩
        · exact ⟨{s₁, r, m₁}, Or.inl rfl, by simp⟩
        · exact ⟨{s₁, r, m₁}, Or.inl rfl, by simp⟩
        · exact ⟨{s₁, r, m₂}, Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨{s₁, r, m₁}, Or.inl rfl, by simp⟩
    have hE : (Finset.univ : Finset (Finset (Fin nV₀))).filter
        (fun c => c.card = 2 ∧ ∃ f ∈ ([{s₁, r, m₁}, {s₁, r, m₂}, {s₁, cap, m₂}] : List (Finset (Fin nV₀))), c ⊆ f) =
        {{cap, s₁}, {s₁, m₁}, {cap, m₂}, {s₁, r}, {m₁, r}, {m₂, r}, {s₁, m₂}} := by
      ext c
      have hSplit : (c.card = 2 ∧ ∃ f ∈ ([{s₁, r, m₁}, {s₁, r, m₂}, {s₁, cap, m₂}] : List (Finset (Fin nV₀))), c ⊆ f) ↔
          (c.card = 2 ∧ c ⊆ {s₁, r, m₁}) ∨ (c.card = 2 ∧ c ⊆ {s₁, r, m₂}) ∨
          (c.card = 2 ∧ c ⊆ {s₁, cap, m₂}) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨hc2, f, rfl | rfl | rfl, hcf⟩
          · exact Or.inl ⟨hc2, hcf⟩
          · exact Or.inr (Or.inl ⟨hc2, hcf⟩)
          · exact Or.inr (Or.inr ⟨hc2, hcf⟩)
        · rintro (⟨hc2, hcf⟩ | ⟨hc2, hcf⟩ | ⟨hc2, hcf⟩)
          · exact ⟨hc2, {s₁, r, m₁}, Or.inl rfl, hcf⟩
          · exact ⟨hc2, {s₁, r, m₂}, Or.inr (Or.inl rfl), hcf⟩
          · exact ⟨hc2, {s₁, cap, m₂}, Or.inr (Or.inr rfl), hcf⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hSplit, hTriEdges s₁ r m₁ h_s1_r h_s1_m1 h_m1_r.symm,
          hTriEdges s₁ r m₂ h_s1_r h_s1_m2 h_m2_r.symm,
          hTriEdges s₁ cap m₂ h_ap_s1.symm h_s1_m2 h_ap_m2]
      have hc1 : ({r, m₁} : Finset (Fin nV₀)) = {m₁, r} := Finset.pair_comm _ _
      have hc2 : ({r, m₂} : Finset (Fin nV₀)) = {m₂, r} := Finset.pair_comm _ _
      have hc3 : ({s₁, cap} : Finset (Fin nV₀)) = {cap, s₁} := Finset.pair_comm _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hc1, hc2, hc3]
      constructor
      · rintro ((hc | hc | hc) | (hc | hc | hc) | (hc | hc | hc)) <;> rw [hc] <;> simp
      · rintro (hc | hc | hc | hc | hc | hc | hc) <;> rw [hc] <;> simp
    have he1 : ψ_E {cap, s₁} = {w₁} := by rw [hPsiPair, hψ_ap, hψ_s1, Finset.empty_union]
    have he2 : ψ_E {s₁, m₁} = {w₁} := by rw [hPsiPair, hψ_s1, hψ_m1, Finset.union_idempotent]
    have he3 : ψ_E {cap, m₂} = {w₂} := by rw [hPsiPair, hψ_ap, hψ_m2, Finset.empty_union]
    have he4 : ψ_E {s₁, r} = {w₁, w₂} := by rw [hPsiPair, hψ_s1, hψ_r]; ext z; simp
    have he5 : ψ_E {m₁, r} = {w₁, w₂} := by rw [hPsiPair, hψ_m1, hψ_r]; ext z; simp
    have he6 : ψ_E {m₂, r} = {w₁, w₂} := by rw [hPsiPair, hψ_m2, hψ_r]; ext z; simp
    have he7 : ψ_E {s₁, m₂} = {w₁, w₂} := by rw [hPsiPair, hψ_s1, hψ_m2]; rfl
    rw [hV, hE]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · rw [hψ_ap]; exact Finset.empty_subset _
      · rw [hψ_s1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [hψ_m1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [hψ_m2]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [hψ_r]
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [he1]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [he2]; intro z hz; simp at hz ⊢; left; exact hz
      · rw [he3]; intro z hz; simp at hz ⊢; right; exact hz
      · rw [he4]
      · rw [he5]
      · rw [he6]
      · rw [he7]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_m2, hψ_r, d10, d20, dη0, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, he6, he7, d10, d20, dη0, ↓reduceIte]
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_m2, hψ_r, d01, d21, dη1, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_m2, hψ_r, d02, d12, dη2, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, he6, he7, d21, dη1, ↓reduceIte]; rfl
    · simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, he6, he7, d12, dη2, ↓reduceIte]; rfl
    · have hVf : ({cap, s₁, m₁, m₂, r} : Finset (Fin nV₀)).filter (fun u => ψ_V u = {w₁, w₂}) = {r} := by
        simp only [Finset.filter_insert, Finset.filter_singleton, hψ_ap, hψ_s1, hψ_m1, hψ_m2, hψ_r, d0η, d1η, d2η, ↓reduceIte]
      have hEf : ({{cap, s₁}, {s₁, m₁}, {cap, m₂}, {s₁, r}, {m₁, r}, {m₂, r}, {s₁, m₂}} :
          Finset (Finset (Fin nV₀))).filter (fun c => ψ_E c = {w₁, w₂}) =
          {{s₁, r}, {m₁, r}, {m₂, r}, {s₁, m₂}} := by
        simp only [Finset.filter_insert, Finset.filter_singleton, he1, he2, he3, he4, he5, he6, he7, d1η, d2η, ↓reduceIte]
      have hN1 : ({s₁, r} : Finset (Fin nV₀)) ∉ ({{m₁, r}, {m₂, r}, {s₁, m₂}} : Finset (Finset (Fin nV₀))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hPairEqIff]
        clear *- h_s1_m1 h_s1_m2 h_s1_r h_m2_r; tauto
      have hN2 : ({m₁, r} : Finset (Fin nV₀)) ∉ ({{m₂, r}, {s₁, m₂}} : Finset (Finset (Fin nV₀))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hPairEqIff]
        clear *- h_m1_m2 h_m1_r h_s1_m1 h_s1_r; tauto
      have hN3 : ({m₂, r} : Finset (Fin nV₀)) ≠ {s₁, m₂} := by
        rw [Ne, hPairEqIff]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact h_s1_m2 h1.symm
        · exact h_s1_r h2.symm
      rw [hVf, hEf, Finset.card_singleton, Finset.card_insert_of_notMem hN1,
          Finset.card_insert_of_notMem hN2, Finset.card_pair hN3]
      norm_num

  
  have hFiberSum : ∀ (nK nV₀ : ℕ)
      (vSupp₀ : Fin nV₀ → Finset (Fin nK))
      (a₀ b₀ : Fin nK) (cap : Fin nV₀)
      (spokeV₀ : Fin nK → Finset (Fin nV₀))
      (spokeE₀ : Fin nK → Finset (Finset (Fin nV₀)))
      (tetsK : List (Fin nK × Fin nK × Fin nK × Fin nK))
      (lkTrisOf₀ : (Fin nK × Fin nK × Fin nK × Fin nK) → List (Finset (Fin nV₀))),
      (tetsK.map tetFinset).Nodup →
      (∃ t₀ ∈ tetsK, ({a₀, b₀} : Finset (Fin nK)) ⊆ tetFinset t₀) →
      (∀ t ∈ tetsK, ¬ (({a₀, b₀} : Finset (Fin nK)) ⊆ tetFinset t) → lkTrisOf₀ t = []) →
      (∀ t ∈ tetsK, ({a₀, b₀} : Finset (Fin nK)) ⊆ tetFinset t →
        let lkTris_t := lkTrisOf₀ t
        let V_t := (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ lkTris_t, u ∈ f)
        let E_t := (Finset.univ : Finset (Finset (Fin nV₀))).filter
          (fun c => c.card = 2 ∧ ∃ f ∈ lkTris_t, c ⊆ f)
        let η := tetFinset t \ {a₀, b₀}
        η.card = 2 ∧
        (∀ w ∈ η, (spokeV₀ w).card = (spokeE₀ w).card) ∧
        (∀ u ∈ V_t, vSupp₀ u \ {a₀, b₀} ⊆ η) ∧
        (∀ c ∈ E_t, (c.biUnion vSupp₀) \ {a₀, b₀} ⊆ η) ∧
        V_t.filter (fun u => vSupp₀ u \ {a₀, b₀} = ∅) = {cap} ∧
        E_t.filter (fun c => (c.biUnion vSupp₀) \ {a₀, b₀} = ∅) = ∅ ∧
        (∀ w ∈ η, V_t.filter (fun u => vSupp₀ u \ {a₀, b₀} = {w}) = spokeV₀ w) ∧
        (∀ w ∈ η, E_t.filter (fun c => (c.biUnion vSupp₀) \ {a₀, b₀} = {w}) = spokeE₀ w) ∧
        ((V_t.filter (fun u => vSupp₀ u \ {a₀, b₀} = η)).card : ℤ) -
          ((E_t.filter (fun c => (c.biUnion vSupp₀) \ {a₀, b₀} = η)).card : ℤ) +
          (lkTris_t.length : ℤ) = 0) →
      let lkT := tetsK.flatMap lkTrisOf₀
      let lkE := (Finset.univ : Finset (Finset (Fin nV₀))).filter
        (fun c => c.card = 2 ∧ ∃ f ∈ lkT, c ⊆ f)
      let lkV := (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ lkT, u ∈ f)
      (lkV.card : ℤ) - (lkE.card : ℤ) + (lkT.length : ℤ) = 1 := by
    clear *-
    intro nK nV₀ vSupp₀ a₀ b₀ cap spokeV₀ spokeE₀ tetsK lkTrisOf₀ hNodup_map hEx₀ hNonInc hLoc
    dsimp only
    let ψ_V : Fin nV₀ → Finset (Fin nK) := fun u => vSupp₀ u \ {a₀, b₀}
    let ψ_E : Finset (Fin nV₀) → Finset (Fin nK) := fun c => (c.biUnion vSupp₀) \ {a₀, b₀}
    let η_f : (Fin nK × Fin nK × Fin nK × Fin nK) → Finset (Fin nK) :=
      fun t => tetFinset t \ {a₀, b₀}
    let V_t : (Fin nK × Fin nK × Fin nK × Fin nK) → Finset (Fin nV₀) :=
      fun t => (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ lkTrisOf₀ t, u ∈ f)
    let E_t : (Fin nK × Fin nK × Fin nK × Fin nK) → Finset (Finset (Fin nV₀)) :=
      fun t => (Finset.univ : Finset (Finset (Fin nV₀))).filter
        (fun c => c.card = 2 ∧ ∃ f ∈ lkTrisOf₀ t, c ⊆ f)
    let lkT := tetsK.flatMap lkTrisOf₀
    let lkE := (Finset.univ : Finset (Finset (Fin nV₀))).filter
      (fun c => c.card = 2 ∧ ∃ f ∈ lkT, c ⊆ f)
    let lkV := (Finset.univ : Finset (Fin nV₀)).filter (fun u => ∃ f ∈ lkT, u ∈ f)
    let T_ab := tetsK.toFinset.filter (fun t => ({a₀, b₀} : Finset (Fin nK)) ⊆ tetFinset t)
    have hNodup_tets : tetsK.Nodup := List.Nodup.of_map tetFinset hNodup_map
    have hInj_tet : ∀ t₁ ∈ tetsK, ∀ t₂ ∈ tetsK, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
      (List.nodup_map_iff_inj_on hNodup_tets).mp hNodup_map
    have hMem_Tab : ∀ t, t ∈ T_ab ↔ t ∈ tetsK ∧ ({a₀, b₀} : Finset (Fin nK)) ⊆ tetFinset t := by
      intro t; simp only [T_ab, Finset.mem_filter, List.mem_toFinset]
    obtain ⟨t₀, ht₀_mem, ht₀_sub⟩ := hEx₀
    have ht₀_Tab : t₀ ∈ T_ab := (hMem_Tab t₀).mpr ⟨ht₀_mem, ht₀_sub⟩
    have hInj_η : Set.InjOn η_f ↑T_ab := by
      intro t₁ ht₁ t₂ ht₂ hEq
      rcases (hMem_Tab t₁).mp ht₁ with ⟨ht₁_k, hsub₁⟩
      rcases (hMem_Tab t₂).mp ht₂ with ⟨ht₂_k, hsub₂⟩
      have hTetEq : tetFinset t₁ = tetFinset t₂ := by
        calc tetFinset t₁
            = η_f t₁ ∪ {a₀, b₀} := (Finset.sdiff_union_of_subset hsub₁).symm
          _ = η_f t₂ ∪ {a₀, b₀} := by rw [hEq]
          _ = tetFinset t₂ := Finset.sdiff_union_of_subset hsub₂
      exact hInj_tet t₁ ht₁_k t₂ ht₂_k hTetEq
    have hMem_lk : ∀ f, f ∈ lkT ↔ ∃ t ∈ T_ab, f ∈ lkTrisOf₀ t := by
      intro f; rw [List.mem_flatMap]
      constructor
      · rintro ⟨t, ht, hf⟩
        by_cases hsub : ({a₀, b₀} : Finset (Fin nK)) ⊆ tetFinset t
        · exact ⟨t, (hMem_Tab t).mpr ⟨ht, hsub⟩, hf⟩
        · rw [hNonInc t ht hsub] at hf; exact absurd hf List.not_mem_nil
      · rintro ⟨t, ht_Tab, hf⟩; exact ⟨t, ((hMem_Tab t).mp ht_Tab).1, hf⟩
    have hVerts_eq : lkV = T_ab.biUnion V_t := by
      ext u; simp only [lkV, V_t, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, hMem_lk]
      constructor
      · rintro ⟨f, ⟨t, ht, hf⟩, huf⟩; exact ⟨t, ht, f, hf, huf⟩
      · rintro ⟨t, ht, f, hf, huf⟩; exact ⟨f, ⟨t, ht, hf⟩, huf⟩
    have hEdges_eq : lkE = T_ab.biUnion E_t := by
      ext c; simp only [lkE, E_t, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, hMem_lk]
      constructor
      · rintro ⟨hc2, f, ⟨t, ht, hf⟩, hcf⟩; exact ⟨t, ht, hc2, f, hf, hcf⟩
      · rintro ⟨t, ht, hc2, f, hf, hcf⟩; exact ⟨hc2, f, ⟨t, ht, hf⟩, hcf⟩
    have hTris_len : lkT.length = ∑ t ∈ T_ab, (lkTrisOf₀ t).length := by
      dsimp only [lkT]
      rw [List.length_flatMap, ← List.sum_toFinset _ hNodup_tets]
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro t ht hnot
      have ht_k : t ∈ tetsK := List.mem_toFinset.mp ht
      have hnsub : ¬ (({a₀, b₀} : Finset (Fin nK)) ⊆ tetFinset t) :=
        fun hsub => hnot ((hMem_Tab t).mpr ⟨ht_k, hsub⟩)
      rw [hNonInc t ht_k hnsub, List.length_nil]
    let S₀ : Finset (Finset (Fin nK)) := {∅}
    let V_L : Finset (Fin nK) := (T_ab.image η_f).biUnion id
    let S₁ : Finset (Finset (Fin nK)) := V_L.image (fun w => ({w} : Finset (Fin nK)))
    let S₂ : Finset (Finset (Fin nK)) := T_ab.image η_f
    let SigmaSet : Finset (Finset (Fin nK)) := (S₀ ∪ S₁) ∪ S₂
    have hCard0 : ∀ σ ∈ S₀, σ.card = 0 := fun σ hσ => by rw [Finset.mem_singleton.mp hσ]; rfl
    have hCard1 : ∀ σ ∈ S₁, σ.card = 1 := by
      intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨w, _, rfl⟩; exact Finset.card_singleton w
    have hCard2 : ∀ σ ∈ S₂, σ.card = 2 := by
      intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨t, ht_Tab, rfl⟩
      rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩; exact (hLoc t ht_k hsub).1
    have hDisj01 : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]; intro σ h0 h1
      have c0 := hCard0 σ h0; have c1 := hCard1 σ h1; omega
    have hDisj01_2 : Disjoint (S₀ ∪ S₁) S₂ := by
      rw [Finset.disjoint_left]; intro σ h01 h2
      have c2 := hCard2 σ h2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have c0 := hCard0 σ h0; omega
      · have c1 := hCard1 σ h1; omega
    have hSub_in_Sigma : ∀ t ∈ T_ab, ∀ σ : Finset (Fin nK), σ ⊆ η_f t → σ ∈ SigmaSet := by
      intro t ht_Tab σ hσ_sub
      rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
      have hη2 : (η_f t).card = 2 := (hLoc t ht_k hsub).1
      have hle : σ.card ≤ 2 := hη2 ▸ Finset.card_le_card hσ_sub
      have hcases : σ.card = 0 ∨ σ.card = 1 ∨ σ.card = 2 := by omega
      rcases hcases with hc0 | hc1 | hc2
      · rw [Finset.card_eq_zero.mp hc0]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self ∅))
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc1
        have hw_η : w ∈ η_f t := Finset.singleton_subset_iff.mp hσ_sub
        have hw_VL : w ∈ V_L :=
          Finset.mem_biUnion.mpr ⟨η_f t, Finset.mem_image_of_mem η_f ht_Tab, hw_η⟩
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw_VL))
      · have hEq : σ = η_f t := Finset.eq_of_subset_of_card_le hσ_sub (by omega)
        rw [hEq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem η_f ht_Tab)
    have hMapsV : Set.MapsTo ψ_V ↑lkV ↑SigmaSet := by
      intro u hu; rw [Finset.mem_coe, hVerts_eq, Finset.mem_biUnion] at hu
      rcases hu with ⟨t, ht_Tab, hu_Vt⟩
      rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
      exact hSub_in_Sigma t ht_Tab (ψ_V u) ((hLoc t ht_k hsub).2.2.1 u hu_Vt)
    have hMapsE : Set.MapsTo ψ_E ↑lkE ↑SigmaSet := by
      intro c hc; rw [Finset.mem_coe, hEdges_eq, Finset.mem_biUnion] at hc
      rcases hc with ⟨t, ht_Tab, hc_Et⟩
      rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
      exact hSub_in_Sigma t ht_Tab (ψ_E c) ((hLoc t ht_k hsub).2.2.2.1 c hc_Et)
    have hFibV_emp : lkV.filter (fun u => ψ_V u = ∅) = {cap} := by
      rw [hVerts_eq, Finset.filter_biUnion]
      apply Finset.Subset.antisymm
      · intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨t, ht_Tab, hu_f⟩
        rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
        rwa [(hLoc t ht_k hsub).2.2.2.2.1] at hu_f
      · intro u hu; refine Finset.mem_biUnion.mpr ⟨t₀, ht₀_Tab, ?_⟩
        rwa [(hLoc t₀ ht₀_mem ht₀_sub).2.2.2.2.1]
    have hFibE_emp : lkE.filter (fun c => ψ_E c = ∅) = ∅ := by
      rw [hEdges_eq, Finset.filter_biUnion, Finset.eq_empty_iff_forall_notMem]
      intro c hc; rcases Finset.mem_biUnion.mp hc with ⟨t, ht_Tab, hc_f⟩
      rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
      rw [(hLoc t ht_k hsub).2.2.2.2.2.1] at hc_f
      exact Finset.notMem_empty c hc_f
    have hFib_spoke : ∀ w ∈ V_L,
        lkV.filter (fun u => ψ_V u = {w}) = spokeV₀ w ∧
        lkE.filter (fun c => ψ_E c = {w}) = spokeE₀ w ∧
        (spokeV₀ w).card = (spokeE₀ w).card := by
      intro w hw_VL
      rcases Finset.mem_biUnion.mp hw_VL with ⟨_, hη_img, hw_tw⟩
      rcases Finset.mem_image.mp hη_img with ⟨tw, htw_Tab, rfl⟩
      rcases (hMem_Tab tw).mp htw_Tab with ⟨htw_k, hsub_tw⟩
      refine ⟨?_, ?_, (hLoc tw htw_k hsub_tw).2.1 w hw_tw⟩
      · rw [hVerts_eq, Finset.filter_biUnion]
        apply Finset.Subset.antisymm
        · intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨t, ht_Tab, hu_f⟩
          rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
          have hu_Vt : u ∈ V_t t := (Finset.mem_filter.mp hu_f).1
          have hψu : ψ_V u = {w} := (Finset.mem_filter.mp hu_f).2
          have hw_ηt : w ∈ η_f t := by
            have hsub_u : ψ_V u ⊆ η_f t := (hLoc t ht_k hsub).2.2.1 u hu_Vt
            rw [hψu] at hsub_u; exact Finset.singleton_subset_iff.mp hsub_u
          rwa [(hLoc t ht_k hsub).2.2.2.2.2.2.1 w hw_ηt] at hu_f
        · intro u hu; refine Finset.mem_biUnion.mpr ⟨tw, htw_Tab, ?_⟩
          rwa [(hLoc tw htw_k hsub_tw).2.2.2.2.2.2.1 w hw_tw]
      · rw [hEdges_eq, Finset.filter_biUnion]
        apply Finset.Subset.antisymm
        · intro c hc; rcases Finset.mem_biUnion.mp hc with ⟨t, ht_Tab, hc_f⟩
          rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
          have hc_Et : c ∈ E_t t := (Finset.mem_filter.mp hc_f).1
          have hψc : ψ_E c = {w} := (Finset.mem_filter.mp hc_f).2
          have hw_ηt : w ∈ η_f t := by
            have hsub_c : ψ_E c ⊆ η_f t := (hLoc t ht_k hsub).2.2.2.1 c hc_Et
            rw [hψc] at hsub_c; exact Finset.singleton_subset_iff.mp hsub_c
          rwa [(hLoc t ht_k hsub).2.2.2.2.2.2.2.1 w hw_ηt] at hc_f
        · intro c hc; refine Finset.mem_biUnion.mpr ⟨tw, htw_Tab, ?_⟩
          rwa [(hLoc tw htw_k hsub_tw).2.2.2.2.2.2.2.1 w hw_tw]
    have hFib_η : ∀ t ∈ T_ab,
        lkV.filter (fun u => ψ_V u = η_f t) = (V_t t).filter (fun u => ψ_V u = η_f t) ∧
        lkE.filter (fun c => ψ_E c = η_f t) = (E_t t).filter (fun c => ψ_E c = η_f t) := by
      intro t ht_Tab
      rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
      have hη_card : (η_f t).card = 2 := (hLoc t ht_k hsub).1
      refine ⟨?_, ?_⟩
      · rw [hVerts_eq, Finset.filter_biUnion]
        apply Finset.Subset.antisymm
        · intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨t', ht'_Tab, hu_f⟩
          rcases (hMem_Tab t').mp ht'_Tab with ⟨ht'_k, hsub'⟩
          have hu_Vt' : u ∈ V_t t' := (Finset.mem_filter.mp hu_f).1
          have hψu : ψ_V u = η_f t := (Finset.mem_filter.mp hu_f).2
          have hsub_η : η_f t ⊆ η_f t' := hψu ▸ (hLoc t' ht'_k hsub').2.2.1 u hu_Vt'
          have hη_eq : η_f t = η_f t' :=
            Finset.eq_of_subset_of_card_le hsub_η (by rw [(hLoc t' ht'_k hsub').1, hη_card])
          have htt' : t = t' := hInj_η ht_Tab ht'_Tab hη_eq
          rwa [← htt'] at hu_f
        · exact Finset.subset_biUnion_of_mem
            (fun x => (V_t x).filter (fun u => ψ_V u = η_f t)) ht_Tab
      · rw [hEdges_eq, Finset.filter_biUnion]
        apply Finset.Subset.antisymm
        · intro c hc; rcases Finset.mem_biUnion.mp hc with ⟨t', ht'_Tab, hc_f⟩
          rcases (hMem_Tab t').mp ht'_Tab with ⟨ht'_k, hsub'⟩
          have hc_Et' : c ∈ E_t t' := (Finset.mem_filter.mp hc_f).1
          have hψc : ψ_E c = η_f t := (Finset.mem_filter.mp hc_f).2
          have hsub_η : η_f t ⊆ η_f t' := hψc ▸ (hLoc t' ht'_k hsub').2.2.2.1 c hc_Et'
          have hη_eq : η_f t = η_f t' :=
            Finset.eq_of_subset_of_card_le hsub_η (by rw [(hLoc t' ht'_k hsub').1, hη_card])
          have htt' : t = t' := hInj_η ht_Tab ht'_Tab hη_eq
          rwa [← htt'] at hc_f
        · exact Finset.subset_biUnion_of_mem
            (fun x => (E_t x).filter (fun c => ψ_E c = η_f t)) ht_Tab
    have hSingInj : Set.InjOn (fun w : Fin nK => ({w} : Finset (Fin nK))) ↑V_L :=
      fun _ _ _ _ h => Finset.singleton_inj.mp h
    have hV_sum : lkV.card =
        1 + (∑ w ∈ V_L, (spokeV₀ w).card) +
          ∑ t ∈ T_ab, ((V_t t).filter (fun u => ψ_V u = η_f t)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hMapsV,
          Finset.sum_union hDisj01_2, Finset.sum_union hDisj01]
      have h0 : ∑ σ ∈ S₀, (lkV.filter (fun u => ψ_V u = σ)).card = 1 := by
        simp only [S₀, Finset.sum_singleton, hFibV_emp, Finset.card_singleton]
      have h1 : ∑ σ ∈ S₁, (lkV.filter (fun u => ψ_V u = σ)).card =
          ∑ w ∈ V_L, (spokeV₀ w).card := by
        dsimp only [S₁]; rw [Finset.sum_image hSingInj]
        exact Finset.sum_congr rfl fun w hw => by rw [(hFib_spoke w hw).1]
      have h2 : ∑ σ ∈ S₂, (lkV.filter (fun u => ψ_V u = σ)).card =
          ∑ t ∈ T_ab, ((V_t t).filter (fun u => ψ_V u = η_f t)).card := by
        dsimp only [S₂]; rw [Finset.sum_image hInj_η]
        exact Finset.sum_congr rfl fun t ht => by rw [(hFib_η t ht).1]
      rw [h0, h1, h2]
    have hE_sum : lkE.card =
        0 + (∑ w ∈ V_L, (spokeE₀ w).card) +
          ∑ t ∈ T_ab, ((E_t t).filter (fun c => ψ_E c = η_f t)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hMapsE,
          Finset.sum_union hDisj01_2, Finset.sum_union hDisj01]
      have h0 : ∑ σ ∈ S₀, (lkE.filter (fun c => ψ_E c = σ)).card = 0 := by
        simp only [S₀, Finset.sum_singleton, hFibE_emp, Finset.card_empty]
      have h1 : ∑ σ ∈ S₁, (lkE.filter (fun c => ψ_E c = σ)).card =
          ∑ w ∈ V_L, (spokeE₀ w).card := by
        dsimp only [S₁]; rw [Finset.sum_image hSingInj]
        exact Finset.sum_congr rfl fun w hw => by rw [(hFib_spoke w hw).2.1]
      have h2 : ∑ σ ∈ S₂, (lkE.filter (fun c => ψ_E c = σ)).card =
          ∑ t ∈ T_ab, ((E_t t).filter (fun c => ψ_E c = η_f t)).card := by
        dsimp only [S₂]; rw [Finset.sum_image hInj_η]
        exact Finset.sum_congr rfl fun t ht => by rw [(hFib_η t ht).2]
      rw [h0, h1, h2]
    have hSpokeEq : ∑ w ∈ V_L, (spokeV₀ w).card = ∑ w ∈ V_L, (spokeE₀ w).card :=
      Finset.sum_congr rfl fun w hw => (hFib_spoke w hw).2.2
    have hEtaZero :
        (∑ t ∈ T_ab, (((V_t t).filter (fun u => ψ_V u = η_f t)).card : ℤ)) -
        (∑ t ∈ T_ab, (((E_t t).filter (fun c => ψ_E c = η_f t)).card : ℤ)) +
        (∑ t ∈ T_ab, ((lkTrisOf₀ t).length : ℤ)) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hEach : ∀ t ∈ T_ab,
          (((V_t t).filter (fun u => ψ_V u = η_f t)).card : ℤ) -
          (((E_t t).filter (fun c => ψ_E c = η_f t)).card : ℤ) +
          ((lkTrisOf₀ t).length : ℤ) = 0 := by
        intro t ht_Tab
        rcases (hMem_Tab t).mp ht_Tab with ⟨ht_k, hsub⟩
        exact (hLoc t ht_k hsub).2.2.2.2.2.2.2.2
      rw [Finset.sum_congr rfl hEach, Finset.sum_const_zero]
    rw [hV_sum, hE_sum, hTris_len, hSpokeEq]
    push_cast
    linarith

  
  let ψ_V : Fin nV → Finset (Fin K'.n) := fun u => vSupp u \ {a, b}
  let ψ_E : Finset (Fin nV) → Finset (Fin K'.n) := fun c => (c.biUnion vSupp) \ {a, b}
  let μ : Fin K'.n → Fin nV := fun w => if w ∈ X₀ then mk {w, b} else mk {a, w}
  let spokeV : Fin K'.n → Finset (Fin nV) :=
    fun w => if w ∈ X₀ ∧ w < a then {mk {w}, μ w} else {μ w}
  let spokeE : Fin K'.n → Finset (Finset (Fin nV)) :=
    fun w => if w ∈ X₀ ∧ w < a then {{c_ap, mk {w}}, {mk {w}, μ w}} else {{c_ap, μ w}}
  let lkTrisOf : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Finset (Fin nV)) :=
    fun t => ((truncNhdTetEmit m K' f' t).filter (fun q => decide (v ∈ tetFinset q))).map
      (fun q => tetFinset q \ {v})

  have hPsiPair : ∀ x y : Fin nV, ψ_E {x, y} = ψ_V x ∪ ψ_V y := by
    intro x y
    dsimp only [ψ_E, ψ_V]
    rw [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.union_sdiff_distrib]

  have hLkTrisOf_raw : ∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
      lkTrisOf t = ((raw_of (LA_of t) (LB_of t)).filter
        (fun r => decide (v ∈ tetFinset r))).map (fun r => tetFinset r \ {v}) := by
    intro t
    dsimp only [lkTrisOf]
    rw [hEmit_eq t, List.filter_map, List.map_map]
    have h1 : ((fun q => decide (v ∈ tetFinset q)) ∘ truncNhdOrientTet posV) =
        (fun r => decide (v ∈ tetFinset r)) := by
      funext r; dsimp only [Function.comp_apply]; rw [htetFinset_orient]
    have h2 : ((fun q => tetFinset q \ {v}) ∘ truncNhdOrientTet posV) =
        (fun r => tetFinset r \ {v}) := by
      funext r; dsimp only [Function.comp_apply]; rw [htetFinset_orient]
    rw [h1, h2]

  have hψ_ap : ψ_V c_ap = ∅ := by
    dsimp only [ψ_V, c_ap]
    rw [hvSupp_mk {a} (hSing_mem a ha)]
    ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
      Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h⟩; exact h (Or.inl rfl)
  have hc_ap : (vSupp c_ap).card = 1 := by
    dsimp only [c_ap]
    rw [hvSupp_mk {a} (hSing_mem a ha), Finset.card_singleton]
  have hc_v : (vSupp v).card = 2 := by
    rw [hv_supp, Finset.card_pair hab_ne]
  have hψ_v : ψ_V v = ∅ := by
    dsimp only [ψ_V]; rw [hv_supp]
    ext z; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    rintro ⟨hz, hnz⟩; exact hnz hz

  have hDisjSdiff : ∀ {α : Type} [DecidableEq α] (x y w₁ w₂ : α),
      w₁ ≠ x → w₁ ≠ y → w₂ ≠ x → w₂ ≠ y →
      ({w₁, w₂} : Finset α) \ {x, y} = {w₁, w₂} := by
    clear *-
    intro α _ x y w₁ w₂ h1x h1y h2x h2y
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rintro (h | h); exact h1x h; exact h1y h⟩
      · exact ⟨Or.inr rfl, by rintro (h | h); exact h2x h; exact h2y h⟩

  have hTetSdiff : ∀ {α : Type} [DecidableEq α] (S : Finset α) (x y w₁ w₂ : α),
      w₁ ≠ x → w₁ ≠ y → w₂ ≠ x → w₂ ≠ y →
      (∀ z, z ∈ S ↔ z = x ∨ z = y ∨ z = w₁ ∨ z = w₂) →
      S \ {x, y} = {w₁, w₂} := by
    clear *-
    intro α _ S x y w₁ w₂ h1x h1y h2x h2y hS
    ext z
    simp only [Finset.mem_sdiff, hS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rintro (h | h); exact h1x h; exact h1y h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rintro (h | h); exact h2x h; exact h2y h⟩

  have hSingSdiff : ∀ {α : Type} [DecidableEq α] (S : Finset α) (x y w : α),
      w ≠ x → w ≠ y →
      (∀ z, z ∈ S \ {x, y} → z = w) → w ∈ S →
      S \ {x, y} = {w} := by
    clear *-
    intro α _ S x y w hwx hwy hOnly hwS
    ext z
    simp only [Finset.mem_singleton]
    constructor
    · exact hOnly z
    · rintro rfl
      exact Finset.mem_sdiff.mpr ⟨hwS, by simp [hwx, hwy]⟩

  have hNe_inv : ∀ x y : Fin nV, (ψ_V x ≠ ψ_V y ∨ (vSupp x).card ≠ (vSupp y).card) → x ≠ y := by
    rintro x y (h1 | h2) hEq
    · exact h1 (congrArg ψ_V hEq)
    · exact h2 (congrArg (fun u => (vSupp u).card) hEq)

  have hDiffV : ∀ (r : Fin nV × Fin nV × Fin nV × Fin nV) (x y z : Fin nV),
      v ≠ x → v ≠ y → v ≠ z →
      tetFinset r = {v, x, y, z} →
      v ∈ tetFinset r ∧ tetFinset r \ {v} = {x, y, z} := by
    intro r x y z hvx hvy hvz hEq
    refine ⟨by rw [hEq]; simp, ?_⟩
    rw [hEq]; ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | h, hnv⟩
      · exact absurd rfl hnv
      · exact h
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hvx.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvy.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hvz.symm⟩

  have hNonInc : ∀ t ∈ K'.tets, ¬ (({a, b} : Finset (Fin K'.n)) ⊆ tetFinset t) →
      lkTrisOf t = [] := by
    intro t ht hnsub
    dsimp only [lkTrisOf]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro q hq hdec
    have hvq : v ∈ tetFinset q := of_decide_eq_true hdec
    have hsub : vSupp v ⊆ tetFinset t := hEmit_supp t ht q hq v hvq
    rw [hv_supp] at hsub
    exact hnsub hsub

  have hLocAll : ∀ t ∈ K'.tets, ({a, b} : Finset (Fin K'.n)) ⊆ tetFinset t →
      let lkTris_t := lkTrisOf t
      let V_t := (Finset.univ : Finset (Fin nV)).filter (fun u => ∃ f ∈ lkTris_t, u ∈ f)
      let E_t := (Finset.univ : Finset (Finset (Fin nV))).filter
        (fun c => c.card = 2 ∧ ∃ f ∈ lkTris_t, c ⊆ f)
      let η := tetFinset t \ {a, b}
      η.card = 2 ∧
      (∀ w ∈ η, (spokeV w).card = (spokeE w).card) ∧
      (∀ u ∈ V_t, ψ_V u ⊆ η) ∧
      (∀ c ∈ E_t, ψ_E c ⊆ η) ∧
      V_t.filter (fun u => ψ_V u = ∅) = {c_ap} ∧
      E_t.filter (fun c => ψ_E c = ∅) = ∅ ∧
      (∀ w ∈ η, V_t.filter (fun u => ψ_V u = {w}) = spokeV w) ∧
      (∀ w ∈ η, E_t.filter (fun c => ψ_E c = {w}) = spokeE w) ∧
      ((V_t.filter (fun u => ψ_V u = η)).card : ℤ) -
        ((E_t.filter (fun c => ψ_E c = η)).card : ℤ) +
        (lkTris_t.length : ℤ) = 0 := by
    intro t ht hsub
    dsimp only
    let η := tetFinset t \ {a, b}
    have hat : a ∈ tetFinset t := hsub (by simp)
    have hbt : b ∈ tetFinset t := hsub (by simp)
    have ha_LA : a ∈ LA_of t := (hMem_LA t a).mpr ⟨hat, ha⟩
    have hb_LB : b ∈ LB_of t := (hMem_LB t b).mpr ⟨hbt, hb⟩
    have hη_card : η.card = 2 := by
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      rw [htet_card4 t ht, Finset.card_pair hab_ne] at hsum
      change η.card + 2 = 4 at hsum
      omega
    have hμ_inv : ∀ w ∈ η, ψ_V (μ w) = {w} ∧ (vSupp (μ w)).card = 2 := by
      intro w hw_η
      have hw_t : w ∈ tetFinset t := (Finset.mem_sdiff.mp hw_η).1
      have hw_not_ab : w ∉ ({a, b} : Finset (Fin K'.n)) := (Finset.mem_sdiff.mp hw_η).2
      have hwa : w ≠ a := fun h => hw_not_ab (by simp [h])
      have hwb : w ≠ b := fun h => hw_not_ab (by simp [h])
      by_cases hwX : w ∈ X₀
      · have hμ_eq : μ w = mk {w, b} := ite_cond_eq_true _ _ (eq_true hwX)
        have hSupp : vSupp (μ w) = {w, b} := by
          rw [hμ_eq]
          exact hvSupp_mk {w, b} (hPair_mem w b hwX hb ⟨t, ht, hw_t, hbt⟩)
        refine ⟨?_, by rw [hSupp, Finset.card_pair hwb]⟩
        dsimp only [ψ_V]; rw [hSupp]
        refine hSingSdiff {w, b} a b w hwa hwb ?_ (by simp)
        intro z hz; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨ rfl | rfl, hnot ⟩
        · rfl
        · exact absurd (Or.inr rfl) hnot
      · have hμ_eq : μ w = mk {a, w} := ite_cond_eq_false _ _ (eq_false hwX)
        have hSupp : vSupp (μ w) = {a, w} := by
          rw [hμ_eq]
          exact hvSupp_mk {a, w} (hPair_mem a w ha hwX ⟨t, ht, hat, hw_t⟩)
        refine ⟨?_, by rw [hSupp, Finset.card_pair hwa.symm]⟩
        dsimp only [ψ_V]; rw [hSupp]
        refine hSingSdiff {a, w} a b w hwa hwb ?_ (by simp)
        intro z hz; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨ rfl | rfl, hnot ⟩
        · exact absurd (Or.inl rfl) hnot
        · rfl
    have hs_inv : ∀ w ∈ η, w ∈ X₀ → ψ_V (mk {w}) = {w} ∧ (vSupp (mk {w})).card = 1 := by
      intro w hw_η hwX
      have hw_not_ab : w ∉ ({a, b} : Finset (Fin K'.n)) := (Finset.mem_sdiff.mp hw_η).2
      have hwa : w ≠ a := fun h => hw_not_ab (by simp [h])
      have hwb : w ≠ b := fun h => hw_not_ab (by simp [h])
      have hSupp : vSupp (mk {w}) = {w} := hvSupp_mk {w} (hSing_mem w hwX)
      refine ⟨?_, by rw [hSupp, Finset.card_singleton]⟩
      dsimp only [ψ_V]; rw [hSupp]
      refine hSingSdiff {w} a b w hwa hwb ?_ (by simp)
      intro z hz; exact Finset.mem_singleton.mp (Finset.mem_sdiff.mp hz).1
    have hSpokeCard : ∀ w ∈ η, (spokeV w).card = (spokeE w).card := by
      intro w hw_η
      obtain ⟨_, hc_μ⟩ := hμ_inv w hw_η
      by_cases hcond : w ∈ X₀ ∧ w < a
      · have hV_eq : spokeV w = {mk {w}, μ w} := ite_cond_eq_true _ _ (eq_true hcond)
        have hE_eq : spokeE w = {{c_ap, mk {w}}, {mk {w}, μ w}} :=
          ite_cond_eq_true _ _ (eq_true hcond)
        obtain ⟨_, hc_s⟩ := hs_inv w hw_η hcond.1
        have hs_ne_μ : mk {w} ≠ μ w := hNe_inv _ _ (Or.inr (by omega))
        have hap_ne_s : c_ap ≠ mk {w} := fun h =>
          ne_of_lt hcond.2 ((hSing_inj a w ha hcond.1).mp h).symm
        have hap_ne_μ : c_ap ≠ μ w := hNe_inv _ _ (Or.inr (by omega))
        have hEdgeNe : ({c_ap, mk {w}} : Finset (Fin nV)) ≠ {mk {w}, μ w} := by
          rw [Ne, hPairEqIff]; clear *- hap_ne_s hap_ne_μ; tauto
        rw [hV_eq, hE_eq, Finset.card_pair hs_ne_μ, Finset.card_pair hEdgeNe]
      · have hV_eq : spokeV w = {μ w} := ite_cond_eq_false _ _ (eq_false hcond)
        have hE_eq : spokeE w = {{c_ap, μ w}} := ite_cond_eq_false _ _ (eq_false hcond)
        rw [hV_eq, hE_eq, Finset.card_singleton, Finset.card_singleton]
    refine ⟨hη_card, hSpokeCard, ?_⟩

    
    have hCloseT1 : ∀ w₁ w₂ : Fin K'.n, w₁ ≠ w₂ → η = {w₁, w₂} →
        ¬ (w₁ ∈ X₀ ∧ w₁ < a) → ¬ (w₂ ∈ X₀ ∧ w₂ < a) →
        lkTrisOf t = [{c_ap, μ w₁, μ w₂}] →
        let Vt := (Finset.univ : Finset (Fin nV)).filter (fun u => ∃ f ∈ lkTrisOf t, u ∈ f)
        let Et := (Finset.univ : Finset (Finset (Fin nV))).filter
          (fun c => c.card = 2 ∧ ∃ f ∈ lkTrisOf t, c ⊆ f)
        (∀ u ∈ Vt, ψ_V u ⊆ η) ∧ (∀ c ∈ Et, ψ_E c ⊆ η) ∧
        Vt.filter (fun u => ψ_V u = ∅) = {c_ap} ∧
        Et.filter (fun c => ψ_E c = ∅) = ∅ ∧
        (∀ w ∈ η, Vt.filter (fun u => ψ_V u = {w}) = spokeV w) ∧
        (∀ w ∈ η, Et.filter (fun c => ψ_E c = {w}) = spokeE w) ∧
        ((Vt.filter (fun u => ψ_V u = η)).card : ℤ) -
          ((Et.filter (fun c => ψ_E c = η)).card : ℤ) + ((lkTrisOf t).length : ℤ) = 0 := by
      intro w₁ w₂ hw hη hn1 hn2 hL
      have hw1_η : w₁ ∈ η := by rw [hη]; simp
      have hw2_η : w₂ ∈ η := by rw [hη]; simp
      obtain ⟨hψ_m1, hc_m1⟩ := hμ_inv w₁ hw1_η
      obtain ⟨hψ_m2, hc_m2⟩ := hμ_inv w₂ hw2_η
      obtain ⟨_, _, _, _, _, _, d12, _, _, _, _, _⟩ := hStrDist w₁ w₂ hw
      have h_ap_m1 : c_ap ≠ μ w₁ := hNe_inv _ _ (Or.inr (by omega))
      have h_ap_m2 : c_ap ≠ μ w₂ := hNe_inv _ _ (Or.inr (by omega))
      have h_m1_m2 : μ w₁ ≠ μ w₂ := hNe_inv _ _ (Or.inl (by rw [hψ_m1, hψ_m2]; exact d12))
      have hT := hTpl1 K'.n nV ψ_V ψ_E hPsiPair w₁ w₂ hw c_ap (μ w₁) (μ w₂)
        h_ap_m1 h_ap_m2 h_m1_m2 hψ_ap hψ_m1 hψ_m2
      dsimp only at hT ⊢
      rw [hL, hη]
      refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, ?_, ?_, hT.2.2.2.2.2.2.2.2⟩
      · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
        rcases hw_m with rfl | rfl
        · rw [hT.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn1)).symm
        · rw [hT.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn2)).symm
      · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
        rcases hw_m with rfl | rfl
        · rw [hT.2.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn1)).symm
        · rw [hT.2.2.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn2)).symm

    
    have hCloseT2 : ∀ w₁ w₂ : Fin K'.n, w₁ ≠ w₂ → η = {w₁, w₂} →
        (w₁ ∈ X₀ ∧ w₁ < a) → ¬ (w₂ ∈ X₀ ∧ w₂ < a) →
        (lkTrisOf t).length = 2 →
        (∀ f, f ∈ lkTrisOf t ↔ f = {mk {w₁}, c_ap, μ w₂} ∨ f = {mk {w₁}, μ w₁, μ w₂}) →
        let Vt := (Finset.univ : Finset (Fin nV)).filter (fun u => ∃ f ∈ lkTrisOf t, u ∈ f)
        let Et := (Finset.univ : Finset (Finset (Fin nV))).filter
          (fun c => c.card = 2 ∧ ∃ f ∈ lkTrisOf t, c ⊆ f)
        (∀ u ∈ Vt, ψ_V u ⊆ η) ∧ (∀ c ∈ Et, ψ_E c ⊆ η) ∧
        Vt.filter (fun u => ψ_V u = ∅) = {c_ap} ∧
        Et.filter (fun c => ψ_E c = ∅) = ∅ ∧
        (∀ w ∈ η, Vt.filter (fun u => ψ_V u = {w}) = spokeV w) ∧
        (∀ w ∈ η, Et.filter (fun c => ψ_E c = {w}) = spokeE w) ∧
        ((Vt.filter (fun u => ψ_V u = η)).card : ℤ) -
          ((Et.filter (fun c => ψ_E c = η)).card : ℤ) + ((lkTrisOf t).length : ℤ) = 0 := by
      intro w₁ w₂ hw hη hp1 hn2 hL_len hL_mem
      have hw1_η : w₁ ∈ η := by rw [hη]; simp
      have hw2_η : w₂ ∈ η := by rw [hη]; simp
      obtain ⟨hψ_s1, hc_s1⟩ := hs_inv w₁ hw1_η hp1.1
      obtain ⟨hψ_m1, hc_m1⟩ := hμ_inv w₁ hw1_η
      obtain ⟨hψ_m2, hc_m2⟩ := hμ_inv w₂ hw2_η
      obtain ⟨d01, _, _, _, _, _, d12, _, _, _, _, _⟩ := hStrDist w₁ w₂ hw
      have h_ap_s1 : c_ap ≠ mk {w₁} := hNe_inv _ _ (Or.inl (by rw [hψ_ap, hψ_s1]; exact d01))
      have h_ap_m1 : c_ap ≠ μ w₁ := hNe_inv _ _ (Or.inr (by omega))
      have h_ap_m2 : c_ap ≠ μ w₂ := hNe_inv _ _ (Or.inr (by omega))
      have h_s1_m1 : mk {w₁} ≠ μ w₁ := hNe_inv _ _ (Or.inr (by omega))
      have h_s1_m2 : mk {w₁} ≠ μ w₂ := hNe_inv _ _ (Or.inr (by omega))
      have h_m1_m2 : μ w₁ ≠ μ w₂ := hNe_inv _ _ (Or.inl (by rw [hψ_m1, hψ_m2]; exact d12))
      have hT := hTpl2 K'.n nV ψ_V ψ_E hPsiPair w₁ w₂ hw c_ap (mk {w₁}) (μ w₁) (μ w₂)
        h_ap_s1 h_ap_m1 h_ap_m2 h_s1_m1 h_s1_m2 h_m1_m2 hψ_ap hψ_s1 hψ_m1 hψ_m2
        (lkTrisOf t) hL_len hL_mem
      dsimp only at hT ⊢
      rw [hη]
      refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, ?_, ?_, hT.2.2.2.2.2.2.2.2⟩
      · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
        rcases hw_m with rfl | rfl
        · rw [hT.2.2.2.2.1]; exact (ite_cond_eq_true _ _ (eq_true hp1)).symm
        · rw [hT.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn2)).symm
      · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
        rcases hw_m with rfl | rfl
        · rw [hT.2.2.2.2.2.2.1]; exact (ite_cond_eq_true _ _ (eq_true hp1)).symm
        · rw [hT.2.2.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn2)).symm

    
    rcases hActiveArms t ht hat hbt with
      ⟨a₀, b₀, b₁, b₂, hLA, hLB, hb01, hb12⟩ |
      ⟨a₀, a₁, a₂, b₀, hLA, hLB, ha01, ha12⟩ |
      ⟨a₀, a₁, b₀, b₁, hLA, hLB, ha01, hb01⟩
    · 
      have ha₀ : a₀ ∈ tetFinset t ∧ a₀ ∈ X₀ := (hMem_LA t a₀).mp (by rw [hLA]; simp)
      have hb₀ : b₀ ∈ tetFinset t ∧ b₀ ∉ X₀ := (hMem_LB t b₀).mp (by rw [hLB]; simp)
      have hb₁ : b₁ ∈ tetFinset t ∧ b₁ ∉ X₀ := (hMem_LB t b₁).mp (by rw [hLB]; simp)
      have hb₂ : b₂ ∈ tetFinset t ∧ b₂ ∉ X₀ := (hMem_LB t b₂).mp (by rw [hLB]; simp)
      have ha_eq : a = a₀ := by rw [hLA] at ha_LA; simpa using ha_LA
      have hb_eq : b = b₀ ∨ b = b₁ ∨ b = b₂ := by rw [hLB] at hb_LB; simpa using hb_LB
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      rcases hb_eq with hb_rfl | hb_rfl | hb_rfl
      · 
        have hw : b₁ ≠ b₂ := ne_of_lt hb12
        have hη : η = {b₁, b₂} := by
          refine hTetSdiff (tetFinset t) a b b₁ b₂
            (fun h => hb₁.2 (h ▸ ha)) (by rw [hb_rfl]; exact (ne_of_lt hb01).symm)
            (fun h => hb₂.2 (h ▸ ha)) (by rw [hb_rfl]; exact (ne_of_lt hb02).symm) ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB, ← ha_eq, ← hb_rfl]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]
        have hμ1 : μ b₁ = mk {a₀, b₁} := by rw [← ha_eq]; exact ite_cond_eq_false _ _ (eq_false hb₁.2)
        have hμ2 : μ b₂ = mk {a₀, b₂} := by rw [← ha_eq]; exact ite_cond_eq_false _ _ (eq_false hb₂.2)
        have hv_ne_1 : v ≠ μ b₁ := hNe_inv _ _ (Or.inl (by
          rw [hψ_v, (hμ_inv b₁ (by rw [hη]; simp)).1]; simp))
        have hv_ne_2 : v ≠ μ b₂ := hNe_inv _ _ (Or.inl (by
          rw [hψ_v, (hμ_inv b₂ (by rw [hη]; simp)).1]; simp))
        have hQ : tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}) =
            {v, c_ap, μ b₁, μ b₂} := by
          dsimp only [c_ap]
          rw [hv_mk, ha_eq, hb_rfl, hμ1, hμ2]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvQ, hDiffQ⟩ := hDiffV _ c_ap (μ b₁) (μ b₂) hc_ap_ne_v.symm hv_ne_1 hv_ne_2 hQ
        have hL : lkTrisOf t = [{c_ap, μ b₁, μ b₂}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvQ)),
              List.filter_nil, List.map_singleton, hDiffQ]
        exact hCloseT1 b₁ b₂ hw hη (fun h => hb₁.2 h.1) (fun h => hb₂.2 h.1) hL
      · 
        have hw : b₀ ≠ b₂ := ne_of_lt hb02
        have hη : η = {b₀, b₂} := by
          refine hTetSdiff (tetFinset t) a b b₀ b₂
            (fun h => hb₀.2 (h ▸ ha)) (by rw [hb_rfl]; exact ne_of_lt hb01)
            (fun h => hb₂.2 (h ▸ ha)) (by rw [hb_rfl]; exact (ne_of_lt hb12).symm) ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB, ← ha_eq, ← hb_rfl]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hμ1 : μ b₀ = mk {a₀, b₀} := by rw [← ha_eq]; exact ite_cond_eq_false _ _ (eq_false hb₀.2)
        have hμ2 : μ b₂ = mk {a₀, b₂} := by rw [← ha_eq]; exact ite_cond_eq_false _ _ (eq_false hb₂.2)
        have hv_ne_1 : v ≠ μ b₀ := hNe_inv _ _ (Or.inl (by
          rw [hψ_v, (hμ_inv b₀ (by rw [hη]; simp)).1]; simp))
        have hv_ne_2 : v ≠ μ b₂ := hNe_inv _ _ (Or.inl (by
          rw [hψ_v, (hμ_inv b₂ (by rw [hη]; simp)).1]; simp))
        have hQ : tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}) =
            {v, c_ap, μ b₀, μ b₂} := by
          dsimp only [c_ap]
          rw [hv_mk, ha_eq, hb_rfl, hμ1, hμ2]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvQ, hDiffQ⟩ := hDiffV _ c_ap (μ b₀) (μ b₂) hc_ap_ne_v.symm hv_ne_1 hv_ne_2 hQ
        have hL : lkTrisOf t = [{c_ap, μ b₀, μ b₂}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvQ)),
              List.filter_nil, List.map_singleton, hDiffQ]
        exact hCloseT1 b₀ b₂ hw hη (fun h => hb₀.2 h.1) (fun h => hb₂.2 h.1) hL
      · 
        have hw : b₀ ≠ b₁ := ne_of_lt hb01
        have hη : η = {b₀, b₁} := by
          refine hTetSdiff (tetFinset t) a b b₀ b₁
            (fun h => hb₀.2 (h ▸ ha)) (by rw [hb_rfl]; exact ne_of_lt hb02)
            (fun h => hb₁.2 (h ▸ ha)) (by rw [hb_rfl]; exact ne_of_lt hb12) ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB, ← ha_eq, ← hb_rfl]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hμ1 : μ b₀ = mk {a₀, b₀} := by rw [← ha_eq]; exact ite_cond_eq_false _ _ (eq_false hb₀.2)
        have hμ2 : μ b₁ = mk {a₀, b₁} := by rw [← ha_eq]; exact ite_cond_eq_false _ _ (eq_false hb₁.2)
        have hv_ne_1 : v ≠ μ b₀ := hNe_inv _ _ (Or.inl (by
          rw [hψ_v, (hμ_inv b₀ (by rw [hη]; simp)).1]; simp))
        have hv_ne_2 : v ≠ μ b₁ := hNe_inv _ _ (Or.inl (by
          rw [hψ_v, (hμ_inv b₁ (by rw [hη]; simp)).1]; simp))
        have hQ : tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}) =
            {v, c_ap, μ b₀, μ b₁} := by
          dsimp only [c_ap]
          rw [hv_mk, ha_eq, hb_rfl, hμ1, hμ2]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvQ, hDiffQ⟩ := hDiffV _ c_ap (μ b₀) (μ b₁) hc_ap_ne_v.symm hv_ne_1 hv_ne_2 hQ
        have hL : lkTrisOf t = [{c_ap, μ b₀, μ b₁}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvQ)),
              List.filter_nil, List.map_singleton, hDiffQ]
        exact hCloseT1 b₀ b₁ hw hη (fun h => hb₀.2 h.1) (fun h => hb₁.2 h.1) hL

    · 
      have ha₀ : a₀ ∈ tetFinset t ∧ a₀ ∈ X₀ := (hMem_LA t a₀).mp (by rw [hLA]; simp)
      have ha₁ : a₁ ∈ tetFinset t ∧ a₁ ∈ X₀ := (hMem_LA t a₁).mp (by rw [hLA]; simp)
      have ha₂ : a₂ ∈ tetFinset t ∧ a₂ ∈ X₀ := (hMem_LA t a₂).mp (by rw [hLA]; simp)
      have hb₀ : b₀ ∈ tetFinset t ∧ b₀ ∉ X₀ := (hMem_LB t b₀).mp (by rw [hLB]; simp)
      have ha_eq : a = a₀ ∨ a = a₁ ∨ a = a₂ := by rw [hLA] at ha_LA; simpa using ha_LA
      have hb_eq : b = b₀ := by rw [hLB] at hb_LB; simpa using hb_LB
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      have hEx0 : ∃ t' ∈ K'.tets, a₀ ∈ tetFinset t' ∧ b₀ ∈ tetFinset t' := ⟨t, ht, ha₀.1, hb₀.1⟩
      have hEx1 : ∃ t' ∈ K'.tets, a₁ ∈ tetFinset t' ∧ b₀ ∈ tetFinset t' := ⟨t, ht, ha₁.1, hb₀.1⟩
      have hEx2 : ∃ t' ∈ K'.tets, a₂ ∈ tetFinset t' ∧ b₀ ∈ tetFinset t' := ⟨t, ht, ha₂.1, hb₀.1⟩
      have hm01 : mk {a₀, b₀} ≠ mk {a₁, b₀} := fun h =>
        ne_of_lt ha01 ((hPair_inj a₀ b₀ a₁ b₀ ha₀.2 hb₀.2 ha₁.2 hb₀.2 hEx0 hEx1).mp h).1
      have hm02 : mk {a₀, b₀} ≠ mk {a₂, b₀} := fun h =>
        ne_of_lt ha02 ((hPair_inj a₀ b₀ a₂ b₀ ha₀.2 hb₀.2 ha₂.2 hb₀.2 hEx0 hEx2).mp h).1
      have hm12 : mk {a₁, b₀} ≠ mk {a₂, b₀} := fun h =>
        ne_of_lt ha12 ((hPair_inj a₁ b₀ a₂ b₀ ha₁.2 hb₀.2 ha₂.2 hb₀.2 hEx1 hEx2).mp h).1
      have hμ0 : μ a₀ = mk {a₀, b₀} := by rw [← hb_eq]; exact ite_cond_eq_true _ _ (eq_true ha₀.2)
      have hμ1 : μ a₁ = mk {a₁, b₀} := by rw [← hb_eq]; exact ite_cond_eq_true _ _ (eq_true ha₁.2)
      have hμ2 : μ a₂ = mk {a₂, b₀} := by rw [← hb_eq]; exact ite_cond_eq_true _ _ (eq_true ha₂.2)
      rcases ha_eq with rfl | rfl | rfl
      · 
        have hw : a₁ ≠ a₂ := ne_of_lt ha12
        have hη : η = {a₁, a₂} := by
          refine hTetSdiff (tetFinset t) a b a₁ a₂
            (ne_of_lt ha01).symm (by rw [hb_eq]; exact fun h => hb₀.2 (h ▸ ha₁.2))
            (ne_of_lt ha02).symm (by rw [hb_eq]; exact fun h => hb₀.2 (h ▸ ha₂.2)) ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB, ← hb_eq]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hv_not1 : v ∉ tetFinset (mk {a}, mk {a₁}, mk {a₂}, mk {a₂, b₀}) := by
          rw [hv_mk, hb_eq]
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h)
          · exact hSing_ne_pair a a b₀ ha₀.2 ha₀.2 hb₀.2 hEx0 h.symm
          · exact hSing_ne_pair a₁ a b₀ ha₁.2 ha₀.2 hb₀.2 hEx0 h.symm
          · exact hSing_ne_pair a₂ a b₀ ha₂.2 ha₀.2 hb₀.2 hEx0 h.symm
          · exact hm02 h
        have hv_not2 : v ∉ tetFinset (mk {a}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}) := by
          rw [hv_mk, hb_eq]
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h)
          · exact hSing_ne_pair a a b₀ ha₀.2 ha₀.2 hb₀.2 hEx0 h.symm
          · exact hSing_ne_pair a₁ a b₀ ha₁.2 ha₀.2 hb₀.2 hEx0 h.symm
          · exact hm01 h
          · exact hm02 h
        have hv_ne_1 : v ≠ μ a₁ := by rw [hv_mk, hb_eq, hμ1]; exact hm01
        have hv_ne_2 : v ≠ μ a₂ := by rw [hv_mk, hb_eq, hμ2]; exact hm02
        have hP3 : tetFinset (mk {a}, mk {a, b₀}, mk {a₁, b₀}, mk {a₂, b₀}) =
            {v, c_ap, μ a₁, μ a₂} := by
          rw [hv_mk, hb_eq, hμ1, hμ2]
          change tetFinset (mk {a}, mk {a, b₀}, mk {a₁, b₀}, mk {a₂, b₀}) =
            {mk {a, b₀}, mk {a}, mk {a₁, b₀}, mk {a₂, b₀}}
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvP3, hDiffP3⟩ := hDiffV _ c_ap (μ a₁) (μ a₂) hc_ap_ne_v.symm hv_ne_1 hv_ne_2 hP3
        have hL : lkTrisOf t = [{c_ap, μ a₁, μ a₂}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hv_not1])),
              List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hv_not2])),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvP3)),
              List.filter_nil, List.map_singleton, hDiffP3]
        exact hCloseT1 a₁ a₂ hw hη (fun h => not_lt.mpr (le_of_lt ha01) h.2)
          (fun h => not_lt.mpr (le_of_lt ha02) h.2) hL
      · 
        have hw : a₀ ≠ a₂ := ne_of_lt ha02
        have hη : η = {a₀, a₂} := by
          refine hTetSdiff (tetFinset t) a b a₀ a₂
            (ne_of_lt ha01) (by rw [hb_eq]; exact fun h => hb₀.2 (h ▸ ha₀.2))
            (ne_of_lt ha12).symm (by rw [hb_eq]; exact fun h => hb₀.2 (h ▸ ha₂.2)) ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB, ← hb_eq]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hv_not1 : v ∉ tetFinset (mk {a₀}, mk {a}, mk {a₂}, mk {a₂, b₀}) := by
          rw [hv_mk, hb_eq]
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h)
          · exact hSing_ne_pair a₀ a b₀ ha₀.2 ha₁.2 hb₀.2 hEx1 h.symm
          · exact hSing_ne_pair a a b₀ ha₁.2 ha₁.2 hb₀.2 hEx1 h.symm
          · exact hSing_ne_pair a₂ a b₀ ha₂.2 ha₁.2 hb₀.2 hEx1 h.symm
          · exact hm12 h
        have hv_ne_s0 : v ≠ mk {a₀} := by
          rw [hv_mk, hb_eq]; exact (hSing_ne_pair a₀ a b₀ ha₀.2 ha₁.2 hb₀.2 hEx1).symm
        have hv_ne_0 : v ≠ μ a₀ := by rw [hv_mk, hb_eq, hμ0]; exact hm01.symm
        have hv_ne_2 : v ≠ μ a₂ := by rw [hv_mk, hb_eq, hμ2]; exact hm12
        have hP2 : tetFinset (mk {a₀}, mk {a}, mk {a, b₀}, mk {a₂, b₀}) =
            {v, mk {a₀}, c_ap, μ a₂} := by
          rw [hv_mk, hb_eq, hμ2]
          change tetFinset (mk {a₀}, mk {a}, mk {a, b₀}, mk {a₂, b₀}) =
            {mk {a, b₀}, mk {a₀}, mk {a}, mk {a₂, b₀}}
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hP3 : tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a, b₀}, mk {a₂, b₀}) =
            {v, mk {a₀}, μ a₀, μ a₂} := by
          rw [hv_mk, hb_eq, hμ0, hμ2]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvP2, hDiffP2⟩ := hDiffV _ (mk {a₀}) c_ap (μ a₂) hv_ne_s0 hc_ap_ne_v.symm hv_ne_2 hP2
        obtain ⟨hvP3, hDiffP3⟩ := hDiffV _ (mk {a₀}) (μ a₀) (μ a₂) hv_ne_s0 hv_ne_0 hv_ne_2 hP3
        have hL : lkTrisOf t = [{mk {a₀}, c_ap, μ a₂}, {mk {a₀}, μ a₀, μ a₂}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hv_not1])),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvP2)),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvP3)),
              List.filter_nil, List.map_cons, List.map_singleton, hDiffP2, hDiffP3]
        exact hCloseT2 a₀ a₂ hw hη ⟨ha₀.2, ha01⟩ (fun h => not_lt.mpr (le_of_lt ha12) h.2)
          (by rw [hL]; rfl) (fun f => by rw [hL]; simp)
      · 
        have hw : a₀ ≠ a₁ := ne_of_lt ha01
        have hη : tetFinset t \ {a, b} = {a₀, a₁} := by
          refine hTetSdiff (tetFinset t) a b a₀ a₁
            (ne_of_lt ha02) (by rw [hb_eq]; exact fun h => hb₀.2 (h ▸ ha₀.2))
            (ne_of_lt ha12) (by rw [hb_eq]; exact fun h => hb₀.2 (h ▸ ha₁.2)) ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB, ← hb_eq]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hv_ne_s0 : v ≠ mk {a₀} := by
          rw [hv_mk, hb_eq]; exact (hSing_ne_pair a₀ a b₀ ha₀.2 ha₂.2 hb₀.2 hEx2).symm
        have hv_ne_s1 : v ≠ mk {a₁} := by
          rw [hv_mk, hb_eq]; exact (hSing_ne_pair a₁ a b₀ ha₁.2 ha₂.2 hb₀.2 hEx2).symm
        have hv_ne_0 : v ≠ μ a₀ := by rw [hv_mk, hb_eq, hμ0]; exact hm02.symm
        have hv_ne_1 : v ≠ μ a₁ := by rw [hv_mk, hb_eq, hμ1]; exact hm12.symm
        have hP1 : tetFinset (mk {a₀}, mk {a₁}, mk {a}, mk {a, b₀}) =
            {v, mk {a₀}, mk {a₁}, c_ap} := by
          rw [hv_mk, hb_eq]
          change tetFinset (mk {a₀}, mk {a₁}, mk {a}, mk {a, b₀}) =
            {mk {a, b₀}, mk {a₀}, mk {a₁}, mk {a}}
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hP2 : tetFinset (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a, b₀}) =
            {v, mk {a₀}, mk {a₁}, μ a₁} := by
          rw [hv_mk, hb_eq, hμ1]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hP3 : tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a, b₀}) =
            {v, mk {a₀}, μ a₀, μ a₁} := by
          rw [hv_mk, hb_eq, hμ0, hμ1]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvP1, hDiffP1⟩ := hDiffV _ (mk {a₀}) (mk {a₁}) c_ap hv_ne_s0 hv_ne_s1 hc_ap_ne_v.symm hP1
        obtain ⟨hvP2, hDiffP2⟩ := hDiffV _ (mk {a₀}) (mk {a₁}) (μ a₁) hv_ne_s0 hv_ne_s1 hv_ne_1 hP2
        obtain ⟨hvP3, hDiffP3⟩ := hDiffV _ (mk {a₀}) (μ a₀) (μ a₁) hv_ne_s0 hv_ne_0 hv_ne_1 hP3
        have hL : lkTrisOf t =
            [{mk {a₀}, mk {a₁}, c_ap}, {mk {a₀}, mk {a₁}, μ a₁}, {mk {a₀}, μ a₀, μ a₁}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvP1)),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvP2)),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvP3)),
              List.filter_nil, List.map_cons, List.map_cons, List.map_singleton,
              hDiffP1, hDiffP2, hDiffP3]
        have hw1_η : a₀ ∈ η := by change a₀ ∈ tetFinset t \ {a, b}; rw [hη]; simp
        have hw2_η : a₁ ∈ η := by change a₁ ∈ tetFinset t \ {a, b}; rw [hη]; simp
        obtain ⟨hψ_s1, hc_s1⟩ := hs_inv a₀ hw1_η ha₀.2
        obtain ⟨hψ_m1, hc_m1⟩ := hμ_inv a₀ hw1_η
        obtain ⟨hψ_s2, hc_s2⟩ := hs_inv a₁ hw2_η ha₁.2
        obtain ⟨hψ_m2, hc_m2⟩ := hμ_inv a₁ hw2_η
        obtain ⟨d01, d02, _, _, _, _, d12, _, _, _, _, _⟩ := hStrDist a₀ a₁ hw
        have hT := hTpl4 K'.n nV ψ_V ψ_E hPsiPair a₀ a₁ hw c_ap (mk {a₀}) (μ a₀) (mk {a₁}) (μ a₁)
          (hNe_inv _ _ (Or.inl (by rw [hψ_ap, hψ_s1]; exact d01)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_ap, hψ_s2]; exact d02)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_s1, hψ_s2]; exact d12)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_m1, hψ_m2]; exact d12)))
          (hNe_inv _ _ (Or.inr (by omega)))
          hψ_ap hψ_s1 hψ_m1 hψ_s2 hψ_m2
        dsimp only at hT
        rw [hL, hη]
        refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, ?_, ?_, hT.2.2.2.2.2.2.2.2⟩
        · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
          rcases hw_m with rfl | rfl
          · rw [hT.2.2.2.2.1]; exact (ite_cond_eq_true _ _ (eq_true ⟨ha₀.2, ha02⟩)).symm
          · rw [hT.2.2.2.2.2.1]; exact (ite_cond_eq_true _ _ (eq_true ⟨ha₁.2, ha12⟩)).symm
        · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
          rcases hw_m with rfl | rfl
          · rw [hT.2.2.2.2.2.2.1]; exact (ite_cond_eq_true _ _ (eq_true ⟨ha₀.2, ha02⟩)).symm
          · rw [hT.2.2.2.2.2.2.2.1]; exact (ite_cond_eq_true _ _ (eq_true ⟨ha₁.2, ha12⟩)).symm

    · 
      have ha₀ : a₀ ∈ tetFinset t ∧ a₀ ∈ X₀ := (hMem_LA t a₀).mp (by rw [hLA]; simp)
      have ha₁ : a₁ ∈ tetFinset t ∧ a₁ ∈ X₀ := (hMem_LA t a₁).mp (by rw [hLA]; simp)
      have hb₀ : b₀ ∈ tetFinset t ∧ b₀ ∉ X₀ := (hMem_LB t b₀).mp (by rw [hLB]; simp)
      have hb₁ : b₁ ∈ tetFinset t ∧ b₁ ∉ X₀ := (hMem_LB t b₁).mp (by rw [hLB]; simp)
      have ha_eq : a = a₀ ∨ a = a₁ := by rw [hLA] at ha_LA; simpa using ha_LA
      have hb_eq : b = b₀ ∨ b = b₁ := by rw [hLB] at hb_LB; simpa using hb_LB
      have hEx00 : ∃ t' ∈ K'.tets, a₀ ∈ tetFinset t' ∧ b₀ ∈ tetFinset t' := ⟨t, ht, ha₀.1, hb₀.1⟩
      have hEx01 : ∃ t' ∈ K'.tets, a₀ ∈ tetFinset t' ∧ b₁ ∈ tetFinset t' := ⟨t, ht, ha₀.1, hb₁.1⟩
      have hEx10 : ∃ t' ∈ K'.tets, a₁ ∈ tetFinset t' ∧ b₀ ∈ tetFinset t' := ⟨t, ht, ha₁.1, hb₀.1⟩
      have hEx11 : ∃ t' ∈ K'.tets, a₁ ∈ tetFinset t' ∧ b₁ ∈ tetFinset t' := ⟨t, ht, ha₁.1, hb₁.1⟩
      have h00_01 : mk {a₀, b₀} ≠ mk {a₀, b₁} := fun h =>
        ne_of_lt hb01 ((hPair_inj a₀ b₀ a₀ b₁ ha₀.2 hb₀.2 ha₀.2 hb₁.2 hEx00 hEx01).mp h).2
      have h00_10 : mk {a₀, b₀} ≠ mk {a₁, b₀} := fun h =>
        ne_of_lt ha01 ((hPair_inj a₀ b₀ a₁ b₀ ha₀.2 hb₀.2 ha₁.2 hb₀.2 hEx00 hEx10).mp h).1
      have h00_11 : mk {a₀, b₀} ≠ mk {a₁, b₁} := fun h =>
        ne_of_lt ha01 ((hPair_inj a₀ b₀ a₁ b₁ ha₀.2 hb₀.2 ha₁.2 hb₁.2 hEx00 hEx11).mp h).1
      have h01_10 : mk {a₀, b₁} ≠ mk {a₁, b₀} := fun h =>
        ne_of_lt ha01 ((hPair_inj a₀ b₁ a₁ b₀ ha₀.2 hb₁.2 ha₁.2 hb₀.2 hEx01 hEx10).mp h).1
      have h01_11 : mk {a₀, b₁} ≠ mk {a₁, b₁} := fun h =>
        ne_of_lt ha01 ((hPair_inj a₀ b₁ a₁ b₁ ha₀.2 hb₁.2 ha₁.2 hb₁.2 hEx01 hEx11).mp h).1
      have h10_11 : mk {a₁, b₀} ≠ mk {a₁, b₁} := fun h =>
        ne_of_lt hb01 ((hPair_inj a₁ b₀ a₁ b₁ ha₁.2 hb₀.2 ha₁.2 hb₁.2 hEx10 hEx11).mp h).2
      rcases ha_eq with rfl | rfl <;> rcases hb_eq with rfl | rfl
      · 
        have hw : a₁ ≠ b₁ := fun h => hb₁.2 (h ▸ ha₁.2)
        have hη : tetFinset t \ {a, b} = {a₁, b₁} := by
          refine hTetSdiff (tetFinset t) a b a₁ b₁
            (ne_of_lt ha01).symm (fun h => hb₀.2 (h ▸ ha₁.2))
            (fun h => hb₁.2 (h.symm ▸ ha₀.2)) (ne_of_lt hb01).symm ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hμ1 : μ a₁ = mk {a₁, b} := ite_cond_eq_true _ _ (eq_true ha₁.2)
        have hμ2 : μ b₁ = mk {a, b₁} := ite_cond_eq_false _ _ (eq_false hb₁.2)
        let r := mk {a₁, b₁}
        have hr_supp : vSupp r = {a₁, b₁} := hvSupp_mk {a₁, b₁} (hPair_mem a₁ b₁ ha₁.2 hb₁.2 hEx11)
        have hψ_r : ψ_V r = {a₁, b₁} := by
          dsimp only [ψ_V]; rw [hr_supp]
          exact hDisjSdiff a b a₁ b₁
            (ne_of_lt ha01).symm (fun h => hb₀.2 (h ▸ ha₁.2))
            (fun h => hb₁.2 (h.symm ▸ ha₀.2)) (ne_of_lt hb01).symm
        have hc_r : (vSupp r).card = 2 := by rw [hr_supp, Finset.card_pair hw]
        have hv_not3 : v ∉ tetFinset (mk {a}, mk {a₁}, mk {a₁, b}, mk {a₁, b₁}) := by
          rw [hv_mk]
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h)
          · exact hSing_ne_pair a a b ha₀.2 ha₀.2 hb₀.2 hEx00 h.symm
          · exact hSing_ne_pair a₁ a b ha₁.2 ha₀.2 hb₀.2 hEx00 h.symm
          · exact h00_10 h
          · exact h00_11 h
        have hv_ne_1 : v ≠ μ a₁ := by rw [hv_mk, hμ1]; exact h00_10
        have hv_ne_2 : v ≠ μ b₁ := by rw [hv_mk, hμ2]; exact h00_01
        have hv_ne_r : v ≠ r := by rw [hv_mk]; exact h00_11
        have hT1 : tetFinset (mk {a}, mk {a, b}, mk {a, b₁}, mk {a₁, b₁}) =
            {v, c_ap, μ b₁, r} := by
          rw [hv_mk, hμ2]
          change tetFinset (mk {a}, mk {a, b}, mk {a, b₁}, mk {a₁, b₁}) =
            {mk {a, b}, mk {a}, mk {a, b₁}, mk {a₁, b₁}}
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hT2 : tetFinset (mk {a}, mk {a, b}, mk {a₁, b}, mk {a₁, b₁}) =
            {v, c_ap, μ a₁, r} := by
          rw [hv_mk, hμ1]
          change tetFinset (mk {a}, mk {a, b}, mk {a₁, b}, mk {a₁, b₁}) =
            {mk {a, b}, mk {a}, mk {a₁, b}, mk {a₁, b₁}}
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvT1, hDiffT1⟩ := hDiffV _ c_ap (μ b₁) r hc_ap_ne_v.symm hv_ne_2 hv_ne_r hT1
        obtain ⟨hvT2, hDiffT2⟩ := hDiffV _ c_ap (μ a₁) r hc_ap_ne_v.symm hv_ne_1 hv_ne_r hT2
        have hL : lkTrisOf t = [{c_ap, μ b₁, r}, {c_ap, μ a₁, r}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvT1)),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvT2)),
              List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hv_not3])),
              List.filter_nil, List.map_cons, List.map_singleton, hDiffT1, hDiffT2]
        have hw1_η : a₁ ∈ η := by change a₁ ∈ tetFinset t \ {a, b}; rw [hη]; simp
        have hw2_η : b₁ ∈ η := by change b₁ ∈ tetFinset t \ {a, b}; rw [hη]; simp
        obtain ⟨hψ_m1, hc_m1⟩ := hμ_inv a₁ hw1_η
        obtain ⟨hψ_m2, hc_m2⟩ := hμ_inv b₁ hw2_η
        obtain ⟨_, _, _, _, _, _, d12, _, d1η, _, d2η, _⟩ := hStrDist a₁ b₁ hw
        have hT := hTpl3 K'.n nV ψ_V ψ_E hPsiPair a₁ b₁ hw c_ap (μ a₁) (μ b₁) r
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_m1, hψ_m2]; exact d12)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_m1, hψ_r]; exact d1η)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_m2, hψ_r]; exact d2η)))
          hψ_ap hψ_m1 hψ_m2 hψ_r
        dsimp only at hT
        rw [hL, hη]
        have hn1 : ¬ (a₁ ∈ X₀ ∧ a₁ < a) := fun h => not_lt.mpr (le_of_lt ha01) h.2
        have hn2 : ¬ (b₁ ∈ X₀ ∧ b₁ < a) := fun h => hb₁.2 h.1
        refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, ?_, ?_, hT.2.2.2.2.2.2.2.2⟩
        · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
          rcases hw_m with rfl | rfl
          · rw [hT.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn1)).symm
          · rw [hT.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn2)).symm
        · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
          rcases hw_m with rfl | rfl
          · rw [hT.2.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn1)).symm
          · rw [hT.2.2.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn2)).symm

      · 
        have hw : a₁ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₁.2)
        have hη : η = {a₁, b₀} := by
          refine hTetSdiff (tetFinset t) a b a₁ b₀
            (ne_of_lt ha01).symm (fun h => hb₁.2 (h ▸ ha₁.2))
            (fun h => hb₀.2 (h.symm ▸ ha₀.2)) (ne_of_lt hb01) ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hμ1 : μ a₁ = mk {a₁, b} := ite_cond_eq_true _ _ (eq_true ha₁.2)
        have hμ2 : μ b₀ = mk {a, b₀} := ite_cond_eq_false _ _ (eq_false hb₀.2)
        have hv_not2 : v ∉ tetFinset (mk {a}, mk {a, b₀}, mk {a₁, b₀}, mk {a₁, b}) := by
          rw [hv_mk]
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h)
          · exact hSing_ne_pair a a b ha₀.2 ha₀.2 hb₁.2 hEx01 h.symm
          · exact h00_01 h.symm
          · exact h01_10 h
          · exact h01_11 h
        have hv_not3 : v ∉ tetFinset (mk {a}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b}) := by
          rw [hv_mk]
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h)
          · exact hSing_ne_pair a a b ha₀.2 ha₀.2 hb₁.2 hEx01 h.symm
          · exact hSing_ne_pair a₁ a b ha₁.2 ha₀.2 hb₁.2 hEx01 h.symm
          · exact h01_10 h
          · exact h01_11 h
        have hv_ne_1 : v ≠ μ a₁ := by rw [hv_mk, hμ1]; exact h01_11
        have hv_ne_2 : v ≠ μ b₀ := by rw [hv_mk, hμ2]; exact h00_01.symm
        have hT1 : tetFinset (mk {a}, mk {a, b₀}, mk {a, b}, mk {a₁, b}) =
            {v, c_ap, μ a₁, μ b₀} := by
          rw [hv_mk, hμ1, hμ2]
          change tetFinset (mk {a}, mk {a, b₀}, mk {a, b}, mk {a₁, b}) =
            {mk {a, b}, mk {a}, mk {a₁, b}, mk {a, b₀}}
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvT1, hDiffT1⟩ := hDiffV _ c_ap (μ a₁) (μ b₀) hc_ap_ne_v.symm hv_ne_1 hv_ne_2 hT1
        have hL : lkTrisOf t = [{c_ap, μ a₁, μ b₀}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvT1)),
              List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hv_not2])),
              List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hv_not3])),
              List.filter_nil, List.map_singleton, hDiffT1]
        exact hCloseT1 a₁ b₀ hw hη (fun h => not_lt.mpr (le_of_lt ha01) h.2)
          (fun h => hb₀.2 h.1) hL

      · 
        have hw : a₀ ≠ b₁ := fun h => hb₁.2 (h ▸ ha₀.2)
        have hη : η = {a₀, b₁} := by
          refine hTetSdiff (tetFinset t) a b a₀ b₁
            (ne_of_lt ha01) (fun h => hb₀.2 (h ▸ ha₀.2))
            (fun h => hb₁.2 (h.symm ▸ ha₁.2)) (ne_of_lt hb01).symm ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hμ1 : μ a₀ = mk {a₀, b} := ite_cond_eq_true _ _ (eq_true ha₀.2)
        have hμ2 : μ b₁ = mk {a, b₁} := ite_cond_eq_false _ _ (eq_false hb₁.2)
        have hv_not1 : v ∉ tetFinset (mk {a₀}, mk {a₀, b}, mk {a₀, b₁}, mk {a, b₁}) := by
          rw [hv_mk]
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h)
          · exact hSing_ne_pair a₀ a b ha₀.2 ha₁.2 hb₀.2 hEx10 h.symm
          · exact h00_10 h.symm
          · exact h01_10 h.symm
          · exact h10_11 h
        have hv_ne_s0 : v ≠ mk {a₀} := by
          rw [hv_mk]; exact (hSing_ne_pair a₀ a b ha₀.2 ha₁.2 hb₀.2 hEx10).symm
        have hv_ne_1 : v ≠ μ a₀ := by rw [hv_mk, hμ1]; exact h00_10.symm
        have hv_ne_2 : v ≠ μ b₁ := by rw [hv_mk, hμ2]; exact h10_11
        have hT2 : tetFinset (mk {a₀}, mk {a₀, b}, mk {a, b}, mk {a, b₁}) =
            {v, mk {a₀}, μ a₀, μ b₁} := by
          rw [hv_mk, hμ1, hμ2]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hT3 : tetFinset (mk {a₀}, mk {a}, mk {a, b}, mk {a, b₁}) =
            {v, mk {a₀}, c_ap, μ b₁} := by
          rw [hv_mk, hμ2]
          change tetFinset (mk {a₀}, mk {a}, mk {a, b}, mk {a, b₁}) =
            {mk {a, b}, mk {a₀}, mk {a}, mk {a, b₁}}
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvT2, hDiffT2⟩ := hDiffV _ (mk {a₀}) (μ a₀) (μ b₁) hv_ne_s0 hv_ne_1 hv_ne_2 hT2
        obtain ⟨hvT3, hDiffT3⟩ := hDiffV _ (mk {a₀}) c_ap (μ b₁) hv_ne_s0 hc_ap_ne_v.symm hv_ne_2 hT3
        have hL : lkTrisOf t = [{mk {a₀}, μ a₀, μ b₁}, {mk {a₀}, c_ap, μ b₁}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_false _ _ (eq_false (by simp [hv_not1])),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvT2)),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvT3)),
              List.filter_nil, List.map_cons, List.map_singleton, hDiffT2, hDiffT3]
        exact hCloseT2 a₀ b₁ hw hη ⟨ha₀.2, ha01⟩ (fun h => hb₁.2 h.1)
          (by rw [hL]; rfl) (fun f => by rw [hL]; simp [or_comm])

      · 
        have hw : a₀ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₀.2)
        have hη : tetFinset t \ {a, b} = {a₀, b₀} := by
          refine hTetSdiff (tetFinset t) a b a₀ b₀
            (ne_of_lt ha01) (fun h => hb₁.2 (h ▸ ha₀.2))
            (fun h => hb₀.2 (h.symm ▸ ha₁.2)) (ne_of_lt hb01) ?_
          intro z; rw [(hLen_AB t ht).2, hLA, hLB]
          clear *-; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false]; tauto
        have hμ1 : μ a₀ = mk {a₀, b} := ite_cond_eq_true _ _ (eq_true ha₀.2)
        have hμ2 : μ b₀ = mk {a, b₀} := ite_cond_eq_false _ _ (eq_false hb₀.2)
        let r := mk {a₀, b₀}
        have hr_supp : vSupp r = {a₀, b₀} := hvSupp_mk {a₀, b₀} (hPair_mem a₀ b₀ ha₀.2 hb₀.2 hEx00)
        have hψ_r : ψ_V r = {a₀, b₀} := by
          dsimp only [ψ_V]; rw [hr_supp]
          exact hDisjSdiff a b a₀ b₀
            (ne_of_lt ha01) (fun h => hb₁.2 (h ▸ ha₀.2))
            (fun h => hb₀.2 (h.symm ▸ ha₁.2)) (ne_of_lt hb01)
        have hc_r : (vSupp r).card = 2 := by rw [hr_supp, Finset.card_pair hw]
        have hv_ne_s0 : v ≠ mk {a₀} := by
          rw [hv_mk]; exact (hSing_ne_pair a₀ a b ha₀.2 ha₁.2 hb₁.2 hEx11).symm
        have hv_ne_1 : v ≠ μ a₀ := by rw [hv_mk, hμ1]; exact h01_11.symm
        have hv_ne_2 : v ≠ μ b₀ := by rw [hv_mk, hμ2]; exact h10_11.symm
        have hv_ne_r : v ≠ r := by rw [hv_mk]; exact h00_11.symm
        have hT1 : tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a₀, b}, mk {a, b}) =
            {v, mk {a₀}, r, μ a₀} := by
          rw [hv_mk, hμ1]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hT2 : tetFinset (mk {a₀}, mk {a₀, b₀}, mk {a, b₀}, mk {a, b}) =
            {v, mk {a₀}, r, μ b₀} := by
          rw [hv_mk, hμ2]
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hT3 : tetFinset (mk {a₀}, mk {a}, mk {a, b₀}, mk {a, b}) =
            {v, mk {a₀}, c_ap, μ b₀} := by
          rw [hv_mk, hμ2]
          change tetFinset (mk {a₀}, mk {a}, mk {a, b₀}, mk {a, b}) =
            {mk {a, b}, mk {a₀}, mk {a}, mk {a, b₀}}
          ext u; clear *-
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨hvT1, hDiffT1⟩ := hDiffV _ (mk {a₀}) r (μ a₀) hv_ne_s0 hv_ne_r hv_ne_1 hT1
        obtain ⟨hvT2, hDiffT2⟩ := hDiffV _ (mk {a₀}) r (μ b₀) hv_ne_s0 hv_ne_r hv_ne_2 hT2
        obtain ⟨hvT3, hDiffT3⟩ := hDiffV _ (mk {a₀}) c_ap (μ b₀) hv_ne_s0 hc_ap_ne_v.symm hv_ne_2 hT3
        have hL : lkTrisOf t =
            [{mk {a₀}, r, μ a₀}, {mk {a₀}, r, μ b₀}, {mk {a₀}, c_ap, μ b₀}] := by
          rw [hLkTrisOf_raw t, hLA, hLB]; dsimp only [raw_of]
          rw [List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvT1)),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvT2)),
              List.filter_cons, ite_cond_eq_true _ _ (eq_true (decide_eq_true hvT3)),
              List.filter_nil, List.map_cons, List.map_cons, List.map_singleton,
              hDiffT1, hDiffT2, hDiffT3]
        have hw1_η : a₀ ∈ η := by change a₀ ∈ tetFinset t \ {a, b}; rw [hη]; simp
        have hw2_η : b₀ ∈ η := by change b₀ ∈ tetFinset t \ {a, b}; rw [hη]; simp
        obtain ⟨hψ_s1, hc_s1⟩ := hs_inv a₀ hw1_η ha₀.2
        obtain ⟨hψ_m1, hc_m1⟩ := hμ_inv a₀ hw1_η
        obtain ⟨hψ_m2, hc_m2⟩ := hμ_inv b₀ hw2_η
        obtain ⟨d01, _, _, _, _, _, d12, _, d1η, _, d2η, _⟩ := hStrDist a₀ b₀ hw
        have hT := hTpl5 K'.n nV ψ_V ψ_E hPsiPair a₀ b₀ hw c_ap (mk {a₀}) (μ a₀) (μ b₀) r
          (hNe_inv _ _ (Or.inl (by rw [hψ_ap, hψ_s1]; exact d01)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inr (by omega)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_m1, hψ_m2]; exact d12)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_m1, hψ_r]; exact d1η)))
          (hNe_inv _ _ (Or.inl (by rw [hψ_m2, hψ_r]; exact d2η)))
          hψ_ap hψ_s1 hψ_m1 hψ_m2 hψ_r
        dsimp only at hT
        rw [hL, hη]
        have hp1 : a₀ ∈ X₀ ∧ a₀ < a := ⟨ha₀.2, ha01⟩
        have hn2 : ¬ (b₀ ∈ X₀ ∧ b₀ < a) := fun h => hb₀.2 h.1
        refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, ?_, ?_, hT.2.2.2.2.2.2.2.2⟩
        · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
          rcases hw_m with rfl | rfl
          · rw [hT.2.2.2.2.1]; exact (ite_cond_eq_true _ _ (eq_true hp1)).symm
          · rw [hT.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn2)).symm
        · intro w hw_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
          rcases hw_m with rfl | rfl
          · rw [hT.2.2.2.2.2.2.1]; exact (ite_cond_eq_true _ _ (eq_true hp1)).symm
          · rw [hT.2.2.2.2.2.2.2.1]; exact (ite_cond_eq_false _ _ (eq_false hn2)).symm

  have hLkTris_flat : lkTris = K'.tets.flatMap lkTrisOf := by
    dsimp only [lkTris, lkTrisOf, truncNhdTets]
    rw [List.filter_flatMap, List.map_flatMap]

  have hEx₀_sub : ∃ t₀ ∈ K'.tets, ({a, b} : Finset (Fin K'.n)) ⊆ tetFinset t₀ := by
    obtain ⟨t₀, ht₀, hat₀, hbt₀⟩ := ht₀_ex
    refine ⟨t₀, ht₀, ?_⟩
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

  have hChi : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 := by
    dsimp only [lkVerts, lkEdgesSet]
    rw [hLkTris_flat]
    exact hFiberSum K'.n nV vSupp a b c_ap spokeV spokeE K'.tets lkTrisOf
      hValid.2.1 hEx₀_sub hNonInc hLocAll

  exact ⟨hConn, hBdry, hChi⟩


theorem trunc_nhd_edge_and_vertex_links : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
      IsValidCombMan3 M K' →
      let V := truncNhdCombMan m K' f'
      (∀ e : Finset (Fin V.n), e.card = 2 → V.isSimplexOf e →
        let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      (∀ v : Fin V.n,
        let lkTris := (V.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin V.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2)) :=
by
  intro M m K' f' hValid
  let V := truncNhdCombMan m K' f'
  have hInj : Function.Injective (truncNhdVertSupp m K' f') := by
    intro u₁ u₂ hEq
    exact (truncNhdVertEquiv m K' f').symm.injective (Subtype.ext hEq)
  have hVertCard : ∀ u : Fin V.n,
      (truncNhdVertSupp m K' f' u).card = 1 ∨ (truncNhdVertSupp m K' f' u).card = 2 := by
    intro u
    have hu : truncNhdVertSupp m K' f' u ∈ truncNhdVertFinset m K' f' :=
      ((truncNhdVertEquiv m K' f').symm u).2
    dsimp only [truncNhdVertFinset] at hu
    rcases Finset.mem_union.mp hu with hSing | hPair
    · rcases Finset.mem_image.mp hSing with ⟨a, _, ha_eq⟩
      left
      rw [← ha_eq, Finset.card_singleton]
    · rcases Finset.mem_image.mp hPair with ⟨p, hp, hp_eq⟩
      right
      have hp_prod : p ∈ truncNhdX0 m K' f' ×ˢ (Finset.univ \ truncNhdX0 m K' f') :=
        (Finset.mem_filter.mp hp).1
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
      have hp2_not : p.2 ∉ truncNhdX0 m K' f' := (Finset.mem_sdiff.mp hp2).2
      have hne : p.1 ≠ p.2 := fun h => hp2_not (h ▸ hp1)
      rw [← hp_eq]
      exact Finset.card_pair hne
  constructor
  · intro e he_card he_simp
    rcases Finset.card_eq_two.mp he_card with ⟨u₁, u₂, hu_ne, he_eq⟩
    let vSupp := truncNhdVertSupp m K' f'
    let e₀ := e.biUnion vSupp
    have hu₁_mem : u₁ ∈ e := by rw [he_eq]; simp
    have hu₂_mem : u₂ ∈ e := by rw [he_eq]; simp
    have hsub₁ : vSupp u₁ ⊆ e₀ := Finset.subset_biUnion_of_mem vSupp hu₁_mem
    have hsub₂ : vSupp u₂ ⊆ e₀ := Finset.subset_biUnion_of_mem vSupp hu₂_mem
    have hc₁_ge : 1 ≤ (vSupp u₁).card := by
      dsimp only [vSupp]
      rcases hVertCard u₁ with h1 | h2 <;> omega
    have hc₂_ge : 1 ≤ (vSupp u₂).card := by
      dsimp only [vSupp]
      rcases hVertCard u₂ with h1 | h2 <;> omega
    have he₀_ge2 : 2 ≤ e₀.card := by
      by_contra hlt
      have hle1 : e₀.card ≤ 1 := by omega
      have heq₁ : vSupp u₁ = e₀ :=
        (Finset.subset_iff_eq_of_card_le (by omega)).mp hsub₁
      have heq₂ : vSupp u₂ = e₀ :=
        (Finset.subset_iff_eq_of_card_le (by omega)).mp hsub₂
      exact hu_ne (hInj (heq₁.trans heq₂.symm))
    have hSplit : e₀.card = 2 ∨ 3 ≤ e₀.card := by omega
    rcases hSplit with hEq2 | hGe3
    · exact trunc_nhd_subdiv_edge_links M m K' f' hValid e he_card he_simp hEq2
    · exact trunc_nhd_prism_diag_and_cut_edge_links M m K' f' hValid e he_card he_simp hGe3
  · intro v
    rcases hVertCard v with h1 | h2
    · exact trunc_nhd_singleton_vertex_links M m K' f' hValid v h1
    · obtain ⟨hConn, hExBdry, hChi1⟩ := trunc_nhd_midpoint_vertex_links M m K' f' hValid v h2
      exact ⟨hConn, fun _ => hChi1, fun hNot => absurd hExBdry hNot⟩


theorem trunc_nhd_staircase_submanifold_inclusion : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
      IsValidCombMan3 M K' →
      let V := truncNhdCombMan m K' f'
      let ι₂ := truncNhdInclusion m K' f'
      (∀ v : Fin V.n, Set.InjOn V.geomMap (V.closedStar v)) ∧
      IsSubmanifoldInclusion V K' ι₂ :=
by
  intro M m K' f' hValid
  dsimp only
  let V := truncNhdCombMan m K' f'
  let ι₂ := truncNhdInclusion m K' f'
  let X₀ : Finset (Fin K'.n) := truncNhdX0 m K' f'
  let Y₀ : Finset (Fin K'.n) := Finset.univ \ X₀
  let VFin : Finset (Finset (Fin K'.n)) := truncNhdVertFinset m K' f'
  let vSupp : Fin V.n → Finset (Fin K'.n) := truncNhdVertSupp m K' f'
  let mk : Finset (Fin K'.n) → Fin V.n := truncNhdMkVert m K' f'

  
  have hPair2 : ∀ {x₀ x₁ : Fin K'.n},
      ([x₀, x₁] : List (Fin K'.n)).Pairwise (· < ·) → x₀ < x₁ := by
    intro x₀ x₁ h; simp at h; exact h
  have hPair3 : ∀ {x₀ x₁ x₂ : Fin K'.n},
      ([x₀, x₁, x₂] : List (Fin K'.n)).Pairwise (· < ·) →
      x₀ < x₁ ∧ x₀ < x₂ ∧ x₁ < x₂ := by
    intro x₀ x₁ x₂ h; simp at h; exact ⟨h.1.1, h.1.2, h.2⟩
  have hPair4 : ∀ {x₀ x₁ x₂ x₃ : Fin K'.n},
      ([x₀, x₁, x₂, x₃] : List (Fin K'.n)).Pairwise (· < ·) →
      x₀ < x₁ ∧ x₀ < x₂ ∧ x₀ < x₃ ∧ x₁ < x₂ ∧ x₁ < x₃ ∧ x₂ < x₃ := by
    intro x₀ x₁ x₂ x₃ h; simp at h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩

  have hNodup4 : ∀ {v₀ v₁ v₂ v₃ : Fin V.n},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ([v₀, v₁, v₂, v₃] : List (Fin V.n)).Nodup := by
    intro v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23
    simp [h01, h02, h03, h12, h13, h23]

  have hNodup6 : ∀ {v₀ v₁ v₂ v₃ v₄ v₅ : Fin V.n},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₀ ≠ v₄ → v₀ ≠ v₅ →
      v₁ ≠ v₂ → v₁ ≠ v₃ → v₁ ≠ v₄ → v₁ ≠ v₅ →
      v₂ ≠ v₃ → v₂ ≠ v₄ → v₂ ≠ v₅ →
      v₃ ≠ v₄ → v₃ ≠ v₅ → v₄ ≠ v₅ →
      ([v₀, v₁, v₂, v₃, v₄, v₅] : List (Fin V.n)).Nodup := by
    intro v₀ v₁ v₂ v₃ v₄ v₅ h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    simp [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

  have hNotMemTet4 : ∀ {u x₀ x₁ x₂ x₃ : Fin V.n},
      u ≠ x₀ → u ≠ x₁ → u ≠ x₂ → u ≠ x₃ →
      u ∉ tetFinset (x₀, x₁, x₂, x₃) := by
    intro u x₀ x₁ x₂ x₃ h0 h1 h2 h3
    simp [tetFinset, h0, h1, h2, h3]

  have hMemList4 : ∀ {v v₀ v₁ v₂ v₃ : Fin V.n},
      v ∈ tetFinset (v₀, v₁, v₂, v₃) → v ∈ ([v₀, v₁, v₂, v₃] : List (Fin V.n)) := by
    intro v v₀ v₁ v₂ v₃ hv
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp

  have hMemList6P : ∀ {v v₀ v₁ v₂ v₃ v₄ v₅ : Fin V.n}
      {q : Fin V.n × Fin V.n × Fin V.n × Fin V.n},
      (q = (v₀, v₁, v₂, v₅) ∨ q = (v₀, v₁, v₄, v₅) ∨ q = (v₀, v₃, v₄, v₅)) →
      v ∈ tetFinset q → v ∈ ([v₀, v₁, v₂, v₃, v₄, v₅] : List (Fin V.n)) := by
    intro v v₀ v₁ v₂ v₃ v₄ v₅ q hq hv
    rcases hq with rfl | rfl | rfl <;>
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl <;> simp

  have hMemList6T : ∀ {v v₀ v₁ v₂ v₃ v₄ v₅ : Fin V.n}
      {q : Fin V.n × Fin V.n × Fin V.n × Fin V.n},
      (q = (v₀, v₂, v₃, v₅) ∨ q = (v₀, v₂, v₄, v₅) ∨ q = (v₀, v₁, v₄, v₅)) →
      v ∈ tetFinset q → v ∈ ([v₀, v₁, v₂, v₃, v₄, v₅] : List (Fin V.n)) := by
    intro v v₀ v₁ v₂ v₃ v₄ v₅ q hq hv
    rcases hq with rfl | rfl | rfl <;>
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl <;> simp

  have hSub34_123 : ∀ (x₀ x₁ x₂ x₃ : Fin V.n),
      ({x₁, x₂, x₃} : Finset (Fin V.n)) ⊆ tetFinset (x₀, x₁, x₂, x₃) := by
    intro x₀ x₁ x₂ x₃ u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> simp
  have hSub34_023 : ∀ (x₀ x₁ x₂ x₃ : Fin V.n),
      ({x₀, x₂, x₃} : Finset (Fin V.n)) ⊆ tetFinset (x₀, x₁, x₂, x₃) := by
    intro x₀ x₁ x₂ x₃ u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> simp
  have hSub34_013 : ∀ (x₀ x₁ x₂ x₃ : Fin V.n),
      ({x₀, x₁, x₃} : Finset (Fin V.n)) ⊆ tetFinset (x₀, x₁, x₂, x₃) := by
    intro x₀ x₁ x₂ x₃ u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> simp
  have hSub34_012 : ∀ (x₀ x₁ x₂ x₃ : Fin V.n),
      ({x₀, x₁, x₂} : Finset (Fin V.n)) ⊆ tetFinset (x₀, x₁, x₂, x₃) := by
    intro x₀ x₁ x₂ x₃ u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> simp

  have hMem3_0 : ∀ (a b c : Fin V.n), a ∈ ({a, b, c} : Finset (Fin V.n)) := by intros; simp
  have hMem3_1 : ∀ (a b c : Fin V.n), b ∈ ({a, b, c} : Finset (Fin V.n)) := by intros; simp
  have hMem3_2 : ∀ (a b c : Fin V.n), c ∈ ({a, b, c} : Finset (Fin V.n)) := by intros; simp

  have hFltLen1 : ∀ (q₀ : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (fb : Finset (Fin V.n)),
      fb ⊆ tetFinset q₀ →
      (([q₀] : List _).filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 := by
    intro q₀ fb h0; simp [h0]
  have hFltLen3_1 : ∀ (q₁ q₂ q₃ : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (fb : Finset (Fin V.n)),
      fb ⊆ tetFinset q₁ → ¬ (fb ⊆ tetFinset q₂) → ¬ (fb ⊆ tetFinset q₃) →
      (([q₁, q₂, q₃] : List _).filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 := by
    intro q₁ q₂ q₃ fb h1 h2 h3; simp [h1, h2, h3]
  have hFltLen3_2 : ∀ (q₁ q₂ q₃ : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (fb : Finset (Fin V.n)),
      ¬ (fb ⊆ tetFinset q₁) → fb ⊆ tetFinset q₂ → ¬ (fb ⊆ tetFinset q₃) →
      (([q₁, q₂, q₃] : List _).filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 := by
    intro q₁ q₂ q₃ fb h1 h2 h3; simp [h1, h2, h3]
  have hFltLen3_3 : ∀ (q₁ q₂ q₃ : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (fb : Finset (Fin V.n)),
      ¬ (fb ⊆ tetFinset q₁) → ¬ (fb ⊆ tetFinset q₂) → fb ⊆ tetFinset q₃ →
      (([q₁, q₂, q₃] : List _).filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 := by
    intro q₁ q₂ q₃ fb h1 h2 h3; simp [h1, h2, h3]

  have hListFin1 : ∀ (z : Fin K'.n → ℝ) (x₀ : Fin K'.n),
      (∑ y ∈ ([x₀] : List (Fin K'.n)).toFinset, z y) = z x₀ ∧
      (∑ y ∈ ([x₀] : List (Fin K'.n)).toFinset.filter (fun y => x₀ < y), z y) = 0 := by
    intro z x₀; simp [Finset.filter_singleton]

  have hListFin2 : ∀ (z : Fin K'.n → ℝ) {x₀ x₁ : Fin K'.n}, x₀ < x₁ →
      (∑ y ∈ ([x₀, x₁] : List (Fin K'.n)).toFinset, z y) = z x₀ + z x₁ ∧
      (∑ y ∈ ([x₀, x₁] : List (Fin K'.n)).toFinset.filter (fun y => x₁ < y), z y) = 0 ∧
      (∑ y ∈ ([x₀, x₁] : List (Fin K'.n)).toFinset.filter (fun y => x₀ < y), z y) = z x₁ := by
    intro z x₀ x₁ h01
    have hne : x₀ ≠ x₁ := ne_of_lt h01
    have hn10 : ¬ (x₁ < x₀) := not_lt_of_gt h01
    refine ⟨?_, ?_, ?_⟩
    · simp [hne]
    · simp [Finset.filter_insert, Finset.filter_singleton, hn10]
    · simp [Finset.filter_insert, Finset.filter_singleton, h01]

  have hListFin3 : ∀ (z : Fin K'.n → ℝ) {x₀ x₁ x₂ : Fin K'.n},
      x₀ < x₁ → x₁ < x₂ →
      (∑ y ∈ ([x₀, x₁, x₂] : List (Fin K'.n)).toFinset, z y) = z x₀ + z x₁ + z x₂ ∧
      (∑ y ∈ ([x₀, x₁, x₂] : List (Fin K'.n)).toFinset.filter (fun y => x₂ < y), z y) = 0 ∧
      (∑ y ∈ ([x₀, x₁, x₂] : List (Fin K'.n)).toFinset.filter (fun y => x₁ < y), z y) = z x₂ ∧
      (∑ y ∈ ([x₀, x₁, x₂] : List (Fin K'.n)).toFinset.filter (fun y => x₀ < y), z y) = z x₁ + z x₂ := by
    intro z x₀ x₁ x₂ h01 h12
    have h02 : x₀ < x₂ := lt_trans h01 h12
    have hne01 : x₀ ≠ x₁ := ne_of_lt h01
    have hne02 : x₀ ≠ x₂ := ne_of_lt h02
    have hne12 : x₁ ≠ x₂ := ne_of_lt h12
    have hn10 : ¬ (x₁ < x₀) := not_lt_of_gt h01
    have hn20 : ¬ (x₂ < x₀) := not_lt_of_gt h02
    have hn21 : ¬ (x₂ < x₁) := not_lt_of_gt h12
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hne01, hne02, hne12]; ring
    · simp [Finset.filter_insert, Finset.filter_singleton, hn20, hn21]
    · simp [Finset.filter_insert, Finset.filter_singleton, hn10, h12]
    · simp [Finset.filter_insert, Finset.filter_singleton, h01, h02, hne12]

  have hListFin4 : ∀ (z : Fin K'.n → ℝ) {x₀ x₁ x₂ x₃ : Fin K'.n},
      x₀ < x₁ → x₁ < x₂ → x₂ < x₃ →
      (∑ y ∈ ([x₀, x₁, x₂, x₃] : List (Fin K'.n)).toFinset.filter (fun y => x₃ < y), z y) = 0 ∧
      (∑ y ∈ ([x₀, x₁, x₂, x₃] : List (Fin K'.n)).toFinset.filter (fun y => x₂ < y), z y) = z x₃ ∧
      (∑ y ∈ ([x₀, x₁, x₂, x₃] : List (Fin K'.n)).toFinset.filter (fun y => x₁ < y), z y) = z x₂ + z x₃ ∧
      (∑ y ∈ ([x₀, x₁, x₂, x₃] : List (Fin K'.n)).toFinset.filter (fun y => x₀ < y), z y) = z x₁ + z x₂ + z x₃ := by
    intro z x₀ x₁ x₂ x₃ h01 h12 h23
    have h02 : x₀ < x₂ := lt_trans h01 h12
    have h03 : x₀ < x₃ := lt_trans h02 h23
    have h13 : x₁ < x₃ := lt_trans h12 h23
    have hne12 : x₁ ≠ x₂ := ne_of_lt h12
    have hne13 : x₁ ≠ x₃ := ne_of_lt h13
    have hne23 : x₂ ≠ x₃ := ne_of_lt h23
    have hn10 : ¬ (x₁ < x₀) := not_lt_of_gt h01
    have hn20 : ¬ (x₂ < x₀) := not_lt_of_gt h02
    have hn21 : ¬ (x₂ < x₁) := not_lt_of_gt h12
    have hn30 : ¬ (x₃ < x₀) := not_lt_of_gt h03
    have hn31 : ¬ (x₃ < x₁) := not_lt_of_gt h13
    have hn32 : ¬ (x₃ < x₂) := not_lt_of_gt h23
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Finset.filter_insert, Finset.filter_singleton, hn30, hn31, hn32]
    · simp [Finset.filter_insert, Finset.filter_singleton, hn20, hn21, h23]
    · simp [Finset.filter_insert, Finset.filter_singleton, hn10, h12, h13, hne23]
    · simp [Finset.filter_insert, Finset.filter_singleton, h01, h02, h03, hne12, hne13, hne23]
      ring

  
  have hvSupp_mem : ∀ u : Fin V.n, vSupp u ∈ VFin :=
    fun u => ((truncNhdVertEquiv m K' f').symm u).2
  have hvSupp_inj : Function.Injective vSupp :=
    fun _ _ h => (truncNhdVertEquiv m K' f').symm.injective (Subtype.ext h)
  have hvSupp_mk : ∀ {s : Finset (Fin K'.n)}, s ∈ VFin → vSupp (mk s) = s := by
    intro s hs
    have hs' : s ∈ truncNhdVertFinset m K' f' := hs
    change ((truncNhdVertEquiv m K' f').symm (truncNhdMkVert m K' f' s)).1 = s
    unfold truncNhdMkVert
    simp only [hs', ↓reduceDIte, Equiv.symm_apply_apply]
  have hmk_vSupp : ∀ u : Fin V.n, mk (vSupp u) = u :=
    fun u => hvSupp_inj (hvSupp_mk (hvSupp_mem u))
  have hmk_eq_iff : ∀ {s₁ s₂ : Finset (Fin K'.n)}, s₁ ∈ VFin → s₂ ∈ VFin →
      (mk s₁ = mk s₂ ↔ s₁ = s₂) :=
    fun h₁ h₂ => ⟨fun h => by rw [← hvSupp_mk h₁, ← hvSupp_mk h₂, h], fun h => by rw [h]⟩
  have hSing_mem : ∀ {a : Fin K'.n}, a ∈ X₀ → ({a} : Finset (Fin K'.n)) ∈ VFin :=
    fun ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hPair_mem : ∀ {t}, t ∈ K'.tets → ∀ {a b : Fin K'.n},
      a ∈ tetFinset t → a ∈ X₀ → b ∈ tetFinset t → b ∉ X₀ →
      ({a, b} : Finset (Fin K'.n)) ∈ VFin := by
    intro t ht a b ha_t ha hb_t hb
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩,
      decide_eq_true ⟨t, ht, ha_t, hb_t⟩⟩
  have hvSupp_cases : ∀ u : Fin V.n,
      (∃ a ∈ X₀, vSupp u = {a}) ∨
      (∃ a ∈ X₀, ∃ b ∉ X₀, a ≠ b ∧ vSupp u = {a, b}) := by
    intro u
    have hmem := hvSupp_mem u
    dsimp only [VFin, truncNhdVertFinset] at hmem
    rcases Finset.mem_union.mp hmem with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨a, ha, heq⟩
      exact Or.inl ⟨a, ha, heq.symm⟩
    · rcases Finset.mem_image.mp hR with ⟨⟨a, b⟩, hp, heq⟩
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have ha : a ∈ X₀ := hp.1.1
      have hb : b ∉ X₀ := (Finset.mem_sdiff.mp hp.1.2).2
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      exact Or.inr ⟨a, ha, b, hb, hab, heq.symm⟩

  have hmk_sing_ne_sing : ∀ {a a' : Fin K'.n}, a ∈ X₀ → a' ∈ X₀ → a ≠ a' →
      mk {a} ≠ mk {a'} := by
    intro a a' ha ha' hne h
    exact hne (Finset.singleton_injective ((hmk_eq_iff (hSing_mem ha) (hSing_mem ha')).mp h))
  have hmk_sing_ne_pair : ∀ {t}, t ∈ K'.tets → ∀ {a a' b' : Fin K'.n},
      a ∈ X₀ → a' ∈ tetFinset t → a' ∈ X₀ → b' ∈ tetFinset t → b' ∉ X₀ →
      mk {a} ≠ mk {a', b'} := by
    intro t ht a a' b' ha ha'_t ha' hb'_t hb' h
    have hs : ({a} : Finset (Fin K'.n)) = {a', b'} :=
      (hmk_eq_iff (hSing_mem ha) (hPair_mem ht ha'_t ha' hb'_t hb')).mp h
    have hb'_mem : b' ∈ ({a} : Finset (Fin K'.n)) := by
      rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b')
    rw [Finset.mem_singleton] at hb'_mem
    exact hb' (hb'_mem ▸ ha)
  have hmk_pair_ne_pair : ∀ {t}, t ∈ K'.tets → ∀ {a b a' b' : Fin K'.n},
      a ∈ tetFinset t → a ∈ X₀ → b ∈ tetFinset t → b ∉ X₀ →
      a' ∈ tetFinset t → a' ∈ X₀ → b' ∈ tetFinset t → b' ∉ X₀ →
      (a ≠ a' ∨ b ≠ b') → mk {a, b} ≠ mk {a', b'} := by
    intro t ht a b a' b' ha_t ha hb_t hb ha'_t ha' hb'_t hb' hne h
    have hs : ({a, b} : Finset (Fin K'.n)) = {a', b'} :=
      (hmk_eq_iff (hPair_mem ht ha_t ha hb_t hb) (hPair_mem ht ha'_t ha' hb'_t hb')).mp h
    have ha_m : a ∈ ({a', b'} : Finset (Fin K'.n)) := hs ▸ Finset.mem_insert_self a {b}
    have hb_m : b ∈ ({a', b'} : Finset (Fin K'.n)) :=
      hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_m hb_m
    have ha_eq : a = a' := ha_m.resolve_right (fun h1 => hb' (h1 ▸ ha))
    have hb_eq : b = b' := hb_m.resolve_left (fun h1 => hb (h1 ▸ ha'))
    rcases hne with h1 | h2
    · exact h1 ha_eq
    · exact h2 hb_eq

  have htet_orient : ∀ {n : ℕ} (pos : Fin n → R3) (q : Fin n × Fin n × Fin n × Fin n),
      tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
    intro n pos q
    unfold truncNhdOrientTet
    split_ifs
    · rfl
    · ext v; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto

  
  have hvSupp_card_ne_zero : ∀ u : Fin V.n, ((vSupp u).card : ℝ) ≠ 0 := by
    intro u
    rcases hvSupp_cases u with ⟨a, _, hu⟩ | ⟨a, _, b, _, hab, hu⟩
    · rw [hu, Finset.card_singleton]; norm_num
    · rw [hu, Finset.card_pair hab]; norm_num
  have hvSupp_half : ∀ u : Fin V.n,
      (1 / 2 : ℝ) ≤ ((X₀ ∩ vSupp u).card : ℝ) * ((vSupp u).card : ℝ)⁻¹ := by
    intro u
    rcases hvSupp_cases u with ⟨a, ha, hu⟩ | ⟨a, ha, b, hb, hab, hu⟩
    · have hinter : X₀ ∩ vSupp u = {a} := by
        rw [hu]; ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
      rw [hinter, hu, Finset.card_singleton]; norm_num
    · have hinter : X₀ ∩ vSupp u = {a} := by
        rw [hu]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxX, rfl | rfl⟩
          · rfl
          · exact absurd hxX hb
        · rintro rfl; exact ⟨ha, Or.inl rfl⟩
      rw [hinter, hu, Finset.card_singleton, Finset.card_pair hab]; norm_num

  have hGeom : ∀ w : Fin V.n → ℝ, K'.geomMap (ι₂ w) = V.geomMap w := by
    intro w
    change (∑ i : Fin K'.n,
        (∑ u : Fin V.n, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) • K'.pos i) =
      ∑ u : Fin V.n, (w u) • (((vSupp u).card : ℝ)⁻¹ • ∑ i ∈ vSupp u, K'.pos i)
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hterm : ∀ i : Fin K'.n,
        (w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) • K'.pos i =
        (w u) • (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ • K'.pos i else 0) := by
      intro i; split_ifs <;> simp [mul_smul]
    have hflt : Finset.univ.filter (fun i : Fin K'.n => i ∈ vSupp u) = vSupp u := by
      ext i; simp
    simp_rw [hterm]
    rw [← Finset.smul_sum, ← Finset.sum_filter, hflt, ← Finset.smul_sum]

  have hSimpHalf : ∀ (S : Finset (Fin V.n)) (w : Fin V.n → ℝ),
      w ∈ simplexCarrier V.n S →
      ι₂ w ∈ simplexCarrier K'.n (S.biUnion vSupp) ∧
      (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, ι₂ w a := by
    rintro S w ⟨hw_nn, hw_sum, hw_supp⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      change 0 ≤ ∑ u : Fin V.n, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)
      refine Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) ?_
      split_ifs
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · exact le_rfl
    · change (∑ i : Fin K'.n, ∑ u : Fin V.n,
        w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = 1
      rw [Finset.sum_comm]
      have hu_eq : ∀ u : Fin V.n,
          (∑ i : Fin K'.n, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = w u := by
        intro u
        have hflt : Finset.univ.filter (fun i : Fin K'.n => i ∈ vSupp u) = vSupp u := by
          ext i; simp
        rw [← Finset.mul_sum, ← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ (hvSupp_card_ne_zero u), mul_one]
      simp_rw [hu_eq]
      exact hw_sum
    · intro i hi
      change (∑ u : Fin V.n, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = 0
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ S
      · have hi_not : i ∉ vSupp u := fun h => hi (Finset.mem_biUnion.mpr ⟨u, hu, h⟩)
        simp only [hi_not, ↓reduceIte, mul_zero]
      · rw [hw_supp u hu, zero_mul]
    · change (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, ∑ u : Fin V.n,
        w u * (if a ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)
      rw [Finset.sum_comm]
      have h_inner : ∀ u : Fin V.n,
          w u * (1 / 2 : ℝ) ≤
          ∑ a ∈ X₀, w u * (if a ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) := by
        intro u
        rw [← Finset.mul_sum, ← Finset.sum_filter]
        have hflt : X₀.filter (fun a => a ∈ vSupp u) = X₀ ∩ vSupp u := by
          ext a; simp
        rw [hflt, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hvSupp_half u) (hw_nn u)
      calc (1 / 2 : ℝ) = (∑ u : Fin V.n, w u) * (1 / 2 : ℝ) := by rw [hw_sum, one_mul]
        _ = ∑ u : Fin V.n, w u * (1 / 2 : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ u : Fin V.n, ∑ a ∈ X₀,
            w u * (if a ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) :=
          Finset.sum_le_sum fun u _ => h_inner u

  have hSimpMono : ∀ {n : ℕ} {S₁ S₂ : Finset (Fin n)}, S₁ ⊆ S₂ →
      simplexCarrier n S₁ ⊆ simplexCarrier n S₂ :=
    fun hSub _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => h3 i (fun h => hi (hSub h))⟩

  let mkLA (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Fin K'.n) :=
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let mkLB (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Fin K'.n) :=
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
  have hMemLA : ∀ t v, v ∈ mkLA t ↔ v ∈ tetFinset t ∧ v ∈ X₀ := by
    intro t v; simp [mkLA]
  have hMemLB : ∀ t v, v ∈ mkLB t ↔ v ∈ tetFinset t ∧ v ∉ X₀ := by
    intro t v; simp [mkLB]

  have hSing_sub : ∀ {t} {a : Fin K'.n}, a ∈ mkLA t →
      vSupp (mk {a}) ⊆ tetFinset t := by
    intro t a ha
    have ha' := (hMemLA t a).mp ha
    rw [hvSupp_mk (hSing_mem ha'.2), Finset.singleton_subset_iff]
    exact ha'.1
  have hPair_sub : ∀ {t}, t ∈ K'.tets → ∀ {a b : Fin K'.n},
      a ∈ mkLA t → b ∈ mkLB t → vSupp (mk {a, b}) ⊆ tetFinset t := by
    intro t ht a b ha hb
    have ha' := (hMemLA t a).mp ha
    have hb' := (hMemLB t b).mp hb
    rw [hvSupp_mk (hPair_mem ht ha'.1 ha'.2 hb'.1 hb'.2)]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha'.1
    · rw [Finset.mem_singleton.mp hx']; exact hb'.1

  have hEmitSupp : ∀ t_K ∈ K'.tets, ∀ t_V ∈ truncNhdTetEmit m K' f' t_K,
      (tetFinset t_V).biUnion vSupp ⊆ tetFinset t_K := by
    intro t_K ht_K t_V ht_emit
    unfold truncNhdTetEmit at ht_emit
    dsimp only at ht_emit
    rcases List.mem_map.mp ht_emit with ⟨q, hq_raw, rfl⟩
    rw [htet_orient, Finset.biUnion_subset]
    split at hq_raw
    · next a₀ a₁ a₂ a₃ hLA _ =>
      have ha₀ : a₀ ∈ mkLA t_K := by change a₀ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have ha₁ : a₁ ∈ mkLA t_K := by change a₁ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have ha₂ : a₂ ∈ mkLA t_K := by change a₂ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have ha₃ : a₃ ∈ mkLA t_K := by change a₃ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      rcases List.mem_singleton.mp hq_raw with rfl
      intro u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hSing_sub ha₀
      · exact hSing_sub ha₁
      · exact hSing_sub ha₂
      · exact hSing_sub ha₃
    · next a₀ b₀ b₁ b₂ hLA hLB =>
      have ha₀ : a₀ ∈ mkLA t_K := by change a₀ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have hb₀ : b₀ ∈ mkLB t_K := by change b₀ ∈ (List.finRange K'.n).filter _; rw [hLB]; simp
      have hb₁ : b₁ ∈ mkLB t_K := by change b₁ ∈ (List.finRange K'.n).filter _; rw [hLB]; simp
      have hb₂ : b₂ ∈ mkLB t_K := by change b₂ ∈ (List.finRange K'.n).filter _; rw [hLB]; simp
      rcases List.mem_singleton.mp hq_raw with rfl
      intro u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hSing_sub ha₀
      · exact hPair_sub ht_K ha₀ hb₀
      · exact hPair_sub ht_K ha₀ hb₁
      · exact hPair_sub ht_K ha₀ hb₂
    · next a₀ a₁ a₂ b₀ hLA hLB =>
      have ha₀ : a₀ ∈ mkLA t_K := by change a₀ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have ha₁ : a₁ ∈ mkLA t_K := by change a₁ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have ha₂ : a₂ ∈ mkLA t_K := by change a₂ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have hb₀ : b₀ ∈ mkLB t_K := by change b₀ ∈ (List.finRange K'.n).filter _; rw [hLB]; simp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq_raw
      intro u hu
      rcases hq_raw with rfl | rfl | rfl <;>
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu <;>
        rcases hu with rfl | rfl | rfl | rfl
      · exact hSing_sub ha₀
      · exact hSing_sub ha₁
      · exact hSing_sub ha₂
      · exact hPair_sub ht_K ha₂ hb₀
      · exact hSing_sub ha₀
      · exact hSing_sub ha₁
      · exact hPair_sub ht_K ha₁ hb₀
      · exact hPair_sub ht_K ha₂ hb₀
      · exact hSing_sub ha₀
      · exact hPair_sub ht_K ha₀ hb₀
      · exact hPair_sub ht_K ha₁ hb₀
      · exact hPair_sub ht_K ha₂ hb₀
    · next a₀ a₁ b₀ b₁ hLA hLB =>
      have ha₀ : a₀ ∈ mkLA t_K := by change a₀ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have ha₁ : a₁ ∈ mkLA t_K := by change a₁ ∈ (List.finRange K'.n).filter _; rw [hLA]; simp
      have hb₀ : b₀ ∈ mkLB t_K := by change b₀ ∈ (List.finRange K'.n).filter _; rw [hLB]; simp
      have hb₁ : b₁ ∈ mkLB t_K := by change b₁ ∈ (List.finRange K'.n).filter _; rw [hLB]; simp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq_raw
      intro u hu
      rcases hq_raw with rfl | rfl | rfl <;>
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu <;>
        rcases hu with rfl | rfl | rfl | rfl
      · exact hSing_sub ha₀
      · exact hPair_sub ht_K ha₀ hb₀
      · exact hPair_sub ht_K ha₀ hb₁
      · exact hPair_sub ht_K ha₁ hb₁
      · exact hSing_sub ha₀
      · exact hPair_sub ht_K ha₀ hb₀
      · exact hPair_sub ht_K ha₁ hb₀
      · exact hPair_sub ht_K ha₁ hb₁
      · exact hSing_sub ha₀
      · exact hSing_sub ha₁
      · exact hPair_sub ht_K ha₁ hb₀
      · exact hPair_sub ht_K ha₁ hb₁
    · simp at hq_raw

  have hTetMap : ∀ t_V ∈ V.tets, ∃ t_K ∈ K'.tets,
      ι₂ '' (simplexCarrier V.n (tetFinset t_V)) ⊆ simplexCarrier K'.n (tetFinset t_K) := by
    intro t_V ht_V
    rcases List.mem_flatMap.mp ht_V with ⟨t_K, ht_K, ht_emit⟩
    refine ⟨t_K, ht_K, ?_⟩
    rintro z ⟨w, hw, rfl⟩
    exact hSimpMono (hEmitSupp t_K ht_K t_V ht_emit) (hSimpHalf (tetFinset t_V) w hw).1

  have hStarMap : ∀ v : Fin V.n, ∃ a₀ : Fin K'.n,
      Set.MapsTo ι₂ (V.closedStar v) (K'.closedStar a₀) := by
    intro v
    have hv_ne : (vSupp v).Nonempty := by
      rcases hvSupp_cases v with ⟨a, _, hv⟩ | ⟨a, _, b, _, _, hv⟩
      · rw [hv]; exact ⟨a, Finset.mem_singleton_self a⟩
      · rw [hv]; exact ⟨a, Finset.mem_insert_self a {b}⟩
    obtain ⟨a₀, ha₀⟩ := hv_ne
    refine ⟨a₀, ?_⟩
    rintro w ⟨t_V, ht_V, hv_tV, hw⟩
    rcases List.mem_flatMap.mp ht_V with ⟨t_K, ht_K, ht_emit⟩
    have hSub := hEmitSupp t_K ht_K t_V ht_emit
    exact ⟨t_K, ht_K, hSub (Finset.mem_biUnion.mpr ⟨v, hv_tV, ha₀⟩),
      hSimpMono hSub (hSimpHalf (tetFinset t_V) w hw).1⟩

  
  let sX_ge (z : Fin K'.n → ℝ) (a : Fin K'.n) : ℝ :=
    ∑ a' ∈ X₀.filter (fun a' => a ≤ a'), z a'
  let sX_gt (z : Fin K'.n → ℝ) (a : Fin K'.n) : ℝ :=
    ∑ a' ∈ X₀.filter (fun a' => a < a'), z a'
  let sY_ge (z : Fin K'.n → ℝ) (b : Fin K'.n) : ℝ :=
    ∑ b' ∈ Y₀.filter (fun b' => b ≤ b'), z b'
  let sY_gt (z : Fin K'.n → ℝ) (b : Fin K'.n) : ℝ :=
    ∑ b' ∈ Y₀.filter (fun b' => b < b'), z b'
  let sY_all (z : Fin K'.n → ℝ) : ℝ :=
    ∑ b' ∈ Y₀, z b'
  let Ψ_V (z : Fin K'.n → ℝ) (u : Fin V.n) : ℝ :=
    let s := vSupp u
    if s.card = 1 then
      ∑ a ∈ s, max 0 (sX_ge z a - max (sX_gt z a) (sY_all z))
    else
      2 * ∑ a ∈ s ∩ X₀, ∑ b ∈ s \ X₀,
        max 0 (min (sX_ge z a) (sY_ge z b) - max (sX_gt z a) (sY_gt z b))

  have hsX_ge_eq : ∀ (z : Fin K'.n → ℝ) {a : Fin K'.n}, a ∈ X₀ →
      sX_ge z a = z a + sX_gt z a := by
    intro z a ha
    have hflt : X₀.filter (fun a' => a ≤ a') = insert a (X₀.filter (fun a' => a < a')) := by
      ext a'; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).imp Eq.symm (fun hlt => ⟨h1, hlt⟩),
        by rintro (rfl | ⟨h1, h2⟩); exact ⟨ha, le_rfl⟩; exact ⟨h1, le_of_lt h2⟩⟩
    have hnot : a ∉ X₀.filter (fun a' => a < a') := by simp
    dsimp only [sX_ge, sX_gt]
    rw [hflt, Finset.sum_insert hnot]

  have hsY_ge_eq : ∀ (z : Fin K'.n → ℝ) {b : Fin K'.n}, b ∉ X₀ →
      sY_ge z b = z b + sY_gt z b := by
    intro z b hb
    have hbY : b ∈ Y₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
    have hflt : Y₀.filter (fun b' => b ≤ b') = insert b (Y₀.filter (fun b' => b < b')) := by
      ext b'; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).imp Eq.symm (fun hlt => ⟨h1, hlt⟩),
        by rintro (rfl | ⟨h1, h2⟩); exact ⟨hbY, le_rfl⟩; exact ⟨h1, le_of_lt h2⟩⟩
    have hnot : b ∉ Y₀.filter (fun b' => b < b') := by simp
    dsimp only [sY_ge, sY_gt]
    rw [hflt, Finset.sum_insert hnot]

  have hPsi_sing : ∀ (z : Fin K'.n → ℝ) {u : Fin V.n} {a : Fin K'.n},
      vSupp u = {a} → Ψ_V z u = max 0 (sX_ge z a - max (sX_gt z a) (sY_all z)) := by
    intro z u a hu
    dsimp only [Ψ_V]
    simp only [hu, Finset.card_singleton, ↓reduceIte, Finset.sum_singleton]

  have hPsi_pair : ∀ (z : Fin K'.n → ℝ) {u : Fin V.n} {a b : Fin K'.n},
      a ∈ X₀ → b ∉ X₀ → vSupp u = {a, b} →
      Ψ_V z u = 2 * max 0 (min (sX_ge z a) (sY_ge z b) - max (sX_gt z a) (sY_gt z b)) := by
    intro z u a b ha hb hu
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hcard : ({a, b} : Finset (Fin K'.n)).card ≠ 1 := by rw [Finset.card_pair hab]; decide
    have hinter : ({a, b} : Finset (Fin K'.n)) ∩ X₀ = {a} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, hxX⟩; rfl; exact absurd hxX hb,
        by rintro rfl; exact ⟨Or.inl rfl, ha⟩⟩
    have hsdiff : ({a, b} : Finset (Fin K'.n)) \ X₀ = {b} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, hxX⟩; exact absurd ha hxX; rfl,
        by rintro rfl; exact ⟨Or.inr rfl, hb⟩⟩
    dsimp only [Ψ_V]
    simp only [hu, hcard, ↓reduceIte, hinter, hsdiff, Finset.sum_singleton]

  have hPsi_zero_out : ∀ (z : Fin K'.n → ℝ) (S : Finset (Fin K'.n)),
      (∀ i : Fin K'.n, i ∉ S → z i = 0) →
      ∀ u : Fin V.n, ¬ (vSupp u ⊆ S) → Ψ_V z u = 0 := by
    intro z S hz_out u hnsub
    rcases hvSupp_cases u with ⟨a, ha, hu⟩ | ⟨a, ha, b, hb, _, hu⟩
    · have ha_not : a ∉ S := fun haS => hnsub (hu ▸ Finset.singleton_subset_iff.mpr haS)
      rw [hPsi_sing z hu, hsX_ge_eq z ha, hz_out a ha_not, zero_add]
      exact max_eq_left (by linarith [le_max_left (sX_gt z a) (sY_all z)])
    · rw [hPsi_pair z ha hb hu]
      by_cases haS : a ∈ S
      · have hb_not : b ∉ S := fun hbS => hnsub (by
          rw [hu]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haS
          · rw [Finset.mem_singleton.mp hx']; exact hbS)
        rw [hsY_ge_eq z hb, hz_out b hb_not, zero_add]
        have hle : min (sX_ge z a) (sY_gt z b) - max (sX_gt z a) (sY_gt z b) ≤ 0 := by
          linarith [min_le_right (sX_ge z a) (sY_gt z b), le_max_right (sX_gt z a) (sY_gt z b)]
        rw [max_eq_left hle, mul_zero]
      · rw [hsX_ge_eq z ha, hz_out a haS, zero_add]
        have hle : min (sX_gt z a) (sY_ge z b) - max (sX_gt z a) (sY_gt z b) ≤ 0 := by
          linarith [min_le_left (sX_gt z a) (sY_ge z b), le_max_left (sX_gt z a) (sY_gt z b)]
        rw [max_eq_left hle, mul_zero]

  have hsX_gt_loc : ∀ {t} (z : Fin K'.n → ℝ),
      (∀ i : Fin K'.n, i ∉ tetFinset t → z i = 0) →
      ∀ a : Fin K'.n, sX_gt z a = ∑ a' ∈ (mkLA t).toFinset.filter (fun a' => a < a'), z a' := by
    intro t z hz_out a
    dsimp only [sX_gt]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro a' ha'
      simp only [Finset.mem_filter, List.mem_toFinset, hMemLA] at ha' ⊢
      exact ⟨ha'.1.2, ha'.2⟩
    · intro a' ha' hna'
      simp only [Finset.mem_filter, List.mem_toFinset, hMemLA] at ha' hna'
      exact hz_out a' (fun ht_a' => hna' ⟨⟨ht_a', ha'.1⟩, ha'.2⟩)

  have hsY_gt_loc : ∀ {t} (z : Fin K'.n → ℝ),
      (∀ i : Fin K'.n, i ∉ tetFinset t → z i = 0) →
      ∀ b : Fin K'.n, sY_gt z b = ∑ b' ∈ (mkLB t).toFinset.filter (fun b' => b < b'), z b' := by
    intro t z hz_out b
    dsimp only [sY_gt]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro b' hb'
      simp only [Finset.mem_filter, List.mem_toFinset, hMemLB, Y₀, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hb' ⊢
      exact ⟨hb'.1.2, hb'.2⟩
    · intro b' hb' hnb'
      simp only [Finset.mem_filter, List.mem_toFinset, hMemLB, Y₀, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hb' hnb'
      exact hz_out b' (fun ht_b' => hnb' ⟨⟨ht_b', hb'.1⟩, hb'.2⟩)

  have hsY_all_loc : ∀ {t} (z : Fin K'.n → ℝ),
      (∀ i : Fin K'.n, i ∉ tetFinset t → z i = 0) →
      sY_all z = ∑ b' ∈ (mkLB t).toFinset, z b' := by
    intro t z hz_out
    dsimp only [sY_all]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro b' hb'
      simp only [List.mem_toFinset, hMemLB, Y₀, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hb' ⊢
      exact hb'.2
    · intro b' hb' hnb'
      simp only [List.mem_toFinset, hMemLB, Y₀, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hb' hnb'
      exact hz_out b' (fun ht_b' => hnb' ⟨ht_b', hb'⟩)

  have hSingVal : ∀ (X Y Z c : ℝ), 0 ≤ c →
      ((Z ≤ Y ∧ X - Y = c) ∨ (Y ≤ Z ∧ X - Z = c) ∨ (c = 0 ∧ (X ≤ Y ∨ X ≤ Z))) →
      max 0 (X - max Y Z) = c := by
    intro X Y Z c hc h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h1 | h1⟩
    · rw [max_eq_left h1, h2, max_eq_right hc]
    · rw [max_eq_right h1, h2, max_eq_right hc]
    · exact max_eq_left (by linarith [le_max_left Y Z])
    · exact max_eq_left (by linarith [le_max_right Y Z])

  have hMidVal : ∀ (X₁ X₂ Y₁ Y₂ d : ℝ), 0 ≤ d →
      ((X₁ ≤ X₂ ∧ Y₁ ≤ Y₂ ∧ 2 * (X₁ - Y₂) = d) ∨
       (X₁ ≤ X₂ ∧ Y₂ ≤ Y₁ ∧ 2 * (X₁ - Y₁) = d) ∨
       (X₂ ≤ X₁ ∧ Y₁ ≤ Y₂ ∧ 2 * (X₂ - Y₂) = d) ∨
       (X₂ ≤ X₁ ∧ Y₂ ≤ Y₁ ∧ 2 * (X₂ - Y₁) = d) ∨
       (d = 0 ∧ (X₁ ≤ Y₁ ∨ X₁ ≤ Y₂ ∨ X₂ ≤ Y₁ ∨ X₂ ≤ Y₂))) →
      2 * max 0 (min X₁ X₂ - max Y₁ Y₂) = d := by
    intro X₁ X₂ Y₁ Y₂ d hd h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨rfl, h1 | h1 | h1 | h1⟩
    · rw [min_eq_left h1, max_eq_right h2, max_eq_right (by linarith), h3]
    · rw [min_eq_left h1, max_eq_left h2, max_eq_right (by linarith), h3]
    · rw [min_eq_right h1, max_eq_right h2, max_eq_right (by linarith), h3]
    · rw [min_eq_right h1, max_eq_left h2, max_eq_right (by linarith), h3]
    · rw [max_eq_left (by linarith [min_le_left X₁ X₂, le_max_left Y₁ Y₂]), mul_zero]
    · rw [max_eq_left (by linarith [min_le_left X₁ X₂, le_max_right Y₁ Y₂]), mul_zero]
    · rw [max_eq_left (by linarith [min_le_right X₁ X₂, le_max_left Y₁ Y₂]), mul_zero]
    · rw [max_eq_left (by linarith [min_le_right X₁ X₂, le_max_right Y₁ Y₂]), mul_zero]

  have hTermSing : ∀ {a : Fin K'.n}, a ∈ X₀ → ∀ (c : ℝ) (i : Fin K'.n),
      c * (if i ∈ vSupp (mk {a}) then ((vSupp (mk {a})).card : ℝ)⁻¹ else 0) =
      if i = a then c else 0 := by
    intro a ha c i
    rw [hvSupp_mk (hSing_mem ha), Finset.card_singleton]
    simp only [Finset.mem_singleton]
    split_ifs <;> norm_num

  have hTermPair : ∀ {t}, t ∈ K'.tets → ∀ {a b : Fin K'.n},
      a ∈ tetFinset t → a ∈ X₀ → b ∈ tetFinset t → b ∉ X₀ → ∀ (d : ℝ) (i : Fin K'.n),
      d * (if i ∈ vSupp (mk {a, b}) then ((vSupp (mk {a, b})).card : ℝ)⁻¹ else 0) =
      (if i = a then d / 2 else 0) + (if i = b then d / 2 else 0) := by
    intro t ht a b ha_t ha hb_t hb d i
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    rw [hvSupp_mk (hPair_mem ht ha_t ha hb_t hb), Finset.card_pair hab]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hia : i = a
    · subst hia; simp [hab]; ring
    · by_cases hib : i = b
      · subst hib; simp [hab.symm]; ring
      · simp [hia, hib]

  have hIotaOnList : ∀ (verts_loc : List (Fin V.n)), verts_loc.Nodup →
      ∀ (w : Fin V.n → ℝ), (∀ u : Fin V.n, u ∉ verts_loc → w u = 0) →
      ∀ i : Fin K'.n,
        ι₂ w i = (verts_loc.map (fun u =>
          w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0))).sum := by
    intro verts_loc hNodup w hw_out i
    change (∑ u : Fin V.n, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = _
    rw [← Finset.sum_subset (Finset.subset_univ verts_loc.toFinset)]
    · exact List.sum_toFinset _ hNodup
    · intro u _ hu
      rw [List.mem_toFinset] at hu
      rw [hw_out u hu, zero_mul]

  have hPairLA : ∀ t, (mkLA t).Pairwise (· < ·) :=
    fun _ => (List.sortedLT_finRange K'.n).pairwise.filter _
  have hPairLB : ∀ t, (mkLB t).Pairwise (· < ·) :=
    fun _ => (List.sortedLT_finRange K'.n).pairwise.filter _

  have hLocalVerts : ∀ {t} (_ht : t ∈ K'.tets) (u : Fin V.n),
      vSupp u ⊆ tetFinset t →
      (∃ a ∈ mkLA t, u = mk {a}) ∨ (∃ a ∈ mkLA t, ∃ b ∈ mkLB t, u = mk {a, b}) := by
    intro t _ u hsub
    rcases hvSupp_cases u with ⟨a, ha, hu⟩ | ⟨a, ha, b, hb, _, hu⟩
    · have ha_t : a ∈ tetFinset t := hsub (hu ▸ Finset.mem_singleton_self a)
      exact Or.inl ⟨a, (hMemLA t a).mpr ⟨ha_t, ha⟩, by rw [← hmk_vSupp u, hu]⟩
    · have ha_t : a ∈ tetFinset t := hsub (hu ▸ Finset.mem_insert_self a {b})
      have hb_t : b ∈ tetFinset t :=
        hsub (hu ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      exact Or.inr ⟨a, (hMemLA t a).mpr ⟨ha_t, ha⟩, b, (hMemLB t b).mpr ⟨hb_t, hb⟩,
        by rw [← hmk_vSupp u, hu]⟩

  have hLeftInv : ∀ w ∈ V.carrier, Ψ_V (ι₂ w) = w := by
    rintro w ⟨t_V, ht_V, hw_tV⟩
    rcases List.mem_flatMap.mp ht_V with ⟨t_K, ht_K, ht_emit⟩
    have hz_supp : ∀ i : Fin K'.n, i ∉ tetFinset t_K → ι₂ w i = 0 :=
      (hSimpMono (hEmitSupp t_K ht_K t_V ht_emit) (hSimpHalf (tetFinset t_V) w hw_tV).1).2.2
    funext u
    by_cases hsub : vSupp u ⊆ tetFinset t_K
    · have hLA_pair := hPairLA t_K
      have hLB_pair := hPairLB t_K
      unfold truncNhdTetEmit at ht_emit
      dsimp only at ht_emit
      rcases List.mem_map.mp ht_emit with ⟨q, hq_raw, rfl⟩
      have hw_nn : ∀ v : Fin V.n, 0 ≤ w v := hw_tV.1
      have hw_out_q : ∀ v : Fin V.n, v ∉ tetFinset q → w v = 0 := by
        intro v hv
        have hq_eq : tetFinset (truncNhdOrientTet (truncNhdPos m K' f') q) = tetFinset q :=
          htet_orient _ q
        exact hw_tV.2.2 v (fun hv' => hv (hq_eq ▸ hv'))
      split at hq_raw
      · 
        next a₀ a₁ a₂ a₃ hLA_eq hLB_eq =>
        have hLA_eq' : mkLA t_K = [a₀, a₁, a₂, a₃] := hLA_eq
        have hLB_eq' : mkLB t_K = [] := hLB_eq
        rw [hLA_eq'] at hLA_pair
        obtain ⟨ha01, ha02, ha03, ha12, ha13, ha23⟩ := hPair4 hLA_pair
        have h0_in : a₀ ∈ tetFinset t_K ∧ a₀ ∈ X₀ := (hMemLA t_K a₀).mp (by rw [hLA_eq']; simp)
        have h1_in : a₁ ∈ tetFinset t_K ∧ a₁ ∈ X₀ := (hMemLA t_K a₁).mp (by rw [hLA_eq']; simp)
        have h2_in : a₂ ∈ tetFinset t_K ∧ a₂ ∈ X₀ := (hMemLA t_K a₂).mp (by rw [hLA_eq']; simp)
        have h3_in : a₃ ∈ tetFinset t_K ∧ a₃ ∈ X₀ := (hMemLA t_K a₃).mp (by rw [hLA_eq']; simp)
        let u₀ : Fin V.n := mk {a₀}; let u₁ : Fin V.n := mk {a₁}
        let u₂ : Fin V.n := mk {a₂}; let u₃ : Fin V.n := mk {a₃}
        rcases List.mem_singleton.mp hq_raw with rfl
        have hNodup : ([u₀, u₁, u₂, u₃] : List (Fin V.n)).Nodup :=
          hNodup4 (hmk_sing_ne_sing h0_in.2 h1_in.2 (ne_of_lt ha01))
            (hmk_sing_ne_sing h0_in.2 h2_in.2 (ne_of_lt ha02))
            (hmk_sing_ne_sing h0_in.2 h3_in.2 (ne_of_lt ha03))
            (hmk_sing_ne_sing h1_in.2 h2_in.2 (ne_of_lt ha12))
            (hmk_sing_ne_sing h1_in.2 h3_in.2 (ne_of_lt ha13))
            (hmk_sing_ne_sing h2_in.2 h3_in.2 (ne_of_lt ha23))
        have hw_loc : ∀ v : Fin V.n, v ∉ ([u₀, u₁, u₂, u₃] : List (Fin V.n)) → w v = 0 :=
          fun v hv => hw_out_q v fun hvq => hv (hMemList4 hvq)
        have hz_eval : ∀ i : Fin K'.n, ι₂ w i =
            (if i = a₀ then w u₀ else 0) + (if i = a₁ then w u₁ else 0) +
            (if i = a₂ then w u₂ else 0) + (if i = a₃ then w u₃ else 0) := by
          intro i
          rw [hIotaOnList [u₀, u₁, u₂, u₃] hNodup w hw_loc i]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            u₀, u₁, u₂, u₃, hTermSing h0_in.2, hTermSing h1_in.2,
            hTermSing h2_in.2, hTermSing h3_in.2]
          ring
        have hz0 : ι₂ w a₀ = w u₀ := by rw [hz_eval]; simp [ne_of_lt ha01, ne_of_lt ha02, ne_of_lt ha03]
        have hz1 : ι₂ w a₁ = w u₁ := by rw [hz_eval]; simp [ne_of_gt ha01, ne_of_lt ha12, ne_of_lt ha13]
        have hz2 : ι₂ w a₂ = w u₂ := by rw [hz_eval]; simp [ne_of_gt ha02, ne_of_gt ha12, ne_of_lt ha23]
        have hz3 : ι₂ w a₃ = w u₃ := by rw [hz_eval]; simp [ne_of_gt ha03, ne_of_gt ha13, ne_of_gt ha23]
        have hsY : sY_all (ι₂ w) = 0 := by rw [hsY_all_loc (ι₂ w) hz_supp, hLB_eq']; simp
        obtain ⟨hLF3, hLF2, hLF1, hLF0⟩ := hListFin4 (ι₂ w) ha01 ha12 ha23
        have hsX3_gt : sX_gt (ι₂ w) a₃ = 0 := by rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLF3]
        have hsX2_gt : sX_gt (ι₂ w) a₂ = w u₃ := by rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLF2, hz3]
        have hsX1_gt : sX_gt (ι₂ w) a₁ = w u₂ + w u₃ := by
          rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLF1, hz2, hz3]
        have hsX0_gt : sX_gt (ι₂ w) a₀ = w u₁ + w u₂ + w u₃ := by
          rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLF0, hz1, hz2, hz3]
        have hc0 := hw_nn u₀; have hc1 := hw_nn u₁; have hc2 := hw_nn u₂; have hc3 := hw_nn u₃
        rcases hLocalVerts ht_K u hsub with ⟨a, ha, rfl⟩ | ⟨a, _, b, hb, rfl⟩
        · rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · rw [hPsi_sing _ (hvSupp_mk (hSing_mem h0_in.2)), hsX_ge_eq _ h0_in.2, hz0]
            exact hSingVal _ _ _ _ hc0 (Or.inl ⟨by linarith, by linarith⟩)
          · rw [hPsi_sing _ (hvSupp_mk (hSing_mem h1_in.2)), hsX_ge_eq _ h1_in.2, hz1]
            exact hSingVal _ _ _ _ hc1 (Or.inl ⟨by linarith, by linarith⟩)
          · rw [hPsi_sing _ (hvSupp_mk (hSing_mem h2_in.2)), hsX_ge_eq _ h2_in.2, hz2]
            exact hSingVal _ _ _ _ hc2 (Or.inl ⟨by linarith, by linarith⟩)
          · rw [hPsi_sing _ (hvSupp_mk (hSing_mem h3_in.2)), hsX_ge_eq _ h3_in.2, hz3]
            exact hSingVal _ _ _ _ hc3 (Or.inl ⟨by linarith, by linarith⟩)
        · rw [hLB_eq'] at hb; simp at hb

      · 
        next a₀ b₀ b₁ b₂ hLA_eq hLB_eq =>
        have hLA_eq' : mkLA t_K = [a₀] := hLA_eq
        have hLB_eq' : mkLB t_K = [b₀, b₁, b₂] := hLB_eq
        rw [hLB_eq'] at hLB_pair
        obtain ⟨hb01, hb02, hb12⟩ := hPair3 hLB_pair
        have ha0_in : a₀ ∈ tetFinset t_K ∧ a₀ ∈ X₀ := (hMemLA t_K a₀).mp (by rw [hLA_eq']; simp)
        have hb0_in : b₀ ∈ tetFinset t_K ∧ b₀ ∉ X₀ := (hMemLB t_K b₀).mp (by rw [hLB_eq']; simp)
        have hb1_in : b₁ ∈ tetFinset t_K ∧ b₁ ∉ X₀ := (hMemLB t_K b₁).mp (by rw [hLB_eq']; simp)
        have hb2_in : b₂ ∈ tetFinset t_K ∧ b₂ ∉ X₀ := (hMemLB t_K b₂).mp (by rw [hLB_eq']; simp)
        have hab0 : a₀ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha0_in.2)
        have hab1 : a₀ ≠ b₁ := fun h => hb1_in.2 (h ▸ ha0_in.2)
        have hab2 : a₀ ≠ b₂ := fun h => hb2_in.2 (h ▸ ha0_in.2)
        let u₀ : Fin V.n := mk {a₀}; let m₀ : Fin V.n := mk {a₀, b₀}
        let m₁ : Fin V.n := mk {a₀, b₁}; let m₂ : Fin V.n := mk {a₀, b₂}
        rcases List.mem_singleton.mp hq_raw with rfl
        have hNodup : ([u₀, m₀, m₁, m₂] : List (Fin V.n)).Nodup :=
          hNodup4 (hmk_sing_ne_pair ht_K ha0_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_K ha0_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2)
            (hmk_sing_ne_pair ht_K ha0_in.2 ha0_in.1 ha0_in.2 hb2_in.1 hb2_in.2)
            (hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 (Or.inr (ne_of_lt hb01)))
            (hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha0_in.1 ha0_in.2 hb2_in.1 hb2_in.2 (Or.inr (ne_of_lt hb02)))
            (hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 ha0_in.1 ha0_in.2 hb2_in.1 hb2_in.2 (Or.inr (ne_of_lt hb12)))
        have hw_loc : ∀ v : Fin V.n, v ∉ ([u₀, m₀, m₁, m₂] : List (Fin V.n)) → w v = 0 :=
          fun v hv => hw_out_q v fun hvq => hv (hMemList4 hvq)
        have hz_eval : ∀ i : Fin K'.n, ι₂ w i =
            (if i = a₀ then w u₀ else 0) +
            ((if i = a₀ then w m₀ / 2 else 0) + (if i = b₀ then w m₀ / 2 else 0)) +
            ((if i = a₀ then w m₁ / 2 else 0) + (if i = b₁ then w m₁ / 2 else 0)) +
            ((if i = a₀ then w m₂ / 2 else 0) + (if i = b₂ then w m₂ / 2 else 0)) := by
          intro i
          rw [hIotaOnList [u₀, m₀, m₁, m₂] hNodup w hw_loc i]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            u₀, m₀, m₁, m₂, hTermSing ha0_in.2,
            hTermPair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2,
            hTermPair ht_K ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2,
            hTermPair ht_K ha0_in.1 ha0_in.2 hb2_in.1 hb2_in.2]
          ring
        have hza0 : ι₂ w a₀ = w u₀ + w m₀ / 2 + w m₁ / 2 + w m₂ / 2 := by
          rw [hz_eval]; simp [hab0, hab1, hab2]
        have hzb0 : ι₂ w b₀ = w m₀ / 2 := by
          rw [hz_eval]; simp [hab0.symm, ne_of_lt hb01, ne_of_lt hb02]
        have hzb1 : ι₂ w b₁ = w m₁ / 2 := by
          rw [hz_eval]; simp [hab1.symm, ne_of_gt hb01, ne_of_lt hb12]
        have hzb2 : ι₂ w b₂ = w m₂ / 2 := by
          rw [hz_eval]; simp [hab2.symm, ne_of_gt hb02, ne_of_gt hb12]
        have hsX0_gt : sX_gt (ι₂ w) a₀ = 0 := by
          rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', (hListFin1 (ι₂ w) a₀).2]
        obtain ⟨hLBSum, hLB2, hLB1, hLB0⟩ := hListFin3 (ι₂ w) hb01 hb12
        have hsY : sY_all (ι₂ w) = w m₀ / 2 + w m₁ / 2 + w m₂ / 2 := by
          rw [hsY_all_loc (ι₂ w) hz_supp, hLB_eq', hLBSum, hzb0, hzb1, hzb2]
        have hsY2_gt : sY_gt (ι₂ w) b₂ = 0 := by rw [hsY_gt_loc (ι₂ w) hz_supp, hLB_eq', hLB2]
        have hsY1_gt : sY_gt (ι₂ w) b₁ = w m₂ / 2 := by
          rw [hsY_gt_loc (ι₂ w) hz_supp, hLB_eq', hLB1, hzb2]
        have hsY0_gt : sY_gt (ι₂ w) b₀ = w m₁ / 2 + w m₂ / 2 := by
          rw [hsY_gt_loc (ι₂ w) hz_supp, hLB_eq', hLB0, hzb1, hzb2]
        have hc0 := hw_nn u₀; have hd0 := hw_nn m₀; have hd1 := hw_nn m₁; have hd2 := hw_nn m₂
        rcases hLocalVerts ht_K u hsub with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
        · rw [hLA_eq'] at ha; rcases List.mem_singleton.mp ha with rfl
          rw [hPsi_sing _ (hvSupp_mk (hSing_mem ha0_in.2)), hsX_ge_eq _ ha0_in.2, hza0]
          exact hSingVal _ _ _ _ hc0 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
        · rw [hLA_eq'] at ha; rcases List.mem_singleton.mp ha with rfl
          rw [hLB_eq'] at hb; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · rw [hPsi_pair _ ha0_in.2 hb0_in.2
              (hvSupp_mk (hPair_mem ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2)),
              hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb0_in.2, hza0, hzb0]
            exact hMidVal _ _ _ _ _ hd0 (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
          · rw [hPsi_pair _ ha0_in.2 hb1_in.2
              (hvSupp_mk (hPair_mem ht_K ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2)),
              hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb1_in.2, hza0, hzb1]
            exact hMidVal _ _ _ _ _ hd1 (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
          · rw [hPsi_pair _ ha0_in.2 hb2_in.2
              (hvSupp_mk (hPair_mem ht_K ha0_in.1 ha0_in.2 hb2_in.1 hb2_in.2)),
              hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb2_in.2, hza0, hzb2]
            exact hMidVal _ _ _ _ _ hd2 (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))

      · 
        next a₀ a₁ a₂ b₀ hLA_eq hLB_eq =>
        have hLA_eq' : mkLA t_K = [a₀, a₁, a₂] := hLA_eq
        have hLB_eq' : mkLB t_K = [b₀] := hLB_eq
        rw [hLA_eq'] at hLA_pair
        obtain ⟨ha01, ha02, ha12⟩ := hPair3 hLA_pair
        have ha0_in : a₀ ∈ tetFinset t_K ∧ a₀ ∈ X₀ := (hMemLA t_K a₀).mp (by rw [hLA_eq']; simp)
        have ha1_in : a₁ ∈ tetFinset t_K ∧ a₁ ∈ X₀ := (hMemLA t_K a₁).mp (by rw [hLA_eq']; simp)
        have ha2_in : a₂ ∈ tetFinset t_K ∧ a₂ ∈ X₀ := (hMemLA t_K a₂).mp (by rw [hLA_eq']; simp)
        have hb0_in : b₀ ∈ tetFinset t_K ∧ b₀ ∉ X₀ := (hMemLB t_K b₀).mp (by rw [hLB_eq']; simp)
        have hab00 : a₀ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha0_in.2)
        have hab10 : a₁ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha1_in.2)
        have hab20 : a₂ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha2_in.2)
        let u₀ : Fin V.n := mk {a₀}; let u₁ : Fin V.n := mk {a₁}; let u₂ : Fin V.n := mk {a₂}
        let m₀ : Fin V.n := mk {a₀, b₀}; let m₁ : Fin V.n := mk {a₁, b₀}; let m₂ : Fin V.n := mk {a₂, b₀}
        have hne_u0_u1 := hmk_sing_ne_sing ha0_in.2 ha1_in.2 (ne_of_lt ha01)
        have hne_u0_u2 := hmk_sing_ne_sing ha0_in.2 ha2_in.2 (ne_of_lt ha02)
        have hne_u1_u2 := hmk_sing_ne_sing ha1_in.2 ha2_in.2 (ne_of_lt ha12)
        have hne_u0_m0 := hmk_sing_ne_pair ht_K ha0_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2
        have hne_u0_m1 := hmk_sing_ne_pair ht_K ha0_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2
        have hne_u0_m2 := hmk_sing_ne_pair ht_K ha0_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2
        have hne_u1_m0 := hmk_sing_ne_pair ht_K ha1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2
        have hne_u1_m1 := hmk_sing_ne_pair ht_K ha1_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2
        have hne_u1_m2 := hmk_sing_ne_pair ht_K ha1_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2
        have hne_u2_m0 := hmk_sing_ne_pair ht_K ha2_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2
        have hne_u2_m1 := hmk_sing_ne_pair ht_K ha2_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2
        have hne_u2_m2 := hmk_sing_ne_pair ht_K ha2_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2
        have hne_m0_m1 := hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha01))
        have hne_m0_m2 := hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha02))
        have hne_m1_m2 := hmk_pair_ne_pair ht_K ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha12))
        have hNodup : ([u₀, u₁, u₂, m₀, m₁, m₂] : List (Fin V.n)).Nodup :=
          hNodup6 hne_u0_u1 hne_u0_u2 hne_u0_m0 hne_u0_m1 hne_u0_m2
            hne_u1_u2 hne_u1_m0 hne_u1_m1 hne_u1_m2 hne_u2_m0 hne_u2_m1 hne_u2_m2
            hne_m0_m1 hne_m0_m2 hne_m1_m2
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq_raw
        have hw_loc : ∀ v : Fin V.n, v ∉ ([u₀, u₁, u₂, m₀, m₁, m₂] : List (Fin V.n)) → w v = 0 :=
          fun v hv => hw_out_q v fun hvq => hv (hMemList6P hq_raw hvq)
        have hz_eval : ∀ i : Fin K'.n, ι₂ w i =
            (if i = a₀ then w u₀ else 0) + (if i = a₁ then w u₁ else 0) + (if i = a₂ then w u₂ else 0) +
            ((if i = a₀ then w m₀ / 2 else 0) + (if i = b₀ then w m₀ / 2 else 0)) +
            ((if i = a₁ then w m₁ / 2 else 0) + (if i = b₀ then w m₁ / 2 else 0)) +
            ((if i = a₂ then w m₂ / 2 else 0) + (if i = b₀ then w m₂ / 2 else 0)) := by
          intro i
          rw [hIotaOnList [u₀, u₁, u₂, m₀, m₁, m₂] hNodup w hw_loc i]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            u₀, u₁, u₂, m₀, m₁, m₂, hTermSing ha0_in.2, hTermSing ha1_in.2, hTermSing ha2_in.2,
            hTermPair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2,
            hTermPair ht_K ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2,
            hTermPair ht_K ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2]
          ring
        have hza0 : ι₂ w a₀ = w u₀ + w m₀ / 2 := by
          rw [hz_eval]; simp [ne_of_lt ha01, ne_of_lt ha02, hab00]
        have hza1 : ι₂ w a₁ = w u₁ + w m₁ / 2 := by
          rw [hz_eval]; simp [ne_of_gt ha01, ne_of_lt ha12, hab10]
        have hza2 : ι₂ w a₂ = w u₂ + w m₂ / 2 := by
          rw [hz_eval]; simp [ne_of_gt ha02, ne_of_gt ha12, hab20]
        have hzb0 : ι₂ w b₀ = w m₀ / 2 + w m₁ / 2 + w m₂ / 2 := by
          rw [hz_eval]; simp [hab00.symm, hab10.symm, hab20.symm]
        obtain ⟨hLB0_sum, hLB0_gt⟩ := hListFin1 (ι₂ w) b₀
        have hsY : sY_all (ι₂ w) = w m₀ / 2 + w m₁ / 2 + w m₂ / 2 := by
          rw [hsY_all_loc (ι₂ w) hz_supp, hLB_eq', hLB0_sum, hzb0]
        have hsY0_gt : sY_gt (ι₂ w) b₀ = 0 := by
          rw [hsY_gt_loc (ι₂ w) hz_supp, hLB_eq', hLB0_gt]
        obtain ⟨_, hLA2, hLA1, hLA0⟩ := hListFin3 (ι₂ w) ha01 ha12
        have hsX2_gt : sX_gt (ι₂ w) a₂ = 0 := by rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLA2]
        have hsX1_gt : sX_gt (ι₂ w) a₁ = w u₂ + w m₂ / 2 := by
          rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLA1, hza2]
        have hsX0_gt : sX_gt (ι₂ w) a₀ = w u₁ + w m₁ / 2 + (w u₂ + w m₂ / 2) := by
          rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLA0, hza1, hza2]
        have hc0 := hw_nn u₀; have hc1 := hw_nn u₁; have hc2 := hw_nn u₂
        have hd0 := hw_nn m₀; have hd1 := hw_nn m₁; have hd2 := hw_nn m₂
        have hp_u0 := hPsi_sing (ι₂ w) (hvSupp_mk (hSing_mem ha0_in.2))
        have hp_u1 := hPsi_sing (ι₂ w) (hvSupp_mk (hSing_mem ha1_in.2))
        have hp_u2 := hPsi_sing (ι₂ w) (hvSupp_mk (hSing_mem ha2_in.2))
        have hp_m0 := hPsi_pair (ι₂ w) ha0_in.2 hb0_in.2
          (hvSupp_mk (hPair_mem ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2))
        have hp_m1 := hPsi_pair (ι₂ w) ha1_in.2 hb0_in.2
          (hvSupp_mk (hPair_mem ht_K ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2))
        have hp_m2 := hPsi_pair (ι₂ w) ha2_in.2 hb0_in.2
          (hvSupp_mk (hPair_mem ht_K ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2))
        rcases hq_raw with rfl | rfl | rfl
        · 
          have hd0_z : w m₀ = 0 := hw_out_q m₀
            (hNotMemTet4 hne_u0_m0.symm hne_u1_m0.symm hne_u2_m0.symm hne_m0_m2)
          have hd1_z : w m₁ = 0 := hw_out_q m₁
            (hNotMemTet4 hne_u0_m1.symm hne_u1_m1.symm hne_u2_m1.symm hne_m1_m2)
          rcases hLocalVerts ht_K u hsub with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · change Ψ_V (ι₂ w) u₀ = w u₀
              rw [hp_u0, hsX_ge_eq _ ha0_in.2, hza0]
              exact hSingVal _ _ _ _ hc0 (Or.inl ⟨by linarith, by linarith⟩)
            · change Ψ_V (ι₂ w) u₁ = w u₁
              rw [hp_u1, hsX_ge_eq _ ha1_in.2, hza1]
              exact hSingVal _ _ _ _ hc1 (Or.inl ⟨by linarith, by linarith⟩)
            · change Ψ_V (ι₂ w) u₂ = w u₂
              rw [hp_u2, hsX_ge_eq _ ha2_in.2, hza2]
              exact hSingVal _ _ _ _ hc2 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
          · rw [hLB_eq'] at hb; rcases List.mem_singleton.mp hb with rfl
            rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · change Ψ_V (ι₂ w) m₀ = w m₀
              rw [hp_m0, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb0_in.2, hza0, hzb0]
              exact hMidVal _ _ _ _ _ hd0 (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hd0_z, Or.inr (Or.inr (Or.inl (by linarith)))⟩))))
            · change Ψ_V (ι₂ w) m₁ = w m₁
              rw [hp_m1, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb0_in.2, hza1, hzb0]
              exact hMidVal _ _ _ _ _ hd1 (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hd1_z, Or.inr (Or.inr (Or.inl (by linarith)))⟩))))
            · change Ψ_V (ι₂ w) m₂ = w m₂
              rw [hp_m2, hsX_ge_eq _ ha2_in.2, hsY_ge_eq _ hb0_in.2, hza2, hzb0]
              exact hMidVal _ _ _ _ _ hd2 (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
        · 
          have hc2_z : w u₂ = 0 := hw_out_q u₂
            (hNotMemTet4 hne_u0_u2.symm hne_u1_u2.symm hne_u2_m1 hne_u2_m2)
          have hd0_z : w m₀ = 0 := hw_out_q m₀
            (hNotMemTet4 hne_u0_m0.symm hne_u1_m0.symm hne_m0_m1 hne_m0_m2)
          rcases hLocalVerts ht_K u hsub with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · change Ψ_V (ι₂ w) u₀ = w u₀
              rw [hp_u0, hsX_ge_eq _ ha0_in.2, hza0]
              exact hSingVal _ _ _ _ hc0 (Or.inl ⟨by linarith, by linarith⟩)
            · change Ψ_V (ι₂ w) u₁ = w u₁
              rw [hp_u1, hsX_ge_eq _ ha1_in.2, hza1]
              exact hSingVal _ _ _ _ hc1 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
            · change Ψ_V (ι₂ w) u₂ = w u₂
              rw [hp_u2, hsX_ge_eq _ ha2_in.2, hza2]
              exact hSingVal _ _ _ _ hc2 (Or.inr (Or.inr ⟨hc2_z, Or.inr (by linarith)⟩))
          · rw [hLB_eq'] at hb; rcases List.mem_singleton.mp hb with rfl
            rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · change Ψ_V (ι₂ w) m₀ = w m₀
              rw [hp_m0, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb0_in.2, hza0, hzb0]
              exact hMidVal _ _ _ _ _ hd0 (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hd0_z, Or.inr (Or.inr (Or.inl (by linarith)))⟩))))
            · change Ψ_V (ι₂ w) m₁ = w m₁
              rw [hp_m1, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb0_in.2, hza1, hzb0]
              exact hMidVal _ _ _ _ _ hd1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
            · change Ψ_V (ι₂ w) m₂ = w m₂
              rw [hp_m2, hsX_ge_eq _ ha2_in.2, hsY_ge_eq _ hb0_in.2, hza2, hzb0]
              exact hMidVal _ _ _ _ _ hd2 (Or.inl ⟨by linarith, by linarith, by linarith⟩)
        · 
          have hc1_z : w u₁ = 0 := hw_out_q u₁
            (hNotMemTet4 hne_u0_u1.symm hne_u1_m0 hne_u1_m1 hne_u1_m2)
          have hc2_z : w u₂ = 0 := hw_out_q u₂
            (hNotMemTet4 hne_u0_u2.symm hne_u2_m0 hne_u2_m1 hne_u2_m2)
          rcases hLocalVerts ht_K u hsub with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · change Ψ_V (ι₂ w) u₀ = w u₀
              rw [hp_u0, hsX_ge_eq _ ha0_in.2, hza0]
              exact hSingVal _ _ _ _ hc0 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
            · change Ψ_V (ι₂ w) u₁ = w u₁
              rw [hp_u1, hsX_ge_eq _ ha1_in.2, hza1]
              exact hSingVal _ _ _ _ hc1 (Or.inr (Or.inr ⟨hc1_z, Or.inr (by linarith)⟩))
            · change Ψ_V (ι₂ w) u₂ = w u₂
              rw [hp_u2, hsX_ge_eq _ ha2_in.2, hza2]
              exact hSingVal _ _ _ _ hc2 (Or.inr (Or.inr ⟨hc2_z, Or.inr (by linarith)⟩))
          · rw [hLB_eq'] at hb; rcases List.mem_singleton.mp hb with rfl
            rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · change Ψ_V (ι₂ w) m₀ = w m₀
              rw [hp_m0, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb0_in.2, hza0, hzb0]
              exact hMidVal _ _ _ _ _ hd0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
            · change Ψ_V (ι₂ w) m₁ = w m₁
              rw [hp_m1, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb0_in.2, hza1, hzb0]
              exact hMidVal _ _ _ _ _ hd1 (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
            · change Ψ_V (ι₂ w) m₂ = w m₂
              rw [hp_m2, hsX_ge_eq _ ha2_in.2, hsY_ge_eq _ hb0_in.2, hza2, hzb0]
              exact hMidVal _ _ _ _ _ hd2 (Or.inl ⟨by linarith, by linarith, by linarith⟩)

      · 
        next a₀ a₁ b₀ b₁ hLA_eq hLB_eq =>
        have hLA_eq' : mkLA t_K = [a₀, a₁] := hLA_eq
        have hLB_eq' : mkLB t_K = [b₀, b₁] := hLB_eq
        rw [hLA_eq'] at hLA_pair
        rw [hLB_eq'] at hLB_pair
        have ha01 : a₀ < a₁ := hPair2 hLA_pair
        have hb01 : b₀ < b₁ := hPair2 hLB_pair
        have ha0_in : a₀ ∈ tetFinset t_K ∧ a₀ ∈ X₀ := (hMemLA t_K a₀).mp (by rw [hLA_eq']; simp)
        have ha1_in : a₁ ∈ tetFinset t_K ∧ a₁ ∈ X₀ := (hMemLA t_K a₁).mp (by rw [hLA_eq']; simp)
        have hb0_in : b₀ ∈ tetFinset t_K ∧ b₀ ∉ X₀ := (hMemLB t_K b₀).mp (by rw [hLB_eq']; simp)
        have hb1_in : b₁ ∈ tetFinset t_K ∧ b₁ ∉ X₀ := (hMemLB t_K b₁).mp (by rw [hLB_eq']; simp)
        have hab00 : a₀ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha0_in.2)
        have hab01 : a₀ ≠ b₁ := fun h => hb1_in.2 (h ▸ ha0_in.2)
        have hab10 : a₁ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha1_in.2)
        have hab11 : a₁ ≠ b₁ := fun h => hb1_in.2 (h ▸ ha1_in.2)
        let u₀ : Fin V.n := mk {a₀}; let u₁ : Fin V.n := mk {a₁}
        let m₀₀ : Fin V.n := mk {a₀, b₀}; let m₀₁ : Fin V.n := mk {a₀, b₁}
        let m₁₀ : Fin V.n := mk {a₁, b₀}; let m₁₁ : Fin V.n := mk {a₁, b₁}
        have hne_u0_u1 := hmk_sing_ne_sing ha0_in.2 ha1_in.2 (ne_of_lt ha01)
        have hne_u0_m00 := hmk_sing_ne_pair ht_K ha0_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2
        have hne_u0_m01 := hmk_sing_ne_pair ht_K ha0_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2
        have hne_u0_m10 := hmk_sing_ne_pair ht_K ha0_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2
        have hne_u0_m11 := hmk_sing_ne_pair ht_K ha0_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2
        have hne_u1_m00 := hmk_sing_ne_pair ht_K ha1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2
        have hne_u1_m01 := hmk_sing_ne_pair ht_K ha1_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2
        have hne_u1_m10 := hmk_sing_ne_pair ht_K ha1_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2
        have hne_u1_m11 := hmk_sing_ne_pair ht_K ha1_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2
        have hne_m00_m01 := hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 (Or.inr (ne_of_lt hb01))
        have hne_m00_m10 := hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha01))
        have hne_m00_m11 := hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (Or.inl (ne_of_lt ha01))
        have hne_m01_m10 := hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha01))
        have hne_m01_m11 := hmk_pair_ne_pair ht_K ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (Or.inl (ne_of_lt ha01))
        have hne_m10_m11 := hmk_pair_ne_pair ht_K ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (Or.inr (ne_of_lt hb01))
        have hNodup : ([u₀, u₁, m₀₀, m₀₁, m₁₀, m₁₁] : List (Fin V.n)).Nodup :=
          hNodup6 hne_u0_u1 hne_u0_m00 hne_u0_m01 hne_u0_m10 hne_u0_m11
            hne_u1_m00 hne_u1_m01 hne_u1_m10 hne_u1_m11 hne_m00_m01 hne_m00_m10 hne_m00_m11
            hne_m01_m10 hne_m01_m11 hne_m10_m11
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq_raw
        have hw_loc : ∀ v : Fin V.n, v ∉ ([u₀, u₁, m₀₀, m₀₁, m₁₀, m₁₁] : List (Fin V.n)) → w v = 0 :=
          fun v hv => hw_out_q v fun hvq => hv (hMemList6T hq_raw hvq)
        have hz_eval : ∀ i : Fin K'.n, ι₂ w i =
            (if i = a₀ then w u₀ else 0) + (if i = a₁ then w u₁ else 0) +
            ((if i = a₀ then w m₀₀ / 2 else 0) + (if i = b₀ then w m₀₀ / 2 else 0)) +
            ((if i = a₀ then w m₀₁ / 2 else 0) + (if i = b₁ then w m₀₁ / 2 else 0)) +
            ((if i = a₁ then w m₁₀ / 2 else 0) + (if i = b₀ then w m₁₀ / 2 else 0)) +
            ((if i = a₁ then w m₁₁ / 2 else 0) + (if i = b₁ then w m₁₁ / 2 else 0)) := by
          intro i
          rw [hIotaOnList [u₀, u₁, m₀₀, m₀₁, m₁₀, m₁₁] hNodup w hw_loc i]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            u₀, u₁, m₀₀, m₀₁, m₁₀, m₁₁, hTermSing ha0_in.2, hTermSing ha1_in.2,
            hTermPair ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2,
            hTermPair ht_K ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2,
            hTermPair ht_K ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2,
            hTermPair ht_K ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2]
          ring
        have hza0 : ι₂ w a₀ = w u₀ + w m₀₀ / 2 + w m₀₁ / 2 := by
          rw [hz_eval]; simp [ne_of_lt ha01, hab00, hab01]
        have hza1 : ι₂ w a₁ = w u₁ + w m₁₀ / 2 + w m₁₁ / 2 := by
          rw [hz_eval]; simp [ne_of_gt ha01, hab10, hab11]
        have hzb0 : ι₂ w b₀ = w m₀₀ / 2 + w m₁₀ / 2 := by
          rw [hz_eval]; simp [hab00.symm, hab10.symm, ne_of_lt hb01]
        have hzb1 : ι₂ w b₁ = w m₀₁ / 2 + w m₁₁ / 2 := by
          rw [hz_eval]; simp [hab01.symm, hab11.symm, ne_of_gt hb01]
        obtain ⟨hLBSum, hLB1, hLB0⟩ := hListFin2 (ι₂ w) hb01
        obtain ⟨_, hLA1, hLA0⟩ := hListFin2 (ι₂ w) ha01
        have hsY : sY_all (ι₂ w) = w m₀₀ / 2 + w m₁₀ / 2 + (w m₀₁ / 2 + w m₁₁ / 2) := by
          rw [hsY_all_loc (ι₂ w) hz_supp, hLB_eq', hLBSum, hzb0, hzb1]
        have hsY1_gt : sY_gt (ι₂ w) b₁ = 0 := by rw [hsY_gt_loc (ι₂ w) hz_supp, hLB_eq', hLB1]
        have hsY0_gt : sY_gt (ι₂ w) b₀ = w m₀₁ / 2 + w m₁₁ / 2 := by
          rw [hsY_gt_loc (ι₂ w) hz_supp, hLB_eq', hLB0, hzb1]
        have hsX1_gt : sX_gt (ι₂ w) a₁ = 0 := by rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLA1]
        have hsX0_gt : sX_gt (ι₂ w) a₀ = w u₁ + w m₁₀ / 2 + w m₁₁ / 2 := by
          rw [hsX_gt_loc (ι₂ w) hz_supp, hLA_eq', hLA0, hza1]
        have hc0 := hw_nn u₀; have hc1 := hw_nn u₁
        have hc00 := hw_nn m₀₀; have hc01 := hw_nn m₀₁
        have hc10 := hw_nn m₁₀; have hc11 := hw_nn m₁₁
        have hp_u0 := hPsi_sing (ι₂ w) (hvSupp_mk (hSing_mem ha0_in.2))
        have hp_u1 := hPsi_sing (ι₂ w) (hvSupp_mk (hSing_mem ha1_in.2))
        have hp_m00 := hPsi_pair (ι₂ w) ha0_in.2 hb0_in.2
          (hvSupp_mk (hPair_mem ht_K ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2))
        have hp_m01 := hPsi_pair (ι₂ w) ha0_in.2 hb1_in.2
          (hvSupp_mk (hPair_mem ht_K ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2))
        have hp_m10 := hPsi_pair (ι₂ w) ha1_in.2 hb0_in.2
          (hvSupp_mk (hPair_mem ht_K ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2))
        have hp_m11 := hPsi_pair (ι₂ w) ha1_in.2 hb1_in.2
          (hvSupp_mk (hPair_mem ht_K ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2))
        rcases hq_raw with rfl | rfl | rfl
        · 
          have hc1_z : w u₁ = 0 := hw_out_q u₁
            (hNotMemTet4 hne_u0_u1.symm hne_u1_m00 hne_u1_m01 hne_u1_m11)
          have hc10_z : w m₁₀ = 0 := hw_out_q m₁₀
            (hNotMemTet4 hne_u0_m10.symm hne_m00_m10.symm hne_m01_m10.symm hne_m10_m11)
          rcases hLocalVerts ht_K u hsub with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl
            · change Ψ_V (ι₂ w) u₀ = w u₀
              rw [hp_u0, hsX_ge_eq _ ha0_in.2, hza0]
              exact hSingVal _ _ _ _ hc0 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
            · change Ψ_V (ι₂ w) u₁ = w u₁
              rw [hp_u1, hsX_ge_eq _ ha1_in.2, hza1]
              exact hSingVal _ _ _ _ hc1 (Or.inr (Or.inr ⟨hc1_z, Or.inr (by linarith)⟩))
          · rw [hLA_eq'] at ha; rw [hLB_eq'] at hb
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · change Ψ_V (ι₂ w) m₀₀ = w m₀₀
              rw [hp_m00, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb0_in.2, hza0, hzb0]
              exact hMidVal _ _ _ _ _ hc00 (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
            · change Ψ_V (ι₂ w) m₀₁ = w m₀₁
              rw [hp_m01, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb1_in.2, hza0, hzb1]
              exact hMidVal _ _ _ _ _ hc01 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
            · change Ψ_V (ι₂ w) m₁₀ = w m₁₀
              rw [hp_m10, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb0_in.2, hza1, hzb0]
              exact hMidVal _ _ _ _ _ hc10 (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hc10_z, Or.inr (Or.inl (by linarith))⟩))))
            · change Ψ_V (ι₂ w) m₁₁ = w m₁₁
              rw [hp_m11, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb1_in.2, hza1, hzb1]
              exact hMidVal _ _ _ _ _ hc11 (Or.inl ⟨by linarith, by linarith, by linarith⟩)
        · 
          have hc1_z : w u₁ = 0 := hw_out_q u₁
            (hNotMemTet4 hne_u0_u1.symm hne_u1_m00 hne_u1_m10 hne_u1_m11)
          have hc01_z : w m₀₁ = 0 := hw_out_q m₀₁
            (hNotMemTet4 hne_u0_m01.symm hne_m00_m01.symm hne_m01_m10 hne_m01_m11)
          rcases hLocalVerts ht_K u hsub with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl
            · change Ψ_V (ι₂ w) u₀ = w u₀
              rw [hp_u0, hsX_ge_eq _ ha0_in.2, hza0]
              exact hSingVal _ _ _ _ hc0 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
            · change Ψ_V (ι₂ w) u₁ = w u₁
              rw [hp_u1, hsX_ge_eq _ ha1_in.2, hza1]
              exact hSingVal _ _ _ _ hc1 (Or.inr (Or.inr ⟨hc1_z, Or.inr (by linarith)⟩))
          · rw [hLA_eq'] at ha; rw [hLB_eq'] at hb
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · change Ψ_V (ι₂ w) m₀₀ = w m₀₀
              rw [hp_m00, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb0_in.2, hza0, hzb0]
              exact hMidVal _ _ _ _ _ hc00 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
            · change Ψ_V (ι₂ w) m₀₁ = w m₀₁
              rw [hp_m01, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb1_in.2, hza0, hzb1]
              exact hMidVal _ _ _ _ _ hc01 (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hc01_z, Or.inr (Or.inr (Or.inl (by linarith)))⟩))))
            · change Ψ_V (ι₂ w) m₁₀ = w m₁₀
              rw [hp_m10, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb0_in.2, hza1, hzb0]
              exact hMidVal _ _ _ _ _ hc10 (Or.inl ⟨by linarith, by linarith, by linarith⟩)
            · change Ψ_V (ι₂ w) m₁₁ = w m₁₁
              rw [hp_m11, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb1_in.2, hza1, hzb1]
              exact hMidVal _ _ _ _ _ hc11 (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
        · 
          have hc00_z : w m₀₀ = 0 := hw_out_q m₀₀
            (hNotMemTet4 hne_u0_m00.symm hne_u1_m00.symm hne_m00_m10 hne_m00_m11)
          have hc01_z : w m₀₁ = 0 := hw_out_q m₀₁
            (hNotMemTet4 hne_u0_m01.symm hne_u1_m01.symm hne_m01_m10 hne_m01_m11)
          rcases hLocalVerts ht_K u hsub with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
          · rw [hLA_eq'] at ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            rcases ha with rfl | rfl
            · change Ψ_V (ι₂ w) u₀ = w u₀
              rw [hp_u0, hsX_ge_eq _ ha0_in.2, hza0]
              exact hSingVal _ _ _ _ hc0 (Or.inl ⟨by linarith, by linarith⟩)
            · change Ψ_V (ι₂ w) u₁ = w u₁
              rw [hp_u1, hsX_ge_eq _ ha1_in.2, hza1]
              exact hSingVal _ _ _ _ hc1 (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
          · rw [hLA_eq'] at ha; rw [hLB_eq'] at hb
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · change Ψ_V (ι₂ w) m₀₀ = w m₀₀
              rw [hp_m00, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb0_in.2, hza0, hzb0]
              exact hMidVal _ _ _ _ _ hc00 (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hc00_z, Or.inr (Or.inr (Or.inl (by linarith)))⟩))))
            · change Ψ_V (ι₂ w) m₀₁ = w m₀₁
              rw [hp_m01, hsX_ge_eq _ ha0_in.2, hsY_ge_eq _ hb1_in.2, hza0, hzb1]
              exact hMidVal _ _ _ _ _ hc01 (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hc01_z, Or.inr (Or.inr (Or.inl (by linarith)))⟩))))
            · change Ψ_V (ι₂ w) m₁₀ = w m₁₀
              rw [hp_m10, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb0_in.2, hza1, hzb0]
              exact hMidVal _ _ _ _ _ hc10 (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
            · change Ψ_V (ι₂ w) m₁₁ = w m₁₁
              rw [hp_m11, hsX_ge_eq _ ha1_in.2, hsY_ge_eq _ hb1_in.2, hza1, hzb1]
              exact hMidVal _ _ _ _ _ hc11 (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))

      · simp at hq_raw
    · have hu_not_tV : u ∉ tetFinset t_V := fun hu_in => hsub (fun i hi =>
        hEmitSupp t_K ht_K t_V ht_emit (Finset.mem_biUnion.mpr ⟨u, hu_in, hi⟩))
      rw [hPsi_zero_out (ι₂ w) (tetFinset t_K) hz_supp u hsub, hw_tV.2.2 u hu_not_tV]

  have hInj_ι : Set.InjOn ι₂ V.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [← hLeftInv w₁ hw₁, ← hLeftInv w₂ hw₂, hEq]

  
  have hFlatMapFilterUnique : ∀ {α β : Type} (L : List α) (p : α → Bool)
      (emit : α → List β) (q : β → Bool),
      (∀ a ∈ L, ∀ b ∈ emit a, q b = true → p a = true) →
      ∀ a₀ : α, L.filter p = [a₀] →
      ((L.flatMap emit).filter q).length = ((emit a₀).filter q).length := by
    intro α β L p emit q hImp a₀ hUniq
    induction L with
    | nil => simp at hUniq
    | cons a as ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append]
      by_cases hpa : p a = true
      · rw [List.filter_cons_of_pos hpa] at hUniq
        injection hUniq with ha_eq has_nil
        subst ha_eq
        have htail_zero : ((as.flatMap emit).filter q).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro b hb
          rcases List.mem_flatMap.mp hb with ⟨a', ha', hb'⟩
          intro hqb
          have hpa' : p a' = true := hImp a' (List.mem_cons_of_mem a ha') b hb' hqb
          have hmem : a' ∈ as.filter p := List.mem_filter.mpr ⟨ha', hpa'⟩
          rw [has_nil] at hmem; simp at hmem
        rw [htail_zero, add_zero]
      · rw [List.filter_cons_of_neg hpa] at hUniq
        have hhead_zero : ((emit a).filter q).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro b hb hqb
          exact hpa (hImp a List.mem_cons_self b hb hqb)
        rw [hhead_zero, zero_add, ih (fun a' ha' => hImp a' (List.mem_cons_of_mem a ha')) hUniq]

  have hTetCard4 : ∀ {t}, t ∈ K'.tets → (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hValid.2.2.2.1 t ht
    have h01 : t.1 ≠ t.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h02 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h03 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h12 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    have h13 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    have h23 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    simp [tetFinset, h01, h02, h03, h12, h13, h23]

  have hLenLAB : ∀ t, (mkLA t).length + (mkLB t).length = (tetFinset t).card := by
    intro t
    have hNodupA : (mkLA t).Nodup := (List.nodup_finRange K'.n).filter _
    have hNodupB : (mkLB t).Nodup := (List.nodup_finRange K'.n).filter _
    have hFinA : (mkLA t).toFinset = (tetFinset t).filter (· ∈ X₀) := by
      ext v; simp [hMemLA]
    have hFinB : (mkLB t).toFinset = (tetFinset t).filter (· ∉ X₀) := by
      ext v; simp [hMemLB]
    rw [← List.toFinset_card_of_nodup hNodupA, ← List.toFinset_card_of_nodup hNodupB,
      hFinA, hFinB]
    exact Finset.card_filter_add_card_filter_not (· ∈ X₀)

  have hCard3V : ∀ {u₀ u₁ u₂ : Fin V.n},
      u₀ ≠ u₁ → u₀ ≠ u₂ → u₁ ≠ u₂ → ({u₀, u₁, u₂} : Finset (Fin V.n)).card = 3 := by
    intro u₀ u₁ u₂ h01 h02 h12; simp [h01, h02, h12]

  let mkBary3 (u₀ u₁ u₂ : Fin V.n) (c₀ c₁ c₂ : ℝ) : Fin V.n → ℝ :=
    fun u => (if u = u₀ then c₀ else 0) + (if u = u₁ then c₁ else 0) + (if u = u₂ then c₂ else 0)

  have hMkBary3_mem : ∀ (u₀ u₁ u₂ : Fin V.n) (c₀ c₁ c₂ : ℝ),
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      mkBary3 u₀ u₁ u₂ c₀ c₁ c₂ ∈ simplexCarrier V.n {u₀, u₁, u₂} := by
    intro u₀ u₁ u₂ c₀ c₁ c₂ hc₀ hc₁ hc₂ hsum
    refine ⟨?_, ?_, ?_⟩
    · intro u; dsimp [mkBary3]
      exact add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
        (by split_ifs <;> linarith)
    · dsimp [mkBary3]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hsum
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      dsimp [mkBary3]; simp [hu.1, hu.2.1, hu.2.2]

  have hIota_mkBary3 : ∀ (u₀ u₁ u₂ : Fin V.n) (c₀ c₁ c₂ : ℝ) (i : Fin K'.n),
      ι₂ (mkBary3 u₀ u₁ u₂ c₀ c₁ c₂) i =
      c₀ * (if i ∈ vSupp u₀ then ((vSupp u₀).card : ℝ)⁻¹ else 0) +
      c₁ * (if i ∈ vSupp u₁ then ((vSupp u₁).card : ℝ)⁻¹ else 0) +
      c₂ * (if i ∈ vSupp u₂ then ((vSupp u₂).card : ℝ)⁻¹ else 0) := by
    intro u₀ u₁ u₂ c₀ c₁ c₂ i
    change (∑ u : Fin V.n, mkBary3 u₀ u₁ u₂ c₀ c₁ c₂ u *
      (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = _
    dsimp only [mkBary3]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hite : ∀ (v : Fin V.n) (c : ℝ),
        (∑ u : Fin V.n, (if u = v then c else 0) *
          (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) =
        c * (if i ∈ vSupp v then ((vSupp v).card : ℝ)⁻¹ else 0) := by
      intro v c
      have hcongr : ∀ u : Fin V.n,
          (if u = v then c else 0) * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) =
          if u = v then c * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) else 0 := by
        intro u; split_ifs <;> ring
      simp_rw [hcongr]
      rw [Finset.sum_ite_eq']
      simp
    rw [hite u₀ c₀, hite u₁ c₁, hite u₂ c₂]

  have hSum3Simp : ∀ {F : Finset (Fin K'.n)} {z : Fin K'.n → ℝ},
      z ∈ simplexCarrier K'.n F →
      ∀ {x₀ x₁ x₂ : Fin K'.n}, x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
      F = {x₀, x₁, x₂} → z x₀ + z x₁ + z x₂ = 1 := by
    intro F z hz x₀ x₁ x₂ h01 h02 h12 hF
    rw [← hz.2.1, ← Finset.sum_subset (Finset.subset_univ F) (fun i _ hi => hz.2.2 i hi), hF]
    simp [h01, h02, h12]; ring

  have hTpl30 : ∀ {F : Finset (Fin K'.n)} {z : Fin K'.n → ℝ},
      z ∈ simplexCarrier K'.n F →
      ∀ {α₀ α₁ α₂ : Fin K'.n},
      α₀ ∈ X₀ → α₁ ∈ X₀ → α₂ ∈ X₀ →
      α₀ ≠ α₁ → α₀ ≠ α₂ → α₁ ≠ α₂ →
      F = {α₀, α₁, α₂} →
      let fb : Finset (Fin V.n) := {mk {α₀}, mk {α₁}, mk {α₂}}
      fb.card = 3 ∧ fb.biUnion vSupp = F ∧
      ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro F z hz α₀ α₁ α₂ h0X h1X h2X h01 h02 h12 hF
    dsimp only
    have hu01 := hmk_sing_ne_sing h0X h1X h01
    have hu02 := hmk_sing_ne_sing h0X h2X h02
    have hu12 := hmk_sing_ne_sing h1X h2X h12
    refine ⟨hCard3V hu01 hu02 hu12, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hvSupp_mk (hSing_mem h0X),
        hvSupp_mk (hSing_mem h1X), hvSupp_mk (hSing_mem h2X), hF]
    · have hsum := hSum3Simp hz h01 h02 h12 hF
      refine ⟨mkBary3 (mk {α₀}) (mk {α₁}) (mk {α₂}) (z α₀) (z α₁) (z α₂),
        hMkBary3_mem _ _ _ _ _ _ (hz.1 α₀) (hz.1 α₁) (hz.1 α₂) hsum, ?_⟩
      funext i
      rw [hIota_mkBary3, hTermSing h0X, hTermSing h1X, hTermSing h2X]
      by_cases hi0 : i = α₀
      · subst hi0; simp [h01, h02]
      · by_cases hi1 : i = α₁
        · subst hi1; simp [Ne.symm h01, h12]
        · by_cases hi2 : i = α₂
          · subst hi2; simp [Ne.symm h02, Ne.symm h12]
          · have hiF : i ∉ F := by simp [hF, hi0, hi1, hi2]
            simp [hi0, hi1, hi2, hz.2.2 i hiF]

  have hTpl12 : ∀ {t_F} (_ht_F : t_F ∈ K'.tets) {F : Finset (Fin K'.n)} {z : Fin K'.n → ℝ},
      z ∈ simplexCarrier K'.n F →
      (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, z a →
      ∀ {α₀ β₀ β₁ : Fin K'.n},
      α₀ ∈ tetFinset t_F → α₀ ∈ X₀ →
      β₀ ∈ tetFinset t_F → β₀ ∉ X₀ →
      β₁ ∈ tetFinset t_F → β₁ ∉ X₀ →
      β₀ ≠ β₁ → F = {α₀, β₀, β₁} →
      let fb : Finset (Fin V.n) := {mk {α₀}, mk {α₀, β₀}, mk {α₀, β₁}}
      fb.card = 3 ∧ fb.biUnion vSupp = F ∧
      ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro t_F ht_F F z hz hHalf α₀ β₀ β₁ ha0_t ha0X hb0_t hb0X hb1_t hb1X hb01 hF
    dsimp only
    have hab0 : α₀ ≠ β₀ := fun h => hb0X (h ▸ ha0X)
    have hab1 : α₀ ≠ β₁ := fun h => hb1X (h ▸ ha0X)
    have hu01 := hmk_sing_ne_pair ht_F ha0X ha0_t ha0X hb0_t hb0X
    have hu02 := hmk_sing_ne_pair ht_F ha0X ha0_t ha0X hb1_t hb1X
    have hu12 := hmk_pair_ne_pair ht_F ha0_t ha0X hb0_t hb0X ha0_t ha0X hb1_t hb1X (Or.inr hb01)
    refine ⟨hCard3V hu01 hu02 hu12, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hvSupp_mk (hSing_mem ha0X),
        hvSupp_mk (hPair_mem ht_F ha0_t ha0X hb0_t hb0X),
        hvSupp_mk (hPair_mem ht_F ha0_t ha0X hb1_t hb1X), hF]
      tauto
    · have hsum := hSum3Simp hz hab0 hab1 hb01 hF
      have hX_sum : (∑ a ∈ X₀, z a) = z α₀ := by
        rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr ha0X)]
        · exact Finset.sum_singleton z α₀
        · intro a haX hna
          rw [Finset.mem_singleton] at hna
          refine hz.2.2 a ?_
          rw [hF]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hna, fun h => hb0X (h ▸ haX), fun h => hb1X (h ▸ haX)⟩
      have hza0_ge : (1 / 2 : ℝ) ≤ z α₀ := hX_sum ▸ hHalf
      refine ⟨mkBary3 (mk {α₀}) (mk {α₀, β₀}) (mk {α₀, β₁})
          (z α₀ - z β₀ - z β₁) (2 * z β₀) (2 * z β₁),
        hMkBary3_mem _ _ _ _ _ _ (by linarith) (by linarith [hz.1 β₀]) (by linarith [hz.1 β₁])
          (by linarith), ?_⟩
      funext i
      rw [hIota_mkBary3, hTermSing ha0X,
        hTermPair ht_F ha0_t ha0X hb0_t hb0X,
        hTermPair ht_F ha0_t ha0X hb1_t hb1X]
      by_cases hi0 : i = α₀
      · subst hi0; simp [hab0, hab1]; ring
      · by_cases hi1 : i = β₀
        · subst hi1; simp [Ne.symm hab0, hb01]
        · by_cases hi2 : i = β₁
          · subst hi2; simp [Ne.symm hab1, Ne.symm hb01]
          · have hiF : i ∉ F := by simp [hF, hi0, hi1, hi2]
            simp [hi0, hi1, hi2, hz.2.2 i hiF]

  have hTpl21_hi : ∀ {t_F} (_ht_F : t_F ∈ K'.tets) {F : Finset (Fin K'.n)} {z : Fin K'.n → ℝ},
      z ∈ simplexCarrier K'.n F →
      ∀ {α₀ α₁ β₀ : Fin K'.n},
      α₀ ∈ tetFinset t_F → α₀ ∈ X₀ →
      α₁ ∈ tetFinset t_F → α₁ ∈ X₀ →
      β₀ ∈ tetFinset t_F → β₀ ∉ X₀ →
      α₀ ≠ α₁ → F = {α₀, α₁, β₀} → z β₀ ≤ z α₁ →
      let fb : Finset (Fin V.n) := {mk {α₀}, mk {α₁}, mk {α₁, β₀}}
      fb.card = 3 ∧ fb.biUnion vSupp = F ∧
      ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro t_F ht_F F z hz α₀ α₁ β₀ ha0_t ha0X ha1_t ha1X hb0_t hb0X ha01 hF hle
    dsimp only
    have hab0 : α₀ ≠ β₀ := fun h => hb0X (h ▸ ha0X)
    have hab1 : α₁ ≠ β₀ := fun h => hb0X (h ▸ ha1X)
    have hu01 := hmk_sing_ne_sing ha0X ha1X ha01
    have hu02 := hmk_sing_ne_pair ht_F ha0X ha1_t ha1X hb0_t hb0X
    have hu12 := hmk_sing_ne_pair ht_F ha1X ha1_t ha1X hb0_t hb0X
    refine ⟨hCard3V hu01 hu02 hu12, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hvSupp_mk (hSing_mem ha0X),
        hvSupp_mk (hSing_mem ha1X),
        hvSupp_mk (hPair_mem ht_F ha1_t ha1X hb0_t hb0X), hF]
      tauto
    · have hsum := hSum3Simp hz ha01 hab0 hab1 hF
      refine ⟨mkBary3 (mk {α₀}) (mk {α₁}) (mk {α₁, β₀})
          (z α₀) (z α₁ - z β₀) (2 * z β₀),
        hMkBary3_mem _ _ _ _ _ _ (hz.1 α₀) (by linarith) (by linarith [hz.1 β₀]) (by linarith), ?_⟩
      funext i
      rw [hIota_mkBary3, hTermSing ha0X, hTermSing ha1X,
        hTermPair ht_F ha1_t ha1X hb0_t hb0X]
      by_cases hi0 : i = α₀
      · subst hi0; simp [ha01, hab0]
      · by_cases hi1 : i = α₁
        · subst hi1; simp [Ne.symm ha01, hab1]
        · by_cases hi2 : i = β₀
          · subst hi2; simp [Ne.symm hab0, Ne.symm hab1]
          · have hiF : i ∉ F := by simp [hF, hi0, hi1, hi2]
            simp [hi0, hi1, hi2, hz.2.2 i hiF]

  have hTpl21_lo : ∀ {t_F} (_ht_F : t_F ∈ K'.tets) {F : Finset (Fin K'.n)} {z : Fin K'.n → ℝ},
      z ∈ simplexCarrier K'.n F →
      (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, z a →
      ∀ {α₀ α₁ β₀ : Fin K'.n},
      α₀ ∈ tetFinset t_F → α₀ ∈ X₀ →
      α₁ ∈ tetFinset t_F → α₁ ∈ X₀ →
      β₀ ∈ tetFinset t_F → β₀ ∉ X₀ →
      α₀ ≠ α₁ → F = {α₀, α₁, β₀} → z α₁ ≤ z β₀ →
      let fb : Finset (Fin V.n) := {mk {α₀}, mk {α₀, β₀}, mk {α₁, β₀}}
      fb.card = 3 ∧ fb.biUnion vSupp = F ∧
      ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro t_F ht_F F z hz hHalf α₀ α₁ β₀ ha0_t ha0X ha1_t ha1X hb0_t hb0X ha01 hF hle
    dsimp only
    have hab0 : α₀ ≠ β₀ := fun h => hb0X (h ▸ ha0X)
    have hab1 : α₁ ≠ β₀ := fun h => hb0X (h ▸ ha1X)
    have hu01 := hmk_sing_ne_pair ht_F ha0X ha0_t ha0X hb0_t hb0X
    have hu02 := hmk_sing_ne_pair ht_F ha0X ha1_t ha1X hb0_t hb0X
    have hu12 := hmk_pair_ne_pair ht_F ha0_t ha0X hb0_t hb0X ha1_t ha1X hb0_t hb0X (Or.inl ha01)
    refine ⟨hCard3V hu01 hu02 hu12, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hvSupp_mk (hSing_mem ha0X),
        hvSupp_mk (hPair_mem ht_F ha0_t ha0X hb0_t hb0X),
        hvSupp_mk (hPair_mem ht_F ha1_t ha1X hb0_t hb0X), hF]
      tauto
    · have hsum := hSum3Simp hz ha01 hab0 hab1 hF
      have hX_sum : (∑ a ∈ X₀, z a) = z α₀ + z α₁ := by
        rw [← Finset.sum_subset (show ({α₀, α₁} : Finset (Fin K'.n)) ⊆ X₀ by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha0X
          · rw [Finset.mem_singleton.mp hx']; exact ha1X)]
        · exact Finset.sum_pair ha01
        · intro a haX hna
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna
          refine hz.2.2 a ?_
          rw [hF]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hna.1, hna.2, fun h => hb0X (h ▸ haX)⟩
      have hza01_ge : (1 / 2 : ℝ) ≤ z α₀ + z α₁ := hX_sum ▸ hHalf
      refine ⟨mkBary3 (mk {α₀}) (mk {α₀, β₀}) (mk {α₁, β₀})
          (z α₀ + z α₁ - z β₀) (2 * (z β₀ - z α₁)) (2 * z α₁),
        hMkBary3_mem _ _ _ _ _ _ (by linarith) (by linarith) (by linarith [hz.1 α₁]) (by linarith),
        ?_⟩
      funext i
      rw [hIota_mkBary3, hTermSing ha0X,
        hTermPair ht_F ha0_t ha0X hb0_t hb0X,
        hTermPair ht_F ha1_t ha1X hb0_t hb0X]
      by_cases hi0 : i = α₀
      · subst hi0; simp [ha01, hab0]
      · by_cases hi1 : i = α₁
        · subst hi1; simp [Ne.symm ha01, hab1]
        · by_cases hi2 : i = β₀
          · subst hi2; simp [Ne.symm hab0, Ne.symm hab1]
          · have hiF : i ∉ F := by simp [hF, hi0, hi1, hi2]
            simp [hi0, hi1, hi2, hz.2.2 i hiF]

  have hFilterMapOrient : ∀ {n : ℕ} (pos : Fin n → R3)
      (raw : List (Fin n × Fin n × Fin n × Fin n)) (fb : Finset (Fin n)),
      ((raw.map (truncNhdOrientTet pos)).filter
        (fun t => decide (fb ⊆ tetFinset t))).length =
      (raw.filter (fun q => decide (fb ⊆ tetFinset q))).length := by
    intro n pos raw fb
    induction raw with
    | nil => rfl
    | cons q qs ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons, htet_orient]
      split_ifs <;> simp [ih]

  have hBdryLift : ∀ (F : Finset (Fin K'.n)) (z : Fin K'.n → ℝ),
      K'.isBdryFace F → z ∈ simplexCarrier K'.n F →
      (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, z a →
      ∃ fb : Finset (Fin V.n),
        V.isBdryFace fb ∧ fb.biUnion vSupp = F ∧
        ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro F z ⟨hF_card, hF_len⟩ hz hHalf
    obtain ⟨t_F, hFilt_tF⟩ := List.length_eq_one_iff.mp hF_len
    have ht_F_mem_flt : t_F ∈ K'.tets.filter (fun t => decide (F ⊆ tetFinset t)) := by
      rw [hFilt_tF]; exact List.mem_singleton_self t_F
    rw [List.mem_filter] at ht_F_mem_flt
    have ht_F : t_F ∈ K'.tets := ht_F_mem_flt.1
    have hF_sub : F ⊆ tetFinset t_F := of_decide_eq_true ht_F_mem_flt.2
    have hCard_tF : (tetFinset t_F).card = 4 := hTetCard4 ht_F
    have hSdiff_card : (tetFinset t_F \ F).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hF_sub
      omega
    obtain ⟨x, hx_sdiff⟩ := Finset.card_eq_one.mp hSdiff_card
    have hx_mem_sdiff : x ∈ tetFinset t_F \ F := by
      rw [hx_sdiff]; exact Finset.mem_singleton_self x
    rw [Finset.mem_sdiff] at hx_mem_sdiff
    have hx_in_tF : x ∈ tetFinset t_F := hx_mem_sdiff.1
    have hMemF_iff : ∀ y : Fin K'.n, y ∈ F ↔ y ∈ tetFinset t_F ∧ y ≠ x := by
      intro y
      constructor
      · intro hy
        exact ⟨hF_sub hy, fun hyx => hx_mem_sdiff.2 (hyx ▸ hy)⟩
      · rintro ⟨hy_tF, hy_ne⟩
        by_contra hy_not
        have hy_sd : y ∈ tetFinset t_F \ F := Finset.mem_sdiff.mpr ⟨hy_tF, hy_not⟩
        rw [hx_sdiff, Finset.mem_singleton] at hy_sd
        exact hy_ne hy_sd

    have hF_of_tet4 : ∀ {v₀ v₁ v₂ v₃ : Fin K'.n},
        (∀ y, y ∈ tetFinset t_F ↔ y = v₀ ∨ y = v₁ ∨ y = v₂ ∨ y = v₃) →
        v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        (x = v₀ ∧ F = {v₁, v₂, v₃}) ∨ (x = v₁ ∧ F = {v₀, v₂, v₃}) ∨
        (x = v₂ ∧ F = {v₀, v₁, v₃}) ∨ (x = v₃ ∧ F = {v₀, v₁, v₂}) := by
      intro v₀ v₁ v₂ v₃ hTF h01 h02 h03 h12 h13 h23
      rcases (hTF x).mp hx_in_tF with rfl | rfl | rfl | rfl
      · refine Or.inl ⟨rfl, ?_⟩
        ext y; rw [hMemF_iff, hTF]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), Ne.symm h01⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Ne.symm h02⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Ne.symm h03⟩
      · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        ext y; rw [hMemF_iff, hTF]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, h01⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Ne.symm h12⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Ne.symm h13⟩
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
        ext y; rw [hMemF_iff, hTF]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, h02⟩
          · exact ⟨Or.inr (Or.inl rfl), h12⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Ne.symm h23⟩
      · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
        ext y; rw [hMemF_iff, hTF]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hne
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, h03⟩
          · exact ⟨Or.inr (Or.inl rfl), h13⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h23⟩

    let emitV (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :
        List (Fin V.n × Fin V.n × Fin V.n × Fin V.n) :=
      truncNhdTetEmit m K' f' t
    have hV_flt_len : ∀ fb : Finset (Fin V.n), fb.biUnion vSupp = F →
        (V.tets.filter (fun t => decide (fb ⊆ tetFinset t))).length =
        ((emitV t_F).filter (fun t => decide (fb ⊆ tetFinset t))).length := by
      intro fb hSupp
      refine hFlatMapFilterUnique K'.tets (fun t => decide (F ⊆ tetFinset t))
        emitV (fun t => decide (fb ⊆ tetFinset t)) ?_ t_F hFilt_tF
      intro t ht t_V ht_emit hq
      have hfb_sub : fb ⊆ tetFinset t_V := of_decide_eq_true hq
      refine decide_eq_true ?_
      rw [← hSupp]
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨u, hu, hiu⟩
      exact hEmitSupp t ht t_V ht_emit (Finset.mem_biUnion.mpr ⟨u, hfb_sub hu, hiu⟩)

    have hTF_mem : ∀ y, y ∈ tetFinset t_F ↔ y ∈ mkLA t_F ∨ y ∈ mkLB t_F := by
      intro y; rw [hMemLA, hMemLB]; by_cases hy : y ∈ X₀ <;> tauto
    have hLen4 : (mkLA t_F).length + (mkLB t_F).length = 4 := by
      rw [hLenLAB, hCard_tF]
    have hLA_pair := hPairLA t_F
    have hLB_pair := hPairLB t_F

    rcases hLA_eq : mkLA t_F with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, tlA⟩⟩⟩⟩⟩
    · exfalso
      have hX_zero : (∑ a ∈ X₀, z a) = 0 := by
        refine Finset.sum_eq_zero fun a haX => hz.2.2 a fun haF => ?_
        have haLA : a ∈ mkLA t_F := (hMemLA t_F a).mpr ⟨hF_sub haF, haX⟩
        rw [hLA_eq] at haLA; simp at haLA
      linarith
    · 
      rcases hLB_eq : mkLB t_F with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4
      · rw [hLB_eq] at hLB_pair
        obtain ⟨hb01, hb02, hb12⟩ := hPair3 hLB_pair
        have ha0_in : a₀ ∈ tetFinset t_F ∧ a₀ ∈ X₀ := (hMemLA t_F a₀).mp (by rw [hLA_eq]; simp)
        have hb0_in : b₀ ∈ tetFinset t_F ∧ b₀ ∉ X₀ := (hMemLB t_F b₀).mp (by rw [hLB_eq]; simp)
        have hb1_in : b₁ ∈ tetFinset t_F ∧ b₁ ∉ X₀ := (hMemLB t_F b₁).mp (by rw [hLB_eq]; simp)
        have hb2_in : b₂ ∈ tetFinset t_F ∧ b₂ ∉ X₀ := (hMemLB t_F b₂).mp (by rw [hLB_eq]; simp)
        have hab0 : a₀ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha0_in.2)
        have hab1 : a₀ ≠ b₁ := fun h => hb1_in.2 (h ▸ ha0_in.2)
        have hab2 : a₀ ≠ b₂ := fun h => hb2_in.2 (h ▸ ha0_in.2)
        have hTF4 : ∀ y, y ∈ tetFinset t_F ↔ y = a₀ ∨ y = b₀ ∨ y = b₁ ∨ y = b₂ := by
          intro y; rw [hTF_mem, hLA_eq, hLB_eq]; simp
        have hEmit_eq : emitV t_F =
            [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})].map
              (truncNhdOrientTet V.pos) := by
          change truncNhdTetEmit m K' f' t_F = _
          unfold truncNhdTetEmit
          change (match mkLA t_F, mkLB t_F with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] => _
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => []).map _ = _
          rw [hLA_eq, hLB_eq]; rfl
        rcases hF_of_tet4 hTF4 hab0 hab1 hab2 (ne_of_lt hb01) (ne_of_lt hb02) (ne_of_lt hb12) with
            ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩
        · exfalso
          have hX_zero : (∑ a ∈ X₀, z a) = 0 := by
            refine Finset.sum_eq_zero fun a haX => hz.2.2 a ?_
            rw [hF_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hb0_in.2 (h ▸ haX), fun h => hb1_in.2 (h ▸ haX),
              fun h => hb2_in.2 (h ▸ haX)⟩
          linarith
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl12 ht_F hz hHalf ha0_in.1 ha0_in.2
            hb1_in.1 hb1_in.2 hb2_in.1 hb2_in.2 (ne_of_lt hb12) hF_eq
          refine ⟨{mk {a₀}, mk {a₀, b₁}, mk {a₀, b₂}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen1 _ _ (hSub34_023 _ _ _ _)
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl12 ht_F hz hHalf ha0_in.1 ha0_in.2
            hb0_in.1 hb0_in.2 hb2_in.1 hb2_in.2 (ne_of_lt hb02) hF_eq
          refine ⟨{mk {a₀}, mk {a₀, b₀}, mk {a₀, b₂}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen1 _ _ (hSub34_013 _ _ _ _)
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl12 ht_F hz hHalf ha0_in.1 ha0_in.2
            hb0_in.1 hb0_in.2 hb1_in.1 hb1_in.2 (ne_of_lt hb01) hF_eq
          refine ⟨{mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen1 _ _ (hSub34_012 _ _ _ _)
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4; omega
    · 
      rcases hLB_eq : mkLB t_F with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlB⟩⟩⟩
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4
      · rw [hLA_eq] at hLA_pair
        rw [hLB_eq] at hLB_pair
        have ha01 : a₀ < a₁ := hPair2 hLA_pair
        have hb01 : b₀ < b₁ := hPair2 hLB_pair
        have ha0_in : a₀ ∈ tetFinset t_F ∧ a₀ ∈ X₀ := (hMemLA t_F a₀).mp (by rw [hLA_eq]; simp)
        have ha1_in : a₁ ∈ tetFinset t_F ∧ a₁ ∈ X₀ := (hMemLA t_F a₁).mp (by rw [hLA_eq]; simp)
        have hb0_in : b₀ ∈ tetFinset t_F ∧ b₀ ∉ X₀ := (hMemLB t_F b₀).mp (by rw [hLB_eq]; simp)
        have hb1_in : b₁ ∈ tetFinset t_F ∧ b₁ ∉ X₀ := (hMemLB t_F b₁).mp (by rw [hLB_eq]; simp)
        have hab00 : a₀ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha0_in.2)
        have hab01 : a₀ ≠ b₁ := fun h => hb1_in.2 (h ▸ ha0_in.2)
        have hab10 : a₁ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha1_in.2)
        have hab11 : a₁ ≠ b₁ := fun h => hb1_in.2 (h ▸ ha1_in.2)
        have hTF4 : ∀ y, y ∈ tetFinset t_F ↔ y = a₀ ∨ y = a₁ ∨ y = b₀ ∨ y = b₁ := by
          intro y; rw [hTF_mem, hLA_eq, hLB_eq]; simp [or_assoc]
        let T₁ : Fin V.n × Fin V.n × Fin V.n × Fin V.n := (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁})
        let T₂ : Fin V.n × Fin V.n × Fin V.n × Fin V.n := (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁})
        let T₃ : Fin V.n × Fin V.n × Fin V.n × Fin V.n := (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})
        have hEmit_eq : emitV t_F =
            [T₁, T₂, T₃].map (truncNhdOrientTet V.pos) := by
          change truncNhdTetEmit m K' f' t_F = _
          unfold truncNhdTetEmit
          change (match mkLA t_F, mkLB t_F with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] => _
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => []).map _ = _
          rw [hLA_eq, hLB_eq]; rfl
        have hu1_not_T1 : mk {a₁} ∉ tetFinset T₁ :=
          hNotMemTet4 (hmk_sing_ne_sing ha1_in.2 ha0_in.2 (ne_of_gt ha01))
            (hmk_sing_ne_pair ht_F ha1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_F ha1_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2)
            (hmk_sing_ne_pair ht_F ha1_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2)
        have hu1_not_T2 : mk {a₁} ∉ tetFinset T₂ :=
          hNotMemTet4 (hmk_sing_ne_sing ha1_in.2 ha0_in.2 (ne_of_gt ha01))
            (hmk_sing_ne_pair ht_F ha1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_F ha1_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_F ha1_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2)
        have hm01_not_T2 : mk {a₀, b₁} ∉ tetFinset T₂ :=
          hNotMemTet4 (hmk_sing_ne_pair ht_F ha0_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2).symm
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 (Or.inr (ne_of_gt hb01)))
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha01)))
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (Or.inl (ne_of_lt ha01)))
        have hm01_not_T3 : mk {a₀, b₁} ∉ tetFinset T₃ :=
          hNotMemTet4 (hmk_sing_ne_pair ht_F ha0_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2).symm
            (hmk_sing_ne_pair ht_F ha1_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2).symm
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha01)))
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (Or.inl (ne_of_lt ha01)))
        have hm10_not_T1 : mk {a₁, b₀} ∉ tetFinset T₁ :=
          hNotMemTet4 (hmk_sing_ne_pair ht_F ha0_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_pair_ne_pair ht_F ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_gt ha01)))
            (hmk_pair_ne_pair ht_F ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 ha0_in.1 ha0_in.2 hb1_in.1 hb1_in.2 (Or.inl (ne_of_gt ha01)))
            (hmk_pair_ne_pair ht_F ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (Or.inr (ne_of_lt hb01)))
        have hm00_not_T3 : mk {a₀, b₀} ∉ tetFinset T₃ :=
          hNotMemTet4 (hmk_sing_ne_pair ht_F ha0_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_sing_ne_pair ht_F ha1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha01)))
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (Or.inl (ne_of_lt ha01)))
        rcases hF_of_tet4 hTF4 (ne_of_lt ha01) hab00 hab01 hab10 hab11 (ne_of_lt hb01) with
            ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl12 ht_F hz hHalf ha1_in.1 ha1_in.2
            hb0_in.1 hb0_in.2 hb1_in.1 hb1_in.2 (ne_of_lt hb01) hF_eq
          refine ⟨{mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen3_3 T₁ T₂ T₃ _
            (fun h => hu1_not_T1 (h (hMem3_0 _ _ _)))
            (fun h => hu1_not_T2 (h (hMem3_0 _ _ _)))
            (hSub34_123 _ _ _ _)
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl12 ht_F hz hHalf ha0_in.1 ha0_in.2
            hb0_in.1 hb0_in.2 hb1_in.1 hb1_in.2 (ne_of_lt hb01) hF_eq
          refine ⟨{mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen3_1 T₁ T₂ T₃ _
            (hSub34_012 _ _ _ _)
            (fun h => hm01_not_T2 (h (hMem3_2 _ _ _)))
            (fun h => hm01_not_T3 (h (hMem3_2 _ _ _)))
        · rcases le_total (z b₁) (z a₁) with hle | hle
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_hi ht_F hz ha0_in.1 ha0_in.2
              ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (ne_of_lt ha01) hF_eq hle
            refine ⟨{mk {a₀}, mk {a₁}, mk {a₁, b₁}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_3 T₁ T₂ T₃ _
              (fun h => hu1_not_T1 (h (hMem3_1 _ _ _)))
              (fun h => hu1_not_T2 (h (hMem3_1 _ _ _)))
              (hSub34_013 _ _ _ _)
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_lo ht_F hz hHalf ha0_in.1 ha0_in.2
              ha1_in.1 ha1_in.2 hb1_in.1 hb1_in.2 (ne_of_lt ha01) hF_eq hle
            refine ⟨{mk {a₀}, mk {a₀, b₁}, mk {a₁, b₁}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_1 T₁ T₂ T₃ _
              (hSub34_023 _ _ _ _)
              (fun h => hm01_not_T2 (h (hMem3_1 _ _ _)))
              (fun h => hm01_not_T3 (h (hMem3_1 _ _ _)))
        · rcases le_total (z b₀) (z a₁) with hle | hle
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_hi ht_F hz ha0_in.1 ha0_in.2
              ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (ne_of_lt ha01) hF_eq hle
            refine ⟨{mk {a₀}, mk {a₁}, mk {a₁, b₀}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_3 T₁ T₂ T₃ _
              (fun h => hu1_not_T1 (h (hMem3_1 _ _ _)))
              (fun h => hu1_not_T2 (h (hMem3_1 _ _ _)))
              (hSub34_012 _ _ _ _)
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_lo ht_F hz hHalf ha0_in.1 ha0_in.2
              ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (ne_of_lt ha01) hF_eq hle
            refine ⟨{mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_2 T₁ T₂ T₃ _
              (fun h => hm10_not_T1 (h (hMem3_2 _ _ _)))
              (hSub34_012 _ _ _ _)
              (fun h => hm00_not_T3 (h (hMem3_1 _ _ _)))
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4; omega
    · 
      rcases hLB_eq : mkLB t_F with _ | ⟨b₀, _ | ⟨b₁, tlB⟩⟩
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4
      · rw [hLA_eq] at hLA_pair
        obtain ⟨ha01, ha02, ha12⟩ := hPair3 hLA_pair
        have ha0_in : a₀ ∈ tetFinset t_F ∧ a₀ ∈ X₀ := (hMemLA t_F a₀).mp (by rw [hLA_eq]; simp)
        have ha1_in : a₁ ∈ tetFinset t_F ∧ a₁ ∈ X₀ := (hMemLA t_F a₁).mp (by rw [hLA_eq]; simp)
        have ha2_in : a₂ ∈ tetFinset t_F ∧ a₂ ∈ X₀ := (hMemLA t_F a₂).mp (by rw [hLA_eq]; simp)
        have hb0_in : b₀ ∈ tetFinset t_F ∧ b₀ ∉ X₀ := (hMemLB t_F b₀).mp (by rw [hLB_eq]; simp)
        have hab00 : a₀ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha0_in.2)
        have hab10 : a₁ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha1_in.2)
        have hab20 : a₂ ≠ b₀ := fun h => hb0_in.2 (h ▸ ha2_in.2)
        have hTF4 : ∀ y, y ∈ tetFinset t_F ↔ y = a₀ ∨ y = a₁ ∨ y = a₂ ∨ y = b₀ := by
          intro y; rw [hTF_mem, hLA_eq, hLB_eq]; simp [or_assoc]
        let P₁ : Fin V.n × Fin V.n × Fin V.n × Fin V.n := (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀})
        let P₂ : Fin V.n × Fin V.n × Fin V.n × Fin V.n := (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀})
        let P₃ : Fin V.n × Fin V.n × Fin V.n × Fin V.n := (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})
        have hEmit_eq : emitV t_F =
            [P₁, P₂, P₃].map (truncNhdOrientTet V.pos) := by
          change truncNhdTetEmit m K' f' t_F = _
          unfold truncNhdTetEmit
          change (match mkLA t_F, mkLB t_F with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] => _
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => []).map _ = _
          rw [hLA_eq, hLB_eq]; rfl
        have hu2_not_P2 : mk {a₂} ∉ tetFinset P₂ :=
          hNotMemTet4 (hmk_sing_ne_sing ha2_in.2 ha0_in.2 (ne_of_gt ha02))
            (hmk_sing_ne_sing ha2_in.2 ha1_in.2 (ne_of_gt ha12))
            (hmk_sing_ne_pair ht_F ha2_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_F ha2_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2)
        have hu2_not_P3 : mk {a₂} ∉ tetFinset P₃ :=
          hNotMemTet4 (hmk_sing_ne_sing ha2_in.2 ha0_in.2 (ne_of_gt ha02))
            (hmk_sing_ne_pair ht_F ha2_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_F ha2_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_F ha2_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2)
        have hu1_not_P3 : mk {a₁} ∉ tetFinset P₃ :=
          hNotMemTet4 (hmk_sing_ne_sing ha1_in.2 ha0_in.2 (ne_of_gt ha01))
            (hmk_sing_ne_pair ht_F ha1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_F ha1_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2)
            (hmk_sing_ne_pair ht_F ha1_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2)
        have hm1_not_P1 : mk {a₁, b₀} ∉ tetFinset P₁ :=
          hNotMemTet4 (hmk_sing_ne_pair ht_F ha0_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_sing_ne_pair ht_F ha1_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_sing_ne_pair ht_F ha2_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_pair_ne_pair ht_F ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha12)))
        have hm0_not_P1 : mk {a₀, b₀} ∉ tetFinset P₁ :=
          hNotMemTet4 (hmk_sing_ne_pair ht_F ha0_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_sing_ne_pair ht_F ha1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_sing_ne_pair ht_F ha2_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha02)))
        have hm0_not_P2 : mk {a₀, b₀} ∉ tetFinset P₂ :=
          hNotMemTet4 (hmk_sing_ne_pair ht_F ha0_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_sing_ne_pair ht_F ha1_in.2 ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2).symm
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha01)))
            (hmk_pair_ne_pair ht_F ha0_in.1 ha0_in.2 hb0_in.1 hb0_in.2 ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (Or.inl (ne_of_lt ha02)))
        rcases hF_of_tet4 hTF4 (ne_of_lt ha01) (ne_of_lt ha02) hab00 (ne_of_lt ha12) hab10 hab20 with
            ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩
        · rcases le_total (z b₀) (z a₂) with hle | hle
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_hi ht_F hz ha1_in.1 ha1_in.2
              ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (ne_of_lt ha12) hF_eq hle
            refine ⟨{mk {a₁}, mk {a₂}, mk {a₂, b₀}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_1 P₁ P₂ P₃ _
              (hSub34_123 _ _ _ _)
              (fun h => hu2_not_P2 (h (hMem3_1 _ _ _)))
              (fun h => hu2_not_P3 (h (hMem3_1 _ _ _)))
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_lo ht_F hz hHalf ha1_in.1 ha1_in.2
              ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (ne_of_lt ha12) hF_eq hle
            refine ⟨{mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_2 P₁ P₂ P₃ _
              (fun h => hm1_not_P1 (h (hMem3_1 _ _ _)))
              (hSub34_123 _ _ _ _)
              (fun h => hu1_not_P3 (h (hMem3_0 _ _ _)))
        · rcases le_total (z b₀) (z a₂) with hle | hle
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_hi ht_F hz ha0_in.1 ha0_in.2
              ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (ne_of_lt ha02) hF_eq hle
            refine ⟨{mk {a₀}, mk {a₂}, mk {a₂, b₀}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_1 P₁ P₂ P₃ _
              (hSub34_023 _ _ _ _)
              (fun h => hu2_not_P2 (h (hMem3_1 _ _ _)))
              (fun h => hu2_not_P3 (h (hMem3_1 _ _ _)))
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_lo ht_F hz hHalf ha0_in.1 ha0_in.2
              ha2_in.1 ha2_in.2 hb0_in.1 hb0_in.2 (ne_of_lt ha02) hF_eq hle
            refine ⟨{mk {a₀}, mk {a₀, b₀}, mk {a₂, b₀}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_3 P₁ P₂ P₃ _
              (fun h => hm0_not_P1 (h (hMem3_1 _ _ _)))
              (fun h => hm0_not_P2 (h (hMem3_1 _ _ _)))
              (hSub34_013 _ _ _ _)
        · rcases le_total (z b₀) (z a₁) with hle | hle
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_hi ht_F hz ha0_in.1 ha0_in.2
              ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (ne_of_lt ha01) hF_eq hle
            refine ⟨{mk {a₀}, mk {a₁}, mk {a₁, b₀}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_2 P₁ P₂ P₃ _
              (fun h => hm1_not_P1 (h (hMem3_2 _ _ _)))
              (hSub34_012 _ _ _ _)
              (fun h => hu1_not_P3 (h (hMem3_1 _ _ _)))
          · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl21_lo ht_F hz hHalf ha0_in.1 ha0_in.2
              ha1_in.1 ha1_in.2 hb0_in.1 hb0_in.2 (ne_of_lt ha01) hF_eq hle
            refine ⟨{mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
            rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
            exact hFltLen3_3 P₁ P₂ P₃ _
              (fun h => hm0_not_P1 (h (hMem3_1 _ _ _)))
              (fun h => hm0_not_P2 (h (hMem3_1 _ _ _)))
              (hSub34_012 _ _ _ _)
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl30 hz ha0_in.2 ha1_in.2 ha2_in.2
            (ne_of_lt ha01) (ne_of_lt ha02) (ne_of_lt ha12) hF_eq
          refine ⟨{mk {a₀}, mk {a₁}, mk {a₂}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen3_1 P₁ P₂ P₃ _
            (hSub34_012 _ _ _ _)
            (fun h => hu2_not_P2 (h (hMem3_2 _ _ _)))
            (fun h => hu2_not_P3 (h (hMem3_2 _ _ _)))
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4; omega
    · 
      rcases hLB_eq : mkLB t_F with _ | ⟨b₀, tlB⟩
      · rw [hLA_eq] at hLA_pair
        obtain ⟨ha01, ha02, ha03, ha12, ha13, ha23⟩ := hPair4 hLA_pair
        have ha0_in : a₀ ∈ tetFinset t_F ∧ a₀ ∈ X₀ := (hMemLA t_F a₀).mp (by rw [hLA_eq]; simp)
        have ha1_in : a₁ ∈ tetFinset t_F ∧ a₁ ∈ X₀ := (hMemLA t_F a₁).mp (by rw [hLA_eq]; simp)
        have ha2_in : a₂ ∈ tetFinset t_F ∧ a₂ ∈ X₀ := (hMemLA t_F a₂).mp (by rw [hLA_eq]; simp)
        have ha3_in : a₃ ∈ tetFinset t_F ∧ a₃ ∈ X₀ := (hMemLA t_F a₃).mp (by rw [hLA_eq]; simp)
        have hTF4 : ∀ y, y ∈ tetFinset t_F ↔ y = a₀ ∨ y = a₁ ∨ y = a₂ ∨ y = a₃ := by
          intro y; rw [hTF_mem, hLA_eq, hLB_eq]; simp
        have hEmit_eq : emitV t_F =
            [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})].map
              (truncNhdOrientTet V.pos) := by
          change truncNhdTetEmit m K' f' t_F = _
          unfold truncNhdTetEmit
          change (match mkLA t_F, mkLB t_F with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] => _
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => []).map _ = _
          rw [hLA_eq, hLB_eq]; rfl
        rcases hF_of_tet4 hTF4 (ne_of_lt ha01) (ne_of_lt ha02) (ne_of_lt ha03)
            (ne_of_lt ha12) (ne_of_lt ha13) (ne_of_lt ha23) with
            ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩ | ⟨_, hF_eq⟩
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl30 hz ha1_in.2 ha2_in.2 ha3_in.2
            (ne_of_lt ha12) (ne_of_lt ha13) (ne_of_lt ha23) hF_eq
          refine ⟨{mk {a₁}, mk {a₂}, mk {a₃}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen1 _ _ (hSub34_123 _ _ _ _)
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl30 hz ha0_in.2 ha2_in.2 ha3_in.2
            (ne_of_lt ha02) (ne_of_lt ha03) (ne_of_lt ha23) hF_eq
          refine ⟨{mk {a₀}, mk {a₂}, mk {a₃}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen1 _ _ (hSub34_023 _ _ _ _)
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl30 hz ha0_in.2 ha1_in.2 ha3_in.2
            (ne_of_lt ha01) (ne_of_lt ha03) (ne_of_lt ha13) hF_eq
          refine ⟨{mk {a₀}, mk {a₁}, mk {a₃}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen1 _ _ (hSub34_013 _ _ _ _)
        · obtain ⟨hcard, hsupp, hw₀⟩ := hTpl30 hz ha0_in.2 ha1_in.2 ha2_in.2
            (ne_of_lt ha01) (ne_of_lt ha02) (ne_of_lt ha12) hF_eq
          refine ⟨{mk {a₀}, mk {a₁}, mk {a₂}}, ⟨hcard, ?_⟩, hsupp, hw₀⟩
          rw [hV_flt_len _ hsupp, hEmit_eq, hFilterMapOrient]
          exact hFltLen1 _ _ (hSub34_012 _ _ _ _)
      · rw [hLA_eq, hLB_eq] at hLen4; simp at hLen4
    · rw [hLA_eq] at hLen4; simp at hLen4; omega

  
  have hOldBdry_imp : ∀ fb : Finset (Fin (truncNhdVertCard m K' f')),
      fb ∈ truncNhdOldBdry m K' f' → fb.biUnion vSupp ∈ K'.oldBdry := by
    intro fb hmem
    unfold truncNhdOldBdry at hmem
    dsimp only at hmem
    rw [Finset.mem_toList, Finset.mem_filter] at hmem
    exact hmem.2.2.2

  have hBdrySubV : V.bdryCarrier ⊆ V.carrier := by
    rintro w ⟨fb, ⟨_, hlen⟩, hw_fb⟩
    cases hL : V.tets.filter (fun t => decide (fb ⊆ tetFinset t)) with
    | nil => rw [hL] at hlen; simp at hlen
    | cons t_V rest =>
      have ht_mem : t_V ∈ V.tets.filter (fun t => decide (fb ⊆ tetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      exact ⟨t_V, ht_mem.1, hSimpMono (of_decide_eq_true ht_mem.2) hw_fb⟩

  have hStarInj : ∀ v : Fin V.n, Set.InjOn V.geomMap (V.closedStar v) := by
    intro v w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨a₀, hMapsStar⟩ := hStarMap v
    have hK_eq : K'.geomMap (ι₂ w₁) = K'.geomMap (ι₂ w₂) := by
      rw [hGeom w₁, hGeom w₂, hEq]
    have hι_eq : ι₂ w₁ = ι₂ w₂ :=
      hValid.2.2.2.2.1 a₀ (hMapsStar hw₁) (hMapsStar hw₂) hK_eq
    rcases hw₁ with ⟨t₁, ht₁, _, hw₁'⟩
    rcases hw₂ with ⟨t₂, ht₂, _, hw₂'⟩
    exact hInj_ι ⟨t₁, ht₁, hw₁'⟩ ⟨t₂, ht₂, hw₂'⟩ hι_eq

  refine ⟨hStarInj, ?_, hInj_ι, hGeom, hTetMap, ?_, ?_⟩
  · rintro w ⟨t_V, ht_V, hw_tV⟩
    obtain ⟨t_K, ht_K, hSub⟩ := hTetMap t_V ht_V
    exact ⟨t_K, ht_K, hSub (Set.mem_image_of_mem ι₂ hw_tV)⟩
  · rintro w hw ⟨F, hBdry_F, hz_F⟩
    rcases hw with ⟨t_V, ht_V, hw_tV⟩
    have hHalf : (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, ι₂ w a := (hSimpHalf (tetFinset t_V) w hw_tV).2
    obtain ⟨fb, hBdry_fb, _, w₀, hw₀_fb, hw₀_eq⟩ := hBdryLift F (ι₂ w) hBdry_F hz_F hHalf
    have hw₀_carr : w₀ ∈ V.carrier := hBdrySubV ⟨fb, hBdry_fb, hw₀_fb⟩
    have hww₀ : w₀ = w := hInj_ι hw₀_carr ⟨t_V, ht_V, hw_tV⟩ hw₀_eq
    exact ⟨fb, hBdry_fb, hww₀ ▸ hw₀_fb⟩
  · intro w hw_bdry hw_not_new
    refine ⟨?_, ?_⟩
    · rcases hw_bdry with ⟨fb, hBdry_fb, hw_fb⟩
      have hfb_old : fb ∈ V.oldBdry := by
        by_contra hNotOld
        exact hw_not_new ⟨fb, hBdry_fb, hNotOld, hw_fb⟩
      have hF_old : fb.biUnion vSupp ∈ K'.oldBdry := hOldBdry_imp fb hfb_old
      exact ⟨fb.biUnion vSupp, (hValid.2.2.2.2.2.2.2.2.2.2 _ hF_old).1,
        (hSimpHalf fb w hw_fb).1⟩
    · rintro ⟨F', hBdry_F', hNotOld_F', hz_F'⟩
      have hw_carr : w ∈ V.carrier := hBdrySubV hw_bdry
      rcases hw_carr with ⟨t_V, ht_V, hw_tV⟩
      have hHalf : (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, ι₂ w a := (hSimpHalf (tetFinset t_V) w hw_tV).2
      obtain ⟨fb', hBdry_fb', hSupp_fb', w₀, hw₀_fb', hw₀_eq⟩ :=
        hBdryLift F' (ι₂ w) hBdry_F' hz_F' hHalf
      have hw₀_carr : w₀ ∈ V.carrier := hBdrySubV ⟨fb', hBdry_fb', hw₀_fb'⟩
      have hww₀ : w₀ = w := hInj_ι hw₀_carr ⟨t_V, ht_V, hw_tV⟩ hw₀_eq
      have hw_fb' : w ∈ simplexCarrier V.n fb' := hww₀ ▸ hw₀_fb'
      have hfb'_not_old : fb' ∉ V.oldBdry := fun hOld =>
        hNotOld_F' (hSupp_fb' ▸ hOldBdry_imp fb' hOld)
      exact hw_not_new ⟨fb', hBdry_fb', hfb'_not_old, hw_fb'⟩

