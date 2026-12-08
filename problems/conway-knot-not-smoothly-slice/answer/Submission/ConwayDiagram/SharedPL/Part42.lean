import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part38
import Submission.ConwayDiagram.SharedPL.Part41

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem trunc_nhd_grid_disk_and_cochain_ext : ∀ (M O_B : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
      IsValidCombMan3 M K' →
      IsValidGridDiskMap M O_B m K' f' →
      (∀ t ∈ K'.tets, ∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t,
        (∃ u : GridVert m, f' u = a) →
        (∃ v : GridVert m, f' v = b) →
        IsGridEdge f' a b) →
      let V := truncNhdCombMan m K' f'
      let f_V := truncNhdDiskMap m K' f'
      IsValidGridDiskMap M O_B m V f_V ∧
      gridSingComplexity m f_V = gridSingComplexity m f' ∧
      (∀ ε : Fin V.n → Fin V.n → ZMod 2,
        IsZMod2Cocycle1 V ε →
        (∃ s_X : Fin V.n → ZMod 2, ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a) →
        ∃ φ : Fin V.n → ZMod 2,
          ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u) :=
by
  intro M O_B m K' f' hValid hDisk hFull V f_V
  let nV : ℕ := truncNhdVertCard m K' f'
  let f_V' : GridVert m → Fin nV := fun u => truncNhdMkVert m K' f' {f' u}
  let X₀ : Finset (Fin K'.n) := truncNhdX0 m K' f'
  let 𝒱 : Finset (Finset (Fin K'.n)) := truncNhdVertFinset m K' f'
  let vSupp : Fin nV → Finset (Fin K'.n) := truncNhdVertSupp m K' f'
  let mk : Finset (Fin K'.n) → Fin nV := truncNhdMkVert m K' f'
  let fSupp : Finset (Fin nV) → Finset (Fin K'.n) := fun fb => fb.biUnion vSupp

  
  have hvSupp_mem : ∀ w : Fin nV, vSupp w ∈ 𝒱 :=
    fun w => ((truncNhdVertEquiv m K' f').symm w).2
  have hvSupp_inj : Function.Injective vSupp :=
    fun _ _ h => (truncNhdVertEquiv m K' f').symm.injective (Subtype.ext h)
  have hvSupp_mk : ∀ {s : Finset (Fin K'.n)}, s ∈ 𝒱 → vSupp (mk s) = s := by
    intro s hs
    dsimp only [vSupp, mk, truncNhdVertSupp, truncNhdMkVert]
    rw [dif_pos hs, Equiv.symm_apply_apply]
  have hmem_sgl : ∀ {a : Fin K'.n}, a ∈ X₀ → ({a} : Finset (Fin K'.n)) ∈ 𝒱 :=
    fun ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hmem_pair : ∀ {a b : Fin K'.n}, a ∈ X₀ → b ∉ X₀ →
      (∃ t ∈ K'.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t) →
      ({a, b} : Finset (Fin K'.n)) ∈ 𝒱 := by
    intro a b ha hb ht
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩, decide_eq_true ht⟩, rfl⟩)
  have hmk_ne : ∀ {s₁ s₂ : Finset (Fin K'.n)}, s₁ ∈ 𝒱 → s₂ ∈ 𝒱 → s₁ ≠ s₂ → mk s₁ ≠ mk s₂ := by
    intro s₁ s₂ h₁ h₂ hne heq
    exact hne (by rw [← hvSupp_mk h₁, ← hvSupp_mk h₂, heq])
  have hsgl_ne_sgl : ∀ {a b : Fin K'.n}, a ≠ b → ({a} : Finset (Fin K'.n)) ≠ {b} :=
    fun hab h => hab (Finset.singleton_inj.mp h)
  have hsgl_ne_pair : ∀ {x a b : Fin K'.n}, x ∈ X₀ → b ∉ X₀ →
      ({x} : Finset (Fin K'.n)) ≠ {a, b} := by
    intro x a b hx hb h
    have hb_in : b ∈ ({x} : Finset (Fin K'.n)) := by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rw [Finset.mem_singleton] at hb_in
    exact hb (hb_in ▸ hx)
  have hpair_ne_pair : ∀ {a₁ b₁ a₂ b₂ : Fin K'.n},
      a₁ ∈ X₀ → b₁ ∉ X₀ → a₂ ∈ X₀ → b₂ ∉ X₀ → (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
      ({a₁, b₁} : Finset (Fin K'.n)) ≠ {a₂, b₂} := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hne h
    have ha₁_in : a₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := h ▸ Finset.mem_insert_self a₁ _
    have hb₁_in : b₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_in hb₁_in
    have ha_eq : a₁ = a₂ := ha₁_in.resolve_right (fun heq => hb₂ (heq ▸ ha₁))
    have hb_eq : b₁ = b₂ := hb₁_in.resolve_left (fun heq => hb₁ (heq ▸ ha₂))
    rcases hne with ha | hb
    · exact ha ha_eq
    · exact hb hb_eq
  have hvSupp_card : ∀ w : Fin nV, (vSupp w).card = 1 ∨ (vSupp w).card = 2 := by
    intro w
    rcases Finset.mem_union.mp (hvSupp_mem w) with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, _, heq⟩
      rw [← heq]
      exact Or.inl (Finset.card_singleton a)
    · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hp, heq⟩
      have hp' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
      have ha : a ∈ X₀ := hp'.1
      have hb : b ∉ X₀ := (Finset.mem_sdiff.mp hp'.2).2
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      rw [← heq]
      exact Or.inr (Finset.card_pair hab)
  have htet_ori : ∀ {N : ℕ} (pos : Fin N → R3) (q : Fin N × Fin N × Fin N × Fin N),
      tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
    intro N pos q
    dsimp only [truncNhdOrientTet]
    split_ifs
    · rfl
    · ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
  have htet_card4 : ∀ {t}, t ∈ K'.tets → (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hValid.2.2.2.1 t ht
    have h01 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h02 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h03 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h12 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by dsimp only [det3Vec]; ring
      linarith
    have h13 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K'.pos t.2.2.2 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by dsimp only [det3Vec]; ring
      linarith
    have h23 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by dsimp only [det3Vec]; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]

  let sortFinset : Finset (Fin K'.n) → List (Fin K'.n) :=
    fun S => (List.finRange K'.n).filter (fun v => decide (v ∈ S))
  have hSort_pair : ∀ S, (sortFinset S).Pairwise (· < ·) :=
    fun _ => List.Pairwise.filter _ (List.pairwise_lt_finRange K'.n)
  have hSort_nodup : ∀ S, (sortFinset S).Nodup :=
    fun _ => (List.nodup_finRange K'.n).filter _
  have hSort_mem : ∀ S v, v ∈ sortFinset S ↔ v ∈ S := by
    intro S v
    simp only [sortFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hSort_len : ∀ S, (sortFinset S).length = S.card := by
    intro S
    rw [← List.toFinset_card_of_nodup (hSort_nodup S)]
    congr 1
    ext v
    simp only [List.mem_toFinset, hSort_mem]
  have heq_of_sorted : ∀ {L₁ L₂ : List (Fin K'.n)},
      L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) → (∀ v, v ∈ L₁ ↔ v ∈ L₂) → L₁ = L₂ := by
    intro L₁ L₂ hP₁ hP₂ hMem
    have hN₁ : L₁.Nodup := hP₁.imp ne_of_lt
    have hN₂ : L₂.Nodup := hP₂.imp ne_of_lt
    have hLe₁ : L₁.Pairwise (· ≤ ·) := hP₁.imp le_of_lt
    have hLe₂ : L₂.Pairwise (· ≤ ·) := hP₂.imp le_of_lt
    exact ((List.perm_ext_iff_of_nodup hN₁ hN₂).mpr hMem).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) hLe₁ hLe₂

  let rawEmit : List (Fin K'.n) → List (Fin K'.n) →
      List (Fin nV × Fin nV × Fin nV × Fin nV) := fun LA LB =>
    match LA, LB with
    | [a₀, a₁, a₂, a₃], [] =>
        [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
    | [a₀], [b₀, b₁, b₂] =>
        [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
    | [a₀, a₁, a₂], [b₀] =>
        [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
         (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
         (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
    | [a₀, a₁], [b₀, b₁] =>
        [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
         (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
         (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
    | _, _ => []

  have hemit_eq : ∀ t, truncNhdTetEmit m K' f' t =
      (rawEmit (sortFinset (tetFinset t ∩ X₀)) (sortFinset (tetFinset t \ X₀))).map
        (truncNhdOrientTet (truncNhdPos m K' f')) := by
    intro t
    have hLA : (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀)) =
        sortFinset (tetFinset t ∩ X₀) := by
      refine List.filter_congr ?_
      intro v _; simp only [Finset.mem_inter]
    have hLB : (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀)) =
        sortFinset (tetFinset t \ X₀) := by
      refine List.filter_congr ?_
      intro v _; simp only [Finset.mem_sdiff]
    dsimp only [truncNhdTetEmit]
    change (match (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀)),
                  (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀)) with
      | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
      | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
      | [a₀, a₁, a₂], [b₀] =>
          [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
           (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
           (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
      | [a₀, a₁], [b₀, b₁] =>
          [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
           (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
           (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
      | _, _ => []).map (truncNhdOrientTet (truncNhdPos m K' f')) = _
    rw [hLA, hLB]

  have hemit_filter_len : ∀ t (fb : Finset (Fin nV)),
      ((truncNhdTetEmit m K' f' t).filter (fun t_V => decide (fb ⊆ tetFinset t_V))).length =
      ((rawEmit (sortFinset (tetFinset t ∩ X₀)) (sortFinset (tetFinset t \ X₀))).filter
        (fun q => decide (fb ⊆ tetFinset q))).length := by
    intro t fb
    rw [hemit_eq t, List.filter_map, List.length_map]
    congr 2
    ext q
    simp only [Function.comp_apply, htet_ori]

  
  have hf'_in_X0 : ∀ u : GridVert m, f' u ∈ X₀ :=
    fun u => Finset.mem_image_of_mem f' (Finset.mem_univ u)
  have hvSupp_fV : ∀ u : GridVert m, vSupp (f_V' u) = {f' u} :=
    fun u => hvSupp_mk (hmem_sgl (hf'_in_X0 u))
  have hfV_inj_iff : ∀ u v : GridVert m, f_V u = f_V v ↔ f' u = f' v := by
    intro u v
    constructor
    · intro h
      have h' : f_V' u = f_V' v := h
      exact Finset.singleton_inj.mp (by rw [← hvSupp_fV u, ← hvSupp_fV v, h'])
    · intro h
      dsimp only [f_V, truncNhdDiskMap]
      rw [h]
  have hpos_fV : ∀ u : GridVert m, V.pos (f_V u) = K'.pos (f' u) := by
    intro u
    change ((vSupp (f_V' u)).card : ℝ)⁻¹ • ∑ i ∈ vSupp (f_V' u), K'.pos i = K'.pos (f' u)
    rw [hvSupp_fV u, Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]

  
  
  
  have hSingEq : gridSingComplexity m f_V = gridSingComplexity m f' := by
    unfold gridSingComplexity
    congr 1
    refine Finset.filter_congr ?_
    intro p _
    rw [hfV_inj_iff]

  have mem_tet0 : ∀ {N : ℕ} {q₀ q₁ q₂ q₃ : Fin N}, q₀ ∈ tetFinset (q₀, q₁, q₂, q₃) :=
    fun {_ q₀ _ _ _} => Finset.mem_insert_self q₀ _
  have mem_tet1 : ∀ {N : ℕ} {q₀ q₁ q₂ q₃ : Fin N}, q₁ ∈ tetFinset (q₀, q₁, q₂, q₃) :=
    fun {_ _ q₁ _ _} => Finset.mem_insert_of_mem (Finset.mem_insert_self q₁ _)
  have mem_tet2 : ∀ {N : ℕ} {q₀ q₁ q₂ q₃ : Fin N}, q₂ ∈ tetFinset (q₀, q₁, q₂, q₃) :=
    fun {_ _ _ q₂ _} => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self q₂ _))
  have mem_tet3 : ∀ {N : ℕ} {q₀ q₁ q₂ q₃ : Fin N}, q₃ ∈ tetFinset (q₀, q₁, q₂, q₃) :=
    fun {_ _ _ _ q₃} => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self q₃)))
  have mem_tri0 : ∀ {γ : Type} [DecidableEq γ] {x y z : γ}, x ∈ ({x, y, z} : Finset γ) :=
    fun {_ _ x _ _} => Finset.mem_insert_self x _
  have mem_tri1 : ∀ {γ : Type} [DecidableEq γ] {x y z : γ}, y ∈ ({x, y, z} : Finset γ) :=
    fun {_ _ _ y _} => Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
  have mem_tri2 : ∀ {γ : Type} [DecidableEq γ] {x y z : γ}, z ∈ ({x, y, z} : Finset γ) :=
    fun {_ _ _ _ z} => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))

  have hTopTet : ∀ {t}, t ∈ K'.tets → (tetFinset t ∩ X₀).Nonempty →
      ∃ t_top ∈ truncNhdTets m K' f', ∀ a ∈ tetFinset t ∩ X₀, mk {a} ∈ tetFinset t_top := by
    intro t ht hne
    have hlen4 : (sortFinset (tetFinset t ∩ X₀)).length +
        (sortFinset (tetFinset t \ X₀)).length = 4 := by
      rw [hSort_len, hSort_len, Finset.card_inter_add_card_sdiff, htet_card4 ht]
    have hposA : 0 < (sortFinset (tetFinset t ∩ X₀)).length := by
      rw [hSort_len]; exact Finset.Nonempty.card_pos hne
    have hmemA : ∀ a, a ∈ tetFinset t ∩ X₀ ↔ a ∈ sortFinset (tetFinset t ∩ X₀) :=
      fun a => (hSort_mem _ a).symm
    rcases hLA : sortFinset (tetFinset t ∩ X₀) with
        _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
      rcases hLB : sortFinset (tetFinset t \ X₀) with
        _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
    all_goals rw [hLA, hLB] at hlen4; rw [hLA] at hposA
    all_goals try (simp only [List.length_cons, List.length_nil] at hlen4 hposA; omega)
    · 
      let q := (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})
      refine ⟨truncNhdOrientTet (truncNhdPos m K' f') q, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨t, ht, by
          rw [hemit_eq t, hLA, hLB]
          exact List.mem_singleton_self _⟩
      · intro a ha; rw [hmemA, hLA] at ha; rw [htet_ori]
        simp only [List.mem_singleton] at ha; subst ha
        exact mem_tet0
    · 
      let q := (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})
      refine ⟨truncNhdOrientTet (truncNhdPos m K' f') q, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨t, ht, by
          rw [hemit_eq t, hLA, hLB]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
      · intro a ha; rw [hmemA, hLA] at ha; rw [htet_ori]
        rcases List.mem_cons.mp ha with rfl | ha1
        · exact mem_tet0
        · simp only [List.mem_singleton] at ha1; subst ha1; exact mem_tet1
    · 
      let q := (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀})
      refine ⟨truncNhdOrientTet (truncNhdPos m K' f') q, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨t, ht, by
          rw [hemit_eq t, hLA, hLB]
          exact List.mem_cons_self⟩
      · intro a ha; rw [hmemA, hLA] at ha; rw [htet_ori]
        rcases List.mem_cons.mp ha with rfl | ha1
        · exact mem_tet0
        · rcases List.mem_cons.mp ha1 with rfl | ha2
          · exact mem_tet1
          · simp only [List.mem_singleton] at ha2; subst ha2; exact mem_tet2
    · 
      let q := (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})
      refine ⟨truncNhdOrientTet (truncNhdPos m K' f') q, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨t, ht, by
          rw [hemit_eq t, hLA, hLB]
          exact List.mem_singleton_self _⟩
      · intro a ha; rw [hmemA, hLA] at ha; rw [htet_ori]
        rcases List.mem_cons.mp ha with rfl | ha1
        · exact mem_tet0
        · rcases List.mem_cons.mp ha1 with rfl | ha2
          · exact mem_tet1
          · rcases List.mem_cons.mp ha2 with rfl | ha3
            · exact mem_tet2
            · simp only [List.mem_singleton] at ha3; subst ha3; exact mem_tet3

  have hD2 : ∀ (ix iy : ℕ) (hix1 : ix + 1 < 2 * m + 1) (hiy1 : iy + 1 < 2 * m + 1),
      let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
      let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
      let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
      let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
      (∃ t ∈ truncNhdTets m K' f', ({f_V' v00, f_V' v10, f_V' v11} : Finset (Fin nV)) ⊆ tetFinset t) ∧
      (∃ t ∈ truncNhdTets m K' f', ({f_V' v00, f_V' v01, f_V' v11} : Finset (Fin nV)) ⊆ tetFinset t) := by
    intro ix iy hix1 hiy1 v00 v10 v01 v11
    obtain ⟨⟨t_lo, ht_lo, hsub_lo⟩, ⟨t_up, ht_up, hsub_up⟩⟩ := hDisk.2.1 ix iy hix1 hiy1
    constructor
    · have h00 : f' v00 ∈ tetFinset t_lo ∩ X₀ :=
        Finset.mem_inter.mpr ⟨hsub_lo mem_tri0, hf'_in_X0 v00⟩
      obtain ⟨t_top, ht_top, hmem_top⟩ := hTopTet ht_lo ⟨f' v00, h00⟩
      refine ⟨t_top, ht_top, ?_⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hmem_top (f' v00) h00
      · exact hmem_top (f' v10) (Finset.mem_inter.mpr ⟨hsub_lo mem_tri1, hf'_in_X0 v10⟩)
      · exact hmem_top (f' v11) (Finset.mem_inter.mpr ⟨hsub_lo mem_tri2, hf'_in_X0 v11⟩)
    · have h00 : f' v00 ∈ tetFinset t_up ∩ X₀ :=
        Finset.mem_inter.mpr ⟨hsub_up mem_tri0, hf'_in_X0 v00⟩
      obtain ⟨t_top, ht_top, hmem_top⟩ := hTopTet ht_up ⟨f' v00, h00⟩
      refine ⟨t_top, ht_top, ?_⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hmem_top (f' v00) h00
      · exact hmem_top (f' v01) (Finset.mem_inter.mpr ⟨hsub_up mem_tri1, hf'_in_X0 v01⟩)
      · exact hmem_top (f' v11) (Finset.mem_inter.mpr ⟨hsub_up mem_tri2, hf'_in_X0 v11⟩)

  have hGeomBary : ∀ p : ℝ × ℝ,
      V.geomMap (gridDiskBary m f_V p) = K'.geomMap (gridDiskBary m f' p) := by
    have hGeom3 : ∀ {N : ℕ} (pos : Fin N → R3) (v₁ v₂ v₃ : Fin N) (c₁ c₂ c₃ : ℝ),
        (∑ k : Fin N, ((if k = v₁ then c₁ else 0) + (if k = v₂ then c₂ else 0) +
          (if k = v₃ then c₃ else 0)) • pos k) =
        c₁ • pos v₁ + c₂ • pos v₂ + c₃ • pos v₃ := by
      intro N pos v₁ v₂ v₃ c₁ c₂ c₃
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    intro p
    by_cases hm : 1 ≤ m
    · let ux : ℝ := (m : ℝ) * (p.1 + 1)
      let uy : ℝ := (m : ℝ) * (p.2 + 1)
      let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
      let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
      let tx : ℝ := ux - (ix : ℝ)
      let ty : ℝ := uy - (iy : ℝ)
      have hix0 : ix < 2 * m + 1 := by omega
      have hix1 : ix + 1 < 2 * m + 1 := by omega
      have hiy0 : iy < 2 * m + 1 := by omega
      have hiy1 : iy + 1 < 2 * m + 1 := by omega
      let v00 : GridVert m := (⟨ix, hix0⟩, ⟨iy, hiy0⟩)
      let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, hiy0⟩)
      let v01 : GridVert m := (⟨ix, hix0⟩, ⟨iy + 1, hiy1⟩)
      let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
      have hbaryV : gridDiskBary m f_V p =
          if ty ≤ tx then
            fun k =>
              (if k = f_V v00 then 1 - tx else 0) +
              (if k = f_V v10 then tx - ty else 0) +
              (if k = f_V v11 then ty else 0)
          else
            fun k =>
              (if k = f_V v00 then 1 - ty else 0) +
              (if k = f_V v01 then ty - tx else 0) +
              (if k = f_V v11 then tx else 0) := dif_pos hm
      have hbaryK : gridDiskBary m f' p =
          if ty ≤ tx then
            fun k =>
              (if k = f' v00 then 1 - tx else 0) +
              (if k = f' v10 then tx - ty else 0) +
              (if k = f' v11 then ty else 0)
          else
            fun k =>
              (if k = f' v00 then 1 - ty else 0) +
              (if k = f' v01 then ty - tx else 0) +
              (if k = f' v11 then tx else 0) := dif_pos hm
      rw [hbaryV, hbaryK]
      by_cases hle : ty ≤ tx
      · rw [if_pos hle, if_pos hle]
        dsimp only [CombMan3.geomMap]
        rw [hGeom3, hGeom3, hpos_fV, hpos_fV, hpos_fV]
      · rw [if_neg hle, if_neg hle]
        dsimp only [CombMan3.geomMap]
        rw [hGeom3, hGeom3, hpos_fV, hpos_fV, hpos_fV]
    · simp only [CombMan3.geomMap, gridDiskBary, dif_neg hm, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero]

  have hD7 : ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
      (fun t => V.geomMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))) := by
    have hEqLoop : (fun t => V.geomMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))) =
        (fun t => K'.geomMap (gridDiskBary m f' (sqPerimParam 1 (8 * t)))) := by
      funext t; exact hGeomBary _
    rw [hEqLoop]
    exact hDisk.2.2.2.2.2.2

  
  
  
  have hEmitSuppSub : ∀ {t}, t ∈ K'.tets → ∀ {t_V}, t_V ∈ truncNhdTetEmit m K' f' t →
      ∀ {u}, u ∈ tetFinset t_V → vSupp u ⊆ tetFinset t := by
    intro t ht t_V ht_V u hu
    rw [hemit_eq t, List.mem_map] at ht_V
    rcases ht_V with ⟨q, hq, rfl⟩
    rw [htet_ori] at hu
    have hA_mem : ∀ {x}, x ∈ sortFinset (tetFinset t ∩ X₀) → x ∈ tetFinset t ∧ x ∈ X₀ := by
      intro x hx; exact Finset.mem_inter.mp ((hSort_mem _ x).mp hx)
    have hB_mem : ∀ {y}, y ∈ sortFinset (tetFinset t \ X₀) → y ∈ tetFinset t ∧ y ∉ X₀ := by
      intro y hy; exact Finset.mem_sdiff.mp ((hSort_mem _ y).mp hy)
    have hsgl_sub : ∀ {a}, a ∈ sortFinset (tetFinset t ∩ X₀) → vSupp (mk {a}) ⊆ tetFinset t := by
      intro a ha
      obtain ⟨hat, haX⟩ := hA_mem ha
      rw [hvSupp_mk (hmem_sgl haX)]
      exact Finset.singleton_subset_iff.mpr hat
    have hpair_sub : ∀ {a b}, a ∈ sortFinset (tetFinset t ∩ X₀) →
        b ∈ sortFinset (tetFinset t \ X₀) → vSupp (mk {a, b}) ⊆ tetFinset t := by
      intro a b ha hb
      obtain ⟨hat, haX⟩ := hA_mem ha
      obtain ⟨hbt, hbX⟩ := hB_mem hb
      rw [hvSupp_mk (hmem_pair haX hbX ⟨t, ht, hat, hbt⟩)]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hat
      · exact (Finset.mem_singleton.mp hz') ▸ hbt
    rcases hLA : sortFinset (tetFinset t ∩ X₀) with
        _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
      rcases hLB : sortFinset (tetFinset t \ X₀) with
        _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
    all_goals rw [hLA, hLB] at hq
    all_goals try (simp only [rawEmit, List.not_mem_nil] at hq)
    · 
      have ha₀ : a₀ ∈ sortFinset (tetFinset t ∩ X₀) := by rw [hLA]; exact List.mem_singleton_self _
      have hb₀ : b₀ ∈ sortFinset (tetFinset t \ X₀) := by rw [hLB]; exact List.mem_cons_self
      have hb₁ : b₁ ∈ sortFinset (tetFinset t \ X₀) := by
        rw [hLB]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hb₂ : b₂ ∈ sortFinset (tetFinset t \ X₀) := by
        rw [hLB]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      simp only [List.mem_singleton] at hq; subst hq
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hsgl_sub ha₀
      · exact hpair_sub ha₀ hb₀
      · exact hpair_sub ha₀ hb₁
      · exact hpair_sub ha₀ hb₂
    · 
      have ha₀ : a₀ ∈ sortFinset (tetFinset t ∩ X₀) := by rw [hLA]; exact List.mem_cons_self
      have ha₁ : a₁ ∈ sortFinset (tetFinset t ∩ X₀) := by
        rw [hLA]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      have hb₀ : b₀ ∈ sortFinset (tetFinset t \ X₀) := by rw [hLB]; exact List.mem_cons_self
      have hb₁ : b₁ ∈ sortFinset (tetFinset t \ X₀) := by
        rw [hLB]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub ha₀
        · exact hpair_sub ha₀ hb₀
        · exact hpair_sub ha₀ hb₁
        · exact hpair_sub ha₁ hb₁
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub ha₀
        · exact hpair_sub ha₀ hb₀
        · exact hpair_sub ha₁ hb₀
        · exact hpair_sub ha₁ hb₁
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub ha₀
        · exact hsgl_sub ha₁
        · exact hpair_sub ha₁ hb₀
        · exact hpair_sub ha₁ hb₁
    · 
      have ha₀ : a₀ ∈ sortFinset (tetFinset t ∩ X₀) := by rw [hLA]; exact List.mem_cons_self
      have ha₁ : a₁ ∈ sortFinset (tetFinset t ∩ X₀) := by
        rw [hLA]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have ha₂ : a₂ ∈ sortFinset (tetFinset t ∩ X₀) := by
        rw [hLA]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      have hb₀ : b₀ ∈ sortFinset (tetFinset t \ X₀) := by rw [hLB]; exact List.mem_singleton_self _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub ha₀
        · exact hsgl_sub ha₁
        · exact hsgl_sub ha₂
        · exact hpair_sub ha₂ hb₀
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub ha₀
        · exact hsgl_sub ha₁
        · exact hpair_sub ha₁ hb₀
        · exact hpair_sub ha₂ hb₀
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub ha₀
        · exact hpair_sub ha₀ hb₀
        · exact hpair_sub ha₁ hb₀
        · exact hpair_sub ha₂ hb₀
    · 
      have ha₀ : a₀ ∈ sortFinset (tetFinset t ∩ X₀) := by rw [hLA]; exact List.mem_cons_self
      have ha₁ : a₁ ∈ sortFinset (tetFinset t ∩ X₀) := by
        rw [hLA]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have ha₂ : a₂ ∈ sortFinset (tetFinset t ∩ X₀) := by
        rw [hLA]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha₃ : a₃ ∈ sortFinset (tetFinset t ∩ X₀) := by
        rw [hLA]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      simp only [List.mem_singleton] at hq; subst hq
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hsgl_sub ha₀
      · exact hsgl_sub ha₁
      · exact hsgl_sub ha₂
      · exact hsgl_sub ha₃

  
  have sub3_of_mem : ∀ {x y z : Fin nV} {S : Finset (Fin nV)},
      x ∈ S → y ∈ S → z ∈ S → ({x, y, z} : Finset (Fin nV)) ⊆ S := by
    intro x y z S hx hy hz u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have not_sub_tet : ∀ {fb : Finset (Fin nV)} {u q₀ q₁ q₂ q₃ : Fin nV},
      u ∈ fb → u ≠ q₀ → u ≠ q₁ → u ≠ q₂ → u ≠ q₃ →
      ¬ (fb ⊆ tetFinset (q₀, q₁, q₂, q₃)) := by
    intro fb u q₀ q₁ q₂ q₃ hu h0 h1 h2 h3 hsub
    have hm := hsub hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
  have filter1_0 : ∀ {α : Type} (p : α → Prop) [DecidablePred p] (r₀ : α),
      p r₀ → ([r₀].filter (fun q => decide (p q))).length = 1 := by
    intro α p _ r₀ h0
    simp [decide_eq_true h0]
  have filter3_0 : ∀ {α : Type} (p : α → Prop) [DecidablePred p] (r₀ r₁ r₂ : α),
      p r₀ → ¬ p r₁ → ¬ p r₂ → ([r₀, r₁, r₂].filter (fun q => decide (p q))).length = 1 := by
    intro α p _ r₀ r₁ r₂ h0 h1 h2
    simp [decide_eq_true h0, decide_eq_false h1, decide_eq_false h2]
  have filter3_1 : ∀ {α : Type} (p : α → Prop) [DecidablePred p] (r₀ r₁ r₂ : α),
      ¬ p r₀ → p r₁ → ¬ p r₂ → ([r₀, r₁, r₂].filter (fun q => decide (p q))).length = 1 := by
    intro α p _ r₀ r₁ r₂ h0 h1 h2
    simp [decide_eq_false h0, decide_eq_true h1, decide_eq_false h2]
  have filter3_2 : ∀ {α : Type} (p : α → Prop) [DecidablePred p] (r₀ r₁ r₂ : α),
      ¬ p r₀ → ¬ p r₁ → p r₂ → ([r₀, r₁, r₂].filter (fun q => decide (p q))).length = 1 := by
    intro α p _ r₀ r₁ r₂ h0 h1 h2
    simp [decide_eq_false h0, decide_eq_false h1, decide_eq_true h2]
  have filter3_ge2 : ∀ {α : Type} (p : α → Prop) [DecidablePred p] (r₀ r₁ r₂ : α),
      ((p r₀ ∧ p r₁) ∨ (p r₁ ∧ p r₂)) →
      2 ≤ ([r₀, r₁, r₂].filter (fun q => decide (p q))).length := by
    intro α p _ r₀ r₁ r₂ h
    rcases h with ⟨h0, h1⟩ | ⟨h1, h2⟩
    · by_cases h2 : p r₂ <;> simp [decide_eq_true h0, decide_eq_true h1, h2]
    · by_cases h0 : p r₀ <;> simp [decide_eq_true h1, decide_eq_true h2, h0]

  let IsCanon3Face : Finset (Fin K'.n) → Finset (Fin nV) → Prop := fun F fb =>
    (∃ t₀ ∈ K'.tets, F ⊆ tetFinset t₀) ∧
    ((∃ α₀ α₁ α₂, α₀ < α₁ ∧ α₁ < α₂ ∧ α₀ ∈ X₀ ∧ α₁ ∈ X₀ ∧ α₂ ∈ X₀ ∧
        F = {α₀, α₁, α₂} ∧ fb = {mk {α₀}, mk {α₁}, mk {α₂}}) ∨
     (∃ α₀ β₀ β₁, β₀ < β₁ ∧ α₀ ∈ X₀ ∧ β₀ ∉ X₀ ∧ β₁ ∉ X₀ ∧
        F = {α₀, β₀, β₁} ∧ fb = {mk {α₀}, mk {α₀, β₀}, mk {α₀, β₁}}) ∨
     (∃ α₀ α₁ β₀, α₀ < α₁ ∧ α₀ ∈ X₀ ∧ α₁ ∈ X₀ ∧ β₀ ∉ X₀ ∧
        F = {α₀, α₁, β₀} ∧
        (fb = {mk {α₀}, mk {α₁}, mk {α₁, β₀}} ∨
         fb = {mk {α₀}, mk {α₀, β₀}, mk {α₁, β₀}})))

  have hCanonProps : ∀ {F fb}, IsCanon3Face F fb →
      F.card = 3 ∧ fb.card = 3 ∧ fSupp fb = F := by
    rintro F fb ⟨⟨t₀, ht₀, hFt₀⟩, hShape⟩
    have card3_of_ne : ∀ {γ : Type} [DecidableEq γ] {x y z : γ},
        x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset γ).card = 3 := by
      intro γ _ x y z hxy hxz hyz
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    have biUnion3 : ∀ {x y z : Fin nV},
        fSupp ({x, y, z} : Finset (Fin nV)) = vSupp x ∪ vSupp y ∪ vSupp z := by
      intro x y z
      ext i
      simp only [fSupp, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union]
      constructor
      · rintro ⟨a, rfl | rfl | rfl, hi⟩
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      · rintro ((hi | hi) | hi)
        · exact ⟨x, Or.inl rfl, hi⟩
        · exact ⟨y, Or.inr (Or.inl rfl), hi⟩
        · exact ⟨z, Or.inr (Or.inr rfl), hi⟩
    rcases hShape with
      ⟨α₀, α₁, α₂, h01, h12, hα₀, hα₁, hα₂, rfl, rfl⟩ |
      ⟨α₀, β₀, β₁, h01, hα₀, hβ₀, hβ₁, rfl, rfl⟩ |
      ⟨α₀, α₁, β₀, h01, hα₀, hα₁, hβ₀, rfl, hfb⟩
    · 
      have h02 : α₀ < α₂ := lt_trans h01 h12
      have hm0 := hmem_sgl hα₀
      have hm1 := hmem_sgl hα₁
      have hm2 := hmem_sgl hα₂
      refine ⟨card3_of_ne (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h12),
        card3_of_ne (hmk_ne hm0 hm1 (hsgl_ne_sgl (ne_of_lt h01)))
          (hmk_ne hm0 hm2 (hsgl_ne_sgl (ne_of_lt h02)))
          (hmk_ne hm1 hm2 (hsgl_ne_sgl (ne_of_lt h12))), ?_⟩
      rw [biUnion3, hvSupp_mk hm0, hvSupp_mk hm1, hvSupp_mk hm2]
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    · 
      have hα₀_t : α₀ ∈ tetFinset t₀ := hFt₀ (by simp)
      have hβ₀_t : β₀ ∈ tetFinset t₀ := hFt₀ (by simp)
      have hβ₁_t : β₁ ∈ tetFinset t₀ := hFt₀ (by simp)
      have hm0 := hmem_sgl hα₀
      have hm00 := hmem_pair hα₀ hβ₀ ⟨t₀, ht₀, hα₀_t, hβ₀_t⟩
      have hm01 := hmem_pair hα₀ hβ₁ ⟨t₀, ht₀, hα₀_t, hβ₁_t⟩
      refine ⟨card3_of_ne (fun h => hβ₀ (h ▸ hα₀)) (fun h => hβ₁ (h ▸ hα₀)) (ne_of_lt h01),
        card3_of_ne (hmk_ne hm0 hm00 (hsgl_ne_pair hα₀ hβ₀))
          (hmk_ne hm0 hm01 (hsgl_ne_pair hα₀ hβ₁))
          (hmk_ne hm00 hm01 (hpair_ne_pair hα₀ hβ₀ hα₀ hβ₁ (Or.inr (ne_of_lt h01)))), ?_⟩
      rw [biUnion3, hvSupp_mk hm0, hvSupp_mk hm00, hvSupp_mk hm01]
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    · 
      have hα₀_t : α₀ ∈ tetFinset t₀ := hFt₀ (by simp)
      have hα₁_t : α₁ ∈ tetFinset t₀ := hFt₀ (by simp)
      have hβ₀_t : β₀ ∈ tetFinset t₀ := hFt₀ (by simp)
      have hm0 := hmem_sgl hα₀
      have hm1 := hmem_sgl hα₁
      have hm0b := hmem_pair hα₀ hβ₀ ⟨t₀, ht₀, hα₀_t, hβ₀_t⟩
      have hm1b := hmem_pair hα₁ hβ₀ ⟨t₀, ht₀, hα₁_t, hβ₀_t⟩
      have hFcard : ({α₀, α₁, β₀} : Finset (Fin K'.n)).card = 3 :=
        card3_of_ne (ne_of_lt h01) (fun h => hβ₀ (h ▸ hα₀)) (fun h => hβ₀ (h ▸ hα₁))
      rcases hfb with rfl | rfl
      · refine ⟨hFcard,
          card3_of_ne (hmk_ne hm0 hm1 (hsgl_ne_sgl (ne_of_lt h01)))
            (hmk_ne hm0 hm1b (hsgl_ne_pair hα₀ hβ₀))
            (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀)), ?_⟩
        rw [biUnion3, hvSupp_mk hm0, hvSupp_mk hm1, hvSupp_mk hm1b]
        ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨hFcard,
          card3_of_ne (hmk_ne hm0 hm0b (hsgl_ne_pair hα₀ hβ₀))
            (hmk_ne hm0 hm1b (hsgl_ne_pair hα₀ hβ₀))
            (hmk_ne hm0b hm1b (hpair_ne_pair hα₀ hβ₀ hα₁ hβ₀ (Or.inl (ne_of_lt h01)))), ?_⟩
        rw [biUnion3, hvSupp_mk hm0, hvSupp_mk hm0b, hvSupp_mk hm1b]
        ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

  have hCanonPerTet : ∀ {F fb}, IsCanon3Face F fb → ∀ {t}, t ∈ K'.tets →
      ((truncNhdTetEmit m K' f' t).filter (fun t_V => decide (fb ⊆ tetFinset t_V))).length =
      if decide (F ⊆ tetFinset t) then 1 else 0 := by
    intro F fb hCan t ht
    obtain ⟨hFcard, _, hfSuppEq⟩ := hCanonProps hCan
    by_cases hSub : F ⊆ tetFinset t
    · rw [decide_eq_true hSub, if_pos rfl, hemit_filter_len t fb]
      have hSdiffCard : (tetFinset t \ F).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hSub
        rw [hFcard, htet_card4 ht] at h1; omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hSdiffCard
      have hw_mem_sdiff : w ∈ tetFinset t \ F := by rw [hw_eq]; exact Finset.mem_singleton_self w
      have hw_t : w ∈ tetFinset t := (Finset.mem_sdiff.mp hw_mem_sdiff).1
      have hw_notF : w ∉ F := (Finset.mem_sdiff.mp hw_mem_sdiff).2
      have htet_eq : tetFinset t = insert w F := by
        ext z
        simp only [Finset.mem_insert]
        constructor
        · intro hzt
          by_cases hzF : z ∈ F
          · exact Or.inr hzF
          · have hzs : z ∈ tetFinset t \ F := Finset.mem_sdiff.mpr ⟨hzt, hzF⟩
            rw [hw_eq, Finset.mem_singleton] at hzs
            exact Or.inl hzs
        · rintro (rfl | hzF)
          · exact hw_t
          · exact hSub hzF
      rcases hCan.2 with
        ⟨α₀, α₁, α₂, h01, h12, hα₀, hα₁, hα₂, hFEq, rfl⟩ |
        ⟨α₀, β₀, β₁, h01, hα₀, hβ₀, hβ₁, hFEq, rfl⟩ |
        ⟨α₀, α₁, β₀, h01, hα₀, hα₁, hβ₀, hFEq, hfb_cases⟩
      · 
        subst hFEq
        have h02 : α₀ < α₂ := lt_trans h01 h12
        have hw_ne0 : w ≠ α₀ := fun h => hw_notF (by simp [h])
        have hw_ne1 : w ≠ α₁ := fun h => hw_notF (by simp [h])
        have hw_ne2 : w ≠ α₂ := fun h => hw_notF (by simp [h])
        by_cases hwX : w ∈ X₀
        · have hLB_nil : sortFinset (tetFinset t \ X₀) = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro z hz
            have hz' := Finset.mem_sdiff.mp ((hSort_mem _ z).mp hz)
            rw [htet_eq] at hz'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz'.1 with rfl | rfl | rfl | rfl
            · exact hz'.2 hwX
            · exact hz'.2 hα₀
            · exact hz'.2 hα₁
            · exact hz'.2 hα₂
          have hLA_len4 : (sortFinset (tetFinset t ∩ X₀)).length = 4 := by
            have hsum : (sortFinset (tetFinset t ∩ X₀)).length +
                (sortFinset (tetFinset t \ X₀)).length = 4 := by
              rw [hSort_len, hSort_len, Finset.card_inter_add_card_sdiff, htet_card4 ht]
            rw [hLB_nil, List.length_nil] at hsum; omega
          rcases hLA : sortFinset (tetFinset t ∩ X₀) with
              _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩
          all_goals rw [hLA] at hLA_len4; try (simp at hLA_len4)
          rw [hLB_nil]
          refine filter1_0 _ _ (sub3_of_mem ?_ ?_ ?_)
          · have hmem : α₀ ∈ sortFinset (tetFinset t ∩ X₀) :=
              (hSort_mem _ α₀).mpr (Finset.mem_inter.mpr ⟨hSub mem_tri0, hα₀⟩)
            rw [hLA] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact mem_tet0
            · exact mem_tet1
            · exact mem_tet2
            · exact mem_tet3
          · have hmem : α₁ ∈ sortFinset (tetFinset t ∩ X₀) :=
              (hSort_mem _ α₁).mpr (Finset.mem_inter.mpr ⟨hSub mem_tri1, hα₁⟩)
            rw [hLA] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact mem_tet0
            · exact mem_tet1
            · exact mem_tet2
            · exact mem_tet3
          · have hmem : α₂ ∈ sortFinset (tetFinset t ∩ X₀) :=
              (hSort_mem _ α₂).mpr (Finset.mem_inter.mpr ⟨hSub mem_tri2, hα₂⟩)
            rw [hLA] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact mem_tet0
            · exact mem_tet1
            · exact mem_tet2
            · exact mem_tet3
        · have hLA_eq : sortFinset (tetFinset t ∩ X₀) = [α₀, α₁, α₂] := by
            refine heq_of_sorted (hSort_pair _) (by simp [h01, h12, h02]) (fun z => ?_)
            rw [hSort_mem, Finset.mem_inter, htet_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
              or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
              · exact absurd hzX hwX
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hα₂⟩
          have hLB_eq : sortFinset (tetFinset t \ X₀) = [w] := by
            refine heq_of_sorted (hSort_pair _) (by simp) (fun z => ?_)
            rw [hSort_mem, Finset.mem_sdiff, htet_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
              · rfl
              · exact absurd hα₀ hzX
              · exact absurd hα₁ hzX
              · exact absurd hα₂ hzX
            · rintro rfl; exact ⟨Or.inl rfl, hwX⟩
          rw [hLA_eq, hLB_eq]
          have hm0 := hmem_sgl hα₀
          have hm1 := hmem_sgl hα₁
          have hm2 := hmem_sgl hα₂
          have hmw0 := hmem_pair hα₀ hwX ⟨t, ht, hSub mem_tri0, hw_t⟩
          have hmw1 := hmem_pair hα₁ hwX ⟨t, ht, hSub mem_tri1, hw_t⟩
          have hmw2 := hmem_pair hα₂ hwX ⟨t, ht, hSub mem_tri2, hw_t⟩
          refine filter3_0 _ _ _ _
            (sub3_of_mem mem_tet0 mem_tet1 mem_tet2)
            (not_sub_tet mem_tri2
              (hmk_ne hm2 hm0 (hsgl_ne_sgl (ne_of_gt h02)))
              (hmk_ne hm2 hm1 (hsgl_ne_sgl (ne_of_gt h12)))
              (hmk_ne hm2 hmw1 (hsgl_ne_pair hα₂ hwX))
              (hmk_ne hm2 hmw2 (hsgl_ne_pair hα₂ hwX)))
            (not_sub_tet mem_tri2
              (hmk_ne hm2 hm0 (hsgl_ne_sgl (ne_of_gt h02)))
              (hmk_ne hm2 hmw0 (hsgl_ne_pair hα₂ hwX))
              (hmk_ne hm2 hmw1 (hsgl_ne_pair hα₂ hwX))
              (hmk_ne hm2 hmw2 (hsgl_ne_pair hα₂ hwX)))
      · 
        subst hFEq
        have hw_neα : w ≠ α₀ := fun h => hw_notF (by simp [h])
        by_cases hwX : w ∈ X₀
        · have hLB_eq : sortFinset (tetFinset t \ X₀) = [β₀, β₁] := by
            refine heq_of_sorted (hSort_pair _) (by simp [h01]) (fun z => ?_)
            rw [hSort_mem, Finset.mem_sdiff, htet_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
              or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
              · exact absurd hwX hzX
              · exact absurd hα₀ hzX
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hβ₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₁⟩
          have hmα := hmem_sgl hα₀
          have hmw := hmem_sgl hwX
          have hmα0 := hmem_pair hα₀ hβ₀ ⟨t, ht, hSub mem_tri0, hSub mem_tri1⟩
          have hmα1 := hmem_pair hα₀ hβ₁ ⟨t, ht, hSub mem_tri0, hSub mem_tri2⟩
          have hmw0 := hmem_pair hwX hβ₀ ⟨t, ht, hw_t, hSub mem_tri1⟩
          have hmw1 := hmem_pair hwX hβ₁ ⟨t, ht, hw_t, hSub mem_tri2⟩
          rcases lt_or_gt_of_ne hw_neα with hw_lt | hw_gt
          · 
            have hLA_eq : sortFinset (tetFinset t ∩ X₀) = [w, α₀] := by
              refine heq_of_sorted (hSort_pair _) (by simp [hw_lt]) (fun z => ?_)
              rw [hSort_mem, Finset.mem_inter, htet_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
                List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hzX hβ₀
                · exact absurd hzX hβ₁
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
            rw [hLA_eq, hLB_eq]
            refine filter3_2 _ _ _ _
              (not_sub_tet mem_tri0
                (hmk_ne hmα hmw (hsgl_ne_sgl hw_neα.symm))
                (hmk_ne hmα hmw0 (hsgl_ne_pair hα₀ hβ₀))
                (hmk_ne hmα hmw1 (hsgl_ne_pair hα₀ hβ₁))
                (hmk_ne hmα hmα1 (hsgl_ne_pair hα₀ hβ₁)))
              (not_sub_tet mem_tri0
                (hmk_ne hmα hmw (hsgl_ne_sgl hw_neα.symm))
                (hmk_ne hmα hmw0 (hsgl_ne_pair hα₀ hβ₀))
                (hmk_ne hmα hmα0 (hsgl_ne_pair hα₀ hβ₀))
                (hmk_ne hmα hmα1 (hsgl_ne_pair hα₀ hβ₁)))
              (sub3_of_mem mem_tet1 mem_tet2 mem_tet3)
          · 
            have hLA_eq : sortFinset (tetFinset t ∩ X₀) = [α₀, w] := by
              refine heq_of_sorted (hSort_pair _) (by simp [hw_gt]) (fun z => ?_)
              rw [hSort_mem, Finset.mem_inter, htet_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
                List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact absurd hzX hβ₀
                · exact absurd hzX hβ₁
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                · exact ⟨Or.inl rfl, hwX⟩
            rw [hLA_eq, hLB_eq]
            refine filter3_0 _ _ _ _
              (sub3_of_mem mem_tet0 mem_tet1 mem_tet2)
              (not_sub_tet mem_tri2
                (hmk_ne hmα1 hmα (hsgl_ne_pair hα₀ hβ₁).symm)
                (hmk_ne hmα1 hmα0 (hpair_ne_pair hα₀ hβ₁ hα₀ hβ₀ (Or.inr (ne_of_gt h01))))
                (hmk_ne hmα1 hmw0 (hpair_ne_pair hα₀ hβ₁ hwX hβ₀ (Or.inl hw_neα.symm)))
                (hmk_ne hmα1 hmw1 (hpair_ne_pair hα₀ hβ₁ hwX hβ₁ (Or.inl hw_neα.symm))))
              (not_sub_tet mem_tri2
                (hmk_ne hmα1 hmα (hsgl_ne_pair hα₀ hβ₁).symm)
                (hmk_ne hmα1 hmw (hsgl_ne_pair hwX hβ₁).symm)
                (hmk_ne hmα1 hmw0 (hpair_ne_pair hα₀ hβ₁ hwX hβ₀ (Or.inl hw_neα.symm)))
                (hmk_ne hmα1 hmw1 (hpair_ne_pair hα₀ hβ₁ hwX hβ₁ (Or.inl hw_neα.symm))))
        · 
          have hLA_eq : sortFinset (tetFinset t ∩ X₀) = [α₀] := by
            refine heq_of_sorted (hSort_pair _) (by simp) (fun z => ?_)
            rw [hSort_mem, Finset.mem_inter, htet_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
              · exact absurd hzX hwX
              · rfl
              · exact absurd hzX hβ₀
              · exact absurd hzX hβ₁
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hα₀⟩
          have hLB_len3 : (sortFinset (tetFinset t \ X₀)).length = 3 := by
            have hsum : (sortFinset (tetFinset t ∩ X₀)).length +
                (sortFinset (tetFinset t \ X₀)).length = 4 := by
              rw [hSort_len, hSort_len, Finset.card_inter_add_card_sdiff, htet_card4 ht]
            rw [hLA_eq, List.length_singleton] at hsum; omega
          rcases hLB : sortFinset (tetFinset t \ X₀) with
              _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
          all_goals rw [hLB] at hLB_len3; try (simp at hLB_len3)
          rw [hLA_eq]
          refine filter1_0 _ _ (sub3_of_mem mem_tet0 ?_ ?_)
          · have hmem : β₀ ∈ sortFinset (tetFinset t \ X₀) :=
              (hSort_mem _ β₀).mpr (Finset.mem_sdiff.mpr ⟨hSub mem_tri1, hβ₀⟩)
            rw [hLB] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact mem_tet1
            · exact mem_tet2
            · exact mem_tet3
          · have hmem : β₁ ∈ sortFinset (tetFinset t \ X₀) :=
              (hSort_mem _ β₁).mpr (Finset.mem_sdiff.mpr ⟨hSub mem_tri2, hβ₁⟩)
            rw [hLB] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact mem_tet1
            · exact mem_tet2
            · exact mem_tet3
      · 
        subst hFEq
        have hw_ne0 : w ≠ α₀ := fun h => hw_notF (by simp [h])
        have hw_ne1 : w ≠ α₁ := fun h => hw_notF (by simp [h])
        have hw_neb : w ≠ β₀ := fun h => hw_notF (by simp [h])
        have hm0 := hmem_sgl hα₀
        have hm1 := hmem_sgl hα₁
        have hm0b := hmem_pair hα₀ hβ₀ ⟨t, ht, hSub mem_tri0, hSub mem_tri2⟩
        have hm1b := hmem_pair hα₁ hβ₀ ⟨t, ht, hSub mem_tri1, hSub mem_tri2⟩
        by_cases hwX : w ∈ X₀
        · have hmw := hmem_sgl hwX
          have hmwb := hmem_pair hwX hβ₀ ⟨t, ht, hw_t, hSub mem_tri2⟩
          have hLB_eq : sortFinset (tetFinset t \ X₀) = [β₀] := by
            refine heq_of_sorted (hSort_pair _) (by simp) (fun z => ?_)
            rw [hSort_mem, Finset.mem_sdiff, htet_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
              · exact absurd hwX hzX
              · exact absurd hα₀ hzX
              · exact absurd hα₁ hzX
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
          rcases lt_or_gt_of_ne hw_ne0 with hw_lt0 | hw_gt0
          · 
            have hLA_eq : sortFinset (tetFinset t ∩ X₀) = [w, α₀, α₁] := by
              refine heq_of_sorted (hSort_pair _)
                (by simp [hw_lt0, h01, lt_trans hw_lt0 h01]) (fun z => ?_)
              rw [hSort_mem, Finset.mem_inter, htet_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
                List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd hzX hβ₀
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
            rw [hLA_eq, hLB_eq]
            rcases hfb_cases with rfl | rfl
            · exact filter3_0 _ _ _ _
                (sub3_of_mem mem_tet1 mem_tet2 mem_tet3)
                (not_sub_tet mem_tri1
                  (hmk_ne hm1 hmw (hsgl_ne_sgl hw_ne1.symm))
                  (hmk_ne hm1 hm0 (hsgl_ne_sgl (ne_of_gt h01)))
                  (hmk_ne hm1 hm0b (hsgl_ne_pair hα₁ hβ₀))
                  (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀)))
                (not_sub_tet mem_tri1
                  (hmk_ne hm1 hmw (hsgl_ne_sgl hw_ne1.symm))
                  (hmk_ne hm1 hmwb (hsgl_ne_pair hα₁ hβ₀))
                  (hmk_ne hm1 hm0b (hsgl_ne_pair hα₁ hβ₀))
                  (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀)))
            · exact filter3_1 _ _ _ _
                (not_sub_tet mem_tri1
                  (hmk_ne hm0b hmw (hsgl_ne_pair hwX hβ₀).symm)
                  (hmk_ne hm0b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                  (hmk_ne hm0b hm1 (hsgl_ne_pair hα₁ hβ₀).symm)
                  (hmk_ne hm0b hm1b (hpair_ne_pair hα₀ hβ₀ hα₁ hβ₀ (Or.inl (ne_of_lt h01)))))
                (sub3_of_mem mem_tet1 mem_tet2 mem_tet3)
                (not_sub_tet mem_tri0
                  (hmk_ne hm0 hmw (hsgl_ne_sgl hw_ne0.symm))
                  (hmk_ne hm0 hmwb (hsgl_ne_pair hα₀ hβ₀))
                  (hmk_ne hm0 hm0b (hsgl_ne_pair hα₀ hβ₀))
                  (hmk_ne hm0 hm1b (hsgl_ne_pair hα₀ hβ₀)))
          · rcases lt_or_gt_of_ne hw_ne1 with hw_lt1 | hw_gt1
            · 
              have hLA_eq : sortFinset (tetFinset t ∩ X₀) = [α₀, w, α₁] := by
                refine heq_of_sorted (hSort_pair _)
                  (by simp [hw_gt0, hw_lt1, h01]) (fun z => ?_)
                rw [hSort_mem, Finset.mem_inter, htet_eq]
                simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
                  List.not_mem_nil, or_false]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact absurd hzX hβ₀
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                  · exact ⟨Or.inl rfl, hwX⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
              rw [hLA_eq, hLB_eq]
              rcases hfb_cases with rfl | rfl
              · exact filter3_0 _ _ _ _
                  (sub3_of_mem mem_tet0 mem_tet2 mem_tet3)
                  (not_sub_tet mem_tri1
                    (hmk_ne hm1 hm0 (hsgl_ne_sgl (ne_of_gt h01)))
                    (hmk_ne hm1 hmw (hsgl_ne_sgl hw_ne1.symm))
                    (hmk_ne hm1 hmwb (hsgl_ne_pair hα₁ hβ₀))
                    (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀)))
                  (not_sub_tet mem_tri1
                    (hmk_ne hm1 hm0 (hsgl_ne_sgl (ne_of_gt h01)))
                    (hmk_ne hm1 hm0b (hsgl_ne_pair hα₁ hβ₀))
                    (hmk_ne hm1 hmwb (hsgl_ne_pair hα₁ hβ₀))
                    (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀)))
              · exact filter3_2 _ _ _ _
                  (not_sub_tet mem_tri1
                    (hmk_ne hm0b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                    (hmk_ne hm0b hmw (hsgl_ne_pair hwX hβ₀).symm)
                    (hmk_ne hm0b hm1 (hsgl_ne_pair hα₁ hβ₀).symm)
                    (hmk_ne hm0b hm1b (hpair_ne_pair hα₀ hβ₀ hα₁ hβ₀ (Or.inl (ne_of_lt h01)))))
                  (not_sub_tet mem_tri1
                    (hmk_ne hm0b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                    (hmk_ne hm0b hmw (hsgl_ne_pair hwX hβ₀).symm)
                    (hmk_ne hm0b hmwb (hpair_ne_pair hα₀ hβ₀ hwX hβ₀ (Or.inl hw_ne0.symm)))
                    (hmk_ne hm0b hm1b (hpair_ne_pair hα₀ hβ₀ hα₁ hβ₀ (Or.inl (ne_of_lt h01)))))
                  (sub3_of_mem mem_tet0 mem_tet1 mem_tet3)
            · 
              have hLA_eq : sortFinset (tetFinset t ∩ X₀) = [α₀, α₁, w] := by
                refine heq_of_sorted (hSort_pair _)
                  (by simp [h01, hw_gt1, lt_trans h01 hw_gt1]) (fun z => ?_)
                rw [hSort_mem, Finset.mem_inter, htet_eq]
                simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
                  List.not_mem_nil, or_false]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact absurd hzX hβ₀
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
                  · exact ⟨Or.inl rfl, hwX⟩
              rw [hLA_eq, hLB_eq]
              rcases hfb_cases with rfl | rfl
              · exact filter3_1 _ _ _ _
                  (not_sub_tet mem_tri2
                    (hmk_ne hm1b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                    (hmk_ne hm1b hm1 (hsgl_ne_pair hα₁ hβ₀).symm)
                    (hmk_ne hm1b hmw (hsgl_ne_pair hwX hβ₀).symm)
                    (hmk_ne hm1b hmwb (hpair_ne_pair hα₁ hβ₀ hwX hβ₀ (Or.inl hw_ne1.symm))))
                  (sub3_of_mem mem_tet0 mem_tet1 mem_tet2)
                  (not_sub_tet mem_tri1
                    (hmk_ne hm1 hm0 (hsgl_ne_sgl (ne_of_gt h01)))
                    (hmk_ne hm1 hm0b (hsgl_ne_pair hα₁ hβ₀))
                    (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀))
                    (hmk_ne hm1 hmwb (hsgl_ne_pair hα₁ hβ₀)))
              · exact filter3_2 _ _ _ _
                  (not_sub_tet mem_tri1
                    (hmk_ne hm0b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                    (hmk_ne hm0b hm1 (hsgl_ne_pair hα₁ hβ₀).symm)
                    (hmk_ne hm0b hmw (hsgl_ne_pair hwX hβ₀).symm)
                    (hmk_ne hm0b hmwb (hpair_ne_pair hα₀ hβ₀ hwX hβ₀ (Or.inl hw_ne0.symm))))
                  (not_sub_tet mem_tri1
                    (hmk_ne hm0b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                    (hmk_ne hm0b hm1 (hsgl_ne_pair hα₁ hβ₀).symm)
                    (hmk_ne hm0b hm1b (hpair_ne_pair hα₀ hβ₀ hα₁ hβ₀ (Or.inl (ne_of_lt h01))))
                    (hmk_ne hm0b hmwb (hpair_ne_pair hα₀ hβ₀ hwX hβ₀ (Or.inl hw_ne0.symm))))
                  (sub3_of_mem mem_tet0 mem_tet1 mem_tet2)
        · 
          have hm0w := hmem_pair hα₀ hwX ⟨t, ht, hSub mem_tri0, hw_t⟩
          have hm1w := hmem_pair hα₁ hwX ⟨t, ht, hSub mem_tri1, hw_t⟩
          have hLA_eq : sortFinset (tetFinset t ∩ X₀) = [α₀, α₁] := by
            refine heq_of_sorted (hSort_pair _) (by simp [h01]) (fun z => ?_)
            rw [hSort_mem, Finset.mem_inter, htet_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
              List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
              · exact absurd hzX hwX
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hzX hβ₀
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
          rcases lt_or_gt_of_ne hw_neb with hw_ltb | hw_gtb
          · 
            have hLB_eq : sortFinset (tetFinset t \ X₀) = [w, β₀] := by
              refine heq_of_sorted (hSort_pair _) (by simp [hw_ltb]) (fun z => ?_)
              rw [hSort_mem, Finset.mem_sdiff, htet_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
                List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                · exact Or.inl rfl
                · exact absurd hα₀ hzX
                · exact absurd hα₁ hzX
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
            rw [hLA_eq, hLB_eq]
            rcases hfb_cases with rfl | rfl
            · exact filter3_2 _ _ _ _
                (not_sub_tet mem_tri1
                  (hmk_ne hm1 hm0 (hsgl_ne_sgl (ne_of_gt h01)))
                  (hmk_ne hm1 hm0w (hsgl_ne_pair hα₁ hwX))
                  (hmk_ne hm1 hm0b (hsgl_ne_pair hα₁ hβ₀))
                  (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀)))
                (not_sub_tet mem_tri1
                  (hmk_ne hm1 hm0 (hsgl_ne_sgl (ne_of_gt h01)))
                  (hmk_ne hm1 hm0w (hsgl_ne_pair hα₁ hwX))
                  (hmk_ne hm1 hm1w (hsgl_ne_pair hα₁ hwX))
                  (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀)))
                (sub3_of_mem mem_tet0 mem_tet1 mem_tet3)
            · exact filter3_0 _ _ _ _
                (sub3_of_mem mem_tet0 mem_tet2 mem_tet3)
                (not_sub_tet mem_tri1
                  (hmk_ne hm0b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                  (hmk_ne hm0b hm0w (hpair_ne_pair hα₀ hβ₀ hα₀ hwX (Or.inr hw_neb.symm)))
                  (hmk_ne hm0b hm1w (hpair_ne_pair hα₀ hβ₀ hα₁ hwX (Or.inl (ne_of_lt h01))))
                  (hmk_ne hm0b hm1b (hpair_ne_pair hα₀ hβ₀ hα₁ hβ₀ (Or.inl (ne_of_lt h01)))))
                (not_sub_tet mem_tri1
                  (hmk_ne hm0b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                  (hmk_ne hm0b hm1 (hsgl_ne_pair hα₁ hβ₀).symm)
                  (hmk_ne hm0b hm1w (hpair_ne_pair hα₀ hβ₀ hα₁ hwX (Or.inl (ne_of_lt h01))))
                  (hmk_ne hm0b hm1b (hpair_ne_pair hα₀ hβ₀ hα₁ hβ₀ (Or.inl (ne_of_lt h01)))))
          · 
            have hLB_eq : sortFinset (tetFinset t \ X₀) = [β₀, w] := by
              refine heq_of_sorted (hSort_pair _) (by simp [hw_gtb]) (fun z => ?_)
              rw [hSort_mem, Finset.mem_sdiff, htet_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
                List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hzX⟩
                · exact Or.inr rfl
                · exact absurd hα₀ hzX
                · exact absurd hα₁ hzX
                · exact Or.inl rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
                · exact ⟨Or.inl rfl, hwX⟩
            rw [hLA_eq, hLB_eq]
            rcases hfb_cases with rfl | rfl
            · exact filter3_2 _ _ _ _
                (not_sub_tet mem_tri1
                  (hmk_ne hm1 hm0 (hsgl_ne_sgl (ne_of_gt h01)))
                  (hmk_ne hm1 hm0b (hsgl_ne_pair hα₁ hβ₀))
                  (hmk_ne hm1 hm0w (hsgl_ne_pair hα₁ hwX))
                  (hmk_ne hm1 hm1w (hsgl_ne_pair hα₁ hwX)))
                (not_sub_tet mem_tri1
                  (hmk_ne hm1 hm0 (hsgl_ne_sgl (ne_of_gt h01)))
                  (hmk_ne hm1 hm0b (hsgl_ne_pair hα₁ hβ₀))
                  (hmk_ne hm1 hm1b (hsgl_ne_pair hα₁ hβ₀))
                  (hmk_ne hm1 hm1w (hsgl_ne_pair hα₁ hwX)))
                (sub3_of_mem mem_tet0 mem_tet1 mem_tet2)
            · exact filter3_1 _ _ _ _
                (not_sub_tet mem_tri2
                  (hmk_ne hm1b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                  (hmk_ne hm1b hm0b (hpair_ne_pair hα₁ hβ₀ hα₀ hβ₀ (Or.inl (ne_of_gt h01))))
                  (hmk_ne hm1b hm0w (hpair_ne_pair hα₁ hβ₀ hα₀ hwX (Or.inl (ne_of_gt h01))))
                  (hmk_ne hm1b hm1w (hpair_ne_pair hα₁ hβ₀ hα₁ hwX (Or.inr hw_neb.symm))))
                (sub3_of_mem mem_tet0 mem_tet1 mem_tet2)
                (not_sub_tet mem_tri1
                  (hmk_ne hm0b hm0 (hsgl_ne_pair hα₀ hβ₀).symm)
                  (hmk_ne hm0b hm1 (hsgl_ne_pair hα₁ hβ₀).symm)
                  (hmk_ne hm0b hm1b (hpair_ne_pair hα₀ hβ₀ hα₁ hβ₀ (Or.inl (ne_of_lt h01))))
                  (hmk_ne hm0b hm1w (hpair_ne_pair hα₀ hβ₀ hα₁ hwX (Or.inl (ne_of_lt h01)))))
    · rw [decide_eq_false hSub, if_neg Bool.false_ne_true]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t_V ht_V hdec
      have hsub_tV : fb ⊆ tetFinset t_V := of_decide_eq_true hdec
      apply hSub
      rw [← hfSuppEq]
      exact Finset.biUnion_subset.mpr (fun u hu => hEmitSuppSub ht ht_V (hsub_tV hu))

  have hCanonGlobalCount : ∀ {F fb}, IsCanon3Face F fb →
      ((truncNhdTets m K' f').filter (fun t_V => decide (fb ⊆ tetFinset t_V))).length =
      (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length := by
    intro F fb hCan
    have hAux : ∀ L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        (∀ t ∈ L, t ∈ K'.tets) →
        ((L.flatMap (truncNhdTetEmit m K' f')).filter
          (fun t_V => decide (fb ⊆ tetFinset t_V))).length =
        (L.filter (fun t => decide (F ⊆ tetFinset t))).length := by
      intro L hL
      induction L with
      | nil => rfl
      | cons t ts ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append,
            ih (fun x hx => hL x (List.mem_cons_of_mem t hx)),
            hCanonPerTet hCan (hL t List.mem_cons_self)]
        by_cases h : F ⊆ tetFinset t
        · simp [h, Nat.add_comm]
        · simp [h]
    exact hAux K'.tets (fun _ h => h)

  let isBdryV : Finset (Fin nV) → Prop := fun fb =>
    fb.card = 3 ∧ ((truncNhdTets m K' f').filter (fun t => decide (fb ⊆ tetFinset t))).length = 1

  have hCanonBdryIff : ∀ {F fb}, IsCanon3Face F fb → (isBdryV fb ↔ K'.isBdryFace F) := by
    intro F fb hCan
    obtain ⟨hFcard, hfbcard, _⟩ := hCanonProps hCan
    dsimp only [isBdryV, CombMan3.isBdryFace]
    rw [hCanonGlobalCount hCan, hfbcard, hFcard]

  have hMemOldBdryV : ∀ {fb : Finset (Fin nV)},
      fb ∈ truncNhdOldBdry m K' f' ↔ (isBdryV fb ∧ fSupp fb ∈ K'.oldBdry) := by
    intro fb
    unfold truncNhdOldBdry
    dsimp only [isBdryV]
    rw [Finset.mem_toList, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, and_assoc]
    rfl

  
  have hFwdOldBdry : ∀ {F : Finset (Fin K'.n)},
      F ∈ K'.oldBdry → (F ∩ X₀).Nonempty →
      ∃ fb ∈ truncNhdOldBdry m K' f', ∀ a ∈ F ∩ X₀, mk {a} ∈ fb := by
    intro F hF_old hF_ne
    have hF_bdry : K'.isBdryFace F := (hValid.2.2.2.2.2.2.2.2.2.2 F hF_old).1
    have hF_card3 : F.card = 3 := hF_bdry.1
    have hF_len1 := hF_bdry.2
    have hFilterNe : K'.tets.filter (fun t => decide (F ⊆ tetFinset t)) ≠ [] := by
      intro hnil; rw [hnil] at hF_len1; simp at hF_len1
    obtain ⟨t₀, ht₀_fil⟩ := List.exists_mem_of_ne_nil _ hFilterNe
    have ht₀ : t₀ ∈ K'.tets := (List.mem_filter.mp ht₀_fil).1
    have hFt₀ : F ⊆ tetFinset t₀ := of_decide_eq_true (List.mem_filter.mp ht₀_fil).2
    have hLenSum : (sortFinset (F ∩ X₀)).length + (sortFinset (F \ X₀)).length = 3 := by
      rw [hSort_len, hSort_len, Finset.card_inter_add_card_sdiff, hF_card3]
    have hPosFA : 0 < (sortFinset (F ∩ X₀)).length := by
      rw [hSort_len]; exact Finset.Nonempty.card_pos hF_ne
    have hPairFA := hSort_pair (F ∩ X₀)
    have hPairFB := hSort_pair (F \ X₀)
    have hF_split : ∀ z, z ∈ F ↔ z ∈ sortFinset (F ∩ X₀) ∨ z ∈ sortFinset (F \ X₀) := by
      intro z
      rw [hSort_mem, hSort_mem, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hzX : z ∈ X₀ <;> tauto
    rcases hFA : sortFinset (F ∩ X₀) with _ | ⟨α₀, _ | ⟨α₁, _ | ⟨α₂, _ | _⟩⟩⟩ <;>
      rcases hFB : sortFinset (F \ X₀) with _ | ⟨β₀, _ | ⟨β₁, _ | _⟩⟩
    all_goals rw [hFA, hFB] at hLenSum; rw [hFA] at hPosFA
    all_goals try (simp only [List.length_cons, List.length_nil] at hLenSum hPosFA; omega)
    · 
      rw [hFB] at hPairFB
      have h01 : β₀ < β₁ := by simpa using hPairFB
      have hα₀ : α₀ ∈ X₀ := (Finset.mem_inter.mp ((hSort_mem _ α₀).mp (by rw [hFA]; simp))).2
      have hβ₀ : β₀ ∉ X₀ := (Finset.mem_sdiff.mp ((hSort_mem _ β₀).mp (by rw [hFB]; simp))).2
      have hβ₁ : β₁ ∉ X₀ := (Finset.mem_sdiff.mp ((hSort_mem _ β₁).mp (by rw [hFB]; simp))).2
      have hFEq : F = {α₀, β₀, β₁} := by
        ext z; rw [hF_split z, hFA, hFB]; simp
      let fb : Finset (Fin nV) := {mk {α₀}, mk {α₀, β₀}, mk {α₀, β₁}}
      have hCan : IsCanon3Face F fb :=
        ⟨⟨t₀, ht₀, hFt₀⟩, Or.inr (Or.inl ⟨α₀, β₀, β₁, h01, hα₀, hβ₀, hβ₁, hFEq, rfl⟩)⟩
      refine ⟨fb, hMemOldBdryV.mpr ⟨(hCanonBdryIff hCan).mpr hF_bdry,
        (hCanonProps hCan).2.2.symm ▸ hF_old⟩, ?_⟩
      intro a ha
      have ha' : a ∈ sortFinset (F ∩ X₀) := (hSort_mem _ a).mpr ha
      rw [hFA, List.mem_singleton] at ha'; subst ha'; exact mem_tri0
    · 
      rw [hFA] at hPairFA
      have h01 : α₀ < α₁ := by simpa using hPairFA
      have hα₀ : α₀ ∈ X₀ := (Finset.mem_inter.mp ((hSort_mem _ α₀).mp (by rw [hFA]; simp))).2
      have hα₁ : α₁ ∈ X₀ := (Finset.mem_inter.mp ((hSort_mem _ α₁).mp (by rw [hFA]; simp))).2
      have hβ₀ : β₀ ∉ X₀ := (Finset.mem_sdiff.mp ((hSort_mem _ β₀).mp (by rw [hFB]; simp))).2
      have hFEq : F = {α₀, α₁, β₀} := by
        ext z; rw [hF_split z, hFA, hFB]; simp; tauto
      let fb : Finset (Fin nV) := {mk {α₀}, mk {α₁}, mk {α₁, β₀}}
      have hCan : IsCanon3Face F fb :=
        ⟨⟨t₀, ht₀, hFt₀⟩, Or.inr (Or.inr ⟨α₀, α₁, β₀, h01, hα₀, hα₁, hβ₀, hFEq, Or.inl rfl⟩)⟩
      refine ⟨fb, hMemOldBdryV.mpr ⟨(hCanonBdryIff hCan).mpr hF_bdry,
        (hCanonProps hCan).2.2.symm ▸ hF_old⟩, ?_⟩
      intro a ha
      have ha' : a ∈ sortFinset (F ∩ X₀) := (hSort_mem _ a).mpr ha
      rw [hFA] at ha'; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl
      · exact mem_tri0
      · exact mem_tri1
    · 
      rw [hFA] at hPairFA
      have h01 : α₀ < α₁ := (List.pairwise_cons.mp hPairFA).1 α₁ (by simp)
      have h12 : α₁ < α₂ :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hPairFA).2).1 α₂ (by simp)
      have hα₀ : α₀ ∈ X₀ := (Finset.mem_inter.mp ((hSort_mem _ α₀).mp (by rw [hFA]; simp))).2
      have hα₁ : α₁ ∈ X₀ := (Finset.mem_inter.mp ((hSort_mem _ α₁).mp (by rw [hFA]; simp))).2
      have hα₂ : α₂ ∈ X₀ := (Finset.mem_inter.mp ((hSort_mem _ α₂).mp (by rw [hFA]; simp))).2
      have hFEq : F = {α₀, α₁, α₂} := by
        ext z; rw [hF_split z, hFA, hFB]; simp
      let fb : Finset (Fin nV) := {mk {α₀}, mk {α₁}, mk {α₂}}
      have hCan : IsCanon3Face F fb :=
        ⟨⟨t₀, ht₀, hFt₀⟩, Or.inl ⟨α₀, α₁, α₂, h01, h12, hα₀, hα₁, hα₂, hFEq, rfl⟩⟩
      refine ⟨fb, hMemOldBdryV.mpr ⟨(hCanonBdryIff hCan).mpr hF_bdry,
        (hCanonProps hCan).2.2.symm ▸ hF_old⟩, ?_⟩
      intro a ha
      have ha' : a ∈ sortFinset (F ∩ X₀) := (hSort_mem _ a).mpr ha
      rw [hFA] at ha'; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl
      · exact mem_tri0
      · exact mem_tri1
      · exact mem_tri2

  have hD3 : ∀ u : GridVert m, isGridBdryVert m u → ∃ fb ∈ truncNhdOldBdry m K' f', f_V' u ∈ fb := by
    intro u hu
    obtain ⟨F, hF_old, hfu⟩ := hDisk.2.2.1 u hu
    have hmem : f' u ∈ F ∩ X₀ := Finset.mem_inter.mpr ⟨hfu, hf'_in_X0 u⟩
    obtain ⟨fb, hfb_old, hfb_mem⟩ := hFwdOldBdry hF_old ⟨f' u, hmem⟩
    exact ⟨fb, hfb_old, hfb_mem (f' u) hmem⟩

  have hPairOldBdry : ∀ u₁ u₂ : GridVert m,
      (∃ F ∈ K'.oldBdry, ({f' u₁, f' u₂} : Finset (Fin K'.n)) ⊆ F) →
      ∃ fb ∈ truncNhdOldBdry m K' f', ({f_V' u₁, f_V' u₂} : Finset (Fin nV)) ⊆ fb := by
    rintro u₁ u₂ ⟨F, hF_old, hsub⟩
    have hm1 : f' u₁ ∈ F ∩ X₀ := Finset.mem_inter.mpr ⟨hsub (by simp), hf'_in_X0 u₁⟩
    have hm2 : f' u₂ ∈ F ∩ X₀ := Finset.mem_inter.mpr ⟨hsub (by simp), hf'_in_X0 u₂⟩
    obtain ⟨fb, hfb_old, hfb_mem⟩ := hFwdOldBdry hF_old ⟨f' u₁, hm1⟩
    refine ⟨fb, hfb_old, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hfb_mem (f' u₁) hm1
    · rw [Finset.mem_singleton] at hw'; subst hw'; exact hfb_mem (f' u₂) hm2

  have hD4 : ∀ (ix : ℕ) (hix1 : ix + 1 < 2 * m + 1),
      (∃ fb ∈ truncNhdOldBdry m K' f', ({f_V' (⟨ix, by omega⟩, ⟨0, by omega⟩),
        f_V' (⟨ix + 1, hix1⟩, ⟨0, by omega⟩)} : Finset (Fin nV)) ⊆ fb) ∧
      (∃ fb ∈ truncNhdOldBdry m K' f', ({f_V' (⟨ix, by omega⟩, ⟨2 * m, by omega⟩),
        f_V' (⟨ix + 1, hix1⟩, ⟨2 * m, by omega⟩)} : Finset (Fin nV)) ⊆ fb) := by
    intro ix hix1
    obtain ⟨h1, h2⟩ := hDisk.2.2.2.1 ix hix1
    exact ⟨hPairOldBdry _ _ h1, hPairOldBdry _ _ h2⟩

  have hD5 : ∀ (iy : ℕ) (hiy1 : iy + 1 < 2 * m + 1),
      (∃ fb ∈ truncNhdOldBdry m K' f', ({f_V' (⟨0, by omega⟩, ⟨iy, by omega⟩),
        f_V' (⟨0, by omega⟩, ⟨iy + 1, hiy1⟩)} : Finset (Fin nV)) ⊆ fb) ∧
      (∃ fb ∈ truncNhdOldBdry m K' f', ({f_V' (⟨2 * m, by omega⟩, ⟨iy, by omega⟩),
        f_V' (⟨2 * m, by omega⟩, ⟨iy + 1, hiy1⟩)} : Finset (Fin nV)) ⊆ fb) := by
    intro iy hiy1
    obtain ⟨h1, h2⟩ := hDisk.2.2.2.2.1 iy hiy1
    exact ⟨hPairOldBdry _ _ h1, hPairOldBdry _ _ h2⟩

  
  have subset_card3_of_distinct4 :
      ∀ {x₀ x₁ x₂ x₃ : Fin nV} {fb : Finset (Fin nV)},
        x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        fb.card = 3 → fb ⊆ ({x₀, x₁, x₂, x₃} : Finset (Fin nV)) →
        fb = {x₁, x₂, x₃} ∨ fb = {x₀, x₂, x₃} ∨ fb = {x₀, x₁, x₃} ∨ fb = {x₀, x₁, x₂} := by
    intro x₀ x₁ x₂ x₃ fb h01 h02 h03 h12 h13 h23 hcard3 hsub
    let S : Finset (Fin nV) := {x₀, x₁, x₂, x₃}
    change fb ⊆ S at hsub
    have hS4 : S.card = 4 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23]
    have hSdiff1 : (S \ fb).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [hcard3, hS4] at h1; omega
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hSdiff1
    have hd_mem : d ∈ S \ fb := by rw [hd_eq]; exact Finset.mem_singleton_self d
    have hd_S : d ∈ S := (Finset.mem_sdiff.mp hd_mem).1
    have hfb_eq : fb = S \ {d} := by
      ext z
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · intro hz
        refine ⟨hsub hz, ?_⟩
        rintro rfl
        exact (Finset.mem_sdiff.mp hd_mem).2 hz
      · rintro ⟨hzS, hzd⟩
        by_contra hnot
        have hzs : z ∈ S \ fb := Finset.mem_sdiff.mpr ⟨hzS, hnot⟩
        rw [hd_eq, Finset.mem_singleton] at hzs
        exact hzd hzs
    dsimp only [S] at hd_S hfb_eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_S
    rcases hd_S with rfl | rfl | rfl | rfl
    · left; rw [hfb_eq]; ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | h, hne⟩
        · exact absurd rfl hne
        · exact h
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h01.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h02.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h03.symm⟩
    · right; left; rw [hfb_eq]; ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | h, hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr h
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h01⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h12.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h13.symm⟩
    · right; right; left; rw [hfb_eq]; ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h02⟩
        · exact ⟨Or.inr (Or.inl rfl), h12⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h23.symm⟩
    · right; right; right; rw [hfb_eq]; ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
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

  have hFilterFlatMapGe : ∀ {t₀} (ht₀ : t₀ ∈ K'.tets) (fb : Finset (Fin nV)),
      ((truncNhdTetEmit m K' f' t₀).filter (fun t_V => decide (fb ⊆ tetFinset t_V))).length ≤
      ((truncNhdTets m K' f').filter (fun t_V => decide (fb ⊆ tetFinset t_V))).length := by
    intro t₀ ht₀ fb
    have hAux : ∀ L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n), t₀ ∈ L →
        ((truncNhdTetEmit m K' f' t₀).filter (fun t_V => decide (fb ⊆ tetFinset t_V))).length ≤
        ((L.flatMap (truncNhdTetEmit m K' f')).filter
          (fun t_V => decide (fb ⊆ tetFinset t_V))).length := by
      intro L hmem
      induction L with
      | nil => cases hmem
      | cons x xs ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append]
        rcases List.mem_cons.mp hmem with rfl | hxs
        · exact Nat.le_add_right _ _
        · exact le_trans (ih hxs) (Nat.le_add_left _ _)
    exact hAux K'.tets ht₀

  have hNoCutFace : ∀ {y₁ y₂ y₃ : Fin nV} {u_g : GridVert m},
      (vSupp y₁).card = 2 → (vSupp y₂).card = 2 → (vSupp y₃).card = 2 →
      f_V' u_g ∈ ({y₁, y₂, y₃} : Finset (Fin nV)) → False := by
    intro y₁ y₂ y₃ u_g hc1 hc2 hc3 hmem
    have hc_u : (vSupp (f_V' u_g)).card = 1 := by
      rw [hvSupp_fV u_g, Finset.card_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> omega

  have hPairCard2 : ∀ {a b : Fin K'.n}, a ∈ X₀ → b ∉ X₀ →
      (∃ t ∈ K'.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t) →
      (vSupp (mk {a, b})).card = 2 := by
    intro a b ha hb ht
    rw [hvSupp_mk (hmem_pair ha hb ht)]
    exact Finset.card_pair (fun h => hb (h ▸ ha))

  have hD6 : ∀ fb : Finset (Fin nV), isBdryV fb →
      (∃ u : GridVert m, isGridBdryVert m u ∧ f_V' u ∈ fb) →
      fb ∈ truncNhdOldBdry m K' f' ∧
      (fun w : Fin nV → ℝ => ∑ i : Fin nV, w i • truncNhdPos m K' f' i) ''
        (simplexCarrier nV fb) ⊆ O_B := by
    rintro fb hBdryV ⟨u_g, hu_bdry, hfu_fb⟩
    have hfb_card3 := hBdryV.1
    have hfb_len1 := hBdryV.2
    have hFilNe : (truncNhdTets m K' f').filter (fun t_V => decide (fb ⊆ tetFinset t_V)) ≠ [] := by
      intro hnil; rw [hnil] at hfb_len1; simp at hfb_len1
    obtain ⟨t_V₀, ht_V₀_fil⟩ := List.exists_mem_of_ne_nil _ hFilNe
    have ht_V₀ : t_V₀ ∈ truncNhdTets m K' f' := (List.mem_filter.mp ht_V₀_fil).1
    have hfb_sub_tV₀ : fb ⊆ tetFinset t_V₀ := of_decide_eq_true (List.mem_filter.mp ht_V₀_fil).2
    obtain ⟨t₀, ht₀, ht_V₀_emit⟩ := List.mem_flatMap.mp ht_V₀
    rw [hemit_eq t₀, List.mem_map] at ht_V₀_emit
    rcases ht_V₀_emit with ⟨q, hq, rfl⟩
    rw [htet_ori] at hfb_sub_tV₀

    
    have hExistsCanon : ∃ F : Finset (Fin K'.n), IsCanon3Face F fb := by
      have hPairLA := hSort_pair (tetFinset t₀ ∩ X₀)
      have hPairLB := hSort_pair (tetFinset t₀ \ X₀)
      have hMemLA : ∀ x, x ∈ sortFinset (tetFinset t₀ ∩ X₀) → x ∈ tetFinset t₀ ∧ x ∈ X₀ :=
        fun x hx => Finset.mem_inter.mp ((hSort_mem _ x).mp hx)
      have hMemLB : ∀ y, y ∈ sortFinset (tetFinset t₀ \ X₀) → y ∈ tetFinset t₀ ∧ y ∉ X₀ :=
        fun y hy => Finset.mem_sdiff.mp ((hSort_mem _ y).mp hy)
      have hSub3t₀ : ∀ {x y z : Fin K'.n},
          x ∈ tetFinset t₀ → y ∈ tetFinset t₀ → z ∈ tetFinset t₀ →
          ({x, y, z} : Finset (Fin K'.n)) ⊆ tetFinset t₀ := by
        intro x y z hx hy hz w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hIntContra : ∀ {r₀ r₁ r₂ : Fin nV × Fin nV × Fin nV × Fin nV},
          rawEmit (sortFinset (tetFinset t₀ ∩ X₀)) (sortFinset (tetFinset t₀ \ X₀)) = [r₀, r₁, r₂] →
          ((fb ⊆ tetFinset r₀ ∧ fb ⊆ tetFinset r₁) ∨ (fb ⊆ tetFinset r₁ ∧ fb ⊆ tetFinset r₂)) →
          False := by
        intro r₀ r₁ r₂ hraw h2
        have hge2 : 2 ≤ ((truncNhdTetEmit m K' f' t₀).filter
            (fun t_V => decide (fb ⊆ tetFinset t_V))).length := by
          rw [hemit_filter_len t₀ fb, hraw]
          exact filter3_ge2 _ r₀ r₁ r₂ h2
        have hle1 := hFilterFlatMapGe ht₀ fb
        omega
      rcases hLA : sortFinset (tetFinset t₀ ∩ X₀) with
          _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
        rcases hLB : sortFinset (tetFinset t₀ \ X₀) with
          _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
      all_goals rw [hLA, hLB] at hq
      all_goals try (simp only [rawEmit, List.not_mem_nil] at hq)
      · 
        obtain ⟨ha₀t, ha₀X⟩ := hMemLA a₀ (by rw [hLA]; simp)
        obtain ⟨hb₀t, hb₀X⟩ := hMemLB b₀ (by rw [hLB]; simp)
        obtain ⟨hb₁t, hb₁X⟩ := hMemLB b₁ (by rw [hLB]; simp)
        obtain ⟨hb₂t, hb₂X⟩ := hMemLB b₂ (by rw [hLB]; simp)
        rw [hLB] at hPairLB
        have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hPairLB).1 b₁ (by simp)
        have hb12 : b₁ < b₂ :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hPairLB).2).1 b₂ (by simp)
        have hb02 : b₀ < b₂ := lt_trans hb01 hb12
        have hm0 := hmem_sgl ha₀X
        have hm00 := hmem_pair ha₀X hb₀X ⟨t₀, ht₀, ha₀t, hb₀t⟩
        have hm01 := hmem_pair ha₀X hb₁X ⟨t₀, ht₀, ha₀t, hb₁t⟩
        have hm02 := hmem_pair ha₀X hb₂X ⟨t₀, ht₀, ha₀t, hb₂t⟩
        simp only [List.mem_singleton] at hq; subst hq
        rcases subset_card3_of_distinct4
          (hmk_ne hm0 hm00 (hsgl_ne_pair ha₀X hb₀X))
          (hmk_ne hm0 hm01 (hsgl_ne_pair ha₀X hb₁X))
          (hmk_ne hm0 hm02 (hsgl_ne_pair ha₀X hb₂X))
          (hmk_ne hm00 hm01 (hpair_ne_pair ha₀X hb₀X ha₀X hb₁X (Or.inr (ne_of_lt hb01))))
          (hmk_ne hm00 hm02 (hpair_ne_pair ha₀X hb₀X ha₀X hb₂X (Or.inr (ne_of_lt hb02))))
          (hmk_ne hm01 hm02 (hpair_ne_pair ha₀X hb₁X ha₀X hb₂X (Or.inr (ne_of_lt hb12))))
          hfb_card3 hfb_sub_tV₀ with rfl | rfl | rfl | rfl
        · exfalso
          exact hNoCutFace (hPairCard2 ha₀X hb₀X ⟨t₀, ht₀, ha₀t, hb₀t⟩)
            (hPairCard2 ha₀X hb₁X ⟨t₀, ht₀, ha₀t, hb₁t⟩)
            (hPairCard2 ha₀X hb₂X ⟨t₀, ht₀, ha₀t, hb₂t⟩) hfu_fb
        · exact ⟨{a₀, b₁, b₂}, ⟨t₀, ht₀, hSub3t₀ ha₀t hb₁t hb₂t⟩,
            Or.inr (Or.inl ⟨a₀, b₁, b₂, hb12, ha₀X, hb₁X, hb₂X, rfl, rfl⟩)⟩
        · exact ⟨{a₀, b₀, b₂}, ⟨t₀, ht₀, hSub3t₀ ha₀t hb₀t hb₂t⟩,
            Or.inr (Or.inl ⟨a₀, b₀, b₂, hb02, ha₀X, hb₀X, hb₂X, rfl, rfl⟩)⟩
        · exact ⟨{a₀, b₀, b₁}, ⟨t₀, ht₀, hSub3t₀ ha₀t hb₀t hb₁t⟩,
            Or.inr (Or.inl ⟨a₀, b₀, b₁, hb01, ha₀X, hb₀X, hb₁X, rfl, rfl⟩)⟩
      · 
        obtain ⟨ha₀t, ha₀X⟩ := hMemLA a₀ (by rw [hLA]; simp)
        obtain ⟨ha₁t, ha₁X⟩ := hMemLA a₁ (by rw [hLA]; simp)
        obtain ⟨hb₀t, hb₀X⟩ := hMemLB b₀ (by rw [hLB]; simp)
        obtain ⟨hb₁t, hb₁X⟩ := hMemLB b₁ (by rw [hLB]; simp)
        rw [hLA] at hPairLA; rw [hLB] at hPairLB
        have ha01 : a₀ < a₁ := by simpa using hPairLA
        have hb01 : b₀ < b₁ := by simpa using hPairLB
        have hm0 := hmem_sgl ha₀X
        have hm1 := hmem_sgl ha₁X
        have hm00 := hmem_pair ha₀X hb₀X ⟨t₀, ht₀, ha₀t, hb₀t⟩
        have hm01 := hmem_pair ha₀X hb₁X ⟨t₀, ht₀, ha₀t, hb₁t⟩
        have hm10 := hmem_pair ha₁X hb₀X ⟨t₀, ht₀, ha₁t, hb₀t⟩
        have hm11 := hmem_pair ha₁X hb₁X ⟨t₀, ht₀, ha₁t, hb₁t⟩
        have hraw_eq : rawEmit (sortFinset (tetFinset t₀ ∩ X₀)) (sortFinset (tetFinset t₀ \ X₀)) =
            [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
             (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
             (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})] := by rw [hLA, hLB]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · 
          rcases subset_card3_of_distinct4
            (hmk_ne hm0 hm00 (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm0 hm01 (hsgl_ne_pair ha₀X hb₁X))
            (hmk_ne hm0 hm11 (hsgl_ne_pair ha₀X hb₁X))
            (hmk_ne hm00 hm01 (hpair_ne_pair ha₀X hb₀X ha₀X hb₁X (Or.inr (ne_of_lt hb01))))
            (hmk_ne hm00 hm11 (hpair_ne_pair ha₀X hb₀X ha₁X hb₁X (Or.inl (ne_of_lt ha01))))
            (hmk_ne hm01 hm11 (hpair_ne_pair ha₀X hb₁X ha₁X hb₁X (Or.inl (ne_of_lt ha01))))
            hfb_card3 hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exfalso
            exact hNoCutFace (hPairCard2 ha₀X hb₀X ⟨t₀, ht₀, ha₀t, hb₀t⟩)
              (hPairCard2 ha₀X hb₁X ⟨t₀, ht₀, ha₀t, hb₁t⟩)
              (hPairCard2 ha₁X hb₁X ⟨t₀, ht₀, ha₁t, hb₁t⟩) hfu_fb
          · exact ⟨{a₀, a₁, b₁}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t hb₁t⟩,
              Or.inr (Or.inr ⟨a₀, a₁, b₁, ha01, ha₀X, ha₁X, hb₁X, rfl, Or.inr rfl⟩)⟩
          · exfalso
            exact hIntContra hraw_eq (Or.inl ⟨hfb_sub_tV₀,
              sub3_of_mem mem_tet0 mem_tet1 mem_tet3⟩)
          · exact ⟨{a₀, b₀, b₁}, ⟨t₀, ht₀, hSub3t₀ ha₀t hb₀t hb₁t⟩,
              Or.inr (Or.inl ⟨a₀, b₀, b₁, hb01, ha₀X, hb₀X, hb₁X, rfl, rfl⟩)⟩
        · 
          rcases subset_card3_of_distinct4
            (hmk_ne hm0 hm00 (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm0 hm10 (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm0 hm11 (hsgl_ne_pair ha₀X hb₁X))
            (hmk_ne hm00 hm10 (hpair_ne_pair ha₀X hb₀X ha₁X hb₀X (Or.inl (ne_of_lt ha01))))
            (hmk_ne hm00 hm11 (hpair_ne_pair ha₀X hb₀X ha₁X hb₁X (Or.inl (ne_of_lt ha01))))
            (hmk_ne hm10 hm11 (hpair_ne_pair ha₁X hb₀X ha₁X hb₁X (Or.inr (ne_of_lt hb01))))
            hfb_card3 hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exfalso
            exact hNoCutFace (hPairCard2 ha₀X hb₀X ⟨t₀, ht₀, ha₀t, hb₀t⟩)
              (hPairCard2 ha₁X hb₀X ⟨t₀, ht₀, ha₁t, hb₀t⟩)
              (hPairCard2 ha₁X hb₁X ⟨t₀, ht₀, ha₁t, hb₁t⟩) hfu_fb
          · exfalso
            exact hIntContra hraw_eq (Or.inr ⟨hfb_sub_tV₀,
              sub3_of_mem mem_tet0 mem_tet2 mem_tet3⟩)
          · exfalso
            exact hIntContra hraw_eq (Or.inl ⟨
              sub3_of_mem mem_tet0 mem_tet1 mem_tet3,
              hfb_sub_tV₀⟩)
          · exact ⟨{a₀, a₁, b₀}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t hb₀t⟩,
              Or.inr (Or.inr ⟨a₀, a₁, b₀, ha01, ha₀X, ha₁X, hb₀X, rfl, Or.inr rfl⟩)⟩
        · 
          rcases subset_card3_of_distinct4
            (hmk_ne hm0 hm1 (hsgl_ne_sgl (ne_of_lt ha01)))
            (hmk_ne hm0 hm10 (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm0 hm11 (hsgl_ne_pair ha₀X hb₁X))
            (hmk_ne hm1 hm10 (hsgl_ne_pair ha₁X hb₀X))
            (hmk_ne hm1 hm11 (hsgl_ne_pair ha₁X hb₁X))
            (hmk_ne hm10 hm11 (hpair_ne_pair ha₁X hb₀X ha₁X hb₁X (Or.inr (ne_of_lt hb01))))
            hfb_card3 hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a₁, b₀, b₁}, ⟨t₀, ht₀, hSub3t₀ ha₁t hb₀t hb₁t⟩,
              Or.inr (Or.inl ⟨a₁, b₀, b₁, hb01, ha₁X, hb₀X, hb₁X, rfl, rfl⟩)⟩
          · exfalso
            exact hIntContra hraw_eq (Or.inr ⟨
              sub3_of_mem mem_tet0 mem_tet2 mem_tet3,
              hfb_sub_tV₀⟩)
          · exact ⟨{a₀, a₁, b₁}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t hb₁t⟩,
              Or.inr (Or.inr ⟨a₀, a₁, b₁, ha01, ha₀X, ha₁X, hb₁X, rfl, Or.inl rfl⟩)⟩
          · exact ⟨{a₀, a₁, b₀}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t hb₀t⟩,
              Or.inr (Or.inr ⟨a₀, a₁, b₀, ha01, ha₀X, ha₁X, hb₀X, rfl, Or.inl rfl⟩)⟩
      · 
        obtain ⟨ha₀t, ha₀X⟩ := hMemLA a₀ (by rw [hLA]; simp)
        obtain ⟨ha₁t, ha₁X⟩ := hMemLA a₁ (by rw [hLA]; simp)
        obtain ⟨ha₂t, ha₂X⟩ := hMemLA a₂ (by rw [hLA]; simp)
        obtain ⟨hb₀t, hb₀X⟩ := hMemLB b₀ (by rw [hLB]; simp)
        rw [hLA] at hPairLA
        have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hPairLA).1 a₁ (by simp)
        have ha12 : a₁ < a₂ :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hPairLA).2).1 a₂ (by simp)
        have ha02 : a₀ < a₂ := lt_trans ha01 ha12
        have hm0 := hmem_sgl ha₀X
        have hm1 := hmem_sgl ha₁X
        have hm2 := hmem_sgl ha₂X
        have hm0b := hmem_pair ha₀X hb₀X ⟨t₀, ht₀, ha₀t, hb₀t⟩
        have hm1b := hmem_pair ha₁X hb₀X ⟨t₀, ht₀, ha₁t, hb₀t⟩
        have hm2b := hmem_pair ha₂X hb₀X ⟨t₀, ht₀, ha₂t, hb₀t⟩
        have hraw_eq : rawEmit (sortFinset (tetFinset t₀ ∩ X₀)) (sortFinset (tetFinset t₀ \ X₀)) =
            [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
             (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
             (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})] := by rw [hLA, hLB]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · 
          rcases subset_card3_of_distinct4
            (hmk_ne hm0 hm1 (hsgl_ne_sgl (ne_of_lt ha01)))
            (hmk_ne hm0 hm2 (hsgl_ne_sgl (ne_of_lt ha02)))
            (hmk_ne hm0 hm2b (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm1 hm2 (hsgl_ne_sgl (ne_of_lt ha12)))
            (hmk_ne hm1 hm2b (hsgl_ne_pair ha₁X hb₀X))
            (hmk_ne hm2 hm2b (hsgl_ne_pair ha₂X hb₀X))
            hfb_card3 hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a₁, a₂, b₀}, ⟨t₀, ht₀, hSub3t₀ ha₁t ha₂t hb₀t⟩,
              Or.inr (Or.inr ⟨a₁, a₂, b₀, ha12, ha₁X, ha₂X, hb₀X, rfl, Or.inl rfl⟩)⟩
          · exact ⟨{a₀, a₂, b₀}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₂t hb₀t⟩,
              Or.inr (Or.inr ⟨a₀, a₂, b₀, ha02, ha₀X, ha₂X, hb₀X, rfl, Or.inl rfl⟩)⟩
          · exfalso
            exact hIntContra hraw_eq (Or.inl ⟨hfb_sub_tV₀,
              sub3_of_mem mem_tet0 mem_tet1 mem_tet3⟩)
          · exact ⟨{a₀, a₁, a₂}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t ha₂t⟩,
              Or.inl ⟨a₀, a₁, a₂, ha01, ha12, ha₀X, ha₁X, ha₂X, rfl, rfl⟩⟩
        · 
          rcases subset_card3_of_distinct4
            (hmk_ne hm0 hm1 (hsgl_ne_sgl (ne_of_lt ha01)))
            (hmk_ne hm0 hm1b (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm0 hm2b (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm1 hm1b (hsgl_ne_pair ha₁X hb₀X))
            (hmk_ne hm1 hm2b (hsgl_ne_pair ha₁X hb₀X))
            (hmk_ne hm1b hm2b (hpair_ne_pair ha₁X hb₀X ha₂X hb₀X (Or.inl (ne_of_lt ha12))))
            hfb_card3 hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a₁, a₂, b₀}, ⟨t₀, ht₀, hSub3t₀ ha₁t ha₂t hb₀t⟩,
              Or.inr (Or.inr ⟨a₁, a₂, b₀, ha12, ha₁X, ha₂X, hb₀X, rfl, Or.inr rfl⟩)⟩
          · exfalso
            exact hIntContra hraw_eq (Or.inr ⟨hfb_sub_tV₀,
              sub3_of_mem mem_tet0 mem_tet2 mem_tet3⟩)
          · exfalso
            exact hIntContra hraw_eq (Or.inl ⟨
              sub3_of_mem mem_tet0 mem_tet1 mem_tet3,
              hfb_sub_tV₀⟩)
          · exact ⟨{a₀, a₁, b₀}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t hb₀t⟩,
              Or.inr (Or.inr ⟨a₀, a₁, b₀, ha01, ha₀X, ha₁X, hb₀X, rfl, Or.inl rfl⟩)⟩
        · 
          rcases subset_card3_of_distinct4
            (hmk_ne hm0 hm0b (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm0 hm1b (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm0 hm2b (hsgl_ne_pair ha₀X hb₀X))
            (hmk_ne hm0b hm1b (hpair_ne_pair ha₀X hb₀X ha₁X hb₀X (Or.inl (ne_of_lt ha01))))
            (hmk_ne hm0b hm2b (hpair_ne_pair ha₀X hb₀X ha₂X hb₀X (Or.inl (ne_of_lt ha02))))
            (hmk_ne hm1b hm2b (hpair_ne_pair ha₁X hb₀X ha₂X hb₀X (Or.inl (ne_of_lt ha12))))
            hfb_card3 hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exfalso
            exact hNoCutFace (hPairCard2 ha₀X hb₀X ⟨t₀, ht₀, ha₀t, hb₀t⟩)
              (hPairCard2 ha₁X hb₀X ⟨t₀, ht₀, ha₁t, hb₀t⟩)
              (hPairCard2 ha₂X hb₀X ⟨t₀, ht₀, ha₂t, hb₀t⟩) hfu_fb
          · exfalso
            exact hIntContra hraw_eq (Or.inr ⟨
              sub3_of_mem mem_tet0 mem_tet2 mem_tet3,
              hfb_sub_tV₀⟩)
          · exact ⟨{a₀, a₂, b₀}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₂t hb₀t⟩,
              Or.inr (Or.inr ⟨a₀, a₂, b₀, ha02, ha₀X, ha₂X, hb₀X, rfl, Or.inr rfl⟩)⟩
          · exact ⟨{a₀, a₁, b₀}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t hb₀t⟩,
              Or.inr (Or.inr ⟨a₀, a₁, b₀, ha01, ha₀X, ha₁X, hb₀X, rfl, Or.inr rfl⟩)⟩
      · 
        obtain ⟨ha₀t, ha₀X⟩ := hMemLA a₀ (by rw [hLA]; simp)
        obtain ⟨ha₁t, ha₁X⟩ := hMemLA a₁ (by rw [hLA]; simp)
        obtain ⟨ha₂t, ha₂X⟩ := hMemLA a₂ (by rw [hLA]; simp)
        obtain ⟨ha₃t, ha₃X⟩ := hMemLA a₃ (by rw [hLA]; simp)
        rw [hLA] at hPairLA
        have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hPairLA).1 a₁ (by simp)
        have hp1 := (List.pairwise_cons.mp hPairLA).2
        have ha12 : a₁ < a₂ := (List.pairwise_cons.mp hp1).1 a₂ (by simp)
        have ha23 : a₂ < a₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hp1).2).1 a₃ (by simp)
        have ha02 : a₀ < a₂ := lt_trans ha01 ha12
        have ha03 : a₀ < a₃ := lt_trans ha02 ha23
        have ha13 : a₁ < a₃ := lt_trans ha12 ha23
        have hm0 := hmem_sgl ha₀X
        have hm1 := hmem_sgl ha₁X
        have hm2 := hmem_sgl ha₂X
        have hm3 := hmem_sgl ha₃X
        simp only [List.mem_singleton] at hq; subst hq
        rcases subset_card3_of_distinct4
          (hmk_ne hm0 hm1 (hsgl_ne_sgl (ne_of_lt ha01)))
          (hmk_ne hm0 hm2 (hsgl_ne_sgl (ne_of_lt ha02)))
          (hmk_ne hm0 hm3 (hsgl_ne_sgl (ne_of_lt ha03)))
          (hmk_ne hm1 hm2 (hsgl_ne_sgl (ne_of_lt ha12)))
          (hmk_ne hm1 hm3 (hsgl_ne_sgl (ne_of_lt ha13)))
          (hmk_ne hm2 hm3 (hsgl_ne_sgl (ne_of_lt ha23)))
          hfb_card3 hfb_sub_tV₀ with rfl | rfl | rfl | rfl
        · exact ⟨{a₁, a₂, a₃}, ⟨t₀, ht₀, hSub3t₀ ha₁t ha₂t ha₃t⟩,
            Or.inl ⟨a₁, a₂, a₃, ha12, ha23, ha₁X, ha₂X, ha₃X, rfl, rfl⟩⟩
        · exact ⟨{a₀, a₂, a₃}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₂t ha₃t⟩,
            Or.inl ⟨a₀, a₂, a₃, ha02, ha23, ha₀X, ha₂X, ha₃X, rfl, rfl⟩⟩
        · exact ⟨{a₀, a₁, a₃}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t ha₃t⟩,
            Or.inl ⟨a₀, a₁, a₃, ha01, ha13, ha₀X, ha₁X, ha₃X, rfl, rfl⟩⟩
        · exact ⟨{a₀, a₁, a₂}, ⟨t₀, ht₀, hSub3t₀ ha₀t ha₁t ha₂t⟩,
            Or.inl ⟨a₀, a₁, a₂, ha01, ha12, ha₀X, ha₁X, ha₂X, rfl, rfl⟩⟩

    obtain ⟨F, hCan⟩ := hExistsCanon
    have hBdryK : K'.isBdryFace F := (hCanonBdryIff hCan).mp hBdryV
    have hfSupp_eq : fSupp fb = F := (hCanonProps hCan).2.2
    have hfu_in_F : f' u_g ∈ F := by
      rw [← hfSupp_eq]
      exact Finset.mem_biUnion.mpr ⟨f_V' u_g, hfu_fb, by rw [hvSupp_fV u_g]; simp⟩
    obtain ⟨hF_old, hF_OB⟩ := hDisk.2.2.2.2.2.1 F hBdryK ⟨u_g, hu_bdry, hfu_in_F⟩
    refine ⟨hMemOldBdryV.mpr ⟨hBdryV, hfSupp_eq.symm ▸ hF_old⟩, ?_⟩
    rintro y ⟨w, ⟨hw_nonneg, hw_sum1, hw_supp⟩, rfl⟩
    let z : Fin K'.n → ℝ := fun i =>
      ∑ u : Fin nV, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)
    have hcard_ne0 : ∀ u : Fin nV, ((vSupp u).card : ℝ) ≠ 0 := by
      intro u
      rcases hvSupp_card u with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    have hz_carrier : z ∈ simplexCarrier K'.n F := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [z]
        refine Finset.sum_nonneg (fun u _ => mul_nonneg (hw_nonneg u) ?_)
        split_ifs
        · exact inv_nonneg.mpr (Nat.cast_nonneg _)
        · exact le_rfl
      · dsimp only [z]
        rw [Finset.sum_comm]
        have hinner : ∀ u : Fin nV,
            (∑ i : Fin K'.n, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = w u := by
          intro u
          rw [← Finset.mul_sum]
          have hsum_ite : (∑ i : Fin K'.n,
              (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = 1 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                mul_inv_cancel₀ (hcard_ne0 u)]
          rw [hsum_ite, mul_one]
        rw [Finset.sum_congr rfl (fun u _ => hinner u)]
        exact hw_sum1
      · intro i hi_notF
        dsimp only [z]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        by_cases hu_fb : u ∈ fb
        · have hi_not_u : i ∉ vSupp u := by
            intro hi_u
            exact hi_notF (hfSupp_eq ▸ Finset.mem_biUnion.mpr ⟨u, hu_fb, hi_u⟩)
          rw [if_neg hi_not_u, mul_zero]
        · rw [hw_supp u hu_fb, zero_mul]
    have hgeom_eq : K'.geomMap z = ∑ i : Fin nV, w i • truncNhdPos m K' f' i := by
      dsimp only [CombMan3.geomMap, z]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      change (∑ x : Fin K'.n, (w u * (if x ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) •
          K'.pos x) = w u • (((vSupp u).card : ℝ)⁻¹ • ∑ x ∈ vSupp u, K'.pos x)
      rw [Finset.smul_sum, Finset.smul_sum]
      have hfilter : (∑ x ∈ vSupp u, w u • ((vSupp u).card : ℝ)⁻¹ • K'.pos x) =
          ∑ x : Fin K'.n, if x ∈ vSupp u then w u • ((vSupp u).card : ℝ)⁻¹ • K'.pos x else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hfilter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs with hx
      · rw [mul_smul]
      · rw [mul_zero, zero_smul]
    dsimp only
    rw [← hgeom_eq]
    exact hF_OB (Set.mem_image_of_mem _ hz_carrier)

  
  
  
  have hCochain : ∀ ε : Fin nV → Fin nV → ZMod 2,
      ((∀ u : Fin nV, ε u u = 0) ∧
       (∀ u v : Fin nV, ε u v = ε v u) ∧
       (∀ t ∈ truncNhdTets m K' f', ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ∀ w ∈ tetFinset t,
         ε u v + ε v w + ε u w = 0)) →
      (∃ s_X : Fin nV → ZMod 2, ∀ a b : Fin nV, IsGridEdge f_V' a b → ε a b = s_X b - s_X a) →
      ∃ φ : Fin nV → ZMod 2,
        ∀ t ∈ truncNhdTets m K' f', ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u := by
    rintro ε hCoc ⟨s_X, hs_X⟩
    let π_X : Fin nV → Fin nV := fun w => mk (vSupp w ∩ X₀)
    let h_hom : Fin nV → ZMod 2 := fun w => ε (π_X w) w
    let φ : Fin nV → ZMod 2 := fun w => s_X (π_X w) + h_hom w
    refine ⟨φ, ?_⟩

    have hZ2_tri : ∀ {t_V}, t_V ∈ truncNhdTets m K' f' → ∀ {x y z},
        x ∈ tetFinset t_V → y ∈ tetFinset t_V → z ∈ tetFinset t_V →
        ε x z = ε x y + ε y z := by
      intro t_V ht_V x y z hx hy hz
      have h0 := hCoc.2.2 t_V ht_V x hx y hy z hz
      calc ε x z = ε x z + 0 := (add_zero _).symm
        _ = ε x z + (ε x y + ε y z + ε x z) := by rw [h0]
        _ = (ε x z + ε x z) + (ε x y + ε y z) := by ring
        _ = 0 + (ε x y + ε y z) := by rw [CharTwo.add_self_eq_zero]
        _ = ε x y + ε y z := zero_add _

    have hZ2_base : ∀ {t_V}, t_V ∈ truncNhdTets m K' f' → ∀ {o x y},
        o ∈ tetFinset t_V → x ∈ tetFinset t_V → y ∈ tetFinset t_V →
        ε x y = ε o x + ε o y := by
      intro t_V ht_V o x y ho hx hy
      calc ε x y = ε x y + 0 := (add_zero _).symm
        _ = ε x y + (ε o x + ε o x) := by rw [CharTwo.add_self_eq_zero]
        _ = ε o x + (ε o x + ε x y) := by ring
        _ = ε o x + ε o y := by rw [← hZ2_tri ht_V ho hx hy]

    have hπ_sgl : ∀ {a : Fin K'.n}, a ∈ X₀ → π_X (mk {a}) = mk {a} ∧ h_hom (mk {a}) = 0 := by
      intro a ha
      have hπ : π_X (mk {a}) = mk {a} := by
        dsimp only [π_X]
        rw [hvSupp_mk (hmem_sgl ha), Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)]
      exact ⟨hπ, by dsimp only [h_hom]; rw [hπ, hCoc.1]⟩

    have hπ_pair : ∀ {a b : Fin K'.n}, a ∈ X₀ → b ∉ X₀ →
        (∃ t ∈ K'.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t) →
        π_X (mk {a, b}) = mk {a} ∧ h_hom (mk {a, b}) = ε (mk {a}) (mk {a, b}) := by
      intro a b ha hb ht
      have hinter : ({a, b} : Finset (Fin K'.n)) ∩ X₀ = {a} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzX⟩
          · rfl
          · exact absurd hzX hb
        · rintro rfl; exact ⟨Or.inl rfl, ha⟩
      have hπ : π_X (mk {a, b}) = mk {a} := by
        dsimp only [π_X]
        rw [hvSupp_mk (hmem_pair ha hb ht), hinter]
      exact ⟨hπ, by dsimp only [h_hom]; rw [hπ]⟩

    have hGridPush : ∀ {a b : Fin K'.n}, IsGridEdge f' a b → IsGridEdge f_V' (mk {a}) (mk {b}) := by
      rintro a b ⟨ix, iy, hix1, hiy1, hSub⟩
      refine ⟨ix, iy, hix1, hiy1, ?_⟩
      have ha_ab : a ∈ ({a, b} : Finset (Fin K'.n)) := Finset.mem_insert_self a _
      have hb_ab : b ∈ ({a, b} : Finset (Fin K'.n)) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      rcases hSub with hlo | hup
      · left
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · have ha := hlo ha_ab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with h | h | h
          · rw [h]; exact mem_tri0
          · rw [h]; exact mem_tri1
          · rw [h]; exact mem_tri2
        · rw [Finset.mem_singleton] at hw'; subst hw'
          have hb := hlo hb_ab
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with h | h | h
          · rw [h]; exact mem_tri0
          · rw [h]; exact mem_tri1
          · rw [h]; exact mem_tri2
      · right
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · have ha := hup ha_ab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with h | h | h
          · rw [h]; exact mem_tri0
          · rw [h]; exact mem_tri1
          · rw [h]; exact mem_tri2
        · rw [Finset.mem_singleton] at hw'; subst hw'
          have hb := hup hb_ab
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with h | h | h
          · rw [h]; exact mem_tri0
          · rw [h]; exact mem_tri1
          · rw [h]; exact mem_tri2

    intro t_V ht_V u hu v hv
    obtain ⟨t, ht, ht_V_emit⟩ := List.mem_flatMap.mp ht_V
    have ht_V_mem := ht_V
    rw [hemit_eq t, List.mem_map] at ht_V_emit
    rcases ht_V_emit with ⟨q, hq, hq_eq⟩
    have htet_eq_q : tetFinset t_V = tetFinset q := by rw [← hq_eq, htet_ori]
    have hMemLA : ∀ x, x ∈ sortFinset (tetFinset t ∩ X₀) → x ∈ tetFinset t ∧ x ∈ X₀ :=
      fun x hx => Finset.mem_inter.mp ((hSort_mem _ x).mp hx)
    have hMemLB : ∀ y, y ∈ sortFinset (tetFinset t \ X₀) → y ∈ tetFinset t ∧ y ∉ X₀ :=
      fun y hy => Finset.mem_sdiff.mp ((hSort_mem _ y).mp hy)

    
    have hLocalDecomp : ∃ (a₀ : Fin K'.n) (t_top : Fin nV × Fin nV × Fin nV × Fin nV),
        mk {a₀} ∈ tetFinset t_V ∧
        t_top ∈ truncNhdTets m K' f' ∧
        mk {a₀} ∈ tetFinset t_top ∧
        ∀ w ∈ tetFinset t_V, ∃ a_w ∈ tetFinset t ∩ X₀,
          π_X w = mk {a_w} ∧
          mk {a_w} ∈ tetFinset t_top ∧
          ε (mk {a₀}) w = ε (mk {a₀}) (π_X w) + h_hom w := by
      rcases hLA : sortFinset (tetFinset t ∩ X₀) with
          _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
        rcases hLB : sortFinset (tetFinset t \ X₀) with
          _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
      all_goals rw [hLA, hLB] at hq
      all_goals try (simp only [rawEmit, List.not_mem_nil] at hq)
      · 
        obtain ⟨ha₀t, ha₀X⟩ := hMemLA a₀ (by rw [hLA]; simp)
        obtain ⟨hb₀t, hb₀X⟩ := hMemLB b₀ (by rw [hLB]; simp)
        obtain ⟨hb₁t, hb₁X⟩ := hMemLB b₁ (by rw [hLB]; simp)
        obtain ⟨hb₂t, hb₂X⟩ := hMemLB b₂ (by rw [hLB]; simp)
        simp only [List.mem_singleton] at hq
        have ha₀_in : mk {a₀} ∈ tetFinset t_V := by rw [htet_eq_q, hq]; exact mem_tet0
        refine ⟨a₀, t_V, ha₀_in, ht_V_mem, ha₀_in, ?_⟩
        intro w hw
        rw [htet_eq_q, hq] at hw
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hw
        refine ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, ?_⟩
        rcases hw with rfl | rfl | rfl | rfl
        · obtain ⟨h1, h2⟩ := hπ_sgl ha₀X
          exact ⟨h1, ha₀_in, by rw [h1, h2, add_zero]⟩
        · obtain ⟨h1, h2⟩ := hπ_pair ha₀X hb₀X ⟨t, ht, ha₀t, hb₀t⟩
          exact ⟨h1, ha₀_in, by rw [h1, h2, hCoc.1, zero_add]⟩
        · obtain ⟨h1, h2⟩ := hπ_pair ha₀X hb₁X ⟨t, ht, ha₀t, hb₁t⟩
          exact ⟨h1, ha₀_in, by rw [h1, h2, hCoc.1, zero_add]⟩
        · obtain ⟨h1, h2⟩ := hπ_pair ha₀X hb₂X ⟨t, ht, ha₀t, hb₂t⟩
          exact ⟨h1, ha₀_in, by rw [h1, h2, hCoc.1, zero_add]⟩
      · 
        obtain ⟨ha₀t, ha₀X⟩ := hMemLA a₀ (by rw [hLA]; simp)
        obtain ⟨ha₁t, ha₁X⟩ := hMemLA a₁ (by rw [hLA]; simp)
        obtain ⟨hb₀t, hb₀X⟩ := hMemLB b₀ (by rw [hLB]; simp)
        obtain ⟨hb₁t, hb₁X⟩ := hMemLB b₁ (by rw [hLB]; simp)
        let q_top := (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})
        let t_top := truncNhdOrientTet (truncNhdPos m K' f') q_top
        have ht_top_mem : t_top ∈ truncNhdTets m K' f' :=
          List.mem_flatMap.mpr ⟨t, ht, by
            rw [hemit_eq t, hLA, hLB]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
        have ht0 : mk {a₀} ∈ tetFinset t_top := by dsimp only [t_top]; rw [htet_ori]; exact mem_tet0
        have ht1 : mk {a₁} ∈ tetFinset t_top := by dsimp only [t_top]; rw [htet_ori]; exact mem_tet1
        have ht2 : mk {a₁, b₀} ∈ tetFinset t_top := by
          dsimp only [t_top]; rw [htet_ori]; exact mem_tet2
        have ht3 : mk {a₁, b₁} ∈ tetFinset t_top := by
          dsimp only [t_top]; rw [htet_ori]; exact mem_tet3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        refine ⟨a₀, t_top, ?_, ht_top_mem, ht0, ?_⟩
        · rw [htet_eq_q]; rcases hq with rfl | rfl | rfl <;> exact mem_tet0
        · intro w hw
          rw [htet_eq_q] at hw
          have hm10 : ε (mk {a₀}) (mk {a₁, b₀}) =
              ε (mk {a₀}) (π_X (mk {a₁, b₀})) + h_hom (mk {a₁, b₀}) := by
            obtain ⟨h1, h2⟩ := hπ_pair ha₁X hb₀X ⟨t, ht, ha₁t, hb₀t⟩
            rw [h1, h2]
            exact hZ2_tri ht_top_mem ht0 ht1 ht2
          have hm11 : ε (mk {a₀}) (mk {a₁, b₁}) =
              ε (mk {a₀}) (π_X (mk {a₁, b₁})) + h_hom (mk {a₁, b₁}) := by
            obtain ⟨h1, h2⟩ := hπ_pair ha₁X hb₁X ⟨t, ht, ha₁t, hb₁t⟩
            rw [h1, h2]
            exact hZ2_tri ht_top_mem ht0 ht1 ht3
          rcases hq with rfl | rfl | rfl <;>
            (simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hw;
             rcases hw with rfl | rfl | rfl | rfl)
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₀X
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, ht0, by rw [h1, h2, add_zero]⟩
          · obtain ⟨h1, h2⟩ := hπ_pair ha₀X hb₀X ⟨t, ht, ha₀t, hb₀t⟩
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, ht0, by rw [h1, h2, hCoc.1, zero_add]⟩
          · obtain ⟨h1, h2⟩ := hπ_pair ha₀X hb₁X ⟨t, ht, ha₀t, hb₁t⟩
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, ht0, by rw [h1, h2, hCoc.1, zero_add]⟩
          · exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩,
              (hπ_pair ha₁X hb₁X ⟨t, ht, ha₁t, hb₁t⟩).1, ht1, hm11⟩
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₀X
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, ht0, by rw [h1, h2, add_zero]⟩
          · obtain ⟨h1, h2⟩ := hπ_pair ha₀X hb₀X ⟨t, ht, ha₀t, hb₀t⟩
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, ht0, by rw [h1, h2, hCoc.1, zero_add]⟩
          · exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩,
              (hπ_pair ha₁X hb₀X ⟨t, ht, ha₁t, hb₀t⟩).1, ht1, hm10⟩
          · exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩,
              (hπ_pair ha₁X hb₁X ⟨t, ht, ha₁t, hb₁t⟩).1, ht1, hm11⟩
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₀X
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, ht0, by rw [h1, h2, add_zero]⟩
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₁X
            exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩, h1, ht1, by rw [h1, h2, add_zero]⟩
          · exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩,
              (hπ_pair ha₁X hb₀X ⟨t, ht, ha₁t, hb₀t⟩).1, ht1, hm10⟩
          · exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩,
              (hπ_pair ha₁X hb₁X ⟨t, ht, ha₁t, hb₁t⟩).1, ht1, hm11⟩
      · 
        obtain ⟨ha₀t, ha₀X⟩ := hMemLA a₀ (by rw [hLA]; simp)
        obtain ⟨ha₁t, ha₁X⟩ := hMemLA a₁ (by rw [hLA]; simp)
        obtain ⟨ha₂t, ha₂X⟩ := hMemLA a₂ (by rw [hLA]; simp)
        obtain ⟨hb₀t, hb₀X⟩ := hMemLB b₀ (by rw [hLB]; simp)
        let q_P1 := (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀})
        let q_P2 := (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀})
        let t_P1 := truncNhdOrientTet (truncNhdPos m K' f') q_P1
        let t_P2 := truncNhdOrientTet (truncNhdPos m K' f') q_P2
        have ht_P1_mem : t_P1 ∈ truncNhdTets m K' f' :=
          List.mem_flatMap.mpr ⟨t, ht, by rw [hemit_eq t, hLA, hLB]; exact List.mem_cons_self⟩
        have ht_P2_mem : t_P2 ∈ truncNhdTets m K' f' :=
          List.mem_flatMap.mpr ⟨t, ht, by
            rw [hemit_eq t, hLA, hLB]
            exact List.mem_cons_of_mem _ List.mem_cons_self⟩
        have hp1_0 : mk {a₀} ∈ tetFinset t_P1 := by
          dsimp only [t_P1]; rw [htet_ori]; exact mem_tet0
        have hp1_1 : mk {a₁} ∈ tetFinset t_P1 := by
          dsimp only [t_P1]; rw [htet_ori]; exact mem_tet1
        have hp1_2 : mk {a₂} ∈ tetFinset t_P1 := by
          dsimp only [t_P1]; rw [htet_ori]; exact mem_tet2
        have hp1_3 : mk {a₂, b₀} ∈ tetFinset t_P1 := by
          dsimp only [t_P1]; rw [htet_ori]; exact mem_tet3
        have hp2_0 : mk {a₀} ∈ tetFinset t_P2 := by
          dsimp only [t_P2]; rw [htet_ori]; exact mem_tet0
        have hp2_1 : mk {a₁} ∈ tetFinset t_P2 := by
          dsimp only [t_P2]; rw [htet_ori]; exact mem_tet1
        have hp2_2 : mk {a₁, b₀} ∈ tetFinset t_P2 := by
          dsimp only [t_P2]; rw [htet_ori]; exact mem_tet2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        refine ⟨a₀, t_P1, ?_, ht_P1_mem, hp1_0, ?_⟩
        · rw [htet_eq_q]; rcases hq with rfl | rfl | rfl <;> exact mem_tet0
        · intro w hw
          rw [htet_eq_q] at hw
          have hm1 : ε (mk {a₀}) (mk {a₁, b₀}) =
              ε (mk {a₀}) (π_X (mk {a₁, b₀})) + h_hom (mk {a₁, b₀}) := by
            obtain ⟨h1, h2⟩ := hπ_pair ha₁X hb₀X ⟨t, ht, ha₁t, hb₀t⟩
            rw [h1, h2]
            exact hZ2_tri ht_P2_mem hp2_0 hp2_1 hp2_2
          have hm2 : ε (mk {a₀}) (mk {a₂, b₀}) =
              ε (mk {a₀}) (π_X (mk {a₂, b₀})) + h_hom (mk {a₂, b₀}) := by
            obtain ⟨h1, h2⟩ := hπ_pair ha₂X hb₀X ⟨t, ht, ha₂t, hb₀t⟩
            rw [h1, h2]
            exact hZ2_tri ht_P1_mem hp1_0 hp1_2 hp1_3
          rcases hq with rfl | rfl | rfl <;>
            (simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hw;
             rcases hw with rfl | rfl | rfl | rfl)
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₀X
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, hp1_0, by rw [h1, h2, add_zero]⟩
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₁X
            exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩, h1, hp1_1, by rw [h1, h2, add_zero]⟩
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₂X
            exact ⟨a₂, Finset.mem_inter.mpr ⟨ha₂t, ha₂X⟩, h1, hp1_2, by rw [h1, h2, add_zero]⟩
          · exact ⟨a₂, Finset.mem_inter.mpr ⟨ha₂t, ha₂X⟩,
              (hπ_pair ha₂X hb₀X ⟨t, ht, ha₂t, hb₀t⟩).1, hp1_2, hm2⟩
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₀X
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, hp1_0, by rw [h1, h2, add_zero]⟩
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₁X
            exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩, h1, hp1_1, by rw [h1, h2, add_zero]⟩
          · exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩,
              (hπ_pair ha₁X hb₀X ⟨t, ht, ha₁t, hb₀t⟩).1, hp1_1, hm1⟩
          · exact ⟨a₂, Finset.mem_inter.mpr ⟨ha₂t, ha₂X⟩,
              (hπ_pair ha₂X hb₀X ⟨t, ht, ha₂t, hb₀t⟩).1, hp1_2, hm2⟩
          · obtain ⟨h1, h2⟩ := hπ_sgl ha₀X
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, hp1_0, by rw [h1, h2, add_zero]⟩
          · obtain ⟨h1, h2⟩ := hπ_pair ha₀X hb₀X ⟨t, ht, ha₀t, hb₀t⟩
            exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, hp1_0, by rw [h1, h2, hCoc.1, zero_add]⟩
          · exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩,
              (hπ_pair ha₁X hb₀X ⟨t, ht, ha₁t, hb₀t⟩).1, hp1_1, hm1⟩
          · exact ⟨a₂, Finset.mem_inter.mpr ⟨ha₂t, ha₂X⟩,
              (hπ_pair ha₂X hb₀X ⟨t, ht, ha₂t, hb₀t⟩).1, hp1_2, hm2⟩
      · 
        obtain ⟨ha₀t, ha₀X⟩ := hMemLA a₀ (by rw [hLA]; simp)
        obtain ⟨ha₁t, ha₁X⟩ := hMemLA a₁ (by rw [hLA]; simp)
        obtain ⟨ha₂t, ha₂X⟩ := hMemLA a₂ (by rw [hLA]; simp)
        obtain ⟨ha₃t, ha₃X⟩ := hMemLA a₃ (by rw [hLA]; simp)
        simp only [List.mem_singleton] at hq
        have ht0 : mk {a₀} ∈ tetFinset t_V := by rw [htet_eq_q, hq]; exact mem_tet0
        have ht1 : mk {a₁} ∈ tetFinset t_V := by rw [htet_eq_q, hq]; exact mem_tet1
        have ht2 : mk {a₂} ∈ tetFinset t_V := by rw [htet_eq_q, hq]; exact mem_tet2
        have ht3 : mk {a₃} ∈ tetFinset t_V := by rw [htet_eq_q, hq]; exact mem_tet3
        refine ⟨a₀, t_V, ht0, ht_V_mem, ht0, ?_⟩
        intro w hw
        rw [htet_eq_q, hq] at hw
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · obtain ⟨h1, h2⟩ := hπ_sgl ha₀X
          exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀t, ha₀X⟩, h1, ht0, by rw [h1, h2, add_zero]⟩
        · obtain ⟨h1, h2⟩ := hπ_sgl ha₁X
          exact ⟨a₁, Finset.mem_inter.mpr ⟨ha₁t, ha₁X⟩, h1, ht1, by rw [h1, h2, add_zero]⟩
        · obtain ⟨h1, h2⟩ := hπ_sgl ha₂X
          exact ⟨a₂, Finset.mem_inter.mpr ⟨ha₂t, ha₂X⟩, h1, ht2, by rw [h1, h2, add_zero]⟩
        · obtain ⟨h1, h2⟩ := hπ_sgl ha₃X
          exact ⟨a₃, Finset.mem_inter.mpr ⟨ha₃t, ha₃X⟩, h1, ht3, by rw [h1, h2, add_zero]⟩

    obtain ⟨a₀, t_top, ha₀_tV, ht_top_mem, ha₀_top, hDecomp⟩ := hLocalDecomp
    obtain ⟨a_u, ha_u_mem, hπ_u, ha_u_top, hε_u⟩ := hDecomp u hu
    obtain ⟨a_v, ha_v_mem, hπ_v, ha_v_top, hε_v⟩ := hDecomp v hv
    obtain ⟨ha_u_t, ha_u_X⟩ := Finset.mem_inter.mp ha_u_mem
    obtain ⟨ha_v_t, ha_v_X⟩ := Finset.mem_inter.mp ha_v_mem
    obtain ⟨g_u, _, hgu⟩ := Finset.mem_image.mp ha_u_X
    obtain ⟨g_v, _, hgv⟩ := Finset.mem_image.mp ha_v_X
    have hEdge_K : IsGridEdge f' a_u a_v := hFull t ht a_u ha_u_t a_v ha_v_t ⟨g_u, hgu⟩ ⟨g_v, hgv⟩
    have hEdge_V : IsGridEdge f_V' (π_X u) (π_X v) := by
      rw [hπ_u, hπ_v]
      exact hGridPush hEdge_K
    have hs_uv : ε (π_X u) (π_X v) = s_X (π_X v) - s_X (π_X u) := hs_X (π_X u) (π_X v) hEdge_V
    have htop_uv : ε (mk {a₀}) (π_X u) + ε (mk {a₀}) (π_X v) = ε (π_X u) (π_X v) := by
      rw [← hπ_u] at ha_u_top
      rw [← hπ_v] at ha_v_top
      exact (hZ2_base ht_top_mem ha₀_top ha_u_top ha_v_top).symm
    calc ε u v
        = ε (mk {a₀}) u + ε (mk {a₀}) v := hZ2_base ht_V_mem ha₀_tV hu hv
      _ = (ε (mk {a₀}) (π_X u) + h_hom u) + (ε (mk {a₀}) (π_X v) + h_hom v) := by
          rw [hε_u, hε_v]
      _ = (ε (mk {a₀}) (π_X u) + ε (mk {a₀}) (π_X v)) + h_hom u + h_hom v := by ring
      _ = ε (π_X u) (π_X v) + h_hom u + h_hom v := by rw [htop_uv]
      _ = (s_X (π_X v) - s_X (π_X u)) + h_hom u + h_hom v := by rw [hs_uv]
      _ = (s_X (π_X v) + s_X (π_X u)) + h_hom u + h_hom v := by rw [CharTwo.sub_eq_add]
      _ = (s_X (π_X v) + h_hom v) + (s_X (π_X u) + h_hom u) := by ring
      _ = φ v - φ u := by dsimp only [φ]; rw [CharTwo.sub_eq_add]

  exact ⟨⟨hDisk.1, hD2, hD3, hD4, hD5, hD6, hD7⟩, hSingEq, hCochain⟩


theorem truncated_derived_nhd_and_cochain_retraction : ∀ (M O_B : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
      IsValidCombMan3 M K' →
      IsValidGridDiskMap M O_B m K' f' →
      (∀ t ∈ K'.tets, ∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t,
        (∃ u : GridVert m, f' u = a) →
        (∃ v : GridVert m, f' v = b) →
        IsGridEdge f' a b) →
      ∃ (V : CombMan3) (ι₂ : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ)) (f_V : GridVert m → Fin V.n),
        IsValidCombMan3 M V ∧
        IsSubmanifoldInclusion V K' ι₂ ∧
        IsValidGridDiskMap M O_B m V f_V ∧
        gridSingComplexity m f_V = gridSingComplexity m f' ∧
        (∀ ε : Fin V.n → Fin V.n → ZMod 2,
          IsZMod2Cocycle1 V ε →
          (∃ s_X : Fin V.n → ZMod 2, ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a) →
          ∃ φ : Fin V.n → ZMod 2,
            ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u) :=
by
  intro M O_B m K' f' hValid hDisk hFull
  let V : CombMan3 := truncNhdCombMan m K' f'
  let ι₂ : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) := truncNhdInclusion m K' f'
  let f_V : GridVert m → Fin V.n := truncNhdDiskMap m K' f'
  obtain ⟨hTetsNe, hNodup, hNonOrphan, hDet, hFaceCnt, hPreconn, hOldBdry⟩ :=
    trunc_nhd_simplicial_det_and_facets M O_B m K' f' hValid hDisk
  obtain ⟨hEdgeLinks, hVertLinks⟩ :=
    trunc_nhd_edge_and_vertex_links M m K' f' hValid
  obtain ⟨hStarInj, hSubInc⟩ :=
    trunc_nhd_staircase_submanifold_inclusion M m K' f' hValid
  obtain ⟨hDiskV, hSingEq, hCochain⟩ :=
    trunc_nhd_grid_disk_and_cochain_ext M O_B m K' f' hValid hDisk hFull
  have hMapsM : Set.MapsTo V.geomMap V.carrier M := by
    intro w hw
    rw [← hSubInc.2.2.1 w]
    exact hValid.2.2.2.2.2.2.2.2.2.1 (hSubInc.1 hw)
  exact ⟨V, ι₂, f_V,
    ⟨hTetsNe, hNodup, hNonOrphan, hDet, hStarInj, hFaceCnt,
      hEdgeLinks, hVertLinks, hPreconn, hMapsM, hOldBdry⟩,
    hSubInc, hDiskV, hSingEq, hCochain⟩


theorem zmod2_double_cover_and_grid_sing_descent : ∀ (M O_B : Set R3) (m : ℕ) (V : CombMan3) (f_V : GridVert m → Fin V.n),
      IsValidCombMan3 M V →
      IsValidGridDiskMap M O_B m V f_V →
      (∀ ε : Fin V.n → Fin V.n → ZMod 2,
        IsZMod2Cocycle1 V ε →
        (∃ s_X : Fin V.n → ZMod 2, ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a) →
        ∃ φ : Fin V.n → ZMod 2,
          ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u) →
      ¬ HasTrivialZMod2H1 V →
      ∃ (V_tilde : CombMan3) (p_cov : Fin V_tilde.n → Fin V.n)
        (τ_cov : Fin V_tilde.n → Fin V_tilde.n) (f_tilde : GridVert m → Fin V_tilde.n),
        IsValidCombMan3 M V_tilde ∧
        IsZMod2DoubleCover V V_tilde p_cov τ_cov ∧
        IsValidGridDiskMap M O_B m V_tilde f_tilde ∧
        gridSingComplexity m f_tilde < gridSingComplexity m f_V :=
by
  intro M O_B m V f_V hValid hDisk hCochain hNotTriv
  have hExEps : ∃ ε : Fin V.n → Fin V.n → ZMod 2,
      IsZMod2Cocycle1 V ε ∧
      ¬ ∃ φ : Fin V.n → ZMod 2,
        ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u := by
    classical
    unfold HasTrivialZMod2H1 at hNotTriv
    rw [not_forall] at hNotTriv
    obtain ⟨ε, hNotImp⟩ := hNotTriv
    rw [not_imp] at hNotImp
    exact ⟨ε, hNotImp⟩
  obtain ⟨ε, hCoc, hNotCob⟩ := hExEps
  have hNotGridCob :
      ¬ ∃ s_X : Fin V.n → ZMod 2, ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a :=
    fun hs => hNotCob (hCochain ε hCoc hs)

  
  let covVert : Fin V.n → ZMod 2 → Fin (2 * V.n) :=
    fun u b => ⟨2 * u.val + b.val, by have hb : b.val < 2 := ZMod.val_lt b; omega⟩
  let p_cov : Fin (2 * V.n) → Fin V.n :=
    fun w => ⟨w.val / 2, by omega⟩
  let covSheet : Fin (2 * V.n) → ZMod 2 :=
    fun w => ((w.val % 2 : ℕ) : ZMod 2)
  let τ_cov : Fin (2 * V.n) → Fin (2 * V.n) :=
    fun w => covVert (p_cov w) (covSheet w + 1)
  let covLiftTet : Fin V.n × Fin V.n × Fin V.n × Fin V.n → ZMod 2 →
      Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n) :=
    fun t b₀ =>
      (covVert t.1 b₀,
       covVert t.2.1 (b₀ + ε t.1 t.2.1),
       covVert t.2.2.1 (b₀ + ε t.1 t.2.2.1),
       covVert t.2.2.2 (b₀ + ε t.1 t.2.2.2))
  let covTets : List (Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n)) :=
    V.tets.flatMap (fun t => [covLiftTet t 0, covLiftTet t 1])
  let V_til : CombMan3 :=
    { n := 2 * V.n
      pos := fun w => V.pos (p_cov w)
      tets := covTets
      oldBdry := ((Finset.univ : Finset (Finset (Fin (2 * V.n)))).filter (fun f =>
        f.card = 3 ∧
        (covTets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∧
        f.image p_cov ∈ V.oldBdry)).toList }

  
  have hz2_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by
    intro b
    have hlt : b.val < 2 := ZMod.val_lt b
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with h0 | h1
    · left; rw [← ZMod.natCast_zmod_val b, h0]; rfl
    · right; rw [← ZMod.natCast_zmod_val b, h1]; rfl
  have hz2_add_one_add_one : ∀ b : ZMod 2, (b + 1) + 1 = b := by
    intro b; rcases hz2_cases b with rfl | rfl <;> decide
  have hz2_add_one_ne : ∀ b : ZMod 2, b + 1 ≠ b := by
    intro b; rcases hz2_cases b with rfl | rfl <;> decide
  have hz2_either : ∀ b b' : ZMod 2, b' = b ∨ b' = b + 1 := by
    intro b b'; rcases hz2_cases b with rfl | rfl <;> rcases hz2_cases b' with rfl | rfl <;> decide
  have hz2_eq_of_add_eq : ∀ a b c : ZMod 2, a + b = c → a = c + b := by
    intro a b c
    rcases hz2_cases a with rfl | rfl <;> rcases hz2_cases b with rfl | rfl <;>
      rcases hz2_cases c with rfl | rfl <;> decide
  have hz2_sub_eq_add : ∀ a b : ZMod 2, a - b = a + b := by
    intro a b; rcases hz2_cases a with rfl | rfl <;> rcases hz2_cases b with rfl | rfl <;> decide
  have hz2_coc_shift : ∀ b₀ x y z : ZMod 2, x + y + z = 0 → (b₀ + x) + z = b₀ + y := by
    intro b₀ x y z
    rcases hz2_cases b₀ with rfl | rfl <;> rcases hz2_cases x with rfl | rfl <;>
      rcases hz2_cases y with rfl | rfl <;> rcases hz2_cases z with rfl | rfl <;> decide
  have hz2_coc_sum : ∀ x y z : ZMod 2, x + y + z = 0 → x + y = z := by
    intro x y z
    rcases hz2_cases x with rfl | rfl <;> rcases hz2_cases y with rfl | rfl <;>
      rcases hz2_cases z with rfl | rfl <;> decide
  have hz2_coc_diff : ∀ b₀ x y z : ZMod 2, x + z + y = 0 → (b₀ + y) - (b₀ + x) = z := by
    intro b₀ x y z
    rcases hz2_cases b₀ with rfl | rfl <;> rcases hz2_cases x with rfl | rfl <;>
      rcases hz2_cases y with rfl | rfl <;> rcases hz2_cases z with rfl | rfl <;> decide

  have hp_vert : ∀ (u : Fin V.n) (b : ZMod 2), p_cov (covVert u b) = u := by
    intro u b
    apply Fin.ext
    dsimp only [p_cov, covVert]
    have hb : b.val < 2 := ZMod.val_lt b
    omega
  have hs_vert : ∀ (u : Fin V.n) (b : ZMod 2), covSheet (covVert u b) = b := by
    intro u b
    dsimp only [covSheet, covVert]
    have hb : b.val < 2 := ZMod.val_lt b
    have hmod : (2 * u.val + b.val) % 2 = b.val := by omega
    rw [hmod]
    exact ZMod.natCast_zmod_val b
  have hvert_ps : ∀ w : Fin (2 * V.n), covVert (p_cov w) (covSheet w) = w := by
    intro w
    apply Fin.ext
    dsimp only [covVert, p_cov, covSheet]
    have hmod_lt : w.val % 2 < 2 := Nat.mod_lt w.val (by omega)
    have hval : (((w.val % 2 : ℕ) : ZMod 2)).val = w.val % 2 := ZMod.val_natCast_of_lt hmod_lt
    rw [hval]
    omega
  have hvert_inj : ∀ u₁ b₁ u₂ b₂, covVert u₁ b₁ = covVert u₂ b₂ ↔ u₁ = u₂ ∧ b₁ = b₂ := by
    intro u₁ b₁ u₂ b₂
    constructor
    · intro h
      exact ⟨by simpa only [hp_vert] using congrArg p_cov h,
             by simpa only [hs_vert] using congrArg covSheet h⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hτ_vert : ∀ (u : Fin V.n) (b : ZMod 2), τ_cov (covVert u b) = covVert u (b + 1) := by
    intro u b
    dsimp only [τ_cov]
    rw [hp_vert, hs_vert]
  have hτ_inv : ∀ w : Fin (2 * V.n), τ_cov (τ_cov w) = w := by
    intro w
    dsimp only [τ_cov]
    rw [hp_vert, hs_vert, hz2_add_one_add_one, hvert_ps]
  have hτ_ne : ∀ w : Fin (2 * V.n), τ_cov w ≠ w := by
    intro w heq
    have hs : covSheet (τ_cov w) = covSheet w := congrArg covSheet heq
    dsimp only [τ_cov] at hs
    rw [hs_vert] at hs
    exact hz2_add_one_ne (covSheet w) hs
  have hp_τ : ∀ w : Fin (2 * V.n), p_cov (τ_cov w) = p_cov w := by
    intro w
    dsimp only [τ_cov]
    exact hp_vert (p_cov w) (covSheet w + 1)

  
  let φ : Fin V.n → ZMod 2 → Fin V.n → Fin (2 * V.n) :=
    fun v₀ b₀ u => covVert u (b₀ + ε v₀ u)
  have hp_φ : ∀ v₀ b₀ u, p_cov (φ v₀ b₀ u) = u :=
    fun v₀ b₀ u => hp_vert u (b₀ + ε v₀ u)
  have hφ_inj : ∀ v₀ b₀, Function.Injective (φ v₀ b₀) :=
    fun v₀ b₀ u₁ u₂ h => by simpa only [hp_φ] using congrArg p_cov h
  have hφ_self : ∀ v₀ b₀, φ v₀ b₀ v₀ = covVert v₀ b₀ := by
    intro v₀ b₀
    dsimp only [φ]
    rw [hCoc.1 v₀, add_zero]
  have himg_p_φ : ∀ v₀ b₀ (s : Finset (Fin V.n)), (s.image (φ v₀ b₀)).image p_cov = s := by
    intro v₀ b₀ s
    ext u
    simp [hp_φ]
  have hTetImg : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (b_base : ZMod 2),
      tetFinset (covLiftTet t b_base) =
        (tetFinset t).image (fun u => covVert u (b_base + ε t.1 u)) := by
    intro t b_base
    simp only [tetFinset, covLiftTet, Finset.image_insert, Finset.image_singleton,
      hCoc.1 t.1, add_zero]
  have hTetProj : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (b_base : ZMod 2),
      (tetFinset (covLiftTet t b_base)).image p_cov = tetFinset t := by
    intro t b_base
    rw [hTetImg]
    ext u
    simp [hp_vert]
  have hTetDeck : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (b_base : ZMod 2),
      (tetFinset (covLiftTet t b_base)).image τ_cov = tetFinset (covLiftTet t (b_base + 1)) := by
    intro t b_base
    rw [hTetImg, hTetImg, Finset.image_image]
    refine Finset.image_congr fun u _ => ?_
    dsimp only [Function.comp_apply]
    rw [hτ_vert, add_right_comm]
  have hLiftMem : ∀ t ∈ V.tets, ∀ b_base : ZMod 2, covLiftTet t b_base ∈ covTets := by
    intro t ht b_base
    dsimp only [covTets]
    rw [List.mem_flatMap]
    refine ⟨t, ht, ?_⟩
    rcases hz2_cases b_base with rfl | rfl <;> simp
  have hMemCovTets : ∀ t_til ∈ covTets, ∃ t ∈ V.tets, ∃ b_base : ZMod 2,
      t_til = covLiftTet t b_base := by
    intro t_til ht_til
    dsimp only [covTets] at ht_til
    rw [List.mem_flatMap] at ht_til
    rcases ht_til with ⟨t, ht, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨t, ht, 0, rfl⟩
    · exact ⟨t, ht, 1, rfl⟩
  have hTetSec : ∀ t ∈ V.tets, ∀ v₀ ∈ tetFinset t, ∀ b₀ : ZMod 2,
      tetFinset (covLiftTet t (b₀ + ε t.1 v₀)) = (tetFinset t).image (φ v₀ b₀) := by
    intro t ht v₀ hv₀ b₀
    rw [hTetImg]
    refine Finset.image_congr fun u hu => ?_
    dsimp only [φ]
    have ht1 : t.1 ∈ tetFinset t := by simp [tetFinset]
    rw [hz2_coc_shift b₀ _ _ _ (hCoc.2.2 t ht t.1 ht1 v₀ hv₀ u hu)]
  have hSubEquiv : ∀ (s : Finset (Fin V.n)) (v₀ : Fin V.n) (b₀ : ZMod 2), v₀ ∈ s →
      ∀ t ∈ V.tets, ∀ b_base : ZMod 2,
        s.image (φ v₀ b₀) ⊆ tetFinset (covLiftTet t b_base) ↔
          (s ⊆ tetFinset t ∧ b_base = b₀ + ε t.1 v₀) := by
    intro s v₀ b₀ hv₀ t ht b_base
    constructor
    · intro hsub
      have hs_sub : s ⊆ tetFinset t := by
        have h1 := Finset.image_subset_image (f := p_cov) hsub
        rwa [himg_p_φ, hTetProj] at h1
      have hv_mem : covVert v₀ b₀ ∈ tetFinset (covLiftTet t b_base) :=
        hsub (by rw [← hφ_self v₀ b₀]; exact Finset.mem_image_of_mem _ hv₀)
      rw [hTetImg, Finset.mem_image] at hv_mem
      rcases hv_mem with ⟨u, _, hu_eq⟩
      rcases (hvert_inj _ _ _ _).mp hu_eq with ⟨rfl, hb⟩
      exact ⟨hs_sub, hz2_eq_of_add_eq _ _ _ hb⟩
    · rintro ⟨hs_sub, rfl⟩
      rw [hTetSec t ht v₀ (hs_sub hv₀) b₀]
      exact Finset.image_subset_image hs_sub
  have hFilterEq : ∀ (s : Finset (Fin V.n)) (v₀ : Fin V.n) (b₀ : ZMod 2), v₀ ∈ s →
      covTets.filter (fun t_til => decide (s.image (φ v₀ b₀) ⊆ tetFinset t_til)) =
        (V.tets.filter (fun t => decide (s ⊆ tetFinset t))).map
          (fun t => covLiftTet t (b₀ + ε t.1 v₀)) := by
    intro s v₀ b₀ hv₀
    have hAux : ∀ L : List (Fin V.n × Fin V.n × Fin V.n × Fin V.n),
        (∀ t ∈ L, t ∈ V.tets) →
        (L.flatMap (fun t => [covLiftTet t 0, covLiftTet t 1])).filter
          (fun t_til => decide (s.image (φ v₀ b₀) ⊆ tetFinset t_til)) =
        (L.filter (fun t => decide (s ⊆ tetFinset t))).map
          (fun t => covLiftTet t (b₀ + ε t.1 v₀)) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons t ts ih =>
        have ht : t ∈ V.tets := hL t List.mem_cons_self
        have hts : ∀ t' ∈ ts, t' ∈ V.tets := fun t' ht' => hL t' (List.mem_cons_of_mem t ht')
        have h0 := hSubEquiv s v₀ b₀ hv₀ t ht 0
        have h1 := hSubEquiv s v₀ b₀ hv₀ t ht 1
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons]
        by_cases hs : s ⊆ tetFinset t
        · rcases hz2_cases (b₀ + ε t.1 v₀) with hb0 | hb1
          · have hd0 : decide (s.image (φ v₀ b₀) ⊆ tetFinset (covLiftTet t 0)) = true :=
              decide_eq_true_eq.mpr (h0.mpr ⟨hs, hb0.symm⟩)
            have hd1 : decide (s.image (φ v₀ b₀) ⊆ tetFinset (covLiftTet t 1)) = false :=
              decide_eq_false_iff_not.mpr (fun hc => by
                have := (h1.mp hc).2; rw [hb0] at this; exact absurd this (by decide))
            simp only [hd0, hd1, decide_eq_true hs, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, hb0, ih hts]
          · have hd0 : decide (s.image (φ v₀ b₀) ⊆ tetFinset (covLiftTet t 0)) = false :=
              decide_eq_false_iff_not.mpr (fun hc => by
                have := (h0.mp hc).2; rw [hb1] at this; exact absurd this (by decide))
            have hd1 : decide (s.image (φ v₀ b₀) ⊆ tetFinset (covLiftTet t 1)) = true :=
              decide_eq_true_eq.mpr (h1.mpr ⟨hs, hb1.symm⟩)
            simp only [hd0, hd1, decide_eq_true hs, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, hb1, ih hts]
        · have hd0 : decide (s.image (φ v₀ b₀) ⊆ tetFinset (covLiftTet t 0)) = false :=
            decide_eq_false_iff_not.mpr (fun hc => hs (h0.mp hc).1)
          have hd1 : decide (s.image (φ v₀ b₀) ⊆ tetFinset (covLiftTet t 1)) = false :=
            decide_eq_false_iff_not.mpr (fun hc => hs (h1.mp hc).1)
          simp only [hd0, hd1, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte, ih hts]
    exact hAux V.tets (fun t ht => ht)

  have hSimpDown : ∀ (s_til : Finset (Fin (2 * V.n))) (w₀ : Fin (2 * V.n)),
      w₀ ∈ s_til →
      (∃ t_til ∈ covTets, s_til ⊆ tetFinset t_til) →
      s_til = (s_til.image p_cov).image (φ (p_cov w₀) (covSheet w₀)) ∧
      V.isSimplexOf (s_til.image p_cov) ∧
      s_til.card = (s_til.image p_cov).card := by
    intro s_til w₀ hw₀ ⟨t_til, ht_til, hsub_til⟩
    obtain ⟨t, ht, b_base, rfl⟩ := hMemCovTets t_til ht_til
    let v₀ := p_cov w₀
    let b₀ := covSheet w₀
    have hw₀_tet : w₀ ∈ tetFinset (covLiftTet t b_base) := hsub_til hw₀
    rw [hTetImg, Finset.mem_image] at hw₀_tet
    rcases hw₀_tet with ⟨u₀, hu₀, hu₀_eq⟩
    have hv₀_eq : u₀ = v₀ := by simpa only [hp_vert, v₀] using congrArg p_cov hu₀_eq
    subst hv₀_eq
    have hb₀_eq : b_base + ε t.1 v₀ = b₀ := by
      simpa only [hs_vert, b₀] using congrArg covSheet hu₀_eq
    have hb_base : b_base = b₀ + ε t.1 v₀ := hz2_eq_of_add_eq _ _ _ hb₀_eq
    have htet_eq : tetFinset (covLiftTet t b_base) = (tetFinset t).image (φ v₀ b₀) := by
      rw [hb_base]
      exact hTetSec t ht v₀ hu₀ b₀
    have hs_eq : s_til = (s_til.image p_cov).image (φ v₀ b₀) := by
      ext w
      constructor
      · intro hw
        have hw_tet : w ∈ (tetFinset t).image (φ v₀ b₀) := htet_eq ▸ hsub_til hw
        rw [Finset.mem_image] at hw_tet ⊢
        rcases hw_tet with ⟨u, _, rfl⟩
        exact ⟨u, Finset.mem_image.mpr ⟨φ v₀ b₀ u, hw, hp_φ v₀ b₀ u⟩, rfl⟩
      · intro hw
        rw [Finset.mem_image] at hw
        rcases hw with ⟨u, hu, rfl⟩
        rw [Finset.mem_image] at hu
        rcases hu with ⟨w', hw', rfl⟩
        have hw'_tet : w' ∈ (tetFinset t).image (φ v₀ b₀) := htet_eq ▸ hsub_til hw'
        rw [Finset.mem_image] at hw'_tet
        rcases hw'_tet with ⟨u', _, rfl⟩
        rwa [hp_φ]
    have hs_sub : s_til.image p_cov ⊆ tetFinset t := by
      have h1 := Finset.image_subset_image (f := p_cov) hsub_til
      rwa [hTetProj] at h1
    refine ⟨hs_eq, ⟨⟨v₀, Finset.mem_image_of_mem p_cov hw₀⟩, t, ht, hs_sub⟩, ?_⟩
    conv_lhs => rw [hs_eq]
    exact Finset.card_image_of_injective _ (hφ_inj v₀ b₀)

  have hOldBdryIff : ∀ f : Finset (Fin (2 * V.n)),
      f ∈ V_til.oldBdry ↔ (V_til.isBdryFace f ∧ f.image p_cov ∈ V.oldBdry) := by
    intro f
    dsimp only [V_til, CombMan3.isBdryFace]
    rw [Finset.mem_toList, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, and_assoc]

  have hBdryUp : ∀ (g : Finset (Fin V.n)) (v₀ : Fin V.n) (b₀ : ZMod 2),
      V.isBdryFace g → v₀ ∈ g →
      V_til.isBdryFace (g.image (φ v₀ b₀)) ∧ (g.image (φ v₀ b₀)).image p_cov = g := by
    intro g v₀ b₀ ⟨hcard, hlen⟩ hv₀
    refine ⟨⟨?_, ?_⟩, himg_p_φ v₀ b₀ g⟩
    · rw [Finset.card_image_of_injective _ (hφ_inj v₀ b₀)]
      exact hcard
    · dsimp only [V_til]
      rw [hFilterEq g v₀ b₀ hv₀, List.length_map]
      exact hlen

  have hBdryDown : ∀ (f_til : Finset (Fin (2 * V.n))) (w₀ : Fin (2 * V.n)),
      V_til.isBdryFace f_til → w₀ ∈ f_til →
      f_til = (f_til.image p_cov).image (φ (p_cov w₀) (covSheet w₀)) ∧
      V.isBdryFace (f_til.image p_cov) := by
    intro f_til w₀ ⟨hcard, hlen⟩ hw₀
    have hex_tet : ∃ t_til ∈ covTets, f_til ⊆ tetFinset t_til := by
      cases hL : covTets.filter (fun t_til => decide (f_til ⊆ tetFinset t_til)) with
      | nil =>
        dsimp only [V_til] at hlen
        rw [hL] at hlen
        simp at hlen
      | cons t_til rest =>
        have hmem : t_til ∈ covTets.filter (fun t_til => decide (f_til ⊆ tetFinset t_til)) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at hmem
        exact ⟨t_til, hmem.1, of_decide_eq_true hmem.2⟩
    obtain ⟨hf_eq, _, hcard_eq⟩ := hSimpDown f_til w₀ hw₀ hex_tet
    refine ⟨hf_eq, ⟨hcard_eq.symm.trans hcard, ?_⟩⟩
    have hv₀_in : p_cov w₀ ∈ f_til.image p_cov := Finset.mem_image_of_mem p_cov hw₀
    have hflt := hFilterEq (f_til.image p_cov) (p_cov w₀) (covSheet w₀) hv₀_in
    rw [← hf_eq] at hflt
    dsimp only [V_til] at hlen
    rw [hflt, List.length_map] at hlen
    exact hlen

  have hBdrySubIff : ∀ (s : Finset (Fin V.n)) (v₀ : Fin V.n) (b₀ : ZMod 2),
      v₀ ∈ s →
      ((∃ f_til : Finset (Fin (2 * V.n)), V_til.isBdryFace f_til ∧ s.image (φ v₀ b₀) ⊆ f_til) ↔
       (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ s ⊆ f)) := by
    intro s v₀ b₀ hv₀
    constructor
    · rintro ⟨f_til, hf_bdry, hsub⟩
      have hw₀ : covVert v₀ b₀ ∈ f_til :=
        hsub (by rw [← hφ_self v₀ b₀]; exact Finset.mem_image_of_mem _ hv₀)
      obtain ⟨_, hf_V⟩ := hBdryDown f_til (covVert v₀ b₀) hf_bdry hw₀
      refine ⟨f_til.image p_cov, hf_V, ?_⟩
      have h1 := Finset.image_subset_image (f := p_cov) hsub
      rwa [himg_p_φ] at h1
    · rintro ⟨f, hf_V, hsub⟩
      exact ⟨f.image (φ v₀ b₀), (hBdryUp f v₀ b₀ hf_V (hsub hv₀)).1,
        Finset.image_subset_image hsub⟩

  
  have hGeomPush : ∀ y : Fin (2 * V.n) → ℝ, V.geomMap (pushBary p_cov y) = V_til.geomMap y := by
    intro y
    unfold CombMan3.geomMap pushBary
    simp_rw [Finset.sum_smul]
    have hcongr : ∀ j : Fin V.n,
        ∑ i ∈ Finset.univ.filter (fun i => p_cov i = j), y i • V.pos j =
        ∑ i ∈ Finset.univ.filter (fun i => p_cov i = j), y i • V_til.pos i := by
      intro j
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      dsimp only [V_til]
      rw [hi.2]
    simp_rw [hcongr]
    exact Finset.sum_fiberwise Finset.univ p_cov (fun i => y i • V_til.pos i)

  have hSimpPush : ∀ (s_til : Finset (Fin (2 * V.n))) (y : Fin (2 * V.n) → ℝ),
      y ∈ simplexCarrier (2 * V.n) s_til →
      pushBary p_cov y ∈ simplexCarrier V.n (s_til.image p_cov) := by
    intro s_til y ⟨hy_nonneg, hy_sum, hy_zero⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact Finset.sum_nonneg (fun i _ => hy_nonneg i)
    · exact (Finset.sum_fiberwise Finset.univ p_cov y).trans hy_sum
    · intro j hj_not
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      refine hy_zero i fun hi_in => hj_not ?_
      rw [← hi.2]
      exact Finset.mem_image_of_mem p_cov hi_in

  have hStarBij : ∀ w₀ : Fin (2 * V.n),
      Set.BijOn (pushBary p_cov) (V_til.closedStar w₀) (V.closedStar (p_cov w₀)) := by
    intro w₀
    let v₀ := p_cov w₀
    let b₀ := covSheet w₀
    let ψ := φ v₀ b₀
    let liftStar : (Fin V.n → ℝ) → (Fin (2 * V.n) → ℝ) :=
      fun z w => if w = ψ (p_cov w) then z (p_cov w) else 0
    have hMaps : Set.MapsTo (pushBary p_cov) (V_til.closedStar w₀) (V.closedStar v₀) := by
      rintro y ⟨t_til, ht_til, hw₀_tet, hy_simp⟩
      obtain ⟨t, ht, b_base, rfl⟩ := hMemCovTets t_til ht_til
      have hv₀_tet : v₀ ∈ tetFinset t := by
        rw [← hTetProj t b_base]
        exact Finset.mem_image_of_mem p_cov hw₀_tet
      refine ⟨t, ht, hv₀_tet, ?_⟩
      simpa only [hTetProj t b_base] using hSimpPush (tetFinset (covLiftTet t b_base)) y hy_simp
    have hLeftInv : ∀ y ∈ V_til.closedStar w₀, liftStar (pushBary p_cov y) = y := by
      rintro y ⟨t_til, ht_til, hw₀_tet, hy_simp⟩
      obtain ⟨htet_eq, _, _⟩ :=
        hSimpDown (tetFinset t_til) w₀ hw₀_tet ⟨t_til, ht_til, Finset.Subset.refl _⟩
      have hy_off : ∀ w : Fin (2 * V.n), w ≠ ψ (p_cov w) → y w = 0 := by
        intro w hne
        refine hy_simp.2.2 w fun hw_in => hne ?_
        rw [htet_eq, Finset.mem_image] at hw_in
        rcases hw_in with ⟨u, _, rfl⟩
        dsimp only [ψ]
        rw [hp_φ]
      have hpush_val : ∀ u : Fin V.n, pushBary p_cov y u = y (ψ u) := by
        intro u
        unfold pushBary
        refine Finset.sum_eq_single (ψ u) ?_ ?_
        · intro w hw hne
          rw [Finset.mem_filter] at hw
          exact hy_off w (by rwa [hw.2])
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_φ v₀ b₀ u⟩)
      funext w
      dsimp only [liftStar]
      split_ifs with hw_eq
      · rw [hpush_val (p_cov w), ← hw_eq]
      · exact (hy_off w hw_eq).symm
    have hRightInv : ∀ z : Fin V.n → ℝ, pushBary p_cov (liftStar z) = z := by
      intro z
      funext u
      unfold pushBary
      rw [Finset.sum_eq_single (ψ u)]
      · dsimp only [liftStar, ψ]
        simp only [hp_φ, ↓reduceIte]
      · intro w hw hne
        rw [Finset.mem_filter] at hw
        dsimp only [liftStar]
        have hne' : w ≠ ψ (p_cov w) := by rwa [hw.2]
        simp only [hne', ↓reduceIte]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_φ v₀ b₀ u⟩)
    refine ⟨hMaps, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [← hLeftInv y₁ hy₁, ← hLeftInv y₂ hy₂, heq]
    · rintro z ⟨t, ht, hv₀_tet, hz_simp⟩
      refine ⟨liftStar z, ?_, hRightInv z⟩
      let t_til := covLiftTet t (b₀ + ε t.1 v₀)
      have ht_til : t_til ∈ covTets := hLiftMem t ht (b₀ + ε t.1 v₀)
      have htet_eq : tetFinset t_til = (tetFinset t).image ψ := hTetSec t ht v₀ hv₀_tet b₀
      have hw₀_in : w₀ ∈ tetFinset t_til := by
        rw [htet_eq, ← hvert_ps w₀, ← hφ_self v₀ b₀]
        exact Finset.mem_image_of_mem ψ hv₀_tet
      refine ⟨t_til, ht_til, hw₀_in, ?_, ?_, ?_⟩
      · intro w
        dsimp only [liftStar]
        split_ifs
        · exact hz_simp.1 (p_cov w)
        · exact le_rfl
      · calc ∑ w : Fin (2 * V.n), liftStar z w
            = ∑ u : Fin V.n, pushBary p_cov (liftStar z) u :=
              (Finset.sum_fiberwise Finset.univ p_cov (liftStar z)).symm
          _ = ∑ u : Fin V.n, z u := by rw [hRightInv z]
          _ = 1 := hz_simp.2.1
      · intro w hw_not
        dsimp only [liftStar]
        split_ifs with hw_eq
        · refine hz_simp.2.2 (p_cov w) fun hp_in => hw_not ?_
          rw [htet_eq, hw_eq]
          exact Finset.mem_image_of_mem ψ hp_in
        · rfl

  have hDoubleCov : IsZMod2DoubleCover V V_til p_cov τ_cov := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hStarBij, hOldBdryIff⟩
    · intro w
      exact ⟨hτ_inv w, hτ_ne w, hp_τ w⟩
    · intro u
      refine ⟨covVert u 0, hp_vert u 0, ?_⟩
      intro w'
      constructor
      · intro hpw'
        rcases hz2_either 0 (covSheet w') with hs0 | hs1
        · left
          rw [← hvert_ps w', hpw', hs0]
        · right
          rw [hτ_vert, ← hvert_ps w', hpw', hs1]
      · rintro (rfl | rfl)
        · exact hp_vert u 0
        · rw [hp_τ, hp_vert]
    · intro w; rfl
    · intro t_til ht_til
      obtain ⟨t, ht, b_base, rfl⟩ := hMemCovTets t_til ht_til
      refine ⟨?_, ?_⟩
      · rw [hTetProj]
        exact List.mem_map_of_mem ht
      · rw [hTetDeck]
        exact List.mem_map_of_mem (hLiftMem t ht (b_base + 1))
    · intro t ht
      exact ⟨covLiftTet t 0, hLiftMem t ht 0, hTetProj t 0⟩

  
  let stdBary : ∀ n : ℕ, Fin n → Fin n → ℝ :=
    fun n u i => if i = u then 1 else 0
  have hStdBaryMem : ∀ (n : ℕ) (s : Finset (Fin n)) (u : Fin n),
      u ∈ s → stdBary n u ∈ simplexCarrier n s := by
    intro n s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i; dsimp only [stdBary]; split_ifs <;> norm_num
    · dsimp only [stdBary]
      simp [Finset.sum_ite_eq']
    · intro i hi_not
      dsimp only [stdBary]
      split_ifs with heq
      · exact absurd (heq ▸ hu) hi_not
      · rfl
  have hSimpPreconn : ∀ (n : ℕ) (s : Finset (Fin n)), IsPreconnected (simplexCarrier n s) := by
    intro n s
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change 0 ≤ a * x i + b * y i
      nlinarith [hx.1 i, hy.1 i]
    · change ∑ i : Fin n, (a * x i + b * y i) = 1
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one]
      exact hab
    · intro i hi_not
      change a * x i + b * y i = 0
      rw [hx.2.2 i hi_not, hy.2.2 i hi_not]
      ring

  let Adj1 : ∀ K : CombMan3, Fin K.n → Fin K.n → Prop :=
    fun K a b => ∃ t ∈ K.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t

  obtain ⟨hTetsNe_V, hNodup_V, hEveryVert_V, hDet_V, hInjStar_V, hFace3_V,
    hEdgeLk_V, hVertLk_V, hPreconn_V, hMapsM_V, hOldBdry_V⟩ := hValid

  have hPreconn_til : IsPreconnected V_til.carrier := by
    classical
    cases hL0 : V.tets with
    | nil => exact absurd hL0 hTetsNe_V
    | cons t₀ ts_rest =>
      have ht₀ : t₀ ∈ V.tets := by rw [hL0]; exact List.mem_cons_self
      let u₀ : Fin V.n := t₀.1
      have hu₀_tet : u₀ ∈ tetFinset t₀ := by simp [u₀, tetFinset]

      
      have hConn1_V : ∀ v : Fin V.n, Relation.ReflTransGen (Adj1 V) u₀ v := by
        let C₀ : Finset (Fin V.n) :=
          Finset.univ.filter (fun u => Relation.ReflTransGen (Adj1 V) u₀ u)
        let Φ_ind : (Fin V.n → ℝ) → ℝ := fun z => ∑ u ∈ C₀, z u
        have hContΦ : Continuous Φ_ind :=
          continuous_finsetSum C₀ (fun u _ => continuous_apply u)
        have hBinΦ : ∀ z ∈ V.carrier, Φ_ind z = 1 ∨ Φ_ind z = 0 := by
          rintro z ⟨t, ht, hz⟩
          by_cases ht1 : t.1 ∈ C₀
          · left
            rw [Finset.mem_filter] at ht1
            have htet_sub : ∀ v ∈ tetFinset t, v ∈ C₀ := by
              intro v hv
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _,
                ht1.2.tail ⟨t, ht, by simp [tetFinset], hv⟩⟩
            dsimp only [Φ_ind]
            have hsum_eq : ∑ u ∈ C₀, z u = ∑ u : Fin V.n, z u := by
              refine Finset.sum_subset (Finset.subset_univ C₀) fun i _ hi_not => ?_
              exact hz.2.2 i (fun hi_tet => hi_not (htet_sub i hi_tet))
            exact hsum_eq.trans hz.2.1
          · right
            dsimp only [Φ_ind]
            refine Finset.sum_eq_zero fun u hu_C => ?_
            refine hz.2.2 u fun hu_tet => ht1 ?_
            rw [Finset.mem_filter] at hu_C ⊢
            exact ⟨Finset.mem_univ _,
              hu_C.2.tail ⟨t, ht, hu_tet, by simp [tetFinset]⟩⟩
        let U₁ : Set (Fin V.n → ℝ) := {z | (1 / 2 : ℝ) < Φ_ind z}
        let U₀ : Set (Fin V.n → ℝ) := {z | Φ_ind z < (1 / 2 : ℝ)}
        have hOpen₁ : IsOpen U₁ := isOpen_lt continuous_const hContΦ
        have hOpen₀ : IsOpen U₀ := isOpen_lt hContΦ continuous_const
        have hDisj : Disjoint U₁ U₀ := by
          rw [Set.disjoint_left]
          intro z hz1 hz0
          change (1 / 2 : ℝ) < Φ_ind z at hz1
          change Φ_ind z < (1 / 2 : ℝ) at hz0
          linarith
        have hUnion : V.carrier ⊆ U₁ ∪ U₀ := by
          intro z hz
          rcases hBinΦ z hz with h1 | h0
          · left; change (1 / 2 : ℝ) < Φ_ind z; linarith
          · right; change Φ_ind z < (1 / 2 : ℝ); linarith
        have hu₀_C : u₀ ∈ C₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
        have hBaseMem : (V.carrier ∩ U₁).Nonempty := by
          refine ⟨stdBary V.n u₀, ⟨t₀, ht₀, hStdBaryMem V.n (tetFinset t₀) u₀ hu₀_tet⟩, ?_⟩
          change (1 / 2 : ℝ) < ∑ u ∈ C₀, stdBary V.n u₀ u
          dsimp only [stdBary]
          simp only [Finset.sum_ite_eq' C₀ u₀, hu₀_C, ↓reduceIte]
          norm_num
        have hSubU₁ : V.carrier ⊆ U₁ :=
          hPreconn_V.subset_left_of_subset_union hOpen₁ hOpen₀ hDisj hUnion hBaseMem
        intro v
        obtain ⟨tv, htv, hv_tet⟩ := hEveryVert_V v
        have hv_U₁ : stdBary V.n v ∈ U₁ :=
          hSubU₁ ⟨tv, htv, hStdBaryMem V.n (tetFinset tv) v hv_tet⟩
        change (1 / 2 : ℝ) < ∑ u ∈ C₀, stdBary V.n v u at hv_U₁
        dsimp only [stdBary] at hv_U₁
        rw [Finset.sum_ite_eq' C₀ v] at hv_U₁
        by_contra hnv
        have hv_not_C : v ∉ C₀ := fun hc => hnv (Finset.mem_filter.mp hc).2
        simp only [hv_not_C, ↓reduceIte] at hv_U₁
        norm_num at hv_U₁

      
      let w₀ : Fin (2 * V.n) := covVert u₀ 0
      let ConnTil := Relation.ReflTransGen (Adj1 V_til)
      have hAdjSymm : ∀ a b : Fin (2 * V.n), Adj1 V_til a b → Adj1 V_til b a := by
        rintro a b ⟨t_til, ht_til, ha, hb⟩
        exact ⟨t_til, ht_til, hb, ha⟩
      have hConnSymm : ∀ a b : Fin (2 * V.n), ConnTil a b → ConnTil b a := by
        intro a b hrel
        induction hrel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          exact (Relation.ReflTransGen.single (hAdjSymm _ _ hstep)).trans ih
      have hConnDeck : ∀ a b : Fin (2 * V.n), ConnTil a b → ConnTil (τ_cov a) (τ_cov b) := by
        intro a b hrel
        induction hrel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨t_til, ht_til, hx, hy⟩
          obtain ⟨t, ht, b_base, rfl⟩ := hMemCovTets t_til ht_til
          refine ih.tail ⟨covLiftTet t (b_base + 1), hLiftMem t ht (b_base + 1), ?_, ?_⟩
          · rw [← hTetDeck]; exact Finset.mem_image_of_mem τ_cov hx
          · rw [← hTetDeck]; exact Finset.mem_image_of_mem τ_cov hy
      have hEdgeLift : ∀ (u v : Fin V.n) (b : ZMod 2),
          Adj1 V u v → Adj1 V_til (covVert u b) (covVert v (b + ε u v)) := by
        rintro u v b ⟨t, ht, hu, hv⟩
        refine ⟨covLiftTet t (b + ε t.1 u), hLiftMem t ht (b + ε t.1 u), ?_, ?_⟩
        · rw [hTetSec t ht u hu b, ← hφ_self u b]
          exact Finset.mem_image_of_mem (φ u b) hu
        · rw [hTetSec t ht u hu b]
          exact Finset.mem_image_of_mem (φ u b) hv
      have hPathLift : ∀ u : Fin V.n, ∃ b : ZMod 2, ConnTil w₀ (covVert u b) := by
        intro u
        have hrel := hConn1_V u
        induction hrel with
        | refl => exact ⟨0, Relation.ReflTransGen.refl⟩
        | tail _ hstep ih =>
          obtain ⟨b, hb⟩ := ih
          exact ⟨b + ε _ _, hb.tail (hEdgeLift _ _ b hstep)⟩
      have hConnAll : ∀ w : Fin (2 * V.n), ConnTil w₀ w := by
        by_contra hNotAll
        rw [not_forall] at hNotAll
        obtain ⟨w_bad, hw_bad⟩ := hNotAll
        have hNotBothBase : ¬ ConnTil w₀ (covVert u₀ 1) := by
          intro h01
          obtain ⟨b, hb⟩ := hPathLift (p_cov w_bad)
          rcases hz2_either b (covSheet w_bad) with hsb | hsb1
          · rw [← hvert_ps w_bad, hsb] at hw_bad
            exact hw_bad hb
          · have hb_deck := hConnDeck w₀ (covVert (p_cov w_bad) b) hb
            change ConnTil (τ_cov (covVert u₀ 0)) (τ_cov (covVert (p_cov w_bad) b)) at hb_deck
            rw [hτ_vert, hτ_vert, zero_add] at hb_deck
            have hconn_bad : ConnTil w₀ w_bad := by
              rw [← hvert_ps w_bad, hsb1]
              exact h01.trans hb_deck
            exact hw_bad hconn_bad
        have hUniqueSheet : ∀ (u : Fin V.n) (b₁ b₂ : ZMod 2),
            ConnTil w₀ (covVert u b₁) → ConnTil w₀ (covVert u b₂) → b₁ = b₂ := by
          intro u b₁ b₂ hc₁ hc₂
          by_contra hne
          rcases hz2_either b₁ b₂ with heq | h1
          · exact hne heq.symm
          · subst h1
            have hc₁_deck := hConnDeck w₀ (covVert u b₁) hc₁
            change ConnTil (τ_cov (covVert u₀ 0)) (τ_cov (covVert u b₁)) at hc₁_deck
            rw [hτ_vert, hτ_vert, zero_add] at hc₁_deck
            exact hNotBothBase (hc₂.trans (hConnSymm _ _ hc₁_deck))
        let φ_cob : Fin V.n → ZMod 2 :=
          fun u => if ConnTil w₀ (covVert u 0) then 0 else 1
        have hφ_conn : ∀ u : Fin V.n, ConnTil w₀ (covVert u (φ_cob u)) := by
          intro u
          dsimp only [φ_cob]
          split_ifs with hc0
          · exact hc0
          · obtain ⟨b, hb⟩ := hPathLift u
            rcases hz2_cases b with rfl | rfl
            · exact absurd hb hc0
            · exact hb
        refine hNotCob ⟨φ_cob, ?_⟩
        intro t ht u hu v hv
        have hstep : Adj1 V_til (covVert u (φ_cob u)) (covVert v (φ_cob u + ε u v)) :=
          hEdgeLift u v (φ_cob u) ⟨t, ht, hu, hv⟩
        have hconn1 : ConnTil w₀ (covVert v (φ_cob u + ε u v)) := (hφ_conn u).tail hstep
        have heq : φ_cob u + ε u v = φ_cob v := hUniqueSheet v _ _ hconn1 (hφ_conn v)
        rw [hz2_sub_eq_add, ← heq]
        rcases hz2_cases (φ_cob u) with h | h <;> rcases hz2_cases (ε u v) with e | e <;>
          rw [h, e] <;> decide

      
      intro U W hOpenU hOpenW hSubUW hInterU hInterW
      by_contra hDisjUW
      rw [Set.not_nonempty_iff_eq_empty] at hDisjUW
      have hTetStick : ∀ t_til ∈ covTets,
          ∀ y ∈ simplexCarrier (2 * V.n) (tetFinset t_til), y ∈ U →
          simplexCarrier (2 * V.n) (tetFinset t_til) ⊆ U := by
        intro t_til ht_til y hy hyU z hz
        have hS_sub : simplexCarrier (2 * V.n) (tetFinset t_til) ⊆ V_til.carrier :=
          fun q hq => ⟨t_til, ht_til, hq⟩
        have hPreS := hSimpPreconn (2 * V.n) (tetFinset t_til)
        by_contra hzNotU
        have hzW : z ∈ W := by
          rcases hSubUW (hS_sub hz) with h1 | h2
          · exact absurd h1 hzNotU
          · exact h2
        obtain ⟨q, hqS, hqUW⟩ := hPreS U W hOpenU hOpenW (Set.Subset.trans hS_sub hSubUW)
          ⟨y, hy, hyU⟩ ⟨z, hz, hzW⟩
        have hqEmpty : q ∈ (∅ : Set (Fin (2 * V.n) → ℝ)) := by
          rw [← hDisjUW]
          exact ⟨hS_sub hqS, hqUW⟩
        exact hqEmpty
      rcases hInterU with ⟨xU, ⟨t₁, ht₁, hxU_S⟩, hxU_U⟩
      rcases hInterW with ⟨xW, ⟨t₂, ht₂, hxW_S⟩, hxW_W⟩
      have ht₁_vertU : stdBary (2 * V.n) t₁.1 ∈ U :=
        hTetStick t₁ ht₁ xU hxU_S hxU_U
          (hStdBaryMem (2 * V.n) (tetFinset t₁) t₁.1 (by simp [tetFinset]))
      have hConn12 : ConnTil t₁.1 t₂.1 :=
        (hConnSymm w₀ t₁.1 (hConnAll t₁.1)).trans (hConnAll t₂.1)
      have hPropagate : ∀ w : Fin (2 * V.n), ConnTil t₁.1 w → stdBary (2 * V.n) w ∈ U := by
        intro w hw
        induction hw with
        | refl => exact ht₁_vertU
        | tail _ hstep ih =>
          rcases hstep with ⟨t_m, ht_m, ha, hb⟩
          exact hTetStick t_m ht_m (stdBary (2 * V.n) _)
            (hStdBaryMem (2 * V.n) (tetFinset t_m) _ ha) ih
            (hStdBaryMem (2 * V.n) (tetFinset t_m) _ hb)
      have ht₂_vertU : stdBary (2 * V.n) t₂.1 ∈ U := hPropagate t₂.1 hConn12
      have hxW_U : xW ∈ U :=
        hTetStick t₂ ht₂ (stdBary (2 * V.n) t₂.1)
          (hStdBaryMem (2 * V.n) (tetFinset t₂) t₂.1 (by simp [tetFinset]))
          ht₂_vertU hxW_S
      have hxW_empty : xW ∈ (∅ : Set (Fin (2 * V.n) → ℝ)) := by
        rw [← hDisjUW]
        exact ⟨⟨t₂, ht₂, hxW_S⟩, hxW_U, hxW_W⟩
      exact hxW_empty

  
  have hGraphLift : ∀ (verts : Finset (Fin V.n)) (cells : List (Finset (Fin V.n)))
      (ψ : Fin V.n → Fin (2 * V.n)),
      Function.Injective ψ →
      IsSimpleGraphConn verts cells →
      IsSimpleGraphConn (verts.image ψ) (cells.map (fun c => c.image ψ)) := by
    intro verts cells ψ hψ ⟨hNe, hRel⟩
    have hLiftRel : ∀ x y : Fin V.n,
        Relation.ReflTransGen (fun p q => ∃ c ∈ cells, p ∈ c ∧ q ∈ c) x y →
        Relation.ReflTransGen (fun p q => ∃ c ∈ cells.map (fun c => c.image ψ), p ∈ c ∧ q ∈ c)
          (ψ x) (ψ y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, hx, hy⟩
        exact ih.tail ⟨c.image ψ, List.mem_map_of_mem hc,
          Finset.mem_image_of_mem ψ hx, Finset.mem_image_of_mem ψ hy⟩
    refine ⟨hNe.image ψ, ?_⟩
    intro a' ha' b' hb'
    rw [Finset.mem_image] at ha' hb'
    rcases ha' with ⟨a, ha, rfl⟩
    rcases hb' with ⟨b, hb, rfl⟩
    exact hLiftRel a b (hRel a ha b hb)

  have hValid_til : IsValidCombMan3 M V_til := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPreconn_til, ?_, ?_⟩
    · 
      cases hL0 : V.tets with
      | nil => exact absurd hL0 hTetsNe_V
      | cons t₀ ts =>
        intro hnil
        have hmem : covLiftTet t₀ 0 ∈ covTets := hLiftMem t₀ (by rw [hL0]; exact List.mem_cons_self) 0
        change covLiftTet t₀ 0 ∈ V_til.tets at hmem
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
    · 
      dsimp only [V_til, covTets]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t ht
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        intro heq
        have hmem0 : covVert t.1 0 ∈ tetFinset (covLiftTet t 0) := by
          simp [tetFinset, covLiftTet]
        rw [heq, hTetImg, Finset.mem_image] at hmem0
        rcases hmem0 with ⟨u, _, hu_eq⟩
        rcases (hvert_inj _ _ _ _).mp hu_eq with ⟨rfl, hb⟩
        rw [hCoc.1 t.1, add_zero] at hb
        exact absurd hb (by decide)
      · have hPairV : List.Pairwise (fun t₁ t₂ => tetFinset t₁ ≠ tetFinset t₂) V.tets := by
          rw [List.Nodup, List.pairwise_map] at hNodup_V
          exact hNodup_V
        refine hPairV.imp fun {t₁ t₂} hne s hmem₁ hmem₂ => hne ?_
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
          at hmem₁ hmem₂
        have hp₁ : s.image p_cov = tetFinset t₁ := by
          rcases hmem₁ with rfl | rfl <;> exact hTetProj t₁ _
        have hp₂ : s.image p_cov = tetFinset t₂ := by
          rcases hmem₂ with rfl | rfl <;> exact hTetProj t₂ _
        exact hp₁.symm.trans hp₂
    · 
      intro w
      obtain ⟨t, ht, hp_in⟩ := hEveryVert_V (p_cov w)
      refine ⟨covLiftTet t (covSheet w + ε t.1 (p_cov w)),
        hLiftMem t ht (covSheet w + ε t.1 (p_cov w)), ?_⟩
      rw [hTetSec t ht (p_cov w) hp_in (covSheet w)]
      have hw_img : φ (p_cov w) (covSheet w) (p_cov w) ∈
          (tetFinset t).image (φ (p_cov w) (covSheet w)) :=
        Finset.mem_image_of_mem _ hp_in
      rwa [hφ_self, hvert_ps] at hw_img
    · 
      intro t_til ht_til
      obtain ⟨t, ht, b_base, rfl⟩ := hMemCovTets t_til ht_til
      dsimp only [V_til, covLiftTet]
      simp only [hp_vert]
      exact hDet_V t ht
    · 
      intro w y₁ hy₁ y₂ hy₂ heq
      rw [← hGeomPush y₁, ← hGeomPush y₂] at heq
      have hp_eq := hInjStar_V (p_cov w) ((hStarBij w).mapsTo hy₁) ((hStarBij w).mapsTo hy₂) heq
      exact (hStarBij w).injOn hy₁ hy₂ hp_eq
    · 
      intro f_til hcard ⟨⟨w₀, hw₀⟩, t_til, ht_til, hsub⟩
      obtain ⟨hf_eq, hSimp_f, hcard_eq⟩ := hSimpDown f_til w₀ hw₀ ⟨t_til, ht_til, hsub⟩
      have hv₀_in : p_cov w₀ ∈ f_til.image p_cov := Finset.mem_image_of_mem p_cov hw₀
      have hflt := hFilterEq (f_til.image p_cov) (p_cov w₀) (covSheet w₀) hv₀_in
      rw [← hf_eq] at hflt
      dsimp only [V_til]
      rw [hflt, List.length_map]
      exact hFace3_V (f_til.image p_cov) (hcard_eq.symm.trans hcard) hSimp_f
    · 
      intro e_til hcard ⟨⟨w₀, hw₀⟩, t_til, ht_til, hsub⟩
      obtain ⟨he_eq, hSimp_e, hcard_eq⟩ := hSimpDown e_til w₀ hw₀ ⟨t_til, ht_til, hsub⟩
      let v₀ := p_cov w₀
      let b₀ := covSheet w₀
      let ψ := φ v₀ b₀
      let e := e_til.image p_cov
      have hv₀_e : v₀ ∈ e := Finset.mem_image_of_mem p_cov hw₀
      have he_card : e.card = 2 := hcard_eq.symm.trans hcard
      obtain ⟨hConn_e, hBdry_e, hInt_e⟩ := hEdgeLk_V e he_card hSimp_e
      let lkEdges_V := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts_V := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_V, u ∈ s)
      let lkEdges_til := (V_til.tets.filter (fun t => decide (e_til ⊆ tetFinset t))).map
        (fun t => tetFinset t \ e_til)
      let lkVerts_til := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_til, w ∈ s)
      have hEdgesEq : lkEdges_til = lkEdges_V.map (fun s => s.image ψ) := by
        dsimp only [lkEdges_til, lkEdges_V, V_til]
        rw [he_eq, hFilterEq e v₀ b₀ hv₀_e, List.map_map, List.map_map]
        refine List.map_congr_left fun t ht_f => ?_
        rw [List.mem_filter] at ht_f
        have ht_mem : t ∈ V.tets := ht_f.1
        have he_sub : e ⊆ tetFinset t := of_decide_eq_true ht_f.2
        dsimp only [Function.comp_apply]
        rw [hTetSec t ht_mem v₀ (he_sub hv₀_e) b₀, ← Finset.image_sdiff _ _ (hφ_inj v₀ b₀)]
      have hVertsEq : lkVerts_til = lkVerts_V.image ψ := by
        ext w
        dsimp only [lkVerts_til, lkVerts_V]
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, s_til, hs_til, hw_s⟩
          rw [hEdgesEq, List.mem_map] at hs_til
          rcases hs_til with ⟨s, hs, rfl⟩
          rw [Finset.mem_image] at hw_s
          rcases hw_s with ⟨u, hu, rfl⟩
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hu⟩, rfl⟩
        · rintro ⟨u, hu_V, rfl⟩
          rw [Finset.mem_filter] at hu_V
          rcases hu_V with ⟨_, s, hs, hu_s⟩
          refine ⟨Finset.mem_univ _, s.image ψ, ?_, Finset.mem_image_of_mem ψ hu_s⟩
          rw [hEdgesEq]
          exact List.mem_map_of_mem hs
      have hDegEq : ∀ u : Fin V.n,
          (lkEdges_til.filter (fun s => decide (ψ u ∈ s))).length =
          (lkEdges_V.filter (fun s => decide (u ∈ s))).length := by
        intro u
        rw [hEdgesEq, List.filter_map, List.length_map]
        refine congrArg List.length (List.filter_congr fun s _ => ?_)
        dsimp only [Function.comp_apply]
        have hmem_iff : ψ u ∈ s.image ψ ↔ u ∈ s :=
          (hφ_inj v₀ b₀).mem_finset_image
        simp [hmem_iff]
      have hBdryEdgeIff :
          (∃ f_til : Finset (Fin (2 * V.n)), V_til.isBdryFace f_til ∧ e_til ⊆ f_til) ↔
          (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) := by
        rw [he_eq]
        exact hBdrySubIff e v₀ b₀ hv₀_e
      change IsSimpleGraphConn lkVerts_til lkEdges_til ∧
        ((∃ f_til : Finset (Fin (2 * V.n)), V_til.isBdryFace f_til ∧ e_til ⊆ f_til) →
          (lkVerts_til.filter (fun w => (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 1)).card = 2 ∧
          ∀ w ∈ lkVerts_til, (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 1 ∨
            (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 2) ∧
        ((¬ ∃ f_til : Finset (Fin (2 * V.n)), V_til.isBdryFace f_til ∧ e_til ⊆ f_til) →
          ∀ w ∈ lkVerts_til, (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 2)
      refine ⟨?_, ?_, ?_⟩
      · rw [hVertsEq, hEdgesEq]
        exact hGraphLift lkVerts_V lkEdges_V ψ (hφ_inj v₀ b₀) hConn_e
      · intro hbe_til
        obtain ⟨hcard2, hdeg12⟩ := hBdry_e (hBdryEdgeIff.mp hbe_til)
        refine ⟨?_, ?_⟩
        · rw [hVertsEq, Finset.filter_image]
          have hflt_congr :
              lkVerts_V.filter (fun u => (lkEdges_til.filter (fun s => decide (ψ u ∈ s))).length = 1) =
              lkVerts_V.filter (fun u => (lkEdges_V.filter (fun s => decide (u ∈ s))).length = 1) := by
            refine Finset.filter_congr fun u _ => ?_
            rw [hDegEq u]
          rw [hflt_congr, Finset.card_image_of_injective _ (hφ_inj v₀ b₀)]
          exact hcard2
        · intro w hw
          rw [hVertsEq, Finset.mem_image] at hw
          rcases hw with ⟨u, hu, rfl⟩
          rw [hDegEq u]
          exact hdeg12 u hu
      · intro hnbe_til w hw
        have hnbe : ¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f :=
          fun hbe => hnbe_til (hBdryEdgeIff.mpr hbe)
        rw [hVertsEq, Finset.mem_image] at hw
        rcases hw with ⟨u, hu, rfl⟩
        rw [hDegEq u]
        exact hInt_e hnbe u hu
    · 
      intro w₀
      let v₀ := p_cov w₀
      let b₀ := covSheet w₀
      let ψ := φ v₀ b₀
      have hw₀_eq : w₀ = ψ v₀ := by
        dsimp only [ψ]
        rw [hφ_self, hvert_ps]
      obtain ⟨hConn_v, hBdry_v, hInt_v⟩ := hVertLk_V v₀
      let lkTris_V := (V.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map
        (fun t => tetFinset t \ {v₀})
      let lkEdgesSet_V := (Finset.univ : Finset (Finset (Fin V.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris_V, s ⊆ f)
      let lkVerts_V := Finset.univ.filter (fun u => ∃ f ∈ lkTris_V, u ∈ f)
      let lkTris_til := (V_til.tets.filter (fun t => decide (w₀ ∈ tetFinset t))).map
        (fun t => tetFinset t \ {w₀})
      let lkEdgesSet_til := (Finset.univ : Finset (Finset (Fin (2 * V.n)))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris_til, s ⊆ f)
      let lkVerts_til := Finset.univ.filter (fun w => ∃ f ∈ lkTris_til, w ∈ f)
      have hTrisEq : lkTris_til = lkTris_V.map (fun f => f.image ψ) := by
        dsimp only [lkTris_til, lkTris_V, V_til]
        have hFlt1 : covTets.filter (fun t => decide (w₀ ∈ tetFinset t)) =
            covTets.filter (fun t => decide (({v₀} : Finset (Fin V.n)).image ψ ⊆ tetFinset t)) := by
          refine List.filter_congr fun t _ => ?_
          rw [Finset.image_singleton, ← hw₀_eq]
          simp [Finset.singleton_subset_iff]
        have hFlt2 : V.tets.filter (fun t => decide (v₀ ∈ tetFinset t)) =
            V.tets.filter (fun t => decide (({v₀} : Finset (Fin V.n)) ⊆ tetFinset t)) := by
          refine List.filter_congr fun t _ => ?_
          simp [Finset.singleton_subset_iff]
        rw [hFlt1, hFlt2, hFilterEq {v₀} v₀ b₀ (Finset.mem_singleton_self v₀),
          List.map_map, List.map_map]
        refine List.map_congr_left fun t ht_f => ?_
        rw [List.mem_filter] at ht_f
        have ht_mem : t ∈ V.tets := ht_f.1
        have hv₀_in : v₀ ∈ tetFinset t :=
          Finset.singleton_subset_iff.mp (of_decide_eq_true ht_f.2)
        dsimp only [Function.comp_apply]
        rw [hTetSec t ht_mem v₀ hv₀_in b₀, hw₀_eq, ← Finset.image_singleton,
          ← Finset.image_sdiff _ _ (hφ_inj v₀ b₀)]
      have hVertsEq : lkVerts_til = lkVerts_V.image ψ := by
        ext w
        dsimp only [lkVerts_til, lkVerts_V]
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, f_til, hf_til, hw_f⟩
          rw [hTrisEq, List.mem_map] at hf_til
          rcases hf_til with ⟨f, hf, rfl⟩
          rw [Finset.mem_image] at hw_f
          rcases hw_f with ⟨u, hu, rfl⟩
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hu⟩, rfl⟩
        · rintro ⟨u, hu_V, rfl⟩
          rw [Finset.mem_filter] at hu_V
          rcases hu_V with ⟨_, f, hf, hu_f⟩
          refine ⟨Finset.mem_univ _, f.image ψ, ?_, Finset.mem_image_of_mem ψ hu_f⟩
          rw [hTrisEq]
          exact List.mem_map_of_mem hf
      have hEdgesSetEq : lkEdgesSet_til = lkEdgesSet_V.image (fun s => s.image ψ) := by
        ext s_til
        dsimp only [lkEdgesSet_til, lkEdgesSet_V]
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, hcard2, f_til, hf_til, hsub⟩
          rw [hTrisEq, List.mem_map] at hf_til
          rcases hf_til with ⟨f, hf, rfl⟩
          have hs_eq : (s_til.image p_cov).image ψ = s_til := by
            ext w
            constructor
            · intro hw
              rw [Finset.mem_image] at hw
              rcases hw with ⟨u, hu, rfl⟩
              rw [Finset.mem_image] at hu
              rcases hu with ⟨w', hw', rfl⟩
              have hw'_f : w' ∈ f.image ψ := hsub hw'
              rw [Finset.mem_image] at hw'_f
              rcases hw'_f with ⟨u', _, rfl⟩
              dsimp only [ψ] at *
              rwa [hp_φ]
            · intro hw
              have hw_f : w ∈ f.image ψ := hsub hw
              rw [Finset.mem_image] at hw_f ⊢
              rcases hw_f with ⟨u, _, rfl⟩
              exact ⟨u, Finset.mem_image.mpr ⟨ψ u, hw, hp_φ v₀ b₀ u⟩, rfl⟩
          have hs_sub : s_til.image p_cov ⊆ f := by
            have h1 := Finset.image_subset_image (f := p_cov) hsub
            rwa [himg_p_φ] at h1
          have hs_card : (s_til.image p_cov).card = 2 := by
            have hc := Finset.card_image_of_injective (s_til.image p_cov) (hφ_inj v₀ b₀)
            change ((s_til.image p_cov).image ψ).card = (s_til.image p_cov).card at hc
            rw [hs_eq, hcard2] at hc
            exact hc.symm
          exact ⟨s_til.image p_cov,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_card, f, hf, hs_sub⟩, hs_eq⟩
        · rintro ⟨s, hs_V, rfl⟩
          rw [Finset.mem_filter] at hs_V
          rcases hs_V with ⟨_, hcard2, f, hf, hsub⟩
          refine ⟨Finset.mem_univ _,
            (Finset.card_image_of_injective s (hφ_inj v₀ b₀)).trans hcard2,
            f.image ψ, ?_, Finset.image_subset_image hsub⟩
          rw [hTrisEq]
          exact List.mem_map_of_mem hf
      have hCardV : lkVerts_til.card = lkVerts_V.card := by
        rw [hVertsEq, Finset.card_image_of_injective _ (hφ_inj v₀ b₀)]
      have hCardE : lkEdgesSet_til.card = lkEdgesSet_V.card := by
        rw [hEdgesSetEq,
          Finset.card_image_of_injective _ (Finset.image_injective (hφ_inj v₀ b₀))]
      have hLenT : lkTris_til.length = lkTris_V.length := by
        rw [hTrisEq, List.length_map]
      have hBdryVertIff :
          (∃ f_til : Finset (Fin (2 * V.n)), V_til.isBdryFace f_til ∧ w₀ ∈ f_til) ↔
          (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v₀ ∈ f) := by
        have h1 : (∃ f_til : Finset (Fin (2 * V.n)), V_til.isBdryFace f_til ∧ w₀ ∈ f_til) ↔
            (∃ f_til : Finset (Fin (2 * V.n)),
              V_til.isBdryFace f_til ∧ ({v₀} : Finset (Fin V.n)).image ψ ⊆ f_til) := by
          rw [Finset.image_singleton, ← hw₀_eq]
          simp [Finset.singleton_subset_iff]
        have h2 : (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v₀ ∈ f) ↔
            (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ ({v₀} : Finset (Fin V.n)) ⊆ f) := by
          simp [Finset.singleton_subset_iff]
        rw [h1, h2]
        exact hBdrySubIff {v₀} v₀ b₀ (Finset.mem_singleton_self v₀)
      change IsSimpleGraphConn lkVerts_til lkTris_til ∧
        ((∃ f_til : Finset (Fin (2 * V.n)), V_til.isBdryFace f_til ∧ w₀ ∈ f_til) →
          (lkVerts_til.card : ℤ) - (lkEdgesSet_til.card : ℤ) + (lkTris_til.length : ℤ) = 1) ∧
        ((¬ ∃ f_til : Finset (Fin (2 * V.n)), V_til.isBdryFace f_til ∧ w₀ ∈ f_til) →
          (lkVerts_til.card : ℤ) - (lkEdgesSet_til.card : ℤ) + (lkTris_til.length : ℤ) = 2)
      refine ⟨?_, ?_, ?_⟩
      · rw [hVertsEq, hTrisEq]
        exact hGraphLift lkVerts_V lkTris_V ψ (hφ_inj v₀ b₀) hConn_v
      · intro hbv
        rw [hCardV, hCardE, hLenT]
        exact hBdry_v (hBdryVertIff.mp hbv)
      · intro hnbv
        rw [hCardV, hCardE, hLenT]
        exact hInt_v (fun hbv => hnbv (hBdryVertIff.mpr hbv))
    · 
      rintro y ⟨t_til, ht_til, hy⟩
      obtain ⟨t, ht, b_base, rfl⟩ := hMemCovTets t_til ht_til
      rw [← hGeomPush y]
      refine hMapsM_V ⟨t, ht, ?_⟩
      simpa only [hTetProj t b_base] using hSimpPush (tetFinset (covLiftTet t b_base)) y hy
    · 
      intro f_til hf_old
      obtain ⟨hf_bdry, hf_img_old⟩ := (hOldBdryIff f_til).mp hf_old
      refine ⟨hf_bdry, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      rw [← hGeomPush y]
      exact (hOldBdry_V (f_til.image p_cov) hf_img_old).2
        (Set.mem_image_of_mem _ (hSimpPush f_til y hy))

  
  obtain ⟨hm1, hDiskTris, hDiskBdryV, hDiskBdryX, hDiskBdryY, hDiskRimProper, hDiskEss⟩ := hDisk
  let rowZero : ℕ → ZMod 2 := fun i =>
    ∑ k ∈ Finset.range i,
      if hk : k + 1 < 2 * m + 1 then
        ε (f_V (⟨k, by omega⟩, ⟨0, by omega⟩)) (f_V (⟨k + 1, hk⟩, ⟨0, by omega⟩))
      else 0
  let s_tilde : GridVert m → ZMod 2 := fun u =>
    rowZero u.1.val +
      ∑ k ∈ Finset.range u.2.val,
        if hk : k + 1 < 2 * m + 1 then
          ε (f_V (u.1, ⟨k, by omega⟩)) (f_V (u.1, ⟨k + 1, hk⟩))
        else 0
  let f_tilde : GridVert m → Fin (2 * V.n) := fun u =>
    covVert (f_V u) (s_tilde u)

  have hp_ftil : ∀ u : GridVert m, p_cov (f_tilde u) = f_V u :=
    fun u => hp_vert (f_V u) (s_tilde u)
  have hs_ftil : ∀ u : GridVert m, covSheet (f_tilde u) = s_tilde u :=
    fun u => hs_vert (f_V u) (s_tilde u)

  have hVertStep : ∀ (ix : Fin (2 * m + 1)) (iy : ℕ) (hiy1 : iy + 1 < 2 * m + 1),
      s_tilde (ix, ⟨iy + 1, hiy1⟩) =
        s_tilde (ix, ⟨iy, by omega⟩) + ε (f_V (ix, ⟨iy, by omega⟩)) (f_V (ix, ⟨iy + 1, hiy1⟩)) := by
    intro ix iy hiy1
    dsimp only [s_tilde]
    simp only [Finset.sum_range_succ, hiy1, ↓reduceDIte, add_assoc]

  have hHorizStep : ∀ (ix iy : ℕ) (hix1 : ix + 1 < 2 * m + 1) (hiy : iy < 2 * m + 1),
      s_tilde (⟨ix + 1, hix1⟩, ⟨iy, hiy⟩) =
        s_tilde (⟨ix, by omega⟩, ⟨iy, hiy⟩) +
          ε (f_V (⟨ix, by omega⟩, ⟨iy, hiy⟩)) (f_V (⟨ix + 1, hix1⟩, ⟨iy, hiy⟩)) := by
    intro ix iy hix1
    induction iy with
    | zero =>
      intro hiy
      dsimp only [s_tilde, rowZero]
      simp only [Finset.sum_range_zero, add_zero, Finset.sum_range_succ, hix1, ↓reduceDIte]
    | succ j ih =>
      intro hj1
      let v00 : GridVert m := (⟨ix, by omega⟩, ⟨j, by omega⟩)
      let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨j, by omega⟩)
      let v01 : GridVert m := (⟨ix, by omega⟩, ⟨j + 1, hj1⟩)
      let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨j + 1, hj1⟩)
      have hv1 := hVertStep ⟨ix + 1, hix1⟩ j hj1
      have hv0 := hVertStep ⟨ix, by omega⟩ j hj1
      have hh0 := ih (by omega)
      obtain ⟨⟨t_LR, ht_LR, hsub_LR⟩, ⟨t_UL, ht_UL, hsub_UL⟩⟩ := hDiskTris ix j hix1 hj1
      have hc_LR : ε (f_V v00) (f_V v10) + ε (f_V v10) (f_V v11) = ε (f_V v00) (f_V v11) :=
        hz2_coc_sum _ _ _
          (hCoc.2.2 t_LR ht_LR _ (hsub_LR (by simp [v00]))
            _ (hsub_LR (by simp [v10])) _ (hsub_LR (by simp [v11])))
      have hc_UL : ε (f_V v00) (f_V v01) + ε (f_V v01) (f_V v11) = ε (f_V v00) (f_V v11) :=
        hz2_coc_sum _ _ _
          (hCoc.2.2 t_UL ht_UL _ (hsub_UL (by simp [v00]))
            _ (hsub_UL (by simp [v01])) _ (hsub_UL (by simp [v11])))
      change s_tilde v11 = s_tilde v01 + ε (f_V v01) (f_V v11)
      calc s_tilde v11
          = s_tilde v10 + ε (f_V v10) (f_V v11) := hv1
        _ = (s_tilde v00 + ε (f_V v00) (f_V v10)) + ε (f_V v10) (f_V v11) := by rw [hh0]
        _ = s_tilde v00 + (ε (f_V v00) (f_V v10) + ε (f_V v10) (f_V v11)) := by rw [add_assoc]
        _ = s_tilde v00 + (ε (f_V v00) (f_V v01) + ε (f_V v01) (f_V v11)) := by rw [hc_LR, hc_UL]
        _ = (s_tilde v00 + ε (f_V v00) (f_V v01)) + ε (f_V v01) (f_V v11) := by rw [← add_assoc]
        _ = s_tilde v01 + ε (f_V v01) (f_V v11) := by rw [← hv0]

  have hCellSec : ∀ (ix iy : ℕ) (hix1 : ix + 1 < 2 * m + 1) (hiy1 : iy + 1 < 2 * m + 1),
      let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
      let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
      let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
      let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
      let ψ := φ (f_V v00) (s_tilde v00)
      f_tilde v00 = ψ (f_V v00) ∧
      f_tilde v10 = ψ (f_V v10) ∧
      f_tilde v01 = ψ (f_V v01) ∧
      f_tilde v11 = ψ (f_V v11) ∧
      s_tilde v11 = s_tilde v00 + ε (f_V v00) (f_V v11) := by
    intro ix iy hix1 hiy1 v00 v10 v01 v11 ψ
    obtain ⟨⟨t_LR, ht_LR, hsub_LR⟩, _⟩ := hDiskTris ix iy hix1 hiy1
    have hh := hHorizStep ix iy hix1 (by omega)
    have hv := hVertStep ⟨ix, by omega⟩ iy hiy1
    have hv1 := hVertStep ⟨ix + 1, hix1⟩ iy hiy1
    have hc_LR : ε (f_V v00) (f_V v10) + ε (f_V v10) (f_V v11) = ε (f_V v00) (f_V v11) :=
      hz2_coc_sum _ _ _
        (hCoc.2.2 t_LR ht_LR _ (hsub_LR (by simp [v00]))
          _ (hsub_LR (by simp [v10])) _ (hsub_LR (by simp [v11])))
    have hdiag : s_tilde v11 = s_tilde v00 + ε (f_V v00) (f_V v11) := by
      calc s_tilde v11
          = s_tilde v10 + ε (f_V v10) (f_V v11) := hv1
        _ = (s_tilde v00 + ε (f_V v00) (f_V v10)) + ε (f_V v10) (f_V v11) := by rw [hh]
        _ = s_tilde v00 + (ε (f_V v00) (f_V v10) + ε (f_V v10) (f_V v11)) := by rw [add_assoc]
        _ = s_tilde v00 + ε (f_V v00) (f_V v11) := by rw [hc_LR]
    refine ⟨?_, ?_, ?_, ?_, hdiag⟩
    · dsimp only [f_tilde, ψ]; rw [hφ_self]
    · dsimp only [f_tilde, ψ, φ]; rw [hh]
    · dsimp only [f_tilde, ψ, φ]; rw [hv]
    · dsimp only [f_tilde, ψ, φ]; rw [hdiag]

  have hBdryPairLift : ∀ (u₁ u₂ : GridVert m),
      s_tilde u₂ = s_tilde u₁ + ε (f_V u₁) (f_V u₂) →
      (∃ g_b ∈ V.oldBdry, ({f_V u₁, f_V u₂} : Finset (Fin V.n)) ⊆ g_b) →
      ∃ f_b ∈ V_til.oldBdry, ({f_tilde u₁, f_tilde u₂} : Finset (Fin (2 * V.n))) ⊆ f_b := by
    intro u₁ u₂ hs_step ⟨g_b, hg_old, hg_sub⟩
    have hg_bdry : V.isBdryFace g_b := (hOldBdry_V g_b hg_old).1
    have hu₁_in : f_V u₁ ∈ g_b := hg_sub (by simp)
    let ψ := φ (f_V u₁) (s_tilde u₁)
    obtain ⟨hf_bdry, hf_img⟩ := hBdryUp g_b (f_V u₁) (s_tilde u₁) hg_bdry hu₁_in
    refine ⟨g_b.image ψ, (hOldBdryIff _).mpr ⟨hf_bdry, hf_img.symm ▸ hg_old⟩, ?_⟩
    have hf1 : f_tilde u₁ = ψ (f_V u₁) := by dsimp only [f_tilde, ψ]; rw [hφ_self]
    have hf2 : f_tilde u₂ = ψ (f_V u₂) := by dsimp only [f_tilde, ψ, φ]; rw [hs_step]
    rw [hf1, hf2, ← Finset.image_singleton, ← Finset.image_insert]
    exact Finset.image_subset_image hg_sub

  have hGeomThreeIte : ∀ (K : CombMan3) (a b c : Fin K.n) (c₁ c₂ c₃ : ℝ),
      K.geomMap (fun k =>
        (if k = a then c₁ else 0) + (if k = b then c₂ else 0) + (if k = c then c₃ else 0)) =
      c₁ • K.pos a + c₂ • K.pos b + c₃ • K.pos c := by
    intro K a b c c₁ c₂ c₃
    unfold CombMan3.geomMap
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

  have hGridBaryGeomEq : ∀ p : ℝ × ℝ,
      V_til.geomMap (gridDiskBary m f_tilde p) = V.geomMap (gridDiskBary m f_V p) := by
    intro p
    unfold gridDiskBary
    simp only [hm1, ↓reduceDIte]
    split_ifs
    · rw [hGeomThreeIte, hGeomThreeIte]
      dsimp only [V_til]
      simp only [hp_ftil]
    · rw [hGeomThreeIte, hGeomThreeIte]
      dsimp only [V_til]
      simp only [hp_ftil]

  have hDisk_til : IsValidGridDiskMap M O_B m V_til f_tilde := by
    refine ⟨hm1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      intro ix iy hix1 hiy1
      let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
      obtain ⟨⟨t_LR, ht_LR, hsub_LR⟩, ⟨t_UL, ht_UL, hsub_UL⟩⟩ := hDiskTris ix iy hix1 hiy1
      obtain ⟨hf00, hf10, hf01, hf11, _⟩ := hCellSec ix iy hix1 hiy1
      refine ⟨?_, ?_⟩
      · refine ⟨covLiftTet t_LR (s_tilde v00 + ε t_LR.1 (f_V v00)),
          hLiftMem t_LR ht_LR _, ?_⟩
        rw [hTetSec t_LR ht_LR (f_V v00) (hsub_LR (by simp [v00])) (s_tilde v00),
          hf00, hf10, hf11, ← Finset.image_singleton, ← Finset.image_insert, ← Finset.image_insert]
        exact Finset.image_subset_image hsub_LR
      · refine ⟨covLiftTet t_UL (s_tilde v00 + ε t_UL.1 (f_V v00)),
          hLiftMem t_UL ht_UL _, ?_⟩
        rw [hTetSec t_UL ht_UL (f_V v00) (hsub_UL (by simp [v00])) (s_tilde v00),
          hf00, hf01, hf11, ← Finset.image_singleton, ← Finset.image_insert, ← Finset.image_insert]
        exact Finset.image_subset_image hsub_UL
    · 
      intro u hu_bdry
      obtain ⟨g_b, hg_old, hu_in⟩ := hDiskBdryV u hu_bdry
      obtain ⟨hf_bdry, hf_img⟩ :=
        hBdryUp g_b (f_V u) (s_tilde u) (hOldBdry_V g_b hg_old).1 hu_in
      refine ⟨g_b.image (φ (f_V u) (s_tilde u)),
        (hOldBdryIff _).mpr ⟨hf_bdry, hf_img.symm ▸ hg_old⟩, ?_⟩
      dsimp only [f_tilde]
      rw [← hφ_self (f_V u) (s_tilde u)]
      exact Finset.mem_image_of_mem _ hu_in
    · 
      intro ix hix1
      obtain ⟨hBot, hTop⟩ := hDiskBdryX ix hix1
      exact ⟨hBdryPairLift _ _ (hHorizStep ix 0 hix1 (by omega)) hBot,
             hBdryPairLift _ _ (hHorizStep ix (2 * m) hix1 (by omega)) hTop⟩
    · 
      intro iy hiy1
      obtain ⟨hLeft, hRight⟩ := hDiskBdryY iy hiy1
      exact ⟨hBdryPairLift _ _ (hVertStep ⟨0, by omega⟩ iy hiy1) hLeft,
             hBdryPairLift _ _ (hVertStep ⟨2 * m, by omega⟩ iy hiy1) hRight⟩
    · 
      intro f_b hf_bdry ⟨u, hu_bdry, hu_in⟩
      obtain ⟨_, hg_bdry⟩ := hBdryDown f_b (f_tilde u) hf_bdry hu_in
      have hfu_in : f_V u ∈ f_b.image p_cov := by
        rw [← hp_ftil u]
        exact Finset.mem_image_of_mem p_cov hu_in
      obtain ⟨hg_old, hg_OB⟩ := hDiskRimProper (f_b.image p_cov) hg_bdry ⟨u, hu_bdry, hfu_in⟩
      refine ⟨(hOldBdryIff f_b).mpr ⟨hf_bdry, hg_old⟩, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      rw [← hGeomPush y]
      exact hg_OB (Set.mem_image_of_mem _ (hSimpPush f_b y hy))
    · 
      have hLoopEq :
          (fun t => V_til.geomMap (gridDiskBary m f_tilde (sqPerimParam 1 (8 * t)))) =
          (fun t => V.geomMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))) := by
        funext t
        exact hGridBaryGeomEq (sqPerimParam 1 (8 * t))
      rw [hLoopEq]
      exact hDiskEss

  
  have hSingLt : gridSingComplexity m f_tilde < gridSingComplexity m f_V := by
    classical
    unfold gridSingComplexity
    let S_til := (Finset.univ : Finset (GridVert m × GridVert m)).filter
      (fun p => p.1 ≠ p.2 ∧ f_tilde p.1 = f_tilde p.2)
    let S_V := (Finset.univ : Finset (GridVert m × GridVert m)).filter
      (fun p => p.1 ≠ p.2 ∧ f_V p.1 = f_V p.2)
    change S_til.card < S_V.card
    have hSubS : S_til ⊆ S_V := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, hp.2.1, ?_⟩
      rw [← hp_ftil p.1, ← hp_ftil p.2, hp.2.2]
    by_contra hNotLt
    have hEqS : S_til = S_V :=
      Finset.eq_of_subset_of_card_le hSubS (Nat.le_of_not_lt hNotLt)
    have hFiberConst : ∀ u v : GridVert m, f_V u = f_V v → s_tilde u = s_tilde v := by
      intro u v hf_eq
      by_cases huv : u = v
      · rw [huv]
      · have hp_mem : (u, v) ∈ S_V :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hf_eq⟩
        rw [← hEqS, Finset.mem_filter] at hp_mem
        rw [← hs_ftil u, ← hs_ftil v, hp_mem.2.2]
    let s_X : Fin V.n → ZMod 2 := fun a =>
      if h : ∃ u : GridVert m, f_V u = a then s_tilde (Classical.choose h) else 0
    have hs_X_val : ∀ u : GridVert m, s_X (f_V u) = s_tilde u := by
      intro u
      have hex : ∃ w : GridVert m, f_V w = f_V u := ⟨u, rfl⟩
      dsimp only [s_X]
      simp only [hex, ↓reduceDIte]
      exact hFiberConst (Classical.choose hex) u (Classical.choose_spec hex)
    refine hNotGridCob ⟨s_X, ?_⟩
    rintro a b ⟨ix, iy, hix1, hiy1, hTri⟩
    let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
    let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    obtain ⟨⟨t_LR, ht_LR, hsub_LR⟩, ⟨t_UL, ht_UL, hsub_UL⟩⟩ := hDiskTris ix iy hix1 hiy1
    obtain ⟨_, _, _, _, hdiag⟩ := hCellSec ix iy hix1 hiy1
    have hCornerSheet : ∀ u : GridVert m,
        (u = v00 ∨ u = v10 ∨ u = v01 ∨ u = v11) →
        s_tilde u = s_tilde v00 + ε (f_V v00) (f_V u) := by
      rintro u (rfl | rfl | rfl | rfl)
      · rw [hCoc.1, add_zero]
      · exact hHorizStep ix iy hix1 (by omega)
      · exact hVertStep ⟨ix, by omega⟩ iy hiy1
      · exact hdiag
    rcases hTri with hLR | hUL
    · have ha_mem : a ∈ ({f_V v00, f_V v10, f_V v11} : Finset (Fin V.n)) := hLR (by simp)
      have hb_mem : b ∈ ({f_V v00, f_V v10, f_V v11} : Finset (Fin V.n)) := hLR (by simp)
      have hex_u : ∃ u : GridVert m,
          (u = v00 ∨ u = v10 ∨ u = v01 ∨ u = v11) ∧ f_V u ∈ tetFinset t_LR ∧ a = f_V u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with rfl | rfl | rfl
        · exact ⟨v00, Or.inl rfl, hsub_LR (by simp [v00]), rfl⟩
        · exact ⟨v10, Or.inr (Or.inl rfl), hsub_LR (by simp [v10]), rfl⟩
        · exact ⟨v11, Or.inr (Or.inr (Or.inr rfl)), hsub_LR (by simp [v11]), rfl⟩
      have hex_v : ∃ v : GridVert m,
          (v = v00 ∨ v = v10 ∨ v = v01 ∨ v = v11) ∧ f_V v ∈ tetFinset t_LR ∧ b = f_V v := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with rfl | rfl | rfl
        · exact ⟨v00, Or.inl rfl, hsub_LR (by simp [v00]), rfl⟩
        · exact ⟨v10, Or.inr (Or.inl rfl), hsub_LR (by simp [v10]), rfl⟩
        · exact ⟨v11, Or.inr (Or.inr (Or.inr rfl)), hsub_LR (by simp [v11]), rfl⟩
      rcases hex_u with ⟨u, hu_cor, hu_tet, rfl⟩
      rcases hex_v with ⟨v, hv_cor, hv_tet, rfl⟩
      rw [hs_X_val u, hs_X_val v, hCornerSheet u hu_cor, hCornerSheet v hv_cor]
      exact (hz2_coc_diff (s_tilde v00) _ _ _
        (hCoc.2.2 t_LR ht_LR (f_V v00) (hsub_LR (by simp [v00])) (f_V u) hu_tet (f_V v) hv_tet)).symm
    · have ha_mem : a ∈ ({f_V v00, f_V v01, f_V v11} : Finset (Fin V.n)) := hUL (by simp)
      have hb_mem : b ∈ ({f_V v00, f_V v01, f_V v11} : Finset (Fin V.n)) := hUL (by simp)
      have hex_u : ∃ u : GridVert m,
          (u = v00 ∨ u = v10 ∨ u = v01 ∨ u = v11) ∧ f_V u ∈ tetFinset t_UL ∧ a = f_V u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with rfl | rfl | rfl
        · exact ⟨v00, Or.inl rfl, hsub_UL (by simp [v00]), rfl⟩
        · exact ⟨v01, Or.inr (Or.inr (Or.inl rfl)), hsub_UL (by simp [v01]), rfl⟩
        · exact ⟨v11, Or.inr (Or.inr (Or.inr rfl)), hsub_UL (by simp [v11]), rfl⟩
      have hex_v : ∃ v : GridVert m,
          (v = v00 ∨ v = v10 ∨ v = v01 ∨ v = v11) ∧ f_V v ∈ tetFinset t_UL ∧ b = f_V v := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with rfl | rfl | rfl
        · exact ⟨v00, Or.inl rfl, hsub_UL (by simp [v00]), rfl⟩
        · exact ⟨v01, Or.inr (Or.inr (Or.inl rfl)), hsub_UL (by simp [v01]), rfl⟩
        · exact ⟨v11, Or.inr (Or.inr (Or.inr rfl)), hsub_UL (by simp [v11]), rfl⟩
      rcases hex_u with ⟨u, hu_cor, hu_tet, rfl⟩
      rcases hex_v with ⟨v, hv_cor, hv_tet, rfl⟩
      rw [hs_X_val u, hs_X_val v, hCornerSheet u hu_cor, hCornerSheet v hv_cor]
      exact (hz2_coc_diff (s_tilde v00) _ _ _
        (hCoc.2.2 t_UL ht_UL (f_V v00) (hsub_UL (by simp [v00])) (f_V u) hu_tet (f_V v) hv_tet)).symm

  exact ⟨V_til, p_cov, τ_cov, f_tilde, hValid_til, hDoubleCov, hDisk_til, hSingLt⟩


theorem unsubdivided_derived_nhd_and_zmod2_cover_step : ∀ (M O_B : Set R3) (m : ℕ) (K : CombMan3) (f : GridVert m → Fin K.n),
      IsValidCombMan3 M K →
      IsValidGridDiskMap M O_B m K f →
      ∃ (V : CombMan3) (ι_V : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) (f_V : GridVert m → Fin V.n),
        IsValidCombMan3 M V ∧
        IsSubmanifoldInclusion V K ι_V ∧
        IsValidGridDiskMap M O_B m V f_V ∧
        gridSingComplexity m f_V = gridSingComplexity m f ∧
        (HasTrivialZMod2H1 V ∨
          ∃ (V_tilde : CombMan3) (p_cov : Fin V_tilde.n → Fin V.n)
            (τ_cov : Fin V_tilde.n → Fin V_tilde.n) (f_tilde : GridVert m → Fin V_tilde.n),
            IsValidCombMan3 M V_tilde ∧
            IsZMod2DoubleCover V V_tilde p_cov τ_cov ∧
            IsValidGridDiskMap M O_B m V_tilde f_tilde ∧
            gridSingComplexity m f_tilde < gridSingComplexity m f) :=
by
  intro M O_B m K f hValid_K hDisk_K
  have hIncComp : ∀ (V₀ K₁ K₂ : CombMan3)
      (ι₂ : (Fin V₀.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₂.n → ℝ)),
      IsSubmanifoldInclusion V₀ K₁ ι₂ →
      IsSubmanifoldInclusion K₁ K₂ ι₁ →
      IsSubmanifoldInclusion V₀ K₂ (ι₁.comp ι₂) := by
    rintro V₀ K₁ K₂ ι₂ ι₁ ⟨hMaps₂, hInj₂, hGeom₂, hSimp₂, hBdry₂, hOld₂⟩
      ⟨hMaps₁, hInj₁, hGeom₁, hSimp₁, hBdry₁, hOld₁⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      exact hMaps₁ (hMaps₂ hw)
    · intro w₁ hw₁ w₂ hw₂ hEq
      exact hInj₂ hw₁ hw₂ (hInj₁ (hMaps₂ hw₁) (hMaps₂ hw₂) hEq)
    · intro w
      exact (hGeom₁ (ι₂ w)).trans (hGeom₂ w)
    · intro t_V ht_V
      obtain ⟨t_K₁, ht_K₁, hSub₂⟩ := hSimp₂ t_V ht_V
      obtain ⟨t_K₂, ht_K₂, hSub₁⟩ := hSimp₁ t_K₁ ht_K₁
      refine ⟨t_K₂, ht_K₂, ?_⟩
      rintro z ⟨w, hw, rfl⟩
      exact hSub₁ (Set.mem_image_of_mem _ (hSub₂ (Set.mem_image_of_mem _ hw)))
    · intro w hw hBdryK₂
      exact hBdry₂ w hw (hBdry₁ (ι₂ w) (hMaps₂ hw) hBdryK₂)
    · intro w hw hNotNew
      have hOldK₁ := hOld₂ w hw hNotNew
      exact hOld₁ (ι₂ w) hOldK₁.1 hOldK₁.2
  obtain ⟨K', ι₁, f', hValid_K', hInc₁, hDisk_K', hSing₁, hFull⟩ :=
    chordal_edge_bisection_to_grid_one_full M O_B m K f hValid_K hDisk_K
  obtain ⟨V, ι₂, f_V, hValid_V, hInc₂, hDisk_V, hSing₂, hCochain⟩ :=
    truncated_derived_nhd_and_cochain_retraction M O_B m K' f' hValid_K' hDisk_K' hFull
  let ι_V : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := ι₁.comp ι₂
  have hInc_V : IsSubmanifoldInclusion V K ι_V := hIncComp V K' K ι₂ ι₁ hInc₂ hInc₁
  have hSing_V : gridSingComplexity m f_V = gridSingComplexity m f := hSing₂.trans hSing₁
  refine ⟨V, ι_V, f_V, hValid_V, hInc_V, hDisk_V, hSing_V, ?_⟩
  by_cases hTriv : HasTrivialZMod2H1 V
  · exact Or.inl hTriv
  · obtain ⟨V_tilde, p_cov, τ_cov, f_tilde, hValid_til, hCov, hDisk_til, hLt⟩ :=
      zmod2_double_cover_and_grid_sing_descent M O_B m V f_V hValid_V hDisk_V hCochain hTriv
    rw [hSing_V] at hLt
    exact Or.inr ⟨V_tilde, p_cov, τ_cov, f_tilde, hValid_til, hCov, hDisk_til, hLt⟩


theorem comb_man3_f2_lefschetz_bdry_h1_trivial : ∀ (M : Set R3) (V : CombMan3),
      IsValidCombMan3 M V →
      HasTrivialZMod2H1 V →
      (∃ f : Finset (Fin V.n), V.isBdryFace f) →
      ∃ tris_bdry : List (Finset (Fin V.n)),
        (∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f) ∧
        IsClosedCombSurf2 V.n tris_bdry ∧
        HasTrivialSurf2ZMod2H1 V.n tris_bdry :=
by
  intro M V hValid hTrivH1 hBdryEx
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hValid with ⟨_hTetsNe, hTetsNodup, hVertInTet, hDetPos, _hStarInj,
    hFaceDeg, hEdgeLk, hVertLk, _hPreconn, _hMapsTo, _hOldBdry⟩

  
  have hNodupFilterCard : ∀ {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup)
      (P : α → Prop) [DecidablePred P],
      (L.filter (fun x => decide (P x))).length = (L.toFinset.filter P).card := by
    intro α _ L hL P _
    have hnd : (L.filter (fun x => decide (P x))).Nodup := hL.filter _
    rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter]
    simp

  have hExistsOfFilterPos : ∀ {α : Type} (L : List α) (p : α → Bool),
      0 < (L.filter p).length → ∃ x ∈ L, p x = true := by
    intro α L p hpos
    cases h : L.filter p with
    | nil => rw [h] at hpos; simp at hpos
    | cons x xs =>
      have hx : x ∈ L.filter p := by rw [h]; exact List.mem_cons_self
      rw [List.mem_filter] at hx
      exact ⟨x, hx.1, hx.2⟩

  have hBipCount : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (S : Finset α) (T : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)],
      ∑ a ∈ S, (T.filter (fun b => R a b)).card =
        ∑ b ∈ T, (S.filter (fun a => R a b)).card := by
    intro α β _ _ S T R _
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm

  have hSumCard2 : ∀ {α : Type} [DecidableEq α] (s : Finset α) (c : ZMod 2),
      s.card = 2 → ∑ _x ∈ s, c = 0 := by
    intro α _ s c hs
    rw [Finset.sum_const, hs, two_nsmul]
    exact CharTwo.add_self_eq_zero c

  have hCardOneEqMin : ∀ {α : Type} [LinearOrder α] (s : Finset α) (hs : s.Nonempty),
      s.card = 1 → s = {s.min' hs} := by
    intro α _ s hs h1
    let m := s.min' hs
    have hm : ({m} : Finset α) ⊆ s := Finset.singleton_subset_iff.mpr (Finset.min'_mem s hs)
    exact (Finset.eq_of_subset_of_card_le hm (by rw [h1, Finset.card_singleton])).symm

  have hTransposeRank : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (Mat : α → β → ZMod 2)
      (A : (α → ZMod 2) →ₗ[ZMod 2] (β → ZMod 2))
      (AT : (β → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2)),
      (∀ x j, A x j = ∑ i : α, Mat i j * x i) →
      (∀ y i, AT y i = ∑ j : β, Mat i j * y j) →
      Module.finrank (ZMod 2) (LinearMap.range A) +
        Module.finrank (ZMod 2) (LinearMap.ker AT) = Fintype.card β := by
    intro α β _ _ _ _ Mat A AT hA hAT
    let dotMap : (β → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (β → ZMod 2) := {
      toFun := fun y => {
        toFun := fun z => ∑ j : β, z j * y j
        map_add' := fun z₁ z₂ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
      }
      map_add' := fun y₁ y₂ => LinearMap.ext fun z => by
        change ∑ j : β, z j * (y₁ j + y₂ j) = (∑ j : β, z j * y₁ j) + ∑ j : β, z j * y₂ j
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => LinearMap.ext fun z => by
        change ∑ j : β, z j * (r * y j) = r * ∑ j : β, z j * y j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    }
    have hDotInj : Function.Injective dotMap := by
      intro y₁ y₂ hEq
      funext j
      have hj := LinearMap.congr_fun hEq (Pi.single j 1)
      simpa [dotMap, Pi.single_apply] using hj
    have hDotSurj : Function.Surjective dotMap := by
      intro f
      refine ⟨fun j => f (Pi.single j 1), ?_⟩
      apply LinearMap.ext
      intro z
      change ∑ j : β, z j * f (Pi.single j 1) = f z
      have hz : z = ∑ j : β, z j • Pi.single j 1 := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    have hSwap : ∀ (x : α → ZMod 2) (y : β → ZMod 2),
        dotMap y (A x) = ∑ i : α, x i * AT y i := by
      intro x y
      change ∑ j : β, A x j * y j = ∑ i : α, x i * AT y i
      simp_rw [hA, hAT, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hKerIff : ∀ y : β → ZMod 2,
        y ∈ LinearMap.ker AT ↔ dotMap y ∈ (LinearMap.range A).dualAnnihilator := by
      intro y
      rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
      constructor
      · intro hy w hw
        rcases hw with ⟨x, rfl⟩
        rw [hSwap, hy]
        simp
      · intro hann
        funext i
        have hi := hann (A (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
        rw [hSwap] at hi
        simpa [Pi.single_apply] using hi
    let eKer : LinearMap.ker AT ≃ₗ[ZMod 2] (LinearMap.range A).dualAnnihilator :=
      LinearEquiv.ofBijective
        { toFun := fun y => ⟨dotMap y.1, (hKerIff y.1).mp y.2⟩
          map_add' := fun y₁ y₂ => Subtype.ext (map_add dotMap y₁.1 y₂.1)
          map_smul' := fun r y => Subtype.ext (map_smul dotMap r y.1) }
        ⟨fun y₁ y₂ hEq => Subtype.ext (hDotInj (Subtype.ext_iff.mp hEq)),
         fun f => by
           obtain ⟨y, hy⟩ := hDotSurj f.1
           refine ⟨⟨y, (hKerIff y).mpr ?_⟩, Subtype.ext hy⟩
           rw [hy]; exact f.2⟩
    rw [eKer.finrank_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]

  
  have hCard4 : ∀ t ∈ V.tets, (tetFinset t).card = 4 := by
    rintro ⟨a, b, c, d⟩ ht
    have hdet := hDetPos (a, b, c, d) ht
    dsimp only at hdet
    have hab : a ≠ b := by rintro rfl; unfold det3Vec at hdet; simp at hdet
    have hac : a ≠ c := by rintro rfl; unfold det3Vec at hdet; simp at hdet
    have had : a ≠ d := by rintro rfl; unfold det3Vec at hdet; simp at hdet
    have hbc : b ≠ c := by
      rintro rfl
      have h0 : det3Vec (V.pos b - V.pos a) (V.pos b - V.pos a) (V.pos d - V.pos a) = 0 := by
        unfold det3Vec; ring
      linarith
    have hbd : b ≠ d := by
      rintro rfl
      have h0 : det3Vec (V.pos b - V.pos a) (V.pos c - V.pos a) (V.pos b - V.pos a) = 0 := by
        unfold det3Vec; ring
      linarith
    have hcd : c ≠ d := by
      rintro rfl
      have h0 : det3Vec (V.pos b - V.pos a) (V.pos c - V.pos a) (V.pos c - V.pos a) = 0 := by
        unfold det3Vec; ring
      linarith
    change ({a, b, c, d} : Finset (Fin V.n)).card = 4
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]),
        Finset.card_singleton]

  have hTetEq : ∀ t₁ ∈ V.tets, ∀ t₂ ∈ V.tets, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
    have hInjOn := List.nodup_map_iff_inj_on (List.Nodup.of_map tetFinset hTetsNodup) |>.mp hTetsNodup
    intro t₁ ht₁ t₂ ht₂ hEq
    exact hInjOn t₁ ht₁ t₂ ht₂ hEq

  let F_bdry : Finset (Finset (Fin V.n)) :=
    (Finset.univ : Finset (Finset (Fin V.n))).filter
      (fun f => f.card = 3 ∧ (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1)
  let tris_bdry : List (Finset (Fin V.n)) := F_bdry.toList

  have hMem_Fbdry : ∀ f : Finset (Fin V.n), f ∈ F_bdry ↔ V.isBdryFace f := by
    intro f
    simp [F_bdry, CombMan3.isBdryFace]
  have hMem_bdry : ∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f := by
    intro f
    rw [Finset.mem_toList, hMem_Fbdry]
  have hNodup_bdry : tris_bdry.Nodup := Finset.nodup_toList F_bdry
  have hToFinset_bdry : tris_bdry.toFinset = F_bdry := by
    ext f; simp [tris_bdry]

  have hBdrySimp : ∀ f : Finset (Fin V.n), V.isBdryFace f → V.isSimplexOf f := by
    intro f ⟨hcard, hlen⟩
    obtain ⟨t, ht_mem, ht_sub⟩ := hExistsOfFilterPos V.tets (fun t => decide (f ⊆ tetFinset t)) (by omega)
    exact ⟨Finset.card_pos.mp (by omega), t, ht_mem, of_decide_eq_true ht_sub⟩

  
  have hBdryEdgeDeg2 : ∀ e ∈ surf2Edges V.n tris_bdry,
      (tris_bdry.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    rcases he' with ⟨he_card, f₀, hf₀_mem, he_sub_f₀⟩
    have hf₀_bdry : V.isBdryFace f₀ := (hMem_bdry f₀).mp hf₀_mem
    obtain ⟨_, t₀, ht₀_mem, hf₀_sub_t₀⟩ := hBdrySimp f₀ hf₀_bdry
    have he_simp : V.isSimplexOf e :=
      ⟨Finset.card_pos.mp (by omega), t₀, ht₀_mem, Finset.Subset.trans he_sub_f₀ hf₀_sub_t₀⟩
    have hLk := hEdgeLk e he_card he_simp
    let lkEdges_e := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts_e := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_e, u ∈ s)
    have hCard2 : (lkVerts_e.filter (fun u =>
        (lkEdges_e.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 :=
      (hLk.2.1 ⟨f₀, hf₀_bdry, he_sub_f₀⟩).1
    have hLenEq : ∀ u : Fin V.n, u ∉ e →
        (lkEdges_e.filter (fun s => decide (u ∈ s))).length =
          (V.tets.filter (fun t => decide (insert u e ⊆ tetFinset t))).length := by
      intro u hu_not_e
      dsimp only [lkEdges_e]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun t _ => ?_
      by_cases h1 : u ∈ tetFinset t <;> by_cases h2 : e ⊆ tetFinset t <;>
        simp [h1, h2, hu_not_e, Finset.insert_subset_iff]
    rw [hNodupFilterCard tris_bdry hNodup_bdry (fun f => e ⊆ f), hToFinset_bdry, ← hCard2]
    symm
    refine Finset.card_bij (fun u _ => insert u e) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_vert, hu_len1⟩
      rcases (Finset.mem_filter.mp hu_vert).2 with ⟨s, hs_mem, hu_s⟩
      rcases List.mem_map.mp hs_mem with ⟨t, _, rfl⟩
      have hu_not_e : u ∉ e := (Finset.mem_sdiff.mp hu_s).2
      rw [hLenEq u hu_not_e] at hu_len1
      rw [Finset.mem_filter, hMem_Fbdry]
      exact ⟨⟨by rw [Finset.card_insert_of_notMem hu_not_e, he_card], hu_len1⟩,
        Finset.subset_insert u e⟩
    · intro u₁ hu₁ u₂ _ hInsEq
      have h1 : u₁ ∉ e := by
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2 with ⟨s, hs, hu⟩
        rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
        exact (Finset.mem_sdiff.mp hu).2
      have hmem : u₁ ∈ insert u₂ e := hInsEq ▸ Finset.mem_insert_self u₁ e
      rcases Finset.mem_insert.mp hmem with hEq | hInE
      · exact hEq
      · exact absurd hInE h1
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hf_bdry_mem, he_sub_f⟩
      have hf_bdry : V.isBdryFace f := (hMem_Fbdry f).mp hf_bdry_mem
      have hcard_sdiff : (f \ e).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card he_sub_f
        have hf3 : f.card = 3 := hf_bdry.1
        omega
      obtain ⟨u, hu_sdiff⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hu_mem_sdiff : u ∈ f \ e := hu_sdiff ▸ Finset.mem_singleton_self u
      have hu_not_e : u ∉ e := (Finset.mem_sdiff.mp hu_mem_sdiff).2
      have hins_eq : insert u e = f := by
        calc insert u e = {u} ∪ e := rfl
          _ = (f \ e) ∪ e := by rw [hu_sdiff]
          _ = f := Finset.sdiff_union_of_subset he_sub_f
      have hlen1 : (V.tets.filter (fun t => decide (insert u e ⊆ tetFinset t))).length = 1 := by
        rw [hins_eq]; exact hf_bdry.2
      obtain ⟨t, ht_mem, ht_sub⟩ :=
        hExistsOfFilterPos V.tets (fun t => decide (insert u e ⊆ tetFinset t)) (by omega)
      have ht_sub' : insert u e ⊆ tetFinset t := of_decide_eq_true ht_sub
      have he_t : e ⊆ tetFinset t := Finset.Subset.trans (Finset.subset_insert u e) ht_sub'
      have hu_t : u ∈ tetFinset t := ht_sub' (Finset.mem_insert_self u e)
      have hs_mem : tetFinset t \ e ∈ lkEdges_e :=
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem, decide_eq_true he_t⟩, rfl⟩
      have hu_vert : u ∈ lkVerts_e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, tetFinset t \ e, hs_mem,
          Finset.mem_sdiff.mpr ⟨hu_t, hu_not_e⟩⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨hu_vert, ?_⟩, hins_eq⟩
      rw [hLenEq u hu_not_e]
      exact hlen1

  
  let lkTrisOf : Fin V.n → List (Finset (Fin V.n)) := fun v =>
    (V.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
  let AdjLk : Fin V.n → Finset (Fin V.n) → Finset (Fin V.n) → Prop := fun v τ₁ τ₂ =>
    τ₁ ∈ lkTrisOf v ∧ τ₂ ∈ lkTrisOf v ∧ (τ₁ ∩ τ₂).card = 2

  have hInsSdiffSingleton : ∀ (s : Finset (Fin V.n)) (v : Fin V.n),
      v ∈ s → insert v (s \ {v}) = s := by
    intro s v hv
    ext x
    by_cases hxv : x = v
    · subst hxv; simp [hv]
    · simp [hxv]

  have hLkTrisMem : ∀ (v : Fin V.n) (τ : Finset (Fin V.n)),
      τ ∈ lkTrisOf v →
        v ∉ τ ∧ τ.card = 3 ∧ ∃ t ∈ V.tets, v ∈ tetFinset t ∧ τ = tetFinset t \ {v} ∧
          insert v τ = tetFinset t := by
    intro v τ hτ
    rcases List.mem_map.mp hτ with ⟨t, ht_filt, rfl⟩
    rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hv_dec⟩
    have hv_t : v ∈ tetFinset t := of_decide_eq_true hv_dec
    have hv_sub : ({v} : Finset (Fin V.n)) ⊆ tetFinset t := Finset.singleton_subset_iff.mpr hv_t
    have hcard : (tetFinset t \ {v}).card = 3 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hv_sub
      rw [Finset.card_singleton, hCard4 t ht_mem] at hadd
      omega
    exact ⟨fun hv => (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton_self v),
      hcard, t, ht_mem, hv_t, rfl, hInsSdiffSingleton (tetFinset t) v hv_t⟩

  have hLkTrisNodup : ∀ v : Fin V.n, (lkTrisOf v).Nodup := by
    intro v
    have hnd_filt : (V.tets.filter (fun t => decide (v ∈ tetFinset t))).Nodup :=
      (List.Nodup.of_map tetFinset hTetsNodup).filter _
    refine List.Nodup.map_on ?_ hnd_filt
    intro t₁ ht₁ t₂ ht₂ hEq
    have hv₁ : v ∈ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
    have hv₂ : v ∈ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
    have hTetEq12 : tetFinset t₁ = tetFinset t₂ := by
      rw [← hInsSdiffSingleton (tetFinset t₁) v hv₁,
          ← hInsSdiffSingleton (tetFinset t₂) v hv₂, hEq]
    exact hTetEq t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 hTetEq12

  have hLkDualSharedVert : ∀ (v u : Fin V.n) (τ₁ τ₂ : Finset (Fin V.n)),
      τ₁ ∈ lkTrisOf v → τ₂ ∈ lkTrisOf v → u ∈ τ₁ → u ∈ τ₂ →
      Relation.ReflTransGen (AdjLk v) τ₁ τ₂ := by
    intro v u τ₁ τ₂ hτ₁ hτ₂ hu₁ hu₂
    obtain ⟨hv_not₁, _, t₁, ht₁_mem, hv_t₁, hτ₁_eq, _⟩ := hLkTrisMem v τ₁ hτ₁
    obtain ⟨_, _, t₂, ht₂_mem, hv_t₂, hτ₂_eq, _⟩ := hLkTrisMem v τ₂ hτ₂
    have huv_ne : v ≠ u := fun h => hv_not₁ (h ▸ hu₁)
    let e : Finset (Fin V.n) := {v, u}
    have he_card : e.card = 2 := Finset.card_pair huv_ne
    have hu_t₁ : u ∈ tetFinset t₁ := (Finset.mem_sdiff.mp (hτ₁_eq ▸ hu₁)).1
    have hu_t₂ : u ∈ tetFinset t₂ := (Finset.mem_sdiff.mp (hτ₂_eq ▸ hu₂)).1
    have he_sub₁ : e ⊆ tetFinset t₁ := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv_t₁
      · rw [Finset.mem_singleton.mp hx']; exact hu_t₁
    have he_sub₂ : e ⊆ tetFinset t₂ := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv_t₂
      · rw [Finset.mem_singleton.mp hx']; exact hu_t₂
    have he_simp : V.isSimplexOf e := ⟨⟨v, Finset.mem_insert_self v {u}⟩, t₁, ht₁_mem, he_sub₁⟩
    let lkEdges_e := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts_e := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_e, w ∈ s)
    have hConn_e : IsSimpleGraphConn lkVerts_e lkEdges_e := (hEdgeLk e he_card he_simp).1
    have hInsSdiffPair : ∀ t : Fin V.n × Fin V.n × Fin V.n × Fin V.n,
        e ⊆ tetFinset t → insert u (tetFinset t \ e) = tetFinset t \ {v} := by
      intro t he_t
      ext z
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, e]
      constructor
      · rintro (hzu | ⟨hz_t, hz_ne⟩)
        · rw [hzu]
          exact ⟨he_t (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), huv_ne.symm⟩
        · exact ⟨hz_t, fun hzv => hz_ne (Or.inl hzv)⟩
      · rintro ⟨hz_t, hzv⟩
        by_cases hzu : z = u
        · exact Or.inl hzu
        · exact Or.inr ⟨hz_t, not_or.mpr ⟨hzv, hzu⟩⟩
    have hEdgeLift : ∀ s ∈ lkEdges_e,
        u ∉ s ∧ s.card = 2 ∧ insert u s ∈ lkTrisOf v := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
      rcases List.mem_filter.mp ht_filt with ⟨ht_mem, he_dec⟩
      have he_t : e ⊆ tetFinset t := of_decide_eq_true he_dec
      have hu_not : u ∉ tetFinset t \ e := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
      have hcard2 : (tetFinset t \ e).card = 2 := by
        have hadd := Finset.card_sdiff_add_card_eq_card he_t
        rw [he_card, hCard4 t ht_mem] at hadd
        omega
      have hv_t : v ∈ tetFinset t := he_t (Finset.mem_insert_self v {u})
      exact ⟨hu_not, hcard2, (hInsSdiffPair t he_t) ▸ List.mem_map.mpr
        ⟨t, List.mem_filter.mpr ⟨ht_mem, decide_eq_true hv_t⟩, rfl⟩⟩
    have hStepAdj : ∀ (s_a s_b : Finset (Fin V.n)) (w : Fin V.n),
        s_a ∈ lkEdges_e → s_b ∈ lkEdges_e → w ∈ s_a → w ∈ s_b →
        Relation.ReflTransGen (AdjLk v) (insert u s_a) (insert u s_b) := by
      intro s_a s_b w hsa hsb hwa hwb
      by_cases hEq : s_a = s_b
      · rw [hEq]
      · obtain ⟨hu_na, hca2, hmem_a⟩ := hEdgeLift s_a hsa
        obtain ⟨_, hcb2, hmem_b⟩ := hEdgeLift s_b hsb
        refine Relation.ReflTransGen.single ⟨hmem_a, hmem_b, ?_⟩
        have hinter_sub : s_a ∩ s_b ⊆ s_a := Finset.inter_subset_left
        have hinter_lt : (s_a ∩ s_b).card < s_a.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hinter_sub, ?_⟩)
          intro hIntEq
          have hsub_ab : s_a ⊆ s_b := by rw [← hIntEq]; exact Finset.inter_subset_right
          exact hEq (Finset.eq_of_subset_of_card_le hsub_ab (by rw [hcb2, hca2]))
        have hw_inter : ({w} : Finset (Fin V.n)) ⊆ s_a ∩ s_b :=
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hwa, hwb⟩)
        have hcard_inter1 : (s_a ∩ s_b).card = 1 := by
          have hge1 : 1 ≤ (s_a ∩ s_b).card := by simpa using Finset.card_le_card hw_inter
          omega
        have hinter_eq : s_a ∩ s_b = {w} :=
          (Finset.eq_of_subset_of_card_le hw_inter (by rw [hcard_inter1, Finset.card_singleton])).symm
        have hins_inter : insert u s_a ∩ insert u s_b = {u, w} := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            rcases hz with ⟨hza, hzb⟩
            rcases hza with hzu | hza'
            · exact Or.inl hzu
            · rcases hzb with hzu | hzb'
              · exact Or.inl hzu
              · have hz_w : z ∈ s_a ∩ s_b := Finset.mem_inter.mpr ⟨hza', hzb'⟩
                rw [hinter_eq, Finset.mem_singleton] at hz_w
                exact Or.inr hz_w
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr hwa, Or.inr hwb⟩
        have huw_ne : u ≠ w := fun h => hu_na (h ▸ hwa)
        rw [hins_inter, Finset.card_pair huw_ne]
    let s₁ := tetFinset t₁ \ e
    let s₂ := tetFinset t₂ \ e
    have hs₁_mem : s₁ ∈ lkEdges_e :=
      List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁_mem, decide_eq_true he_sub₁⟩, rfl⟩
    have hs₂_mem : s₂ ∈ lkEdges_e :=
      List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂_mem, decide_eq_true he_sub₂⟩, rfl⟩
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by rw [(hEdgeLift s₁ hs₁_mem).2.1]; omega)
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by rw [(hEdgeLift s₂ hs₂_mem).2.1]; omega)
    have hw₁_v : w₁ ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, s₁, hs₁_mem, hw₁⟩
    have hw₂_v : w₂ ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, s₂, hs₂_mem, hw₂⟩
    have hWalk := hConn_e.2 w₁ hw₁_v w₂ hw₂_v
    have hInd : ∀ (a b : Fin V.n),
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_e, x ∈ s ∧ y ∈ s) a b →
        ∀ s_a ∈ lkEdges_e, a ∈ s_a → ∀ s_b ∈ lkEdges_e, b ∈ s_b →
        Relation.ReflTransGen (AdjLk v) (insert u s_a) (insert u s_b) := by
      intro a b hab
      induction hab with
      | refl =>
        intro s_a hsa ha s_b hsb hb
        exact hStepAdj s_a s_b a hsa hsb ha hb
      | tail _ hstep ih =>
        rcases hstep with ⟨s_m, hsm, hbm, hcm⟩
        intro s_a hsa ha s_c hsc hc
        exact Relation.ReflTransGen.trans
          (ih s_a hsa ha s_m hsm hbm)
          (hStepAdj s_m s_c _ hsm hsc hcm hc)
    have hRes := hInd w₁ w₂ hWalk s₁ hs₁_mem hw₁ s₂ hs₂_mem hw₂
    rwa [hInsSdiffPair t₁ he_sub₁, hInsSdiffPair t₂ he_sub₂, ← hτ₁_eq, ← hτ₂_eq] at hRes

  have hLkDualConn : ∀ (v : Fin V.n), ∀ τ₁ ∈ lkTrisOf v, ∀ τ₂ ∈ lkTrisOf v,
      Relation.ReflTransGen (AdjLk v) τ₁ τ₂ := by
    intro v τ₁ hτ₁ τ₂ hτ₂
    have hConn_v := (hVertLk v).1
    let lkVerts_v := Finset.univ.filter (fun u => ∃ f ∈ lkTrisOf v, u ∈ f)
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [(hLkTrisMem v τ₁ hτ₁).2.1]; omega)
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [(hLkTrisMem v τ₂ hτ₂).2.1]; omega)
    have hu₁_v : u₁ ∈ lkVerts_v := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, τ₁, hτ₁, hu₁⟩
    have hu₂_v : u₂ ∈ lkVerts_v := Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, τ₂, hτ₂, hu₂⟩
    have hWalk := hConn_v.2 u₁ hu₁_v u₂ hu₂_v
    have hInd : ∀ (a b : Fin V.n),
        Relation.ReflTransGen (fun x y => ∃ τ ∈ lkTrisOf v, x ∈ τ ∧ y ∈ τ) a b →
        ∀ τ_a ∈ lkTrisOf v, a ∈ τ_a → ∀ τ_b ∈ lkTrisOf v, b ∈ τ_b →
        Relation.ReflTransGen (AdjLk v) τ_a τ_b := by
      intro a b hab
      induction hab with
      | refl =>
        intro τ_a hτa ha τ_b hτb hb
        exact hLkDualSharedVert v a τ_a τ_b hτa hτb ha hb
      | tail _ hstep ih =>
        rcases hstep with ⟨τ_m, hτm, hbm, hcm⟩
        intro τ_a hτa ha τ_c hτc hc
        exact Relation.ReflTransGen.trans
          (ih τ_a hτa ha τ_m hτm hbm)
          (hLkDualSharedVert v _ τ_m τ_c hτm hτc hcm hc)
    exact hInd u₁ u₂ hWalk τ₁ hτ₁ hu₁ τ₂ hτ₂ hu₂

  
  have hClosedSurf : IsClosedCombSurf2 V.n tris_bdry := by
    refine ⟨?_, hNodup_bdry, ?_, hBdryEdgeDeg2, ?_⟩
    · rcases hBdryEx with ⟨f₀, hf₀⟩
      intro hNil
      have hmem : f₀ ∈ tris_bdry := (hMem_bdry f₀).mpr hf₀
      rw [hNil] at hmem
      exact List.not_mem_nil hmem
    · intro f hf
      exact ((hMem_bdry f).mp hf).1
    · intro v hv_bdry
      rcases (Finset.mem_filter.mp hv_bdry).2 with ⟨f₀_b, hf₀_b_mem, hv_f₀⟩
      have hf₀_bdry : V.isBdryFace f₀_b := (hMem_bdry f₀_b).mp hf₀_b_mem
      let bdryLkEdges := (tris_bdry.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let bdryLkVerts := Finset.univ.filter (fun u => ∃ s ∈ bdryLkEdges, u ∈ s)
      have hBdryLkDeg2 : ∀ u ∈ bdryLkVerts,
          (bdryLkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs_mem, hu_s⟩
        rcases List.mem_map.mp hs_mem with ⟨f₁, hf₁_filt, rfl⟩
        rcases List.mem_filter.mp hf₁_filt with ⟨hf₁_mem, hv_dec⟩
        have hv_f₁ : v ∈ f₁ := of_decide_eq_true hv_dec
        have hu_f₁ : u ∈ f₁ := (Finset.mem_sdiff.mp hu_s).1
        have huv_ne : v ≠ u := fun h =>
          (Finset.mem_sdiff.mp hu_s).2 (Finset.mem_singleton.mpr h.symm)
        have he_mem : ({v, u} : Finset (Fin V.n)) ∈ surf2Edges V.n tris_bdry := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv_ne, f₁, hf₁_mem, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv_f₁
          · rw [Finset.mem_singleton.mp hx']; exact hu_f₁
        have hLenEq : (bdryLkEdges.filter (fun s => decide (u ∈ s))).length =
            (tris_bdry.filter (fun f => decide (({v, u} : Finset (Fin V.n)) ⊆ f))).length := by
          dsimp only [bdryLkEdges]
          rw [List.filter_map, List.length_map, List.filter_filter]
          congr 1
          refine List.filter_congr fun f _ => ?_
          by_cases hvf : v ∈ f <;> by_cases huf : u ∈ f <;>
            simp [hvf, huf, huv_ne.symm, Finset.insert_subset_iff]
        rw [hLenEq]
        exact hBdryEdgeDeg2 {v, u} he_mem
      refine ⟨?_, hBdryLkDeg2⟩
      let lkTris := lkTrisOf v
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin V.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      have hVLk := hVertLk v
      have hChi1 : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 :=
        hVLk.2.1 ⟨f₀_b, hf₀_bdry, hv_f₀⟩
      have hBdryLkNodup : bdryLkEdges.Nodup := by
        refine List.Nodup.map_on ?_ (hNodup_bdry.filter _)
        intro f₁ hf₁ f₂ hf₂ hEq
        have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        rw [← hInsSdiffSingleton f₁ v hv₁, ← hInsSdiffSingleton f₂ v hv₂, hEq]
      have hLkEdgeDeg : ∀ s ∈ lkEdgesSet,
          ((lkTris.toFinset.filter (fun τ => s ⊆ τ)).card = 1 ∧ s ∈ bdryLkEdges) ∨
          ((lkTris.toFinset.filter (fun τ => s ⊆ τ)).card = 2 ∧ s ∉ bdryLkEdges) := by
        intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨hs_card2, τ₀, hτ₀_mem, hs_sub_τ₀⟩
        obtain ⟨hv_not_τ₀, _, t₀, ht₀_mem, _, _, hins_τ₀⟩ := hLkTrisMem v τ₀ hτ₀_mem
        have hv_not_s : v ∉ s := fun hv => hv_not_τ₀ (hs_sub_τ₀ hv)
        have hins_card3 : (insert v s).card = 3 := by
          rw [Finset.card_insert_of_notMem hv_not_s, hs_card2]
        have hins_sub_t₀ : insert v s ⊆ tetFinset t₀ := by
          rw [← hins_τ₀]; exact Finset.insert_subset_insert v hs_sub_τ₀
        have hins_simp : V.isSimplexOf (insert v s) :=
          ⟨⟨v, Finset.mem_insert_self v s⟩, t₀, ht₀_mem, hins_sub_t₀⟩
        have hCardEq : (lkTris.toFinset.filter (fun τ => s ⊆ τ)).card =
            (V.tets.filter (fun t => decide (insert v s ⊆ tetFinset t))).length := by
          rw [← hNodupFilterCard lkTris (hLkTrisNodup v) (fun τ => s ⊆ τ)]
          dsimp only [lkTris, lkTrisOf]
          rw [List.filter_map, List.length_map, List.filter_filter]
          congr 1
          refine List.filter_congr fun t _ => ?_
          by_cases hvt : v ∈ tetFinset t <;> by_cases hst : s ⊆ tetFinset t <;>
            simp [hvt, hst, hv_not_s, Finset.insert_subset_iff, Finset.subset_sdiff]
        have hBdryIff : s ∈ bdryLkEdges ↔ V.isBdryFace (insert v s) := by
          constructor
          · intro hs_b
            rcases List.mem_map.mp hs_b with ⟨f, hf_filt, rfl⟩
            rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hv_dec⟩
            have hv_f : v ∈ f := of_decide_eq_true hv_dec
            rw [hInsSdiffSingleton f v hv_f]
            exact (hMem_bdry f).mp hf_mem
          · intro hbdry
            have hf_mem : insert v s ∈ tris_bdry := (hMem_bdry _).mpr hbdry
            have hsdiff : (insert v s) \ {v} = s := by
              ext x
              by_cases hxv : x = v
              · subst hxv; simp [hv_not_s]
              · simp [hxv]
            exact hsdiff ▸ List.mem_map.mpr ⟨insert v s,
              List.mem_filter.mpr ⟨hf_mem, decide_eq_true (Finset.mem_insert_self v s)⟩, rfl⟩
        rcases hFaceDeg (insert v s) hins_card3 hins_simp with h1 | h2
        · left
          exact ⟨hCardEq.trans h1, hBdryIff.mpr ⟨hins_card3, h1⟩⟩
        · right
          refine ⟨hCardEq.trans h2, fun hs_b => ?_⟩
          have h1' := (hBdryIff.mp hs_b).2
          omega
      have hBdrySubLkEdges : ∀ s ∈ bdryLkEdges, s ∈ lkEdgesSet := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hv_dec⟩
        have hv_f : v ∈ f := of_decide_eq_true hv_dec
        have hf_bdry : V.isBdryFace f := (hMem_bdry f).mp hf_mem
        obtain ⟨_, t, ht_mem, hf_sub_t⟩ := hBdrySimp f hf_bdry
        have hs_card2 : (f \ {v}).card = 2 := by
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hv_f)
          rw [Finset.card_singleton, hf_bdry.1] at hadd
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_card2, tetFinset t \ {v}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨t,
            List.mem_filter.mpr ⟨ht_mem, decide_eq_true (hf_sub_t hv_f)⟩, rfl⟩
        · exact Finset.sdiff_subset_sdiff hf_sub_t Finset.Subset.rfl
      let Mat0 : ↥lkVerts → ↥lkEdgesSet → ZMod 2 := fun u s => if u.1 ∈ s.1 then 1 else 0
      let d0_Lv : (↥lkVerts → ZMod 2) →ₗ[ZMod 2] (↥lkEdgesSet → ZMod 2) := {
        toFun := fun φ s => ∑ u : ↥lkVerts, Mat0 u s * φ u
        map_add' := fun φ₁ φ₂ => by ext s; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r φ => by
          ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
      }
      let p1_Lv : (↥lkEdgesSet → ZMod 2) →ₗ[ZMod 2] (↥lkVerts → ZMod 2) := {
        toFun := fun w u => ∑ s : ↥lkEdgesSet, Mat0 u s * w s
        map_add' := fun w₁ w₂ => by ext u; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r w => by
          ext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      }
      let p2_Lv : (↥lkTris.toFinset → ZMod 2) →ₗ[ZMod 2] (↥lkEdgesSet → ZMod 2) := {
        toFun := fun c s => ∑ τ : ↥lkTris.toFinset, if s.1 ⊆ τ.1 then c τ else 0
        map_add' := fun c₁ c₂ => by
          ext s; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
        map_smul' := fun r c => by
          ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
      }
      obtain ⟨u_base, hu_base⟩ := hVLk.1.1
      have hKer_d0_const : ∀ φ ∈ LinearMap.ker d0_Lv, ∀ u : ↥lkVerts, φ u = φ ⟨u_base, hu_base⟩ := by
        intro φ hφ u
        have hStep : ∀ a ∈ lkVerts, ∀ b ∈ lkVerts,
            (∃ τ ∈ lkTris, a ∈ τ ∧ b ∈ τ) →
            ∀ (ha : a ∈ lkVerts) (hb : b ∈ lkVerts), φ ⟨a, ha⟩ = φ ⟨b, hb⟩ := by
          intro a _ b _ ⟨τ, hτ, haτ, hbτ⟩ ha hb
          by_cases hab : a = b
          · subst hab; rfl
          · have hs_mem : ({a, b} : Finset (Fin V.n)) ∈ lkEdgesSet := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, τ, hτ, ?_⟩
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact haτ
              · rw [Finset.mem_singleton.mp hx']; exact hbτ
            have h0 := congrFun (LinearMap.mem_ker.mp hφ) ⟨{a, b}, hs_mem⟩
            change ∑ w : ↥lkVerts, (if w.1 ∈ ({a, b} : Finset (Fin V.n)) then 1 else 0) * φ w = 0 at h0
            have hPair : (Finset.univ : Finset ↥lkVerts).filter
                (fun w : ↥lkVerts => w.1 ∈ ({a, b} : Finset (Fin V.n))) =
                {⟨a, ha⟩, ⟨b, hb⟩} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Subtype.ext_iff]
            have hSumEq : (∑ w : ↥lkVerts,
                (if w.1 ∈ ({a, b} : Finset (Fin V.n)) then (1 : ZMod 2) else 0) * φ w) =
                φ ⟨a, ha⟩ + φ ⟨b, hb⟩ := by
              simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hPair]
              rw [Finset.sum_pair (fun hEq => hab (Subtype.ext_iff.mp hEq))]
            rw [hSumEq] at h0
            exact CharTwo.add_eq_zero.mp h0
        have hWalk := hVLk.1.2 u.1 u.2 u_base hu_base
        have hInd : ∀ x y,
            Relation.ReflTransGen (fun a b => ∃ τ ∈ lkTris, a ∈ τ ∧ b ∈ τ) x y →
            ∀ (hx : x ∈ lkVerts) (hy : y ∈ lkVerts), φ ⟨x, hx⟩ = φ ⟨y, hy⟩ := by
          intro x y hxy
          induction hxy with
          | refl => intro _ _; rfl
          | tail _ hst ih =>
            intro hx hz
            rcases hst with ⟨τ, hτ, hbτ, hzτ⟩
            have hb_mem : _ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ, hbτ⟩
            exact (ih hx hb_mem).trans (hStep _ hb_mem _ hz ⟨τ, hτ, hbτ, hzτ⟩ hb_mem hz)
        exact hInd u.1 u_base hWalk u.2 hu_base
      have hFinrank_ker_d0 : Module.finrank (ZMod 2) (LinearMap.ker d0_Lv) = 1 := by
        let evBase : LinearMap.ker d0_Lv ≃ₗ[ZMod 2] ZMod 2 :=
          LinearEquiv.ofBijective
            { toFun := fun φ => φ.1 ⟨u_base, hu_base⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
            ⟨fun φ₁ φ₂ hEq => Subtype.ext (funext fun u =>
                (hKer_d0_const φ₁.1 φ₁.2 u).trans (hEq.trans (hKer_d0_const φ₂.1 φ₂.2 u).symm)),
             fun c => ⟨⟨fun _ => c, LinearMap.mem_ker.mpr (funext fun s => by
                change ∑ u : ↥lkVerts, (if u.1 ∈ s.1 then (1 : ZMod 2) else 0) * c = 0
                simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
                refine hSumCard2 _ c ?_
                rcases (Finset.mem_filter.mp s.2).2 with ⟨hs2, τ, hτ, hs_sub⟩
                rw [← hs2]
                refine Finset.card_bij (fun u _ => u.1) (fun u hu => (Finset.mem_filter.mp hu).2)
                  (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
                have hx_v : x ∈ lkVerts :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ x, τ, hτ, hs_sub hx⟩
                exact ⟨⟨x, hx_v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)⟩, rfl⟩⟩
        rw [evBase.finrank_eq, Module.finrank_self]
      have hRk_d0 : Module.finrank (ZMod 2) (LinearMap.range d0_Lv) + 1 = lkVerts.card := by
        have h := LinearMap.finrank_range_add_finrank_ker d0_Lv
        rwa [Module.finrank_pi, Fintype.card_coe, hFinrank_ker_d0] at h
      have hRk_p1 : Module.finrank (ZMod 2) (LinearMap.range d0_Lv) +
          Module.finrank (ZMod 2) (LinearMap.ker p1_Lv) = lkEdgesSet.card := by
        have h := hTransposeRank Mat0 d0_Lv p1_Lv (fun _ _ => rfl) (fun _ _ => rfl)
        rwa [Fintype.card_coe] at h
      have hRange_le_ker : LinearMap.range p2_Lv ≤ LinearMap.ker p1_Lv := by
        rintro _ ⟨c, rfl⟩
        rw [LinearMap.mem_ker]
        funext u
        change ∑ s : ↥lkEdgesSet, (if u.1 ∈ s.1 then (1 : ZMod 2) else 0) *
          (∑ τ : ↥lkTris.toFinset, if s.1 ⊆ τ.1 then c τ else 0) = 0
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hTerm : (∑ s : ↥lkEdgesSet, (if u.1 ∈ s.1 then (1 : ZMod 2) else 0) *
            (if s.1 ⊆ τ.1 then c τ else 0)) =
            ∑ s ∈ (Finset.univ : Finset ↥lkEdgesSet).filter (fun s => u.1 ∈ s.1 ∧ s.1 ⊆ τ.1), c τ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases h1 : u.1 ∈ s.1 <;> by_cases h2 : s.1 ⊆ τ.1 <;> simp [h1, h2]
        rw [hTerm]
        by_cases huτ : u.1 ∈ τ.1
        · refine hSumCard2 _ (c τ) ?_
          have hτ_mem : τ.1 ∈ lkTris := List.mem_toFinset.mp τ.2
          have hτ3 : τ.1.card = 3 := (hLkTrisMem v τ.1 hτ_mem).2.1
          have herase2 : (τ.1.erase u.1).card = 2 := by
            rw [Finset.card_erase_of_mem huτ, hτ3]
          rw [← herase2]
          refine Finset.card_bij (fun s hs => (s.1.erase u.1).min' (by
              rcases Finset.mem_filter.mp hs with ⟨_, hu_s, _⟩
              have hs2 : s.1.card = 2 := (Finset.mem_filter.mp s.2).2.1
              exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu_s, hs2]; omega)))
            ?_ ?_ ?_
          · intro s hs
            rcases Finset.mem_filter.mp hs with ⟨_, hu_s, hs_sub⟩
            have hs2 : s.1.card = 2 := (Finset.mem_filter.mp s.2).2.1
            have hne : (s.1.erase u.1).Nonempty :=
              Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu_s, hs2]; omega)
            have hm := Finset.min'_mem (s.1.erase u.1) hne
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, hs_sub (Finset.mem_erase.mp hm).2⟩
          · intro s₁ hs₁ s₂ hs₂ hMinEq
            rcases Finset.mem_filter.mp hs₁ with ⟨_, hu_s₁, _⟩
            rcases Finset.mem_filter.mp hs₂ with ⟨_, hu_s₂, _⟩
            have hs1_2 : s₁.1.card = 2 := (Finset.mem_filter.mp s₁.2).2.1
            have hs2_2 : s₂.1.card = 2 := (Finset.mem_filter.mp s₂.2).2.1
            have hc1 : (s₁.1.erase u.1).card = 1 := by rw [Finset.card_erase_of_mem hu_s₁, hs1_2]
            have hc2 : (s₂.1.erase u.1).card = 1 := by rw [Finset.card_erase_of_mem hu_s₂, hs2_2]
            have heq1 := hCardOneEqMin (s₁.1.erase u.1) (Finset.card_pos.mp (by omega)) hc1
            have heq2 := hCardOneEqMin (s₂.1.erase u.1) (Finset.card_pos.mp (by omega)) hc2
            apply Subtype.ext
            rw [← Finset.insert_erase hu_s₁, ← Finset.insert_erase hu_s₂, heq1, heq2, hMinEq]
          · intro w hw
            rcases Finset.mem_erase.mp hw with ⟨hwu, hwτ⟩
            have hs_lk : ({u.1, w} : Finset (Fin V.n)) ∈ lkEdgesSet := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hwu.symm,
                τ.1, List.mem_toFinset.mp τ.2, ?_⟩
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact huτ
              · rw [Finset.mem_singleton.mp hx']; exact hwτ
            refine ⟨⟨{u.1, w}, hs_lk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_insert_self u.1 {w}, ?_⟩, ?_⟩
            · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact huτ
              · rw [Finset.mem_singleton.mp hx']; exact hwτ
            · dsimp only
              have her : ({u.1, w} : Finset (Fin V.n)).erase u.1 = {w} := by
                ext x
                by_cases hxu : x = u.1
                · subst hxu; simp [hwu.symm]
                · simp [hxu]
              simp [her]
        · have hEmpty : (Finset.univ : Finset ↥lkEdgesSet).filter
              (fun s => u.1 ∈ s.1 ∧ s.1 ⊆ τ.1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro s hs
            rcases Finset.mem_filter.mp hs with ⟨_, hu_s, hs_sub⟩
            exact huτ (hs_sub hu_s)
          rw [hEmpty, Finset.sum_empty]
      have hConstOnLk : ∀ c : ↥lkTris.toFinset → ZMod 2,
          (∀ s : ↥lkEdgesSet, s.1 ∉ bdryLkEdges → p2_Lv c s = 0) →
          ∀ τ₁ τ₂ : ↥lkTris.toFinset, c τ₁ = c τ₂ := by
        intro c hc_int τ₁ τ₂
        have hStep : ∀ a b : Finset (Fin V.n), AdjLk v a b →
            ∀ (ha : a ∈ lkTris.toFinset) (hb : b ∈ lkTris.toFinset), c ⟨a, ha⟩ = c ⟨b, hb⟩ := by
          intro a b ⟨ha_lk, hb_lk, hab_card2⟩ ha hb
          have hab_ne : a ≠ b := by
            rintro rfl
            rw [Finset.inter_self, (hLkTrisMem v a ha_lk).2.1] at hab_card2
            omega
          have hs_mem : a ∩ b ∈ lkEdgesSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_card2, a, ha_lk, Finset.inter_subset_left⟩
          have hPairSub : ({a, b} : Finset (Finset (Fin V.n))) ⊆
              lkTris.toFinset.filter (fun τ => a ∩ b ⊆ τ) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨ha, Finset.inter_subset_left⟩
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_filter.mpr ⟨hb, Finset.inter_subset_right⟩
          have hCardGe2 : 2 ≤ (lkTris.toFinset.filter (fun τ => a ∩ b ⊆ τ)).card := by
            have hle := Finset.card_le_card hPairSub
            rwa [Finset.card_pair hab_ne] at hle
          rcases hLkEdgeDeg (a ∩ b) hs_mem with ⟨h1, _⟩ | ⟨h2, hnot_bdry⟩
          · omega
          · have hFiltEq : lkTris.toFinset.filter (fun τ => a ∩ b ⊆ τ) = {a, b} :=
              (Finset.eq_of_subset_of_card_le hPairSub (by rw [h2, Finset.card_pair hab_ne])).symm
            have h0 := hc_int ⟨a ∩ b, hs_mem⟩ hnot_bdry
            change (∑ τ : ↥lkTris.toFinset, if a ∩ b ⊆ τ.1 then c τ else 0) = 0 at h0
            have hSubFilt : (Finset.univ : Finset ↥lkTris.toFinset).filter (fun τ => a ∩ b ⊆ τ.1) =
                {⟨a, ha⟩, ⟨b, hb⟩} := by
              ext τ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Subtype.ext_iff]
              have hmem_f : τ.1 ∈ lkTris.toFinset.filter (fun x => a ∩ b ⊆ x) ↔ a ∩ b ⊆ τ.1 := by
                simp [τ.2]
              rw [← hmem_f, hFiltEq, Finset.mem_insert, Finset.mem_singleton]
            rw [← Finset.sum_filter, hSubFilt,
                Finset.sum_pair (fun h => hab_ne (Subtype.ext_iff.mp h))] at h0
            exact CharTwo.add_eq_zero.mp h0
        have hWalk := hLkDualConn v τ₁.1 (List.mem_toFinset.mp τ₁.2) τ₂.1 (List.mem_toFinset.mp τ₂.2)
        have hInd : ∀ x y, Relation.ReflTransGen (AdjLk v) x y →
            ∀ (hx : x ∈ lkTris.toFinset) (hy : y ∈ lkTris.toFinset), c ⟨x, hx⟩ = c ⟨y, hy⟩ := by
          intro x y hxy
          induction hxy with
          | refl => intro _ _; rfl
          | tail _ hst ih =>
            intro hx hz
            have hm : _ ∈ lkTris.toFinset := List.mem_toFinset.mpr hst.1
            exact (ih hx hm).trans (hStep _ _ hst hm hz)
        exact hInd τ₁.1 τ₂.1 hWalk τ₁.2 τ₂.2
      let s₀ : Finset (Fin V.n) := f₀_b \ {v}
      have hs₀_bdry : s₀ ∈ bdryLkEdges :=
        List.mem_map.mpr ⟨f₀_b, List.mem_filter.mpr ⟨hf₀_b_mem, decide_eq_true hv_f₀⟩, rfl⟩
      have hs₀_lk : s₀ ∈ lkEdgesSet := hBdrySubLkEdges s₀ hs₀_bdry
      have hs₀_deg1 : (lkTris.toFinset.filter (fun τ => s₀ ⊆ τ)).card = 1 := by
        rcases hLkEdgeDeg s₀ hs₀_lk with ⟨h1, _⟩ | ⟨_, hnot⟩
        · exact h1
        · exact absurd hs₀_bdry hnot
      obtain ⟨τ₀_s, hτ₀_s_eq⟩ := Finset.card_eq_one.mp hs₀_deg1
      have hτ₀_mem_filt : τ₀_s ∈ lkTris.toFinset.filter (fun τ => s₀ ⊆ τ) :=
        hτ₀_s_eq ▸ Finset.mem_singleton_self τ₀_s
      have hτ₀_in_lk : τ₀_s ∈ lkTris.toFinset := (Finset.mem_filter.mp hτ₀_mem_filt).1
      have hEvalBdryEdge : ∀ s ∈ bdryLkEdges, ∀ hs : s ∈ lkEdgesSet,
          p2_Lv (fun _ => 1) ⟨s, hs⟩ = 1 := by
        intro s hs_b hs_l
        have hd1 : (lkTris.toFinset.filter (fun τ => s ⊆ τ)).card = 1 := by
          rcases hLkEdgeDeg s hs_l with ⟨h1, _⟩ | ⟨_, hnot⟩
          · exact h1
          · exact absurd hs_b hnot
        obtain ⟨τ_s, hτ_s_eq⟩ := Finset.card_eq_one.mp hd1
        change (∑ τ : ↥lkTris.toFinset, if s ⊆ τ.1 then (1 : ZMod 2) else 0) = 1
        have hSubEq : (Finset.univ : Finset ↥lkTris.toFinset).filter (fun τ => s ⊆ τ.1) =
            {⟨τ_s, (Finset.mem_filter.mp (hτ_s_eq ▸ Finset.mem_singleton_self τ_s)).1⟩} := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
          have hm : τ.1 ∈ lkTris.toFinset.filter (fun x => s ⊆ x) ↔ s ⊆ τ.1 := by simp [τ.2]
          rw [← hm, hτ_s_eq, Finset.mem_singleton]
        rw [← Finset.sum_filter, hSubEq, Finset.sum_singleton]
      have hInj_p2 : Function.Injective p2_Lv := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro c hc
        have hConst := hConstOnLk c (fun s _ => congrFun (LinearMap.mem_ker.mp hc) s)
        have h0_s₀ : p2_Lv c ⟨s₀, hs₀_lk⟩ = 0 := congrFun (LinearMap.mem_ker.mp hc) ⟨s₀, hs₀_lk⟩
        have hSubEq : (Finset.univ : Finset ↥lkTris.toFinset).filter (fun τ => s₀ ⊆ τ.1) =
            {⟨τ₀_s, hτ₀_in_lk⟩} := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
          have hm : τ.1 ∈ lkTris.toFinset.filter (fun x => s₀ ⊆ x) ↔ s₀ ⊆ τ.1 := by simp [τ.2]
          rw [← hm, hτ₀_s_eq, Finset.mem_singleton]
        change (∑ τ : ↥lkTris.toFinset, if s₀ ⊆ τ.1 then c τ else 0) = 0 at h0_s₀
        rw [← Finset.sum_filter, hSubEq, Finset.sum_singleton] at h0_s₀
        funext τ
        exact (hConst τ ⟨τ₀_s, hτ₀_in_lk⟩).trans h0_s₀
      have hRangeEqKer : LinearMap.range p2_Lv = LinearMap.ker p1_Lv := by
        refine Submodule.eq_of_le_of_finrank_eq hRange_le_ker ?_
        have hRk_p2 : Module.finrank (ZMod 2) (LinearMap.range p2_Lv) = lkTris.length := by
          rw [LinearMap.finrank_range_of_inj hInj_p2, Module.finrank_pi, Fintype.card_coe,
              List.toFinset_card_of_nodup (hLkTrisNodup v)]
        omega
      have hs₀_card2 : s₀.card = 2 := (Finset.mem_filter.mp hs₀_lk).2.1
      obtain ⟨u₀, hu₀_s₀⟩ := Finset.card_pos.mp (by rw [hs₀_card2]; omega)
      have hu₀_bdry : u₀ ∈ bdryLkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, s₀, hs₀_bdry, hu₀_s₀⟩
      refine ⟨⟨u₀, hu₀_bdry⟩, ?_⟩
      classical
      let R_b : Fin V.n → Fin V.n → Prop := fun a b => ∃ s ∈ bdryLkEdges, a ∈ s ∧ b ∈ s
      let C₀ : Finset (Fin V.n) := bdryLkVerts.filter (fun u => Relation.ReflTransGen R_b u₀ u)
      let E₀ : Finset (Finset (Fin V.n)) := bdryLkEdges.toFinset.filter (fun s => s ⊆ C₀)
      have hClosed_C₀ : ∀ s ∈ bdryLkEdges, ∀ u ∈ C₀, u ∈ s → s ⊆ C₀ := by
        intro s hs u hu hu_s w hw_s
        have hu_rel : Relation.ReflTransGen R_b u₀ u := (Finset.mem_filter.mp hu).2
        have hw_vert : w ∈ bdryLkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs, hw_s⟩
        exact Finset.mem_filter.mpr ⟨hw_vert, Relation.ReflTransGen.tail hu_rel ⟨s, hs, hu_s, hw_s⟩⟩
      let ind_E₀ : ↥lkEdgesSet → ZMod 2 := fun s => if s.1 ∈ E₀ then 1 else 0
      have hInd_in_ker : ind_E₀ ∈ LinearMap.ker p1_Lv := by
        rw [LinearMap.mem_ker]
        funext u
        change ∑ s : ↥lkEdgesSet, (if u.1 ∈ s.1 then (1 : ZMod 2) else 0) *
          (if s.1 ∈ E₀ then 1 else 0) = 0
        have hTerm : (∑ s : ↥lkEdgesSet, (if u.1 ∈ s.1 then (1 : ZMod 2) else 0) *
            (if s.1 ∈ E₀ then 1 else 0)) =
            ∑ _s ∈ (Finset.univ : Finset ↥lkEdgesSet).filter (fun s => u.1 ∈ s.1 ∧ s.1 ∈ E₀),
              (1 : ZMod 2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases h1 : u.1 ∈ s.1 <;> by_cases h2 : s.1 ∈ E₀ <;> simp [h1, h2]
        rw [hTerm]
        by_cases huC : u.1 ∈ C₀
        · refine hSumCard2 _ 1 ?_
          have hu_bv : u.1 ∈ bdryLkVerts := (Finset.mem_filter.mp huC).1
          have hdeg2 := hBdryLkDeg2 u.1 hu_bv
          rw [hNodupFilterCard bdryLkEdges hBdryLkNodup (fun s => u.1 ∈ s)] at hdeg2
          rw [← hdeg2]
          refine Finset.card_bij (fun s _ => s.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro s hs
            rcases Finset.mem_filter.mp hs with ⟨_, hu_s, hs_E₀⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs_E₀).1, hu_s⟩
          · intro s hs
            rcases Finset.mem_filter.mp hs with ⟨hs_btf, hu_s⟩
            have hs_b : s ∈ bdryLkEdges := List.mem_toFinset.mp hs_btf
            have hs_lk : s ∈ lkEdgesSet := hBdrySubLkEdges s hs_b
            have hs_E₀ : s ∈ E₀ := Finset.mem_filter.mpr ⟨hs_btf, hClosed_C₀ s hs_b u.1 huC hu_s⟩
            exact ⟨⟨s, hs_lk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_s, hs_E₀⟩, rfl⟩
        · have hEmpty : (Finset.univ : Finset ↥lkEdgesSet).filter
              (fun s => u.1 ∈ s.1 ∧ s.1 ∈ E₀) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro s hs
            rcases Finset.mem_filter.mp hs with ⟨_, hu_s, hs_E₀⟩
            exact huC ((Finset.mem_filter.mp hs_E₀).2 hu_s)
          rw [hEmpty, Finset.sum_empty]
      rw [← hRangeEqKer] at hInd_in_ker
      rcases hInd_in_ker with ⟨c₀, hc₀⟩
      have hc₀_const : ∀ τ₁ τ₂ : ↥lkTris.toFinset, c₀ τ₁ = c₀ τ₂ := by
        refine hConstOnLk c₀ fun s hs_not_b => ?_
        rw [hc₀]
        dsimp only [ind_E₀]
        have hs_not_E₀ : s.1 ∉ E₀ := fun hE =>
          hs_not_b (List.mem_toFinset.mp (Finset.mem_filter.mp hE).1)
        simp [hs_not_E₀]
      have hu₀_C₀ : u₀ ∈ C₀ := Finset.mem_filter.mpr ⟨hu₀_bdry, Relation.ReflTransGen.refl⟩
      have hs₀_E₀ : s₀ ∈ E₀ := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hs₀_bdry, hClosed_C₀ s₀ hs₀_bdry u₀ hu₀_C₀ hu₀_s₀⟩
      have hc₀_s₀ : p2_Lv c₀ ⟨s₀, hs₀_lk⟩ = 1 := by
        rw [hc₀]; dsimp only [ind_E₀]; simp [hs₀_E₀]
      have hc₀_eq_one : c₀ = fun _ => 1 := by
        funext τ
        have hval : c₀ ⟨τ₀_s, hτ₀_in_lk⟩ = 1 := by
          have hSubEq : (Finset.univ : Finset ↥lkTris.toFinset).filter (fun x => s₀ ⊆ x.1) =
              {⟨τ₀_s, hτ₀_in_lk⟩} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
            have hm : x.1 ∈ lkTris.toFinset.filter (fun y => s₀ ⊆ y) ↔ s₀ ⊆ x.1 := by simp [x.2]
            rw [← hm, hτ₀_s_eq, Finset.mem_singleton]
          change (∑ x : ↥lkTris.toFinset, if s₀ ⊆ x.1 then c₀ x else 0) = 1 at hc₀_s₀
          rwa [← Finset.sum_filter, hSubEq, Finset.sum_singleton] at hc₀_s₀
        exact (hc₀_const τ ⟨τ₀_s, hτ₀_in_lk⟩).trans hval
      have hAllInC₀ : ∀ u ∈ bdryLkVerts, Relation.ReflTransGen R_b u₀ u := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨s_u, hs_u_b, hu_su⟩
        have hs_u_lk : s_u ∈ lkEdgesSet := hBdrySubLkEdges s_u hs_u_b
        have h1 : ind_E₀ ⟨s_u, hs_u_lk⟩ = 1 := by
          rw [← hc₀, hc₀_eq_one]
          exact hEvalBdryEdge s_u hs_u_b hs_u_lk
        dsimp only [ind_E₀] at h1
        have hs_u_E₀ : s_u ∈ E₀ := by
          by_contra hnot; simp [hnot] at h1
        exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hs_u_E₀).2 hu_su)).2
      have hSymm_R : ∀ a b, Relation.ReflTransGen R_b a b → Relation.ReflTransGen R_b b a := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih =>
          rcases hst with ⟨s, hs, hbs, hcs⟩
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨s, hs, hcs, hbs⟩) ih
      intro u₁ hu₁ u₂ hu₂
      exact Relation.ReflTransGen.trans (hSymm_R u₀ u₁ (hAllInC₀ u₁ hu₁)) (hAllInC₀ u₂ hu₂)

  
  let E_V : Finset (Finset (Fin V.n)) :=
    (Finset.univ : Finset (Finset (Fin V.n))).filter (fun e => e.card = 2 ∧ ∃ t ∈ V.tets, e ⊆ tetFinset t)
  let F_V : Finset (Finset (Fin V.n)) :=
    (Finset.univ : Finset (Finset (Fin V.n))).filter (fun f => f.card = 3 ∧ ∃ t ∈ V.tets, f ⊆ tetFinset t)
  let T_V : Finset (Finset (Fin V.n)) := (V.tets.map tetFinset).toFinset
  let F_int : Finset (Finset (Fin V.n)) := F_V \ F_bdry
  let V_bdry : Finset (Fin V.n) := surf2Verts V.n tris_bdry
  let E_bdry : Finset (Finset (Fin V.n)) := surf2Edges V.n tris_bdry

  have hFB_sub_FV : F_bdry ⊆ F_V := by
    intro f hf
    have hbdry := (hMem_Fbdry f).mp hf
    obtain ⟨_, t, ht, hsub⟩ := hBdrySimp f hbdry
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbdry.1, t, ht, hsub⟩

  have hEB_sub_EV : E_bdry ⊆ E_V := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he2, f, hf_mem, he_sub⟩
    obtain ⟨_, t, ht, hf_sub⟩ := hBdrySimp f ((hMem_bdry f).mp hf_mem)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, t, ht, Finset.Subset.trans he_sub hf_sub⟩

  have hFV_split_card : F_int.card + F_bdry.card = F_V.card :=
    Finset.card_sdiff_add_card_eq_card hFB_sub_FV

  have hTV_deg : ∀ s : Finset (Fin V.n),
      (T_V.filter (fun T => s ⊆ T)).card =
        (V.tets.filter (fun t => decide (s ⊆ tetFinset t))).length := by
    intro s
    dsimp only [T_V]
    rw [← hNodupFilterCard (V.tets.map tetFinset) hTetsNodup (fun T => s ⊆ T),
        List.filter_map, List.length_map]
    rfl

  have hTV_card4 : ∀ T ∈ T_V, T.card = 4 := by
    intro T hT
    rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨t, ht, rfl⟩
    exact hCard4 t ht

  have hIntFaceDeg2 : ∀ f ∈ F_int, (T_V.filter (fun T => f ⊆ T)).card = 2 := by
    intro f hf
    rcases Finset.mem_sdiff.mp hf with ⟨hf_V, hf_not_B⟩
    rcases (Finset.mem_filter.mp hf_V).2 with ⟨hf3, t, ht, hsub⟩
    have hsimp : V.isSimplexOf f := ⟨Finset.card_pos.mp (by omega), t, ht, hsub⟩
    rw [hTV_deg f]
    rcases hFaceDeg f hf3 hsimp with h1 | h2
    · exfalso; exact hf_not_B ((hMem_Fbdry f).mpr ⟨hf3, h1⟩)
    · exact h2

  
  have hCountEV : ∑ v : Fin V.n,
      ((Finset.univ : Finset (Fin V.n)).filter (fun u => ∃ f ∈ lkTrisOf v, u ∈ f)).card =
      2 * E_V.card := by
    have hBip := hBipCount (Finset.univ : Finset (Fin V.n)) E_V (fun v e => v ∈ e)
    have hRhs : ∑ e ∈ E_V, ((Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ e)).card =
        2 * E_V.card := by
      have hEach : ∀ e ∈ E_V, ((Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ e)).card = 2 := by
        intro e he
        have hEq : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ e) = e := by
          ext v; simp
        rw [hEq]
        exact (Finset.mem_filter.mp he).2.1
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hRhs, ← hBip]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin V.n))) ?_ ?_ ?_
    · intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨τ, hτ, huτ⟩
      obtain ⟨hv_not, _, t, ht, hv_t, _, hins_t⟩ := hLkTrisMem v τ hτ
      have huv_ne : v ≠ u := fun h => hv_not (h ▸ huτ)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pair huv_ne, t, ht, ?_⟩, Finset.mem_insert_self v {u}⟩
      rw [← hins_t]
      intro x hx; rcases Finset.mem_insert.mp hx with hxv | hx'
      · rw [hxv]; exact Finset.mem_insert_self v τ
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_insert_of_mem huτ
    · intro u₁ hu₁ u₂ _ hPairEq
      rcases (Finset.mem_filter.mp hu₁).2 with ⟨τ₁, hτ₁, hu₁τ⟩
      have hv_not₁ := (hLkTrisMem v τ₁ hτ₁).1
      have huv₁ : u₁ ≠ v := fun h => hv_not₁ (h ▸ hu₁τ)
      have hmem : u₁ ∈ ({v, u₂} : Finset (Fin V.n)) :=
        hPairEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact absurd h1 huv₁
      · exact Finset.mem_singleton.mp h2
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he_EV, hv_e⟩
      rcases (Finset.mem_filter.mp he_EV).2 with ⟨he2, t, ht, he_sub⟩
      have her1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv_e, he2]
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp her1
      have hu_er : u ∈ e.erase v := hu_eq ▸ Finset.mem_singleton_self u
      rcases Finset.mem_erase.mp hu_er with ⟨huv_ne, hu_e⟩
      have hPairEq : ({v, u} : Finset (Fin V.n)) = e := by
        calc ({v, u} : Finset (Fin V.n)) = insert v {u} := rfl
          _ = insert v (e.erase v) := by rw [hu_eq]
          _ = e := Finset.insert_erase hv_e
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, tetFinset t \ {v}, ?_, ?_⟩, hPairEq⟩
      · exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (he_sub hv_e)⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨he_sub hu_e, Finset.mem_singleton.not.mpr huv_ne⟩

  have hCountFV : ∑ v : Fin V.n,
      ((Finset.univ : Finset (Finset (Fin V.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTrisOf v, s ⊆ f)).card = 3 * F_V.card := by
    have hBip := hBipCount (Finset.univ : Finset (Fin V.n)) F_V (fun v f => v ∈ f)
    have hRhs : ∑ f ∈ F_V, ((Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ f)).card =
        3 * F_V.card := by
      have hEach : ∀ f ∈ F_V, ((Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ f)).card = 3 := by
        intro f hf
        have hEq : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ f) = f := by
          ext v; simp
        rw [hEq]
        exact (Finset.mem_filter.mp hf).2.1
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hRhs, ← hBip]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.card_bij (fun s _ => insert v s) ?_ ?_ ?_
    · intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨hs2, τ, hτ, hs_sub⟩
      obtain ⟨hv_not_τ, _, t, ht, _, _, hins_t⟩ := hLkTrisMem v τ hτ
      have hv_not_s : v ∉ s := fun hv => hv_not_τ (hs_sub hv)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, t, ht, ?_⟩,
        Finset.mem_insert_self v s⟩
      · rw [Finset.card_insert_of_notMem hv_not_s, hs2]
      · rw [← hins_t]; exact Finset.insert_subset_insert v hs_sub
    · intro s₁ hs₁ s₂ hs₂ hInsEq
      rcases (Finset.mem_filter.mp hs₁).2 with ⟨_, τ₁, hτ₁, hs₁_sub⟩
      rcases (Finset.mem_filter.mp hs₂).2 with ⟨_, τ₂, hτ₂, hs₂_sub⟩
      have hv₁ : v ∉ s₁ := fun hv => (hLkTrisMem v τ₁ hτ₁).1 (hs₁_sub hv)
      have hv₂ : v ∉ s₂ := fun hv => (hLkTrisMem v τ₂ hτ₂).1 (hs₂_sub hv)
      calc s₁ = (insert v s₁).erase v := (Finset.erase_insert hv₁).symm
        _ = (insert v s₂).erase v := by rw [hInsEq]
        _ = s₂ := Finset.erase_insert hv₂
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hf_FV, hv_f⟩
      rcases (Finset.mem_filter.mp hf_FV).2 with ⟨hf3, t, ht, hf_sub⟩
      refine ⟨f.erase v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, tetFinset t \ {v}, ?_, ?_⟩,
        Finset.insert_erase hv_f⟩
      · rw [Finset.card_erase_of_mem hv_f, hf3]
      · exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (hf_sub hv_f)⟩, rfl⟩
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxv, hxf⟩
        exact Finset.mem_sdiff.mpr ⟨hf_sub hxf, Finset.mem_singleton.not.mpr hxv⟩

  have hCountTV : ∑ v : Fin V.n, (lkTrisOf v).length = 4 * T_V.card := by
    have hBip := hBipCount (Finset.univ : Finset (Fin V.n)) T_V (fun v T => v ∈ T)
    have hRhs : ∑ T ∈ T_V, ((Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ T)).card =
        4 * T_V.card := by
      have hEach : ∀ T ∈ T_V, ((Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ T)).card = 4 := by
        intro T hT
        have hEq : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ T) = T := by
          ext v; simp
        rw [hEq]
        exact hTV_card4 T hT
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hRhs, ← hBip]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [lkTrisOf]
    have hdeg := hTV_deg {v}
    simp only [Finset.singleton_subset_iff] at hdeg
    rw [List.length_map, ← hdeg]

  have hCountFaceTet : F_bdry.card + 2 * F_int.card = 4 * T_V.card := by
    have hBip := hBipCount F_V T_V (fun f T => f ⊆ T)
    have hRhs : ∑ T ∈ T_V, (F_V.filter (fun f => f ⊆ T)).card = 4 * T_V.card := by
      have hEach : ∀ T ∈ T_V, (F_V.filter (fun f => f ⊆ T)).card = 4 := by
        intro T hT
        rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨t, ht, rfl⟩
        have hEq : F_V.filter (fun f => f ⊆ tetFinset t) = (tetFinset t).powersetCard 3 := by
          ext f
          simp only [F_V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hf3, _⟩, hsub⟩ => ⟨hsub, hf3⟩,
            fun ⟨hsub, hf3⟩ => ⟨⟨hf3, t, ht, hsub⟩, hsub⟩⟩
        rw [hEq, Finset.card_powersetCard, hCard4 t ht]
        decide
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hLhs : ∑ f ∈ F_V, (T_V.filter (fun T => f ⊆ T)).card = F_bdry.card + 2 * F_int.card := by
      have hUnion : F_V = F_bdry ∪ F_int := (Finset.union_sdiff_of_subset hFB_sub_FV).symm
      rw [hUnion, Finset.sum_union Finset.disjoint_sdiff]
      have hSumB : ∑ f ∈ F_bdry, (T_V.filter (fun T => f ⊆ T)).card = F_bdry.card := by
        have h1 : ∀ f ∈ F_bdry, (T_V.filter (fun T => f ⊆ T)).card = 1 := fun f hf =>
          (hTV_deg f).trans ((hMem_Fbdry f).mp hf).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      have hSumI : ∑ f ∈ F_int, (T_V.filter (fun T => f ⊆ T)).card = 2 * F_int.card := by
        rw [Finset.sum_congr rfl hIntFaceDeg2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hSumB, hSumI]
    omega

  have hCountEdgeBdry : 2 * E_bdry.card = 3 * F_bdry.card := by
    have hBip := hBipCount E_bdry F_bdry (fun e f => e ⊆ f)
    have hLhs : ∑ e ∈ E_bdry, (F_bdry.filter (fun f => e ⊆ f)).card = 2 * E_bdry.card := by
      have hEach : ∀ e ∈ E_bdry, (F_bdry.filter (fun f => e ⊆ f)).card = 2 := by
        intro e he
        rw [← hToFinset_bdry, ← hNodupFilterCard tris_bdry hNodup_bdry (fun f => e ⊆ f)]
        exact hBdryEdgeDeg2 e he
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hRhs : ∑ f ∈ F_bdry, (E_bdry.filter (fun e => e ⊆ f)).card = 3 * F_bdry.card := by
      have hEach : ∀ f ∈ F_bdry, (E_bdry.filter (fun e => e ⊆ f)).card = 3 := by
        intro f hf
        have hf_bdry := (hMem_Fbdry f).mp hf
        have hf_mem : f ∈ tris_bdry := (hMem_bdry f).mpr hf_bdry
        have hEq : E_bdry.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
          ext e
          simp only [E_bdry, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨he2, _⟩, hsub⟩ => ⟨hsub, he2⟩,
            fun ⟨hsub, he2⟩ => ⟨⟨he2, f, hf_mem, hsub⟩, hsub⟩⟩
        rw [hEq, Finset.card_powersetCard, hf_bdry.1]
        decide
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    omega

  have hEulerTwice : (V_bdry.card : ℤ) - (E_bdry.card : ℤ) + (F_bdry.card : ℤ) =
      2 * ((V.n : ℤ) - (E_V.card : ℤ) + (F_bdry.card : ℤ) + (F_int.card : ℤ) - (T_V.card : ℤ)) := by
    let chiLk : Fin V.n → ℤ := fun v =>
      ((((Finset.univ : Finset (Fin V.n)).filter (fun u => ∃ f ∈ lkTrisOf v, u ∈ f)).card : ℤ) -
        (((Finset.univ : Finset (Finset (Fin V.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTrisOf v, s ⊆ f)).card : ℤ)) +
      ((lkTrisOf v).length : ℤ)
    have hSumChiLhs : ∑ v : Fin V.n, chiLk v =
        2 * (E_V.card : ℤ) - 3 * (F_V.card : ℤ) + 4 * (T_V.card : ℤ) := by
      dsimp only [chiLk]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      norm_cast
      rw [hCountEV, hCountFV, hCountTV]
    have hChiVal : ∀ v : Fin V.n, chiLk v = if v ∈ V_bdry then 1 else 2 := by
      intro v
      have hV := hVertLk v
      by_cases hv : v ∈ V_bdry
      · simp only [hv, ↓reduceIte]
        rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf_mem, hvf⟩
        exact hV.2.1 ⟨f, (hMem_bdry f).mp hf_mem, hvf⟩
      · simp only [hv, ↓reduceIte]
        refine hV.2.2 fun ⟨f, hf_b, hvf⟩ => hv ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, (hMem_bdry f).mpr hf_b, hvf⟩
    have hSumChiRhs : ∑ v : Fin V.n, chiLk v = 2 * (V.n : ℤ) - (V_bdry.card : ℤ) := by
      rw [Finset.sum_congr rfl fun v _ => hChiVal v]
      have hSplit : ∀ v : Fin V.n, (if v ∈ V_bdry then (1 : ℤ) else 2) =
          2 - (if v ∈ V_bdry then 1 else 0) := by
        intro v; split_ifs <;> rfl
      simp_rw [hSplit]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.sum_filter]
      have hVB : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ V_bdry) = V_bdry := by
        ext v; simp
      rw [hVB, Finset.sum_const]
      simp
      ring
    omega

  
  let d0_V : (Fin V.n → ZMod 2) →ₗ[ZMod 2] (↥E_V → ZMod 2) := {
    toFun := fun φ e => ∑ v : Fin V.n, if v ∈ e.1 then φ v else 0
    map_add' := fun φ₁ φ₂ => by
      ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    map_smul' := fun r φ => by
      ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  }
  let d1_V : (↥E_V → ZMod 2) →ₗ[ZMod 2] (↥F_V → ZMod 2) := {
    toFun := fun α f => ∑ e : ↥E_V, if e.1 ⊆ f.1 then α e else 0
    map_add' := fun α₁ α₂ => by
      ext f; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    map_smul' := fun r α => by
      ext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  }

  have hKer_d1V_eq : LinearMap.ker d1_V = LinearMap.range d0_V := by
    apply le_antisymm
    · intro α hα
      let ε : Fin V.n → Fin V.n → ZMod 2 := fun u v =>
        if h : ({u, v} : Finset (Fin V.n)) ∈ E_V then α ⟨{u, v}, h⟩ else 0
      have hDiag : ∀ u : Fin V.n, ε u u = 0 := by
        intro u
        have hnot : ({u, u} : Finset (Fin V.n)) ∉ E_V := by
          intro hmem
          have hc := (Finset.mem_filter.mp hmem).2.1
          simp at hc
        dsimp only [ε]
        exact dite_eq_right_iff.mpr fun h => absurd h hnot
      have hSymm : ∀ u v : Fin V.n, ε u v = ε v u := by
        intro u v
        have hcomm : ({u, v} : Finset (Fin V.n)) = {v, u} := Finset.pair_comm u v
        dsimp only [ε]
        by_cases h : ({u, v} : Finset (Fin V.n)) ∈ E_V
        · have h' : ({v, u} : Finset (Fin V.n)) ∈ E_V := hcomm ▸ h
          simp only [h, h', ↓reduceDIte]
          congr 1; exact Subtype.ext hcomm
        · have h' : ({v, u} : Finset (Fin V.n)) ∉ E_V := hcomm ▸ h
          simp [h, h']
      have hCoc : IsZMod2Cocycle1 V ε := by
        refine ⟨hDiag, hSymm, ?_⟩
        intro t ht u hu v hv w hw
        by_cases huv : u = v
        · subst huv; rw [hDiag u, zero_add, hSymm u w, CharTwo.add_self_eq_zero]
        · by_cases hvw : v = w
          · subst hvw; rw [hDiag v, add_zero, CharTwo.add_self_eq_zero]
          · by_cases huw : u = w
            · subst huw; rw [hDiag u, add_zero, hSymm u v, CharTwo.add_self_eq_zero]
            · let f : Finset (Fin V.n) := {u, v, w}
              have hf3 : f.card = 3 := by
                dsimp only [f]
                rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
                    Finset.card_pair hvw]
              have hf_sub : f ⊆ tetFinset t := by
                intro x hx; dsimp only [f] at hx
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact hu
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact hv
                  · rw [Finset.mem_singleton.mp hx2]; exact hw
              have hf_FV : f ∈ F_V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3, t, ht, hf_sub⟩
              have he_uv : ({u, v} : Finset (Fin V.n)) ∈ E_V :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, t, ht,
                  Finset.Subset.trans (by intro x hx; dsimp [f]; simp at hx ⊢; tauto) hf_sub⟩
              have he_vw : ({v, w} : Finset (Fin V.n)) ∈ E_V :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hvw, t, ht,
                  Finset.Subset.trans (by intro x hx; dsimp [f]; simp at hx ⊢; tauto) hf_sub⟩
              have he_uw : ({u, w} : Finset (Fin V.n)) ∈ E_V :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw, t, ht,
                  Finset.Subset.trans (by intro x hx; dsimp [f]; simp at hx ⊢; tauto) hf_sub⟩
              have h0 := congrFun (LinearMap.mem_ker.mp hα) ⟨f, hf_FV⟩
              change (∑ e : ↥E_V, if e.1 ⊆ f then α e else 0) = 0 at h0
              have hEdgesEq : (Finset.univ : Finset ↥E_V).filter (fun e => e.1 ⊆ f) =
                  {⟨{u, v}, he_uv⟩, ⟨{v, w}, he_vw⟩, ⟨{u, w}, he_uw⟩} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Subtype.ext_iff]
                constructor
                · intro he_sub
                  have he2 := (Finset.mem_filter.mp e.2).2.1
                  obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp he2
                  have ha : a ∈ f := he_sub (he_eq ▸ Finset.mem_insert_self a {b})
                  have hb : b ∈ f := he_sub (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
                  dsimp only [f] at ha hb
                  rcases Finset.mem_insert.mp ha with hau | ha1 <;>
                    rcases Finset.mem_insert.mp hb with hbu | hb1
                  · exact absurd (hau.trans hbu.symm) hab
                  · rcases Finset.mem_insert.mp hb1 with hbv | hb2
                    · rw [hau, hbv] at he_eq; exact Or.inl he_eq
                    · rw [hau, Finset.mem_singleton.mp hb2] at he_eq; exact Or.inr (Or.inr he_eq)
                  · rcases Finset.mem_insert.mp ha1 with hav | ha2
                    · rw [hav, hbu] at he_eq; exact Or.inl (he_eq.trans (Finset.pair_comm v u))
                    · rw [Finset.mem_singleton.mp ha2, hbu] at he_eq
                      exact Or.inr (Or.inr (he_eq.trans (Finset.pair_comm w u)))
                  · rcases Finset.mem_insert.mp ha1 with hav | ha2 <;>
                      rcases Finset.mem_insert.mp hb1 with hbv | hb2
                    · exact absurd (hav.trans hbv.symm) hab
                    · rw [hav, Finset.mem_singleton.mp hb2] at he_eq; exact Or.inr (Or.inl he_eq)
                    · rw [Finset.mem_singleton.mp ha2, hbv] at he_eq
                      exact Or.inr (Or.inl (he_eq.trans (Finset.pair_comm w v)))
                    · rw [Finset.mem_singleton.mp ha2, Finset.mem_singleton.mp hb2] at hab
                      exact absurd rfl hab
                · intro h
                  rcases h with h1 | h2 | h3
                  · rw [h1]; intro x hx; dsimp [f]; simp at hx ⊢; tauto
                  · rw [h2]; intro x hx; dsimp [f]; simp at hx ⊢; tauto
                  · rw [h3]; intro x hx; dsimp [f]; simp at hx ⊢; tauto
              rw [← Finset.sum_filter, hEdgesEq] at h0
              have hne12 : (⟨{u, v}, he_uv⟩ : ↥E_V) ≠ ⟨{v, w}, he_vw⟩ := by
                intro h
                have hset : ({u, v} : Finset (Fin V.n)) = {v, w} := congrArg Subtype.val h
                have hm : u ∈ ({v, w} : Finset (Fin V.n)) := by
                  rw [← hset]; exact Finset.mem_insert_self u {v}
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exact huv h1
                · exact huw (Finset.mem_singleton.mp h2)
              have hne13 : (⟨{u, v}, he_uv⟩ : ↥E_V) ≠ ⟨{u, w}, he_uw⟩ := by
                intro h
                have hset : ({u, v} : Finset (Fin V.n)) = {u, w} := congrArg Subtype.val h
                have hm : v ∈ ({u, w} : Finset (Fin V.n)) := by
                  rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exact huv h1.symm
                · exact hvw (Finset.mem_singleton.mp h2)
              have hne23 : (⟨{v, w}, he_vw⟩ : ↥E_V) ≠ ⟨{u, w}, he_uw⟩ := by
                intro h
                have hset : ({v, w} : Finset (Fin V.n)) = {u, w} := congrArg Subtype.val h
                have hm : v ∈ ({u, w} : Finset (Fin V.n)) := by
                  rw [← hset]; exact Finset.mem_insert_self v {w}
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exact huv h1.symm
                · exact hvw (Finset.mem_singleton.mp h2)
              rw [Finset.sum_insert (by simp [hne12, hne13]),
                  Finset.sum_pair hne23, ← add_assoc] at h0
              dsimp only [ε]
              simp only [he_uv, he_vw, he_uw, ↓reduceDIte]
              exact h0
      obtain ⟨φ, hφ⟩ := hTrivH1 ε hCoc
      refine ⟨φ, ?_⟩
      ext e
      rcases (Finset.mem_filter.mp e.2).2 with ⟨he2, t, ht, he_sub⟩
      obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp he2
      have hu_t : u ∈ tetFinset t := he_sub (he_eq ▸ Finset.mem_insert_self u {v})
      have hv_t : v ∈ tetFinset t := he_sub (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have hε_eq := hφ t ht u hu_t v hv_t
      have he_uv : ({u, v} : Finset (Fin V.n)) ∈ E_V := he_eq ▸ e.2
      dsimp only [ε] at hε_eq
      simp only [he_uv, ↓reduceDIte] at hε_eq
      have hα_e : α e = φ v - φ u := by
        have hsub : (⟨{u, v}, he_uv⟩ : ↥E_V) = e := Subtype.ext he_eq.symm
        rw [← hsub, hε_eq]
      change (∑ x : Fin V.n, if x ∈ e.1 then φ x else 0) = α e
      have hFilt : (Finset.univ : Finset (Fin V.n)).filter (fun x => x ∈ e.1) = {u, v} := by
        ext x; simp [he_eq]
      rw [← Finset.sum_filter, hFilt, Finset.sum_pair huv, hα_e, CharTwo.sub_eq_add, add_comm]
    · rintro _ ⟨φ, rfl⟩
      rw [LinearMap.mem_ker]
      funext f
      change ∑ e : ↥E_V, (if e.1 ⊆ f.1 then ∑ v : Fin V.n, (if v ∈ e.1 then φ v else 0) else 0) = 0
      have hSwapSum : (∑ e : ↥E_V, if e.1 ⊆ f.1 then ∑ v : Fin V.n, (if v ∈ e.1 then φ v else 0) else 0) =
          ∑ v : Fin V.n, ∑ e : ↥E_V, (if e.1 ⊆ f.1 ∧ v ∈ e.1 then φ v else 0) := by
        rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hef : e.1 ⊆ f.1
        · simp [hef]
        · simp [hef]
      rw [hSwapSum]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [← Finset.sum_filter]
      by_cases hvf : v ∈ f.1
      · refine hSumCard2 _ (φ v) ?_
        rcases (Finset.mem_filter.mp f.2).2 with ⟨hf3, t, ht, hf_sub⟩
        have her2 : (f.1.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvf, hf3]
        rw [← her2]
        refine Finset.card_bij (fun e he => (e.1.erase v).min' (by
            rcases Finset.mem_filter.mp he with ⟨_, _, hve⟩
            have he2 := (Finset.mem_filter.mp e.2).2.1
            exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hve, he2]; omega)))
          ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨_, hef, hve⟩
          have he2 := (Finset.mem_filter.mp e.2).2.1
          have hne : (e.1.erase v).Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hve, he2]; omega)
          have hm := Finset.min'_mem (e.1.erase v) hne
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, hef (Finset.mem_erase.mp hm).2⟩
        · intro e₁ he₁ e₂ he₂ hMinEq
          rcases Finset.mem_filter.mp he₁ with ⟨_, _, hve₁⟩
          rcases Finset.mem_filter.mp he₂ with ⟨_, _, hve₂⟩
          have hc1 : (e₁.1.erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hve₁, (Finset.mem_filter.mp e₁.2).2.1]
          have hc2 : (e₂.1.erase v).card = 1 := by
            rw [Finset.card_erase_of_mem hve₂, (Finset.mem_filter.mp e₂.2).2.1]
          have hq1 := hCardOneEqMin (e₁.1.erase v) (Finset.card_pos.mp (by omega)) hc1
          have hq2 := hCardOneEqMin (e₂.1.erase v) (Finset.card_pos.mp (by omega)) hc2
          apply Subtype.ext
          rw [← Finset.insert_erase hve₁, ← Finset.insert_erase hve₂, hq1, hq2, hMinEq]
        · intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hwv, hwf⟩
          have he_sub : ({v, w} : Finset (Fin V.n)) ⊆ f.1 := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hvf
            · rw [Finset.mem_singleton.mp hx']; exact hwf
          have he_EV : ({v, w} : Finset (Fin V.n)) ∈ E_V :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hwv.symm,
              t, ht, Finset.Subset.trans he_sub hf_sub⟩
          refine ⟨⟨{v, w}, he_EV⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_sub, Finset.mem_insert_self v {w}⟩, ?_⟩
          dsimp only
          have her : ({v, w} : Finset (Fin V.n)).erase v = {w} := by
            ext x
            by_cases hxv : x = v
            · subst hxv; simp [hwv.symm]
            · simp [hxv]
          simp [her]
      · have hEmpty : (Finset.univ : Finset ↥E_V).filter (fun e => e.1 ⊆ f.1 ∧ v ∈ e.1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_filter.mp he with ⟨_, hef, hve⟩
          exact hvf (hef hve)
        rw [hEmpty, Finset.sum_empty]

  
  let Mat_rel : ↥F_int → ↥T_V → ZMod 2 := fun f T => if f.1 ⊆ T.1 then 1 else 0
  let d2_rel : (↥F_int → ZMod 2) →ₗ[ZMod 2] (↥T_V → ZMod 2) := {
    toFun := fun γ T => ∑ f : ↥F_int, Mat_rel f T * γ f
    map_add' := fun _ _ => by ext T; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun r γ => by
      ext T; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
  }
  let p3_int : (↥T_V → ZMod 2) →ₗ[ZMod 2] (↥F_int → ZMod 2) := {
    toFun := fun x f => ∑ T : ↥T_V, Mat_rel f T * x T
    map_add' := fun _ _ => by ext f; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      ext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
  }

  have hThetaV_finrank :
      Module.finrank (ZMod 2) (LinearMap.ker d0_V) =
        Module.finrank (ZMod 2) (LinearMap.ker p3_int) := by
    have hT_ne : ∀ T : ↥T_V, T.1.Nonempty := fun T =>
      Finset.card_pos.mp (by rw [hTV_card4 T.1 T.2]; omega)
    have hConstTet : ∀ φ ∈ LinearMap.ker d0_V, ∀ (T : ↥T_V), ∀ u ∈ T.1,
        φ u = φ (T.1.min' (hT_ne T)) := by
      intro φ hφ T u hu
      let m := T.1.min' (hT_ne T)
      have hm : m ∈ T.1 := Finset.min'_mem T.1 (hT_ne T)
      by_cases hum : u = m
      · rw [hum]
      · rcases List.mem_map.mp (List.mem_toFinset.mp T.2) with ⟨t, ht, hT_eq⟩
        have he_EV : ({u, m} : Finset (Fin V.n)) ∈ E_V := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hum, t, ht, ?_⟩
          rw [hT_eq]
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rw [Finset.mem_singleton.mp hx']; exact hm
        have h0 := congrFun (LinearMap.mem_ker.mp hφ) ⟨{u, m}, he_EV⟩
        change (∑ v : Fin V.n, if v ∈ ({u, m} : Finset (Fin V.n)) then φ v else 0) = 0 at h0
        have hFilt : (Finset.univ : Finset (Fin V.n)).filter
            (fun v => v ∈ ({u, m} : Finset (Fin V.n))) = {u, m} := by
          ext v; simp
        rw [← Finset.sum_filter, hFilt, Finset.sum_pair hum] at h0
        exact CharTwo.add_eq_zero.mp h0
    let thetaV : LinearMap.ker d0_V →ₗ[ZMod 2] LinearMap.ker p3_int := {
      toFun := fun φ => ⟨fun T => φ.1 (T.1.min' (hT_ne T)), LinearMap.mem_ker.mpr (funext fun f => by
        change ∑ T : ↥T_V, (if f.1 ⊆ T.1 then (1 : ZMod 2) else 0) * φ.1 (T.1.min' (hT_ne T)) = 0
        have hf_V : f.1 ∈ F_V := (Finset.mem_sdiff.mp f.2).1
        have hf3 : f.1.card = 3 := (Finset.mem_filter.mp hf_V).2.1
        obtain ⟨u₀, hu₀_f⟩ := Finset.card_pos.mp (by rw [hf3]; omega)
        have hEqSum : (∑ T : ↥T_V, (if f.1 ⊆ T.1 then (1 : ZMod 2) else 0) *
            φ.1 (T.1.min' (hT_ne T))) =
            ∑ _T ∈ (Finset.univ : Finset ↥T_V).filter (fun T => f.1 ⊆ T.1), φ.1 u₀ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hfT : f.1 ⊆ T.1
          · simp only [hfT, ↓reduceIte, one_mul]
            exact (hConstTet φ.1 φ.2 T u₀ (hfT hu₀_f)).symm
          · simp [hfT]
        rw [hEqSum]
        refine hSumCard2 _ (φ.1 u₀) ?_
        rw [← hIntFaceDeg2 f.1 f.2]
        refine Finset.card_bij (fun T _ => T.1)
          (fun T hT => Finset.mem_filter.mpr ⟨T.2, (Finset.mem_filter.mp hT).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun T hT => ⟨⟨T, (Finset.mem_filter.mp hT).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩, rfl⟩))⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
    }
    have hInj : Function.Injective thetaV := by
      intro φ₁ φ₂ hEq
      apply Subtype.ext; funext v
      obtain ⟨t, ht, hv_t⟩ := hVertInTet v
      let T : ↥T_V := ⟨tetFinset t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)⟩
      have hT := congrFun (Subtype.ext_iff.mp hEq) T
      exact (hConstTet φ₁.1 φ₁.2 T v hv_t).trans (hT.trans (hConstTet φ₂.1 φ₂.2 T v hv_t).symm)
    have hSurj : Function.Surjective thetaV := by
      intro x
      have hx_vert : ∀ (v : Fin V.n) (T₁ T₂ : ↥T_V), v ∈ T₁.1 → v ∈ T₂.1 → x.1 T₁ = x.1 T₂ := by
        intro v T₁ T₂ hv₁ hv₂
        rcases List.mem_map.mp (List.mem_toFinset.mp T₁.2) with ⟨t₁, ht₁, hT₁_eq⟩
        rcases List.mem_map.mp (List.mem_toFinset.mp T₂.2) with ⟨t₂, ht₂, hT₂_eq⟩
        have hτ₁ : T₁.1 \ {v} ∈ lkTrisOf v := by
          rw [← hT₁_eq]
          exact List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true (hT₁_eq ▸ hv₁)⟩, rfl⟩
        have hτ₂ : T₂.1 \ {v} ∈ lkTrisOf v := by
          rw [← hT₂_eq]
          exact List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true (hT₂_eq ▸ hv₂)⟩, rfl⟩
        have hStep : ∀ a b : Finset (Fin V.n), AdjLk v a b →
            ∀ (ha : insert v a ∈ T_V) (hb : insert v b ∈ T_V),
              x.1 ⟨insert v a, ha⟩ = x.1 ⟨insert v b, hb⟩ := by
          intro a b ⟨ha_lk, hb_lk, hab_card2⟩ ha hb
          have hab_ne : a ≠ b := by
            rintro rfl; rw [Finset.inter_self, (hLkTrisMem v a ha_lk).2.1] at hab_card2; omega
          have hv_not_a := (hLkTrisMem v a ha_lk).1
          have hv_not_b := (hLkTrisMem v b hb_lk).1
          have hTab_ne : insert v a ≠ insert v b := by
            intro hIns
            have : a = b := by
              rw [← Finset.erase_insert hv_not_a, ← Finset.erase_insert hv_not_b, hIns]
            exact hab_ne this
          let f := insert v (a ∩ b)
          have hv_not_ab : v ∉ a ∩ b := fun h => hv_not_a (Finset.mem_inter.mp h).1
          have hf3 : f.card = 3 := by
            dsimp only [f]; rw [Finset.card_insert_of_notMem hv_not_ab, hab_card2]
          have hf_sub_a : f ⊆ insert v a := Finset.insert_subset_insert v Finset.inter_subset_left
          have hf_sub_b : f ⊆ insert v b := Finset.insert_subset_insert v Finset.inter_subset_right
          rcases List.mem_map.mp (List.mem_toFinset.mp ha) with ⟨ta, hta, hta_eq⟩
          have hf_FV : f ∈ F_V :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3, ta, hta, hta_eq.symm ▸ hf_sub_a⟩
          have hPairSub : ({insert v a, insert v b} : Finset (Finset (Fin V.n))) ⊆
              T_V.filter (fun T => f ⊆ T) := by
            intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX'
            · exact Finset.mem_filter.mpr ⟨ha, hf_sub_a⟩
            · rw [Finset.mem_singleton.mp hX']; exact Finset.mem_filter.mpr ⟨hb, hf_sub_b⟩
          have hCardGe2 : 2 ≤ (T_V.filter (fun T => f ⊆ T)).card := by
            have hle := Finset.card_le_card hPairSub
            rwa [Finset.card_pair hTab_ne] at hle
          have hf_not_B : f ∉ F_bdry := by
            intro hfB
            have h1 := ((hMem_Fbdry f).mp hfB).2
            rw [← hTV_deg f] at h1
            omega
          have hf_int : f ∈ F_int := Finset.mem_sdiff.mpr ⟨hf_FV, hf_not_B⟩
          have hDeg2 := hIntFaceDeg2 f hf_int
          have hFiltEq : T_V.filter (fun T => f ⊆ T) = {insert v a, insert v b} :=
            (Finset.eq_of_subset_of_card_le hPairSub (by rw [hDeg2, Finset.card_pair hTab_ne])).symm
          have h0 := congrFun (LinearMap.mem_ker.mp x.2) ⟨f, hf_int⟩
          change ∑ T : ↥T_V, (if f ⊆ T.1 then (1 : ZMod 2) else 0) * x.1 T = 0 at h0
          have hSubFilt : (Finset.univ : Finset ↥T_V).filter (fun T => f ⊆ T.1) =
              {⟨insert v a, ha⟩, ⟨insert v b, hb⟩} := by
            ext T
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Subtype.ext_iff]
            have hm : T.1 ∈ T_V.filter (fun X => f ⊆ X) ↔ f ⊆ T.1 := by simp [T.2]
            rw [← hm, hFiltEq, Finset.mem_insert, Finset.mem_singleton]
          simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hSubFilt] at h0
          rw [Finset.sum_pair (fun h => hTab_ne (Subtype.ext_iff.mp h))] at h0
          exact CharTwo.add_eq_zero.mp h0
        have hWalk := hLkDualConn v (T₁.1 \ {v}) hτ₁ (T₂.1 \ {v}) hτ₂
        have hInd : ∀ a b, Relation.ReflTransGen (AdjLk v) a b →
            ∀ (ha : insert v a ∈ T_V) (hb : insert v b ∈ T_V),
              x.1 ⟨insert v a, ha⟩ = x.1 ⟨insert v b, hb⟩ := by
          intro a b hab
          induction hab with
          | refl => intro _ _; rfl
          | tail _ hst ih =>
            intro ha hc
            obtain ⟨_, _, tm, htm, _, _, hins_m⟩ := hLkTrisMem v _ hst.1
            refine (ih ha ?_).trans (hStep _ _ hst ?_ hc)
            all_goals
              rw [hins_m]
              exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨tm, htm, rfl⟩)
        have ha1 : insert v (T₁.1 \ {v}) ∈ T_V := (hInsSdiffSingleton T₁.1 v hv₁).symm ▸ T₁.2
        have ha2 : insert v (T₂.1 \ {v}) ∈ T_V := (hInsSdiffSingleton T₂.1 v hv₂).symm ▸ T₂.2
        have hRes := hInd (T₁.1 \ {v}) (T₂.1 \ {v}) hWalk ha1 ha2
        have hEq1 : (⟨insert v (T₁.1 \ {v}), ha1⟩ : ↥T_V) = T₁ :=
          Subtype.ext (hInsSdiffSingleton T₁.1 v hv₁)
        have hEq2 : (⟨insert v (T₂.1 \ {v}), ha2⟩ : ↥T_V) = T₂ :=
          Subtype.ext (hInsSdiffSingleton T₂.1 v hv₂)
        rwa [hEq1, hEq2] at hRes
      let φ₀ : Fin V.n → ZMod 2 := fun v =>
        let t := Classical.choose (hVertInTet v)
        have ht := (Classical.choose_spec (hVertInTet v)).1
        x.1 ⟨tetFinset t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)⟩
      have hφ₀_eval : ∀ (T : ↥T_V), ∀ v ∈ T.1, φ₀ v = x.1 T := by
        intro T v hv
        dsimp only [φ₀]
        have hspec := Classical.choose_spec (hVertInTet v)
        exact hx_vert v _ T hspec.2 hv
      have hφ₀_ker : φ₀ ∈ LinearMap.ker d0_V := by
        rw [LinearMap.mem_ker]; funext e
        rcases (Finset.mem_filter.mp e.2).2 with ⟨he2, t, ht, he_sub⟩
        let T : ↥T_V := ⟨tetFinset t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)⟩
        change ∑ v : Fin V.n, (if v ∈ e.1 then φ₀ v else 0) = 0
        have hEqSum : (∑ v : Fin V.n, if v ∈ e.1 then φ₀ v else 0) =
            ∑ _v ∈ (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ e.1), x.1 T := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hve : v ∈ e.1
          · simp only [hve, ↓reduceIte]; exact hφ₀_eval T v (he_sub hve)
          · simp [hve]
        rw [hEqSum]
        refine hSumCard2 _ (x.1 T) ?_
        have hFilt : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ e.1) = e.1 := by
          ext v; simp
        rw [hFilt, he2]
      refine ⟨⟨φ₀, hφ₀_ker⟩, Subtype.ext (funext fun T => ?_)⟩
      exact hφ₀_eval T (T.1.min' (hT_ne T)) (Finset.min'_mem T.1 (hT_ne T))
    exact (LinearEquiv.ofBijective thetaV ⟨hInj, hSurj⟩).finrank_eq

  
  let d0_B : (↥V_bdry → ZMod 2) →ₗ[ZMod 2] (↥E_bdry → ZMod 2) := {
    toFun := fun ψ e => ∑ v : ↥V_bdry, if v.1 ∈ e.1 then ψ v else 0
    map_add' := fun _ _ => by
      ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    map_smul' := fun r ψ => by
      ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  }
  let Mat_B : ↥E_bdry → ↥F_bdry → ZMod 2 := fun e f => if e.1 ⊆ f.1 then 1 else 0
  let d1_B : (↥E_bdry → ZMod 2) →ₗ[ZMod 2] (↥F_bdry → ZMod 2) := {
    toFun := fun α f => ∑ e : ↥E_bdry, Mat_B e f * α e
    map_add' := fun _ _ => by ext f; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun r α => by
      ext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
  }
  let p2_B : (↥F_bdry → ZMod 2) →ₗ[ZMod 2] (↥E_bdry → ZMod 2) := {
    toFun := fun z e => ∑ f : ↥F_bdry, Mat_B e f * z f
    map_add' := fun _ _ => by ext e; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun r z => by
      ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
  }

  have hRange_d0B_le : LinearMap.range d0_B ≤ LinearMap.ker d1_B := by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker]; funext f
    change ∑ e : ↥E_bdry, (if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) *
      (∑ v : ↥V_bdry, if v.1 ∈ e.1 then ψ v else 0) = 0
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hTerm : (∑ e : ↥E_bdry, (if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) *
        (if v.1 ∈ e.1 then ψ v else 0)) =
        ∑ _e ∈ (Finset.univ : Finset ↥E_bdry).filter (fun e => e.1 ⊆ f.1 ∧ v.1 ∈ e.1), ψ v := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : e.1 ⊆ f.1 <;> by_cases h2 : v.1 ∈ e.1 <;> simp [h1, h2]
    rw [hTerm]
    by_cases hvf : v.1 ∈ f.1
    · refine hSumCard2 _ (ψ v) ?_
      have hf_b := (hMem_Fbdry f.1).mp f.2
      have hf_mem : f.1 ∈ tris_bdry := (hMem_bdry f.1).mpr hf_b
      have her2 : (f.1.erase v.1).card = 2 := by rw [Finset.card_erase_of_mem hvf, hf_b.1]
      rw [← her2]
      refine Finset.card_bij (fun e he => (e.1.erase v.1).min' (by
          rcases Finset.mem_filter.mp he with ⟨_, _, hve⟩
          have he2 := (Finset.mem_filter.mp e.2).2.1
          exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hve, he2]; omega)))
        ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨_, hef, hve⟩
        have he2 := (Finset.mem_filter.mp e.2).2.1
        have hne : (e.1.erase v.1).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hve, he2]; omega)
        have hm := Finset.min'_mem (e.1.erase v.1) hne
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, hef (Finset.mem_erase.mp hm).2⟩
      · intro e₁ he₁ e₂ he₂ hMinEq
        rcases Finset.mem_filter.mp he₁ with ⟨_, _, hve₁⟩
        rcases Finset.mem_filter.mp he₂ with ⟨_, _, hve₂⟩
        have hc1 : (e₁.1.erase v.1).card = 1 := by
          rw [Finset.card_erase_of_mem hve₁, (Finset.mem_filter.mp e₁.2).2.1]
        have hc2 : (e₂.1.erase v.1).card = 1 := by
          rw [Finset.card_erase_of_mem hve₂, (Finset.mem_filter.mp e₂.2).2.1]
        have hq1 := hCardOneEqMin (e₁.1.erase v.1) (Finset.card_pos.mp (by omega)) hc1
        have hq2 := hCardOneEqMin (e₂.1.erase v.1) (Finset.card_pos.mp (by omega)) hc2
        apply Subtype.ext
        rw [← Finset.insert_erase hve₁, ← Finset.insert_erase hve₂, hq1, hq2, hMinEq]
      · intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwv, hwf⟩
        have he_sub : ({v.1, w} : Finset (Fin V.n)) ⊆ f.1 := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hvf
          · rw [Finset.mem_singleton.mp hx']; exact hwf
        have he_EB : ({v.1, w} : Finset (Fin V.n)) ∈ E_bdry :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hwv.symm, f.1, hf_mem, he_sub⟩
        refine ⟨⟨{v.1, w}, he_EB⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_sub, Finset.mem_insert_self v.1 {w}⟩, ?_⟩
        dsimp only
        have her : ({v.1, w} : Finset (Fin V.n)).erase v.1 = {w} := by
          ext x
          by_cases hxv : x = v.1
          · subst hxv; simp [hwv.symm]
          · simp [hxv]
        simp [her]
    · have hEmpty : (Finset.univ : Finset ↥E_bdry).filter (fun e => e.1 ⊆ f.1 ∧ v.1 ∈ e.1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_filter.mp he with ⟨_, hef, hve⟩
        exact hvf (hef hve)
      rw [hEmpty, Finset.sum_empty]

  have hThetaB_finrank :
      Module.finrank (ZMod 2) (LinearMap.ker d0_B) =
        Module.finrank (ZMod 2) (LinearMap.ker p2_B) := by
    have hf_ne : ∀ f : ↥F_bdry, f.1.Nonempty := fun f =>
      Finset.card_pos.mp (by rw [((hMem_Fbdry f.1).mp f.2).1]; omega)
    have hMemVB : ∀ (f : ↥F_bdry), ∀ u ∈ f.1, u ∈ V_bdry := fun f u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, f.1, (hMem_bdry f.1).mpr ((hMem_Fbdry f.1).mp f.2), hu⟩
    have hConstFace : ∀ ψ ∈ LinearMap.ker d0_B, ∀ (f : ↥F_bdry) (u : Fin V.n) (hu : u ∈ f.1),
        ψ ⟨u, hMemVB f u hu⟩ = ψ ⟨f.1.min' (hf_ne f), hMemVB f _ (Finset.min'_mem f.1 (hf_ne f))⟩ := by
      intro ψ hψ f u hu
      let m := f.1.min' (hf_ne f)
      have hm : m ∈ f.1 := Finset.min'_mem f.1 (hf_ne f)
      by_cases hum : u = m
      · congr 1; exact Subtype.ext hum
      · have hf_mem : f.1 ∈ tris_bdry := (hMem_bdry f.1).mpr ((hMem_Fbdry f.1).mp f.2)
        have he_EB : ({u, m} : Finset (Fin V.n)) ∈ E_bdry := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hum, f.1, hf_mem, ?_⟩
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rw [Finset.mem_singleton.mp hx']; exact hm
        have h0 := congrFun (LinearMap.mem_ker.mp hψ) ⟨{u, m}, he_EB⟩
        change (∑ v : ↥V_bdry, if v.1 ∈ ({u, m} : Finset (Fin V.n)) then ψ v else 0) = 0 at h0
        have hFilt : (Finset.univ : Finset ↥V_bdry).filter
            (fun v => v.1 ∈ ({u, m} : Finset (Fin V.n))) =
            {⟨u, hMemVB f u hu⟩, ⟨m, hMemVB f m hm⟩} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]
        rw [← Finset.sum_filter, hFilt,
            Finset.sum_pair (fun h => hum (Subtype.ext_iff.mp h))] at h0
        exact CharTwo.add_eq_zero.mp h0
    let thetaB : LinearMap.ker d0_B →ₗ[ZMod 2] LinearMap.ker p2_B := {
      toFun := fun ψ => ⟨fun f =>
        ψ.1 ⟨f.1.min' (hf_ne f), hMemVB f _ (Finset.min'_mem f.1 (hf_ne f))⟩,
        LinearMap.mem_ker.mpr (funext fun e => by
          change ∑ f : ↥F_bdry, (if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) *
            ψ.1 ⟨f.1.min' (hf_ne f), hMemVB f _ (Finset.min'_mem f.1 (hf_ne f))⟩ = 0
          rcases (Finset.mem_filter.mp e.2).2 with ⟨he2, f₀, hf₀_mem, he_sub₀⟩
          obtain ⟨u₀, hu₀_e⟩ := Finset.card_pos.mp (by rw [he2]; omega)
          have hu₀_VB : u₀ ∈ V_bdry :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f₀, hf₀_mem, he_sub₀ hu₀_e⟩
          have hEqSum : (∑ f : ↥F_bdry, (if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) *
              ψ.1 ⟨f.1.min' (hf_ne f), hMemVB f _ (Finset.min'_mem f.1 (hf_ne f))⟩) =
              ∑ _f ∈ (Finset.univ : Finset ↥F_bdry).filter (fun f => e.1 ⊆ f.1),
                ψ.1 ⟨u₀, hu₀_VB⟩ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ => ?_
            by_cases hef : e.1 ⊆ f.1
            · simp only [hef, ↓reduceIte, one_mul]
              exact (hConstFace ψ.1 ψ.2 f u₀ (hef hu₀_e)).symm
            · simp [hef]
          rw [hEqSum]
          refine hSumCard2 _ (ψ.1 ⟨u₀, hu₀_VB⟩) ?_
          have hdeg2 := hBdryEdgeDeg2 e.1 e.2
          rw [hNodupFilterCard tris_bdry hNodup_bdry (fun f => e.1 ⊆ f), hToFinset_bdry] at hdeg2
          rw [← hdeg2]
          refine Finset.card_bij (fun f _ => f.1)
            (fun f hf => Finset.mem_filter.mpr ⟨f.2, (Finset.mem_filter.mp hf).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun f hf => ⟨⟨f, (Finset.mem_filter.mp hf).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩, rfl⟩))⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
    }
    have hInj : Function.Injective thetaB := by
      intro ψ₁ ψ₂ hEq
      apply Subtype.ext; funext v
      rcases (Finset.mem_filter.mp v.2).2 with ⟨f, hf_mem, hvf⟩
      let fB : ↥F_bdry := ⟨f, (hMem_Fbdry f).mpr ((hMem_bdry f).mp hf_mem)⟩
      have hfEq := congrFun (Subtype.ext_iff.mp hEq) fB
      exact (hConstFace ψ₁.1 ψ₁.2 fB v.1 hvf).trans
        (hfEq.trans (hConstFace ψ₂.1 ψ₂.2 fB v.1 hvf).symm)
    have hSurj : Function.Surjective thetaB := by
      intro z
      have hz_vert : ∀ (v : ↥V_bdry) (f₁ f₂ : ↥F_bdry),
          v.1 ∈ f₁.1 → v.1 ∈ f₂.1 → z.1 f₁ = z.1 f₂ := by
        intro v f₁ f₂ hv₁ hv₂
        have hSurfLk := (hClosedSurf.2.2.2.2 v.1 v.2).1
        let bdryLkEdges := (tris_bdry.filter (fun f => decide (v.1 ∈ f))).map (fun f => f \ {v.1})
        let bdryLkVerts := Finset.univ.filter (fun u => ∃ s ∈ bdryLkEdges, u ∈ s)
        have hEdgeMem : ∀ f : ↥F_bdry, v.1 ∈ f.1 →
            f.1 \ {v.1} ∈ bdryLkEdges ∧ (f.1 \ {v.1}).card = 2 := by
          intro f hvf
          have hfb := (hMem_Fbdry f.1).mp f.2
          have hf_mem : f.1 ∈ tris_bdry := (hMem_bdry f.1).mpr hfb
          have hc2 : (f.1 \ {v.1}).card = 2 := by
            have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hvf)
            rw [Finset.card_singleton, hfb.1] at hadd
            omega
          exact ⟨List.mem_map.mpr ⟨f.1, List.mem_filter.mpr ⟨hf_mem, decide_eq_true hvf⟩, rfl⟩, hc2⟩
        have hEdgeStep : ∀ (s_a s_b : Finset (Fin V.n)) (w : Fin V.n),
            s_a ∈ bdryLkEdges → s_b ∈ bdryLkEdges → w ∈ s_a → w ∈ s_b →
            ∀ (ha : insert v.1 s_a ∈ F_bdry) (hb : insert v.1 s_b ∈ F_bdry),
              z.1 ⟨insert v.1 s_a, ha⟩ = z.1 ⟨insert v.1 s_b, hb⟩ := by
          intro s_a s_b w hsa hsb hwa hwb ha hb
          by_cases hEq : s_a = s_b
          · subst hEq; rfl
          · rcases List.mem_map.mp hsa with ⟨fa, hfa_filt, hsa_eq⟩
            have hv_not_sa : v.1 ∉ s_a := by
              rw [← hsa_eq]; exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self v.1)
            rcases List.mem_map.mp hsb with ⟨fb, _, hsb_eq⟩
            have hv_not_sb : v.1 ∉ s_b := by
              rw [← hsb_eq]; exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self v.1)
            have hInsNe : insert v.1 s_a ≠ insert v.1 s_b := by
              intro hIns
              have : s_a = s_b := by
                rw [← Finset.erase_insert hv_not_sa, ← Finset.erase_insert hv_not_sb, hIns]
              exact hEq this
            have hvw_ne : v.1 ≠ w := fun h => hv_not_sa (h ▸ hwa)
            let e : Finset (Fin V.n) := {v.1, w}
            have he_sub_a : e ⊆ insert v.1 s_a := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_insert_self v.1 s_a
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_insert_of_mem hwa
            have he_sub_b : e ⊆ insert v.1 s_b := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_insert_self v.1 s_b
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_insert_of_mem hwb
            have he_EB : e ∈ E_bdry :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hvw_ne,
                insert v.1 s_a, (hMem_bdry _).mpr ((hMem_Fbdry _).mp ha), he_sub_a⟩
            have hPairSub : ({insert v.1 s_a, insert v.1 s_b} : Finset (Finset (Fin V.n))) ⊆
                F_bdry.filter (fun f => e ⊆ f) := by
              intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX'
              · exact Finset.mem_filter.mpr ⟨ha, he_sub_a⟩
              · rw [Finset.mem_singleton.mp hX']; exact Finset.mem_filter.mpr ⟨hb, he_sub_b⟩
            have hdeg2 := hBdryEdgeDeg2 e he_EB
            rw [hNodupFilterCard tris_bdry hNodup_bdry (fun f => e ⊆ f), hToFinset_bdry] at hdeg2
            have hFiltEq : F_bdry.filter (fun f => e ⊆ f) = {insert v.1 s_a, insert v.1 s_b} :=
              (Finset.eq_of_subset_of_card_le hPairSub (by rw [hdeg2, Finset.card_pair hInsNe])).symm
            have h0 := congrFun (LinearMap.mem_ker.mp z.2) ⟨e, he_EB⟩
            change ∑ f : ↥F_bdry, (if e ⊆ f.1 then (1 : ZMod 2) else 0) * z.1 f = 0 at h0
            have hSubFilt : (Finset.univ : Finset ↥F_bdry).filter (fun f => e ⊆ f.1) =
                {⟨insert v.1 s_a, ha⟩, ⟨insert v.1 s_b, hb⟩} := by
              ext f
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Subtype.ext_iff]
              have hm : f.1 ∈ F_bdry.filter (fun X => e ⊆ X) ↔ e ⊆ f.1 := by simp [f.2]
              rw [← hm, hFiltEq, Finset.mem_insert, Finset.mem_singleton]
            simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hSubFilt] at h0
            rw [Finset.sum_pair (fun h => hInsNe (Subtype.ext_iff.mp h))] at h0
            exact CharTwo.add_eq_zero.mp h0
        have hEdgeInFB : ∀ s ∈ bdryLkEdges, insert v.1 s ∈ F_bdry := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hv_dec⟩
          rw [hInsSdiffSingleton f v.1 (of_decide_eq_true hv_dec)]
          exact (hMem_Fbdry f).mpr ((hMem_bdry f).mp hf_mem)
        obtain ⟨hs₁_mem, hs₁_c2⟩ := hEdgeMem f₁ hv₁
        obtain ⟨hs₂_mem, hs₂_c2⟩ := hEdgeMem f₂ hv₂
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [hs₁_c2]; omega)
        obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [hs₂_c2]; omega)
        have hu₁_v : u₁ ∈ bdryLkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, f₁.1 \ {v.1}, hs₁_mem, hu₁⟩
        have hu₂_v : u₂ ∈ bdryLkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, f₂.1 \ {v.1}, hs₂_mem, hu₂⟩
        have hWalk := hSurfLk.2 u₁ hu₁_v u₂ hu₂_v
        have hInd : ∀ a b,
            Relation.ReflTransGen (fun x y => ∃ s ∈ bdryLkEdges, x ∈ s ∧ y ∈ s) a b →
            ∀ (s_a : Finset (Fin V.n)) (hsa : s_a ∈ bdryLkEdges), a ∈ s_a →
            ∀ (s_b : Finset (Fin V.n)) (hsb : s_b ∈ bdryLkEdges), b ∈ s_b →
            z.1 ⟨insert v.1 s_a, hEdgeInFB s_a hsa⟩ = z.1 ⟨insert v.1 s_b, hEdgeInFB s_b hsb⟩ := by
          intro a b hab
          induction hab with
          | refl =>
            intro s_a hsa ha s_b hsb hb
            exact hEdgeStep s_a s_b a hsa hsb ha hb (hEdgeInFB s_a hsa) (hEdgeInFB s_b hsb)
          | tail _ hst ih =>
            rcases hst with ⟨s_m, hsm, hbm, hcm⟩
            intro s_a hsa ha s_c hsc hc
            exact (ih s_a hsa ha s_m hsm hbm).trans
              (hEdgeStep s_m s_c _ hsm hsc hcm hc (hEdgeInFB s_m hsm) (hEdgeInFB s_c hsc))
        have hRes := hInd u₁ u₂ hWalk (f₁.1 \ {v.1}) hs₁_mem hu₁ (f₂.1 \ {v.1}) hs₂_mem hu₂
        have hEq1 : (⟨insert v.1 (f₁.1 \ {v.1}), hEdgeInFB _ hs₁_mem⟩ : ↥F_bdry) = f₁ :=
          Subtype.ext (hInsSdiffSingleton f₁.1 v.1 hv₁)
        have hEq2 : (⟨insert v.1 (f₂.1 \ {v.1}), hEdgeInFB _ hs₂_mem⟩ : ↥F_bdry) = f₂ :=
          Subtype.ext (hInsSdiffSingleton f₂.1 v.1 hv₂)
        rwa [hEq1, hEq2] at hRes
      let ψ₀ : ↥V_bdry → ZMod 2 := fun v =>
        let hEx := (Finset.mem_filter.mp v.2).2
        let f := Classical.choose hEx
        have hf := (Classical.choose_spec hEx).1
        z.1 ⟨f, (hMem_Fbdry f).mpr ((hMem_bdry f).mp hf)⟩
      have hψ₀_eval : ∀ (f : ↥F_bdry) (v : ↥V_bdry), v.1 ∈ f.1 → ψ₀ v = z.1 f := by
        intro f v hvf
        dsimp only [ψ₀]
        have hspec := Classical.choose_spec (Finset.mem_filter.mp v.2).2
        exact hz_vert v _ f hspec.2 hvf
      have hψ₀_ker : ψ₀ ∈ LinearMap.ker d0_B := by
        rw [LinearMap.mem_ker]; funext e
        rcases (Finset.mem_filter.mp e.2).2 with ⟨he2, f, hf_mem, he_sub⟩
        let fB : ↥F_bdry := ⟨f, (hMem_Fbdry f).mpr ((hMem_bdry f).mp hf_mem)⟩
        change ∑ v : ↥V_bdry, (if v.1 ∈ e.1 then ψ₀ v else 0) = 0
        have hEqSum : (∑ v : ↥V_bdry, if v.1 ∈ e.1 then ψ₀ v else 0) =
            ∑ _v ∈ (Finset.univ : Finset ↥V_bdry).filter (fun v => v.1 ∈ e.1), z.1 fB := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hve : v.1 ∈ e.1
          · simp only [hve, ↓reduceIte]; exact hψ₀_eval fB v (he_sub hve)
          · simp [hve]
        rw [hEqSum]
        refine hSumCard2 _ (z.1 fB) ?_
        rw [← he2]
        refine Finset.card_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
        have hx_VB : x ∈ V_bdry := Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf_mem, he_sub hx⟩
        exact ⟨⟨x, hx_VB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      refine ⟨⟨ψ₀, hψ₀_ker⟩, Subtype.ext (funext fun f => ?_)⟩
      exact hψ₀_eval f ⟨f.1.min' (hf_ne f), hMemVB f _ (Finset.min'_mem f.1 (hf_ne f))⟩
        (Finset.min'_mem f.1 (hf_ne f))
    exact (LinearEquiv.ofBijective thetaB ⟨hInj, hSurj⟩).finrank_eq

  
  let res2_A : LinearMap.range d1_V →ₗ[ZMod 2] (↥F_bdry → ZMod 2) := {
    toFun := fun β f => β.1 ⟨f.1, hFB_sub_FV f.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

  have hRange_res2A : LinearMap.range res2_A = LinearMap.range d1_B := by
    apply le_antisymm
    · rintro _ ⟨⟨_, ⟨α, rfl⟩⟩, rfl⟩
      refine ⟨fun e => α ⟨e.1, hEB_sub_EV e.2⟩, ?_⟩
      funext f
      change (∑ e : ↥E_bdry, (if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) * α ⟨e.1, hEB_sub_EV e.2⟩) =
        ∑ e : ↥E_V, if e.1 ⊆ f.1 then α e else 0
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => ⟨e.1, hEB_sub_EV e.2⟩) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ hEq
        cases e₁; cases e₂; cases hEq; rfl
      · intro e he
        have hef : e.1 ⊆ f.1 := (Finset.mem_filter.mp he).2
        have he2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
        have hf_mem : f.1 ∈ tris_bdry := (hMem_bdry f.1).mpr ((hMem_Fbdry f.1).mp f.2)
        have he_EB : e.1 ∈ E_bdry :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f.1, hf_mem, hef⟩
        exact ⟨⟨e.1, he_EB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩, Subtype.ext rfl⟩
      · intro _ _; rfl
    · rintro _ ⟨α_B, rfl⟩
      let α_V : ↥E_V → ZMod 2 := fun e => if h : e.1 ∈ E_bdry then α_B ⟨e.1, h⟩ else 0
      refine ⟨⟨d1_V α_V, ⟨α_V, rfl⟩⟩, ?_⟩
      funext f
      change (∑ e : ↥E_V, if e.1 ⊆ f.1 then α_V e else 0) =
        ∑ e : ↥E_bdry, (if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) * α_B e
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun e _ => ⟨e.1, hEB_sub_EV e.2⟩) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ hEq
        cases e₁; cases e₂; cases hEq; rfl
      · intro e he
        have hef : e.1 ⊆ f.1 := (Finset.mem_filter.mp he).2
        have he2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
        have hf_mem : f.1 ∈ tris_bdry := (hMem_bdry f.1).mpr ((hMem_Fbdry f.1).mp f.2)
        have he_EB : e.1 ∈ E_bdry :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f.1, hf_mem, hef⟩
        exact ⟨⟨e.1, he_EB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩, Subtype.ext rfl⟩
      · intro e _
        dsimp only [α_V]
        simp [e.2]

  have hKer_res2A_le :
      Module.finrank (ZMod 2) (LinearMap.ker res2_A) ≤
        Module.finrank (ZMod 2) (LinearMap.ker d2_rel) := by
    have hD2_d1_zero : ∀ (α : ↥E_V → ZMod 2) (T : ↥T_V),
        ∑ f : ↥F_V, (if f.1 ⊆ T.1 then d1_V α f else 0) = 0 := by
      intro α T
      change ∑ f : ↥F_V, (if f.1 ⊆ T.1 then ∑ e : ↥E_V, (if e.1 ⊆ f.1 then α e else 0) else 0) = 0
      have hSwap : (∑ f : ↥F_V, if f.1 ⊆ T.1 then ∑ e : ↥E_V, (if e.1 ⊆ f.1 then α e else 0) else 0) =
          ∑ e : ↥E_V, ∑ f : ↥F_V, (if f.1 ⊆ T.1 ∧ e.1 ⊆ f.1 then α e else 0) := by
        rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hfT : f.1 ⊆ T.1 <;> simp [hfT]
      rw [hSwap]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [← Finset.sum_filter]
      by_cases heT : e.1 ⊆ T.1
      · refine hSumCard2 _ (α e) ?_
        rcases List.mem_map.mp (List.mem_toFinset.mp T.2) with ⟨t, ht, hT_eq⟩
        have he2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
        have hsdiff2 : (T.1 \ e.1).card = 2 := by
          have hadd := Finset.card_sdiff_add_card_eq_card heT
          rw [he2, hTV_card4 T.1 T.2] at hadd
          omega
        rw [← hsdiff2]
        refine Finset.card_bij (fun f hf => (f.1 \ e.1).min' (by
            rcases Finset.mem_filter.mp hf with ⟨_, _, hef⟩
            have hf3 := (Finset.mem_filter.mp f.2).2.1
            have hadd := Finset.card_sdiff_add_card_eq_card hef
            exact Finset.card_pos.mp (by omega)))
          ?_ ?_ ?_
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨_, hfT, hef⟩
          have hf3 := (Finset.mem_filter.mp f.2).2.1
          have hadd := Finset.card_sdiff_add_card_eq_card hef
          have hne : (f.1 \ e.1).Nonempty := Finset.card_pos.mp (by omega)
          have hm := Finset.min'_mem (f.1 \ e.1) hne
          exact Finset.mem_sdiff.mpr ⟨hfT (Finset.mem_sdiff.mp hm).1, (Finset.mem_sdiff.mp hm).2⟩
        · intro f₁ hf₁ f₂ hf₂ hMinEq
          rcases Finset.mem_filter.mp hf₁ with ⟨_, _, hef₁⟩
          rcases Finset.mem_filter.mp hf₂ with ⟨_, _, hef₂⟩
          have hc1 : (f₁.1 \ e.1).card = 1 := by
            have hadd := Finset.card_sdiff_add_card_eq_card hef₁
            have hf3 := (Finset.mem_filter.mp f₁.2).2.1
            omega
          have hc2 : (f₂.1 \ e.1).card = 1 := by
            have hadd := Finset.card_sdiff_add_card_eq_card hef₂
            have hf3 := (Finset.mem_filter.mp f₂.2).2.1
            omega
          have hq1 := hCardOneEqMin (f₁.1 \ e.1) (Finset.card_pos.mp (by omega)) hc1
          have hq2 := hCardOneEqMin (f₂.1 \ e.1) (Finset.card_pos.mp (by omega)) hc2
          apply Subtype.ext
          have hu1 : f₁.1 = {((f₁.1 \ e.1).min' (Finset.card_pos.mp (by omega)))} ∪ e.1 := by
            rw [← hq1, Finset.sdiff_union_of_subset hef₁]
          have hu2 : f₂.1 = {((f₂.1 \ e.1).min' (Finset.card_pos.mp (by omega)))} ∪ e.1 := by
            rw [← hq2, Finset.sdiff_union_of_subset hef₂]
          rw [hu1, hu2, hMinEq]
        · intro w hw
          rcases Finset.mem_sdiff.mp hw with ⟨hwT, hwe⟩
          have hf_sub : insert w e.1 ⊆ T.1 := Finset.insert_subset_iff.mpr ⟨hwT, heT⟩
          have hf3 : (insert w e.1).card = 3 := by rw [Finset.card_insert_of_notMem hwe, he2]
          have hf_FV : insert w e.1 ∈ F_V :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3, t, ht, hT_eq.symm ▸ hf_sub⟩
          refine ⟨⟨insert w e.1, hf_FV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hf_sub, Finset.subset_insert w e.1⟩, ?_⟩
          dsimp only
          have hsdiff_eq : (insert w e.1) \ e.1 = {w} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hx, hne⟩ => hx.resolve_right hne,
              fun h => by subst h; exact ⟨Or.inl rfl, hwe⟩⟩
          simp [hsdiff_eq]
      · have hEmpty : (Finset.univ : Finset ↥F_V).filter (fun f => f.1 ⊆ T.1 ∧ e.1 ⊆ f.1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨_, hfT, hef⟩
          exact heT (Finset.Subset.trans hef hfT)
        rw [hEmpty, Finset.sum_empty]
    let injMap : LinearMap.ker res2_A →ₗ[ZMod 2] LinearMap.ker d2_rel := {
      toFun := fun x => ⟨fun f => x.1.1 ⟨f.1, (Finset.mem_sdiff.mp f.2).1⟩,
        LinearMap.mem_ker.mpr (funext fun T => by
          rcases x.1.2 with ⟨α, hα⟩
          have hTot := hD2_d1_zero α T
          rw [hα] at hTot
          have hZeroB : ∀ f : ↥F_V, f.1 ∈ F_bdry → x.1.1 f = 0 := by
            intro f hfB
            exact congrFun (LinearMap.mem_ker.mp x.2) ⟨f.1, hfB⟩
          change ∑ f : ↥F_int, (if f.1 ⊆ T.1 then (1 : ZMod 2) else 0) *
            x.1.1 ⟨f.1, (Finset.mem_sdiff.mp f.2).1⟩ = 0
          simp only [ite_mul, one_mul, zero_mul]
          have hSplitSum : (∑ f : ↥F_V, if f.1 ⊆ T.1 then x.1.1 f else 0) =
              ∑ f ∈ (Finset.univ : Finset ↥F_V).filter (fun f => f.1 ∉ F_bdry),
                (if f.1 ⊆ T.1 then x.1.1 f else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ => ?_
            by_cases hfB : f.1 ∈ F_bdry
            · simp [hfB, hZeroB f hfB]
            · simp [hfB]
          have hEqInt : (∑ f : ↥F_int, if f.1 ⊆ T.1 then x.1.1 ⟨f.1, (Finset.mem_sdiff.mp f.2).1⟩ else 0) =
              ∑ f ∈ (Finset.univ : Finset ↥F_V).filter (fun f => f.1 ∉ F_bdry),
                (if f.1 ⊆ T.1 then x.1.1 f else 0) := by
            refine Finset.sum_bij (fun f _ => ⟨f.1, (Finset.mem_sdiff.mp f.2).1⟩) ?_ ?_ ?_ ?_
            · intro f _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp f.2).2⟩
            · intro f₁ _ f₂ _ hEq
              cases f₁; cases f₂; cases hEq; rfl
            · intro f hf
              have hnotB : f.1 ∉ F_bdry := (Finset.mem_filter.mp hf).2
              exact ⟨⟨f.1, Finset.mem_sdiff.mpr ⟨f.2, hnotB⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
            · intro _ _; rfl
          rw [hEqInt, ← hSplitSum, hTot])⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
    }
    refine LinearMap.finrank_le_finrank_of_injective (f := injMap) ?_
    intro x₁ x₂ hEq
    apply Subtype.ext; apply Subtype.ext; funext f
    by_cases hfB : f.1 ∈ F_bdry
    · have h1 := congrFun (LinearMap.mem_ker.mp x₁.2) ⟨f.1, hfB⟩
      have h2 := congrFun (LinearMap.mem_ker.mp x₂.2) ⟨f.1, hfB⟩
      exact h1.trans h2.symm
    · have hfI : f.1 ∈ F_int := Finset.mem_sdiff.mpr ⟨f.2, hfB⟩
      exact congrFun (Subtype.ext_iff.mp hEq) ⟨f.1, hfI⟩

  
  have hRange_eq_ker_B : LinearMap.range d0_B = LinearMap.ker d1_B := by
    refine Submodule.eq_of_le_of_finrank_eq hRange_d0B_le ?_
    have hRk_d0V := LinearMap.finrank_range_add_finrank_ker d0_V
    rw [Module.finrank_pi, Fintype.card_fin] at hRk_d0V
    have hRk_d1V := LinearMap.finrank_range_add_finrank_ker d1_V
    rw [Module.finrank_pi, Fintype.card_coe, hKer_d1V_eq] at hRk_d1V
    have hRk_d2rel := LinearMap.finrank_range_add_finrank_ker d2_rel
    rw [Module.finrank_pi, Fintype.card_coe] at hRk_d2rel
    have hRk_p3int := hTransposeRank Mat_rel d2_rel p3_int (fun _ _ => rfl) (fun _ _ => rfl)
    rw [Fintype.card_coe, ← hThetaV_finrank] at hRk_p3int
    have hRk_d0B := LinearMap.finrank_range_add_finrank_ker d0_B
    rw [Module.finrank_pi, Fintype.card_coe] at hRk_d0B
    have hRk_d1B := LinearMap.finrank_range_add_finrank_ker d1_B
    rw [Module.finrank_pi, Fintype.card_coe] at hRk_d1B
    have hRk_p2B := hTransposeRank Mat_B d1_B p2_B (fun _ _ => rfl) (fun _ _ => rfl)
    rw [Fintype.card_coe, ← hThetaB_finrank] at hRk_p2B
    have hRk_res2A := LinearMap.finrank_range_add_finrank_ker res2_A
    rw [hRange_res2A] at hRk_res2A
    have hMono_B : Module.finrank (ZMod 2) (LinearMap.range d0_B) ≤
        Module.finrank (ZMod 2) (LinearMap.ker d1_B) :=
      Submodule.finrank_mono hRange_d0B_le
    omega

  
  refine ⟨tris_bdry, hMem_bdry, hClosedSurf, ?_⟩
  intro ε hDiag hSymm hTri
  have he_ne : ∀ e : ↥E_bdry, e.1.Nonempty := fun e =>
    Finset.card_pos.mp (by rw [(Finset.mem_filter.mp e.2).2.1]; omega)
  have he_er_ne : ∀ e : ↥E_bdry, (e.1.erase (e.1.min' (he_ne e))).Nonempty := fun e =>
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), (Finset.mem_filter.mp e.2).2.1]; omega)
  let α_B : ↥E_bdry → ZMod 2 := fun e =>
    let u := e.1.min' (he_ne e)
    let v := (e.1.erase u).min' (he_er_ne e)
    ε u v
  have hα_B_pair : ∀ (u v : Fin V.n) (huv : u ≠ v) (he : ({u, v} : Finset (Fin V.n)) ∈ E_bdry),
      α_B ⟨{u, v}, he⟩ = ε u v := by
    intro u v huv he
    let e : ↥E_bdry := ⟨{u, v}, he⟩
    change ε (e.1.min' (he_ne e)) ((e.1.erase (e.1.min' (he_ne e))).min' (he_er_ne e)) = ε u v
    let m₁ := e.1.min' (he_ne e)
    let m₂ := (e.1.erase m₁).min' (he_er_ne e)
    have hm₁ : m₁ ∈ ({u, v} : Finset (Fin V.n)) := Finset.min'_mem e.1 (he_ne e)
    have hm₂_er : m₂ ∈ ({u, v} : Finset (Fin V.n)).erase m₁ :=
      Finset.min'_mem (e.1.erase m₁) (he_er_ne e)
    rcases Finset.mem_erase.mp hm₂_er with ⟨hm₂_ne, hm₂⟩
    change ε m₁ m₂ = ε u v
    rcases Finset.mem_insert.mp hm₁ with hm₁_u | hm₁'
    · rcases Finset.mem_insert.mp hm₂ with hm₂_u | hm₂'
      · exact absurd (hm₂_u.trans hm₁_u.symm) hm₂_ne
      · rw [hm₁_u, Finset.mem_singleton.mp hm₂']
    · have hm₁_eq : m₁ = v := Finset.mem_singleton.mp hm₁'
      rcases Finset.mem_insert.mp hm₂ with hm₂_u | hm₂'
      · rw [hm₁_eq, hm₂_u, hSymm v u]
      · exact absurd ((Finset.mem_singleton.mp hm₂').trans hm₁_eq.symm) hm₂_ne
  have hα_B_ker : α_B ∈ LinearMap.ker d1_B := by
    rw [LinearMap.mem_ker]; funext f
    have hf_mem : f.1 ∈ tris_bdry := (hMem_bdry f.1).mpr ((hMem_Fbdry f.1).mp f.2)
    have hf3 : f.1.card = 3 := ((hMem_Fbdry f.1).mp f.2).1
    obtain ⟨a, b, c, hab, hac, hbc, hf_eq⟩ := Finset.card_eq_three.mp hf3
    have ha_f : a ∈ f.1 := hf_eq ▸ Finset.mem_insert_self a {b, c}
    have hb_f : b ∈ f.1 := hf_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})
    have hc_f : c ∈ f.1 := hf_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have he_ab : ({a, b} : Finset (Fin V.n)) ∈ E_bdry :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f.1, hf_mem, by
        intro x hx; rcases Finset.mem_insert.mp hx with hxa | hx'
        · rw [hxa]; exact ha_f
        · rw [Finset.mem_singleton.mp hx']; exact hb_f⟩
    have he_bc : ({b, c} : Finset (Fin V.n)) ∈ E_bdry :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hbc, f.1, hf_mem, by
        intro x hx; rcases Finset.mem_insert.mp hx with hxb | hx'
        · rw [hxb]; exact hb_f
        · rw [Finset.mem_singleton.mp hx']; exact hc_f⟩
    have he_ac : ({a, c} : Finset (Fin V.n)) ∈ E_bdry :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hac, f.1, hf_mem, by
        intro x hx; rcases Finset.mem_insert.mp hx with hxa | hx'
        · rw [hxa]; exact ha_f
        · rw [Finset.mem_singleton.mp hx']; exact hc_f⟩
    change ∑ e : ↥E_bdry, (if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) * α_B e = 0
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hEdgesEq : (Finset.univ : Finset ↥E_bdry).filter (fun e => e.1 ⊆ f.1) =
        {⟨{a, b}, he_ab⟩, ⟨{b, c}, he_bc⟩, ⟨{a, c}, he_ac⟩} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      constructor
      · intro he_sub
        have he2 := (Finset.mem_filter.mp e.2).2.1
        obtain ⟨x, y, hxy, he_eq⟩ := Finset.card_eq_two.mp he2
        have hx : x ∈ f.1 := he_sub (he_eq ▸ Finset.mem_insert_self x {y})
        have hy : y ∈ f.1 := he_sub (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        rw [hf_eq] at hx hy
        rcases Finset.mem_insert.mp hx with hxa | hx1 <;>
          rcases Finset.mem_insert.mp hy with hya | hy1
        · exact absurd (hxa.trans hya.symm) hxy
        · rcases Finset.mem_insert.mp hy1 with hyb | hy2
          · rw [hxa, hyb] at he_eq; exact Or.inl he_eq
          · rw [hxa, Finset.mem_singleton.mp hy2] at he_eq; exact Or.inr (Or.inr he_eq)
        · rcases Finset.mem_insert.mp hx1 with hxb | hx2
          · rw [hxb, hya] at he_eq; exact Or.inl (he_eq.trans (Finset.pair_comm b a))
          · rw [Finset.mem_singleton.mp hx2, hya] at he_eq
            exact Or.inr (Or.inr (he_eq.trans (Finset.pair_comm c a)))
        · rcases Finset.mem_insert.mp hx1 with hxb | hx2 <;>
            rcases Finset.mem_insert.mp hy1 with hyb | hy2
          · exact absurd (hxb.trans hyb.symm) hxy
          · rw [hxb, Finset.mem_singleton.mp hy2] at he_eq; exact Or.inr (Or.inl he_eq)
          · rw [Finset.mem_singleton.mp hx2, hyb] at he_eq
            exact Or.inr (Or.inl (he_eq.trans (Finset.pair_comm c b)))
          · rw [Finset.mem_singleton.mp hx2, Finset.mem_singleton.mp hy2] at hxy
            exact absurd rfl hxy
      · intro h
        rcases h with h1 | h2 | h3
        · rw [h1]; intro x hx; rw [hf_eq]; simp at hx ⊢; tauto
        · rw [h2]; intro x hx; rw [hf_eq]; simp at hx ⊢; tauto
        · rw [h3]; intro x hx; rw [hf_eq]; simp at hx ⊢; tauto
    have hne12 : (⟨{a, b}, he_ab⟩ : ↥E_bdry) ≠ ⟨{b, c}, he_bc⟩ := by
      intro h
      have hset : ({a, b} : Finset (Fin V.n)) = {b, c} := congrArg Subtype.val h
      have hm : a ∈ ({b, c} : Finset (Fin V.n)) := by
        rw [← hset]; exact Finset.mem_insert_self a {b}
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hab h1
      · exact hac (Finset.mem_singleton.mp h2)
    have hne13 : (⟨{a, b}, he_ab⟩ : ↥E_bdry) ≠ ⟨{a, c}, he_ac⟩ := by
      intro h
      have hset : ({a, b} : Finset (Fin V.n)) = {a, c} := congrArg Subtype.val h
      have hm : b ∈ ({a, c} : Finset (Fin V.n)) := by
        rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hab h1.symm
      · exact hbc (Finset.mem_singleton.mp h2)
    have hne23 : (⟨{b, c}, he_bc⟩ : ↥E_bdry) ≠ ⟨{a, c}, he_ac⟩ := by
      intro h
      have hset : ({b, c} : Finset (Fin V.n)) = {a, c} := congrArg Subtype.val h
      have hm : b ∈ ({a, c} : Finset (Fin V.n)) := by
        rw [← hset]; exact Finset.mem_insert_self b {c}
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hab h1.symm
      · exact hbc (Finset.mem_singleton.mp h2)
    rw [hEdgesEq, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23,
        ← add_assoc, hα_B_pair a b hab he_ab, hα_B_pair b c hbc he_bc, hα_B_pair a c hac he_ac]
    exact hTri f.1 hf_mem a ha_f b hb_f c hc_f
  rw [← hRange_eq_ker_B] at hα_B_ker
  rcases hα_B_ker with ⟨ψ₀, hψ₀⟩
  refine ⟨fun v => if hv : v ∈ V_bdry then ψ₀ ⟨v, hv⟩ else 0, ?_⟩
  intro f hf u hu v hv
  have hu_VB : u ∈ V_bdry := Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf, hu⟩
  have hv_VB : v ∈ V_bdry := Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hv⟩
  simp only [hu_VB, hv_VB, ↓reduceDIte]
  by_cases huv : u = v
  · subst huv; rw [hDiag u, sub_self]
  · have he_EB : ({u, v} : Finset (Fin V.n)) ∈ E_bdry :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, f, hf, by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.mp hx']; exact hv⟩
    have hEval := congrFun hψ₀ ⟨{u, v}, he_EB⟩
    rw [hα_B_pair u v huv he_EB] at hEval
    change (∑ w : ↥V_bdry, if w.1 ∈ ({u, v} : Finset (Fin V.n)) then ψ₀ w else 0) = ε u v at hEval
    have hFilt : (Finset.univ : Finset ↥V_bdry).filter
        (fun w => w.1 ∈ ({u, v} : Finset (Fin V.n))) = {⟨u, hu_VB⟩, ⟨v, hv_VB⟩} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
    rw [← Finset.sum_filter, hFilt,
        Finset.sum_pair (fun h => huv (Subtype.ext_iff.mp h))] at hEval
    rw [← hEval, CharTwo.sub_eq_add, add_comm]

