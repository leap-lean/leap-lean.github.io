import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part044
import Submission.ConwayDiagram.ZeroHandle.Part046

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1spg_link_strata_and_bdry_star : ∀ (K : ZHCombMan3) (a b c : Fin K.n)
      (t₁ t₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (u₁ u₂ : Fin K.n),
      IsFC1CombMan3 K →
      a ≠ b → b ≠ c → c ≠ a →
      (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) →
      t₁ ∈ K.tets → t₂ ∈ K.tets → t₁ ≠ t₂ → u₁ ≠ u₂ →
      u₁ ∉ ({a, b, c} : Finset (Fin K.n)) → u₂ ∉ ({a, b, c} : Finset (Fin K.n)) →
      zhTetFinset t₁ = insert u₁ {a, b, c} → zhTetFinset t₂ = insert u₂ {a, b, c} →
      (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ↔ t = t₁ ∨ t = t₂) →
      ((fc1spgStellarTri K a b c).tets.map zhTetFinset).Nodup →
      (∀ f_plus : Finset (Fin (K.n + 1)),
        (fc1spgStellarTri K a b c).isBdryFace f_plus ↔
          ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = f.image Fin.castSucc) →
      let K_plus := fc1spgStellarTri K a b c
      let v_last := Fin.last K.n
      let a' := Fin.castSucc a
      let b' := Fin.castSucc b
      let c' := Fin.castSucc c
      let u₁' := Fin.castSucc u₁
      let u₂' := Fin.castSucc u₂
      let lkK := fun v : Fin K.n =>
        (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v})
      let lkKp := fun v_p : Fin (K.n + 1) =>
        (K_plus.tets.filter (fun t => decide (v_p ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v_p})
      (([a', b', c', u₁', u₂'] : List (Fin (K.n + 1))).Nodup ∧
       List.Perm (lkKp v_last)
         [{u₁', b', c'}, {u₁', a', c'}, {u₁', a', b'},
          {u₂', b', c'}, {u₂', a', c'}, {u₂', a', b'}]) ∧
      (∀ v : Fin K.n, v ∉ ({a, b, c, u₁, u₂} : Finset (Fin K.n)) →
        lkKp (Fin.castSucc v) = (lkK v).map (fun f => f.image Fin.castSucc)) ∧
      (∀ u : Fin K.n, (u = u₁ ∨ u = u₂) →
        (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → u ∉ f_b) ∧
        ({a', b', c'} : Finset (Fin (K.n + 1))) ∈ (lkK u).map (fun f => f.image Fin.castSucc) ∧
        List.Perm (lkKp (Fin.castSucc u))
          ((((lkK u).map (fun f => f.image Fin.castSucc)).erase {a', b', c'}) ++
            [{v_last, a', b'}, {v_last, b', c'}, {v_last, c', a'}])) ∧
      (∀ x y z : Fin K.n,
        ({x, y, z} : Finset (Fin K.n)) = {a, b, c} →
        x ≠ y → y ≠ z → z ≠ x →
        (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → x ∉ f_b) ∧
        ({Fin.castSucc y, Fin.castSucc z} : Finset (Fin (K.n + 1))) ∈
          surf2Edges (K.n + 1) ((lkK x).map (fun f => f.image Fin.castSucc)) ∧
        List.Perm (lkKp (Fin.castSucc x))
          ((((lkK x).map (fun f => f.image Fin.castSucc)).filter
              (fun g => !decide (({Fin.castSucc y, Fin.castSucc z} : Finset (Fin (K.n + 1))) ⊆ g))) ++
           (((lkK x).map (fun f => f.image Fin.castSucc)).filter
              (fun g => decide (({Fin.castSucc y, Fin.castSucc z} : Finset (Fin (K.n + 1))) ⊆ g))).flatMap
             (fun g => [insert v_last (g \ {Fin.castSucc y}),
                        insert v_last (g \ {Fin.castSucc z})]))) ∧
      (∀ v : Fin K.n, (∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ v ∈ f_b) →
        v ∉ ({a, b, c, u₁, u₂} : Finset (Fin K.n)) ∧
        K_plus.closedStar (Fin.castSucc v) ∩ K_plus.bdryCarrier =
          {w : Fin (K.n + 1) → ℝ | ∃ f_plus : Finset (Fin (K.n + 1)),
            K_plus.isBdryFace f_plus ∧ Fin.castSucc v ∈ f_plus ∧
            w ∈ zhSimplexCarrier (K.n + 1) f_plus}) :=
by
  have hNeOfSep : ∀ {α : Type} {s₁ s₂ : Finset α} {z : α}, z ∈ s₁ → z ∉ s₂ → s₁ ≠ s₂ :=
    fun h1 h2 hEq => h2 (hEq ▸ h1)
  have mem3_1 : ∀ {α : Type} [DecidableEq α] (p q r : α), p ∈ ({p, q, r} : Finset α) :=
    fun _ _ _ => Finset.mem_insert_self _ _
  have mem3_2 : ∀ {α : Type} [DecidableEq α] (p q r : α), q ∈ ({p, q, r} : Finset α) :=
    fun _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mem3_3 : ∀ {α : Type} [DecidableEq α] (p q r : α), r ∈ ({p, q, r} : Finset α) :=
    fun _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have not_mem3 : ∀ {α : Type} [DecidableEq α] {p q r z : α},
      z ≠ p → z ≠ q → z ≠ r → z ∉ ({p, q, r} : Finset α) := by
    intro α _ p q r z h1 h2 h3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1, h2, h3⟩
  have mem4_1 : ∀ {α : Type} [DecidableEq α] (p q r s : α), p ∈ ({p, q, r, s} : Finset α) :=
    fun _ _ _ _ => Finset.mem_insert_self _ _
  have mem4_2 : ∀ {α : Type} [DecidableEq α] (p q r s : α), q ∈ ({p, q, r, s} : Finset α) :=
    fun _ _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mem4_3 : ∀ {α : Type} [DecidableEq α] (p q r s : α), r ∈ ({p, q, r, s} : Finset α) :=
    fun _ _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hSwap12_3 : ∀ {α : Type} [DecidableEq α] (p q r : α),
      ({q, p, r} : Finset α) = {p, q, r} :=
    fun p q r => Finset.insert_comm q p {r}
  have hSwap13_3 : ∀ {α : Type} [DecidableEq α] (p q r : α),
      ({r, p, q} : Finset α) = {p, q, r} :=
    fun p q r => (Finset.insert_comm r p {q}).trans (congrArg (insert p) (Finset.pair_comm r q))
  have hSwap23_3 : ∀ {α : Type} [DecidableEq α] (p q r : α),
      ({p, r, q} : Finset α) = {p, q, r} :=
    fun p q r => congrArg (insert p) (Finset.pair_comm r q)
  have hSdiff4_1 : ∀ {α : Type} [DecidableEq α] (p q r s : α),
      p ≠ q → p ≠ r → p ≠ s →
      ({p, q, r, s} : Finset α) \ {p} = {q, r, s} := by
    intro α _ p q r s hpq hpr hps
    rw [Finset.sdiff_singleton_eq_erase]
    exact Finset.erase_insert (not_mem3 hpq hpr hps)
  have hSdiff4_2 : ∀ {α : Type} [DecidableEq α] (p q r s : α),
      q ≠ p → q ≠ r → q ≠ s →
      ({p, q, r, s} : Finset α) \ {q} = {p, r, s} := by
    intro α _ p q r s hqp hqr hqs
    rw [Finset.insert_comm p q {r, s}]
    exact hSdiff4_1 q p r s hqp hqr hqs
  have hSdiff4_3 : ∀ {α : Type} [DecidableEq α] (p q r s : α),
      r ≠ p → r ≠ q → r ≠ s →
      ({p, q, r, s} : Finset α) \ {r} = {p, q, s} := by
    intro α _ p q r s hrp hrq hrs
    have hcomm : ({p, q, r, s} : Finset α) = {r, p, q, s} := by
      calc ({p, q, r, s} : Finset α)
          = insert p (insert r {q, s}) := congrArg (insert p) (Finset.insert_comm q r {s})
        _ = {r, p, q, s} := Finset.insert_comm p r {q, s}
    rw [hcomm]
    exact hSdiff4_1 r p q s hrp hrq hrs
  have hSdiff3_2 : ∀ {α : Type} [DecidableEq α] (p q r : α),
      q ≠ p → q ≠ r →
      ({p, q, r} : Finset α) \ {q} = {p, r} := by
    intro α _ p q r hqp hqr
    rw [Finset.insert_comm p q {r}, Finset.sdiff_singleton_eq_erase]
    exact Finset.erase_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hqp, hqr⟩)
  have hSdiff3_3 : ∀ {α : Type} [DecidableEq α] (p q r : α),
      r ≠ p → r ≠ q →
      ({p, q, r} : Finset α) \ {r} = {p, q} := by
    intro α _ p q r hrp hrq
    rw [← hSwap13_3 p q r, Finset.sdiff_singleton_eq_erase]
    exact Finset.erase_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hrp, hrq⟩)
  have hFilterMapFlatMap : ∀ {α β : Type} (l : List α) (p : α → Bool) (F : α → β),
      (l.filter p).map F = l.flatMap (fun t => if p t then [F t] else []) := by
    intro α β l p F
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      cases hphd : p hd <;> simp [hphd, ih]
  have hMapTet : ∀ {m k : ℕ} (g : Fin m → Fin k) (q : Fin m × Fin m × Fin m × Fin m),
      zhTetFinset (zhRefMapTet4 g q) = (zhTetFinset q).image g := by
    intro m k g q
    ext z
    simp [zhTetFinset, zhRefMapTet4]
  have hLkEqSet : ∀ {N : ℕ} (tets : List (Fin N × Fin N × Fin N × Fin N)) (v : Fin N),
      (tets.filter (fun t => decide (v ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v}) =
        ((tets.map (@zhTetFinset N)).filter (fun s => decide (v ∈ s))).map (fun s => s \ {v}) := by
    intro N tets v
    symm
    rw [List.filter_map, List.map_map]
    rfl
  have hLkMem : ∀ {N : ℕ} (tets : List (Fin N × Fin N × Fin N × Fin N)) (v : Fin N)
      (g : Finset (Fin N)),
      g ∈ (tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v}) ↔
        ∃ s ∈ tets.map (@zhTetFinset N), v ∈ s ∧ g = s \ {v} := by
    intro N tets v g
    rw [hLkEqSet tets v, List.mem_map]
    constructor
    · rintro ⟨s, hs_mem, rfl⟩
      obtain ⟨hs_in, hv_dec⟩ := List.mem_filter.mp hs_mem
      exact ⟨s, hs_in, of_decide_eq_true hv_dec, rfl⟩
    · rintro ⟨s, hs_in, hv_s, rfl⟩
      exact ⟨s, List.mem_filter.mpr ⟨hs_in, decide_eq_true hv_s⟩, rfl⟩
  have hLkNodup : ∀ {N : ℕ} (tets : List (Fin N × Fin N × Fin N × Fin N)),
      (tets.map (@zhTetFinset N)).Nodup →
      ∀ v : Fin N,
        ((tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})).Nodup := by
    intro N tets hnd v
    rw [hLkEqSet tets v]
    refine List.Nodup.map_on ?_ (hnd.filter _)
    intro s₁ hs₁ s₂ hs₂ hEq
    have hv₁ : v ∈ s₁ := of_decide_eq_true (List.mem_filter.mp hs₁).2
    have hv₂ : v ∈ s₂ := of_decide_eq_true (List.mem_filter.mp hs₂).2
    calc s₁ = insert v (s₁.erase v) := (Finset.insert_erase hv₁).symm
      _ = insert v (s₁ \ {v}) := by rw [← Finset.sdiff_singleton_eq_erase]
      _ = insert v (s₂ \ {v}) := by rw [hEq]
      _ = insert v (s₂.erase v) := by rw [Finset.sdiff_singleton_eq_erase]
      _ = s₂ := Finset.insert_erase hv₂

  intro K a b c t₁ t₂ u₁ u₂ hFC1 hab hbc hca hNoBdry
    ht₁ ht₂ ht_ne hu_ne hu₁ hu₂ hSet₁ hSet₂ hStarIff hNodup_plus hBdryIff
    K_plus v_last a' b' c' u₁' u₂' lkK lkKp
  let tets_plus : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    K.tets.flatMap (fun t =>
      if ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t then
        [zhRefMapTet4 (fc1spgSubstVert a) t,
         zhRefMapTet4 (fc1spgSubstVert b) t,
         zhRefMapTet4 (fc1spgSubstVert c) t]
      else
        [zhRefMapTet4 Fin.castSucc t])
  have hNodup_tp : (tets_plus.map (@zhTetFinset (K.n + 1))).Nodup := hNodup_plus
  have hLkKp_eq : ∀ v_p : Fin (K.n + 1),
      lkKp v_p =
        (tets_plus.filter (fun t => decide (v_p ∈ @zhTetFinset (K.n + 1) t))).map
          (fun t => @zhTetFinset (K.n + 1) t \ {v_p}) :=
    fun _ => rfl
  have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
    Fin.castSucc_injective K.n
  have hInjImg : Function.Injective (fun f : Finset (Fin K.n) => f.image Fin.castSucc) :=
    Finset.image_injective hInjCS
  have hac : a ≠ c := hca.symm
  have hu₁a : u₁ ≠ a := fun h => hu₁ (h ▸ mem3_1 a b c)
  have hu₁b : u₁ ≠ b := fun h => hu₁ (h ▸ mem3_2 a b c)
  have hu₁c : u₁ ≠ c := fun h => hu₁ (h ▸ mem3_3 a b c)
  have hu₂a : u₂ ≠ a := fun h => hu₂ (h ▸ mem3_1 a b c)
  have hu₂b : u₂ ≠ b := fun h => hu₂ (h ▸ mem3_2 a b c)
  have hu₂c : u₂ ≠ c := fun h => hu₂ (h ▸ mem3_3 a b c)
  have hab' : a' ≠ b' := fun h => hab (hInjCS h)
  have hbc' : b' ≠ c' := fun h => hbc (hInjCS h)
  have hca' : c' ≠ a' := fun h => hca (hInjCS h)
  have hac' : a' ≠ c' := fun h => hac (hInjCS h)
  have hu₁a' : u₁' ≠ a' := fun h => hu₁a (hInjCS h)
  have hu₁b' : u₁' ≠ b' := fun h => hu₁b (hInjCS h)
  have hu₁c' : u₁' ≠ c' := fun h => hu₁c (hInjCS h)
  have hu₂a' : u₂' ≠ a' := fun h => hu₂a (hInjCS h)
  have hu₂b' : u₂' ≠ b' := fun h => hu₂b (hInjCS h)
  have hu₂c' : u₂' ≠ c' := fun h => hu₂c (hInjCS h)
  have hu_ne' : u₁' ≠ u₂' := fun h => hu_ne (hInjCS h)
  have hNeLast : ∀ w : Fin K.n, Fin.castSucc w ≠ v_last :=
    fun w => Fin.castSucc_ne_last w
  have hLastNe : ∀ w : Fin K.n, v_last ≠ Fin.castSucc w :=
    fun w => (Fin.castSucc_ne_last w).symm
  have hLastNotImg : ∀ f : Finset (Fin K.n), v_last ∉ f.image Fin.castSucc := by
    intro f hmem
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    exact hNeLast w hw
  have hSubstSet : ∀ (w : Fin K.n) (s : Finset (Fin K.n)), w ∈ s →
      s.image (fc1spgSubstVert w) = insert v_last ((s \ {w}).image Fin.castSucc) := by
    intro w s hws
    ext p
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨z, hzs, rfl⟩
      unfold fc1spgSubstVert
      by_cases hzw : z = w
      · simp only [hzw, ↓reduceIte]; exact Or.inl rfl
      · simp only [hzw, ↓reduceIte]; exact Or.inr ⟨z, ⟨hzs, hzw⟩, rfl⟩
    · rintro (rfl | ⟨z, ⟨hzs, hzw⟩, rfl⟩)
      · exact ⟨w, hws, by simp only [fc1spgSubstVert, ↓reduceIte]; rfl⟩
      · exact ⟨z, hzs, by simp only [fc1spgSubstVert, hzw, ↓reduceIte]⟩
  have hImgTri : ∀ (p q r : Fin K.n),
      ({p, q, r} : Finset (Fin K.n)).image Fin.castSucc =
        {Fin.castSucc p, Fin.castSucc q, Fin.castSucc r} := by
    intro p q r
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have hImgSdiff1 : ∀ (s : Finset (Fin K.n)) (w : Fin K.n),
      (s \ {w}).image Fin.castSucc = s.image Fin.castSucc \ {Fin.castSucc w} := by
    intro s w
    rw [Finset.image_sdiff s {w} hInjCS, Finset.image_singleton]
  have hConeEval : ∀ (u p q r : Fin K.n),
      u ∉ ({p, q, r} : Finset (Fin K.n)) → p ≠ q → p ≠ r →
      insert v_last (((insert u ({p, q, r} : Finset (Fin K.n))) \ {p}).image Fin.castSucc) =
        ({v_last, Fin.castSucc u, Fin.castSucc q, Fin.castSucc r} : Finset (Fin (K.n + 1))) := by
    intro u p q r hu hpq hpr
    have hup : u ≠ p := fun h => hu (h ▸ mem3_1 p q r)
    rw [hSdiff4_2 u p q r hup.symm hpq hpr, hImgTri]
  have hSubabc1 : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t₁ := by
    rw [hSet₁]; exact Finset.subset_insert _ _
  have hSubabc2 : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t₂ := by
    rw [hSet₂]; exact Finset.subset_insert _ _
  have hSubTetRaw : ∀ s_plus : Finset (Fin (K.n + 1)),
      s_plus ∈ tets_plus.map (@zhTetFinset (K.n + 1)) ↔
        (∃ t ∈ K.tets, t ≠ t₁ ∧ t ≠ t₂ ∧ s_plus = (zhTetFinset t).image Fin.castSucc) ∨
        (∃ w ∈ ({a, b, c} : Finset (Fin K.n)),
          s_plus = insert v_last ((zhTetFinset t₁ \ {w}).image Fin.castSucc) ∨
          s_plus = insert v_last ((zhTetFinset t₂ \ {w}).image Fin.castSucc)) := by
    intro s_plus
    dsimp only [tets_plus]
    rw [List.mem_map]
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨t_p, ⟨t, ht, ht_p⟩, rfl⟩
      by_cases hSub : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t
      · simp only [hSub, ↓reduceIte] at ht_p
        have ht12 : t = t₁ ∨ t = t₂ := (hStarIff t ht).mp hSub
        right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_p
        rcases ht_p with rfl | rfl | rfl
        · refine ⟨a, mem3_1 a b c, ?_⟩
          rw [hMapTet, hSubstSet a _ (hSub (mem3_1 a b c))]
          rcases ht12 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
        · refine ⟨b, mem3_2 a b c, ?_⟩
          rw [hMapTet, hSubstSet b _ (hSub (mem3_2 a b c))]
          rcases ht12 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
        · refine ⟨c, mem3_3 a b c, ?_⟩
          rw [hMapTet, hSubstSet c _ (hSub (mem3_3 a b c))]
          rcases ht12 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      · simp only [hSub, ↓reduceIte, List.mem_singleton] at ht_p
        subst ht_p
        have hNot12 : ¬ (t = t₁ ∨ t = t₂) := fun h => hSub ((hStarIff t ht).mpr h)
        exact Or.inl ⟨t, ht, fun h => hNot12 (Or.inl h), fun h => hNot12 (Or.inr h),
          hMapTet Fin.castSucc t⟩
    · rintro (⟨t, ht, hne1, hne2, rfl⟩ | ⟨w, hw_abc, hw_eq⟩)
      · have hNotSub : ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) := by
          intro hSub
          rcases (hStarIff t ht).mp hSub with rfl | rfl
          · exact hne1 rfl
          · exact hne2 rfl
        refine ⟨zhRefMapTet4 Fin.castSucc t, ⟨t, ht, ?_⟩, hMapTet Fin.castSucc t⟩
        simp only [hNotSub, ↓reduceIte, List.mem_singleton]
      · have hw_or : w = a ∨ w = b ∨ w = c := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hw_abc
        rcases hw_eq with rfl | rfl
        · refine ⟨zhRefMapTet4 (fc1spgSubstVert w) t₁, ⟨t₁, ht₁, ?_⟩, ?_⟩
          · simp only [hSubabc1, ↓reduceIte]
            rcases hw_or with rfl | rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rw [hMapTet, hSubstSet w _ (hSubabc1 hw_abc)]
        · refine ⟨zhRefMapTet4 (fc1spgSubstVert w) t₂, ⟨t₂, ht₂, ?_⟩, ?_⟩
          · simp only [hSubabc2, ↓reduceIte]
            rcases hw_or with rfl | rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rw [hMapTet, hSubstSet w _ (hSubabc2 hw_abc)]
  have hConesXYZ : ∀ (x y z : Fin K.n),
      ({x, y, z} : Finset (Fin K.n)) = {a, b, c} →
      x ≠ y → y ≠ z → z ≠ x →
      ∀ s_plus : Finset (Fin (K.n + 1)),
        s_plus ∈ tets_plus.map (@zhTetFinset (K.n + 1)) ↔
          (∃ t ∈ K.tets, t ≠ t₁ ∧ t ≠ t₂ ∧ s_plus = (zhTetFinset t).image Fin.castSucc) ∨
          s_plus ∈ ([{v_last, u₁', Fin.castSucc y, Fin.castSucc z},
                     {v_last, u₁', Fin.castSucc x, Fin.castSucc z},
                     {v_last, u₁', Fin.castSucc x, Fin.castSucc y},
                     {v_last, u₂', Fin.castSucc y, Fin.castSucc z},
                     {v_last, u₂', Fin.castSucc x, Fin.castSucc z},
                     {v_last, u₂', Fin.castSucc x, Fin.castSucc y}] :
                    List (Finset (Fin (K.n + 1)))) := by
    intro x y z hxyz hxy hyz hzx s_plus
    have hu₁_xyz : u₁ ∉ ({x, y, z} : Finset (Fin K.n)) := hxyz ▸ hu₁
    have hu₂_xyz : u₂ ∉ ({x, y, z} : Finset (Fin K.n)) := hxyz ▸ hu₂
    have hyxz : ({y, x, z} : Finset (Fin K.n)) = {x, y, z} := hSwap12_3 x y z
    have hzxy : ({z, x, y} : Finset (Fin K.n)) = {x, y, z} := hSwap13_3 x y z
    have hSet₁_xyz : zhTetFinset t₁ = insert u₁ {x, y, z} := hSet₁.trans (congrArg (insert u₁) hxyz.symm)
    have hSet₂_xyz : zhTetFinset t₂ = insert u₂ {x, y, z} := hSet₂.trans (congrArg (insert u₂) hxyz.symm)
    have hc1x : insert v_last ((zhTetFinset t₁ \ {x}).image Fin.castSucc) =
        {v_last, u₁', Fin.castSucc y, Fin.castSucc z} := by
      rw [hSet₁_xyz]; exact hConeEval u₁ x y z hu₁_xyz hxy hzx.symm
    have hc1y : insert v_last ((zhTetFinset t₁ \ {y}).image Fin.castSucc) =
        {v_last, u₁', Fin.castSucc x, Fin.castSucc z} := by
      rw [hSet₁_xyz, ← hyxz]; exact hConeEval u₁ y x z (hyxz.symm ▸ hu₁_xyz) hxy.symm hyz
    have hc1z : insert v_last ((zhTetFinset t₁ \ {z}).image Fin.castSucc) =
        {v_last, u₁', Fin.castSucc x, Fin.castSucc y} := by
      rw [hSet₁_xyz, ← hzxy]; exact hConeEval u₁ z x y (hzxy.symm ▸ hu₁_xyz) hzx hyz.symm
    have hc2x : insert v_last ((zhTetFinset t₂ \ {x}).image Fin.castSucc) =
        {v_last, u₂', Fin.castSucc y, Fin.castSucc z} := by
      rw [hSet₂_xyz]; exact hConeEval u₂ x y z hu₂_xyz hxy hzx.symm
    have hc2y : insert v_last ((zhTetFinset t₂ \ {y}).image Fin.castSucc) =
        {v_last, u₂', Fin.castSucc x, Fin.castSucc z} := by
      rw [hSet₂_xyz, ← hyxz]; exact hConeEval u₂ y x z (hyxz.symm ▸ hu₂_xyz) hxy.symm hyz
    have hc2z : insert v_last ((zhTetFinset t₂ \ {z}).image Fin.castSucc) =
        {v_last, u₂', Fin.castSucc x, Fin.castSucc y} := by
      rw [hSet₂_xyz, ← hzxy]; exact hConeEval u₂ z x y (hzxy.symm ▸ hu₂_xyz) hzx hyz.symm
    rw [hSubTetRaw s_plus]
    refine or_congr Iff.rfl ?_
    rw [← hxyz]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨w, (rfl | rfl | rfl), h | h⟩
      · rw [hc1x] at h; exact Or.inl h
      · rw [hc2x] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rw [hc1y] at h; exact Or.inr (Or.inl h)
      · rw [hc2y] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rw [hc1z] at h; exact Or.inr (Or.inr (Or.inl h))
      · rw [hc2z] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨x, Or.inl rfl, Or.inl hc1x.symm⟩
      · exact ⟨y, Or.inr (Or.inl rfl), Or.inl hc1y.symm⟩
      · exact ⟨z, Or.inr (Or.inr rfl), Or.inl hc1z.symm⟩
      · exact ⟨x, Or.inl rfl, Or.inr hc2x.symm⟩
      · exact ⟨y, Or.inr (Or.inl rfl), Or.inr hc2y.symm⟩
      · exact ⟨z, Or.inr (Or.inr rfl), Or.inr hc2z.symm⟩
  have hConesABC := hConesXYZ a b c rfl hab hbc hca

  have hConj1 : ([a', b', c', u₁', u₂'] : List (Fin (K.n + 1))).Nodup ∧
      List.Perm (lkKp v_last)
        [{u₁', b', c'}, {u₁', a', c'}, {u₁', a', b'},
         {u₂', b', c'}, {u₂', a', c'}, {u₂', a', b'}] := by
    have hNodup5 : ([a', b', c', u₁', u₂'] : List (Fin (K.n + 1))).Nodup := by
      have h5 : ([a, b, c, u₁, u₂] : List (Fin K.n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hab, hac, hu₁a.symm, hu₂a.symm⟩,
               ⟨hbc, hu₁b.symm, hu₂b.symm⟩,
               ⟨hu₁c.symm, hu₂c.symm⟩,
               hu_ne⟩
      exact h5.map hInjCS
    let bip_rhs : List (Finset (Fin (K.n + 1))) :=
      [{u₁', b', c'}, {u₁', a', c'}, {u₁', a', b'},
       {u₂', b', c'}, {u₂', a', c'}, {u₂', a', b'}]
    have hBipNodup : bip_rhs.Nodup := by
      dsimp only [bip_rhs]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h | h)
        · exact hNeOfSep (mem3_2 u₁' a' c') (not_mem3 hu₁a'.symm hab' hac') h.symm
        · exact hNeOfSep (mem3_2 u₁' a' b') (not_mem3 hu₁a'.symm hab' hac') h.symm
        · exact hNeOfSep (mem3_1 u₁' b' c') (not_mem3 hu_ne' hu₁b' hu₁c') h
        · exact hNeOfSep (mem3_1 u₁' b' c') (not_mem3 hu_ne' hu₁a' hu₁c') h
        · exact hNeOfSep (mem3_1 u₁' b' c') (not_mem3 hu_ne' hu₁a' hu₁b') h
      · rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h | h | h)
          · exact hNeOfSep (mem3_3 u₁' a' c') (not_mem3 hu₁c'.symm hca' hbc'.symm) h
          · exact hNeOfSep (mem3_1 u₁' a' c') (not_mem3 hu_ne' hu₁b' hu₁c') h
          · exact hNeOfSep (mem3_1 u₁' a' c') (not_mem3 hu_ne' hu₁a' hu₁c') h
          · exact hNeOfSep (mem3_1 u₁' a' c') (not_mem3 hu_ne' hu₁a' hu₁b') h
        · rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h | h)
            · exact hNeOfSep (mem3_1 u₁' a' b') (not_mem3 hu_ne' hu₁b' hu₁c') h
            · exact hNeOfSep (mem3_1 u₁' a' b') (not_mem3 hu_ne' hu₁a' hu₁c') h
            · exact hNeOfSep (mem3_1 u₁' a' b') (not_mem3 hu_ne' hu₁a' hu₁b') h
          · rw [List.nodup_cons]
            refine ⟨?_, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro (h | h)
              · exact hNeOfSep (mem3_2 u₂' a' c') (not_mem3 hu₂a'.symm hab' hac') h.symm
              · exact hNeOfSep (mem3_2 u₂' a' b') (not_mem3 hu₂a'.symm hab' hac') h.symm
            · rw [List.nodup_cons]
              refine ⟨?_, List.nodup_singleton _⟩
              simp only [List.mem_singleton]
              intro h
              exact hNeOfSep (mem3_3 u₂' a' c') (not_mem3 hu₂c'.symm hca' hbc'.symm) h
    rw [hLkKp_eq v_last]
    refine ⟨hNodup5, (List.perm_ext_iff_of_nodup (hLkNodup tets_plus hNodup_tp v_last) hBipNodup).mpr ?_⟩
    intro g
    rw [hLkMem tets_plus v_last g]
    dsimp only [bip_rhs]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨s_plus, hs_mem, hv_in, rfl⟩
      rcases (hConesABC s_plus).mp hs_mem with ⟨t, _, _, _, rfl⟩ | hCone6
      · exact absurd hv_in (hLastNotImg (zhTetFinset t))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCone6
        rcases hCone6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (hSdiff4_1 v_last u₁' b' c' (hLastNe u₁) (hLastNe b) (hLastNe c))
        · exact Or.inr (Or.inl (hSdiff4_1 v_last u₁' a' c' (hLastNe u₁) (hLastNe a) (hLastNe c)))
        · exact Or.inr (Or.inr (Or.inl (hSdiff4_1 v_last u₁' a' b' (hLastNe u₁) (hLastNe a) (hLastNe b))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hSdiff4_1 v_last u₂' b' c' (hLastNe u₂) (hLastNe b) (hLastNe c)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hSdiff4_1 v_last u₂' a' c' (hLastNe u₂) (hLastNe a) (hLastNe c))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hSdiff4_1 v_last u₂' a' b' (hLastNe u₂) (hLastNe a) (hLastNe b))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨{v_last, u₁', b', c'},
          (hConesABC _).mpr (Or.inr List.mem_cons_self),
          mem4_1 _ _ _ _,
          (hSdiff4_1 v_last u₁' b' c' (hLastNe u₁) (hLastNe b) (hLastNe c)).symm⟩
      · exact ⟨{v_last, u₁', a', c'},
          (hConesABC _).mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)),
          mem4_1 _ _ _ _,
          (hSdiff4_1 v_last u₁' a' c' (hLastNe u₁) (hLastNe a) (hLastNe c)).symm⟩
      · exact ⟨{v_last, u₁', a', b'},
          (hConesABC _).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
          mem4_1 _ _ _ _,
          (hSdiff4_1 v_last u₁' a' b' (hLastNe u₁) (hLastNe a) (hLastNe b)).symm⟩
      · exact ⟨{v_last, u₂', b', c'},
          (hConesABC _).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))),
          mem4_1 _ _ _ _,
          (hSdiff4_1 v_last u₂' b' c' (hLastNe u₂) (hLastNe b) (hLastNe c)).symm⟩
      · exact ⟨{v_last, u₂', a', c'},
          (hConesABC _).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))),
          mem4_1 _ _ _ _,
          (hSdiff4_1 v_last u₂' a' c' (hLastNe u₂) (hLastNe a) (hLastNe c)).symm⟩
      · exact ⟨{v_last, u₂', a', b'},
          (hConesABC _).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))),
          mem4_1 _ _ _ _,
          (hSdiff4_1 v_last u₂' a' b' (hLastNe u₂) (hLastNe a) (hLastNe b)).symm⟩

  have hConj2 : ∀ v : Fin K.n, v ∉ ({a, b, c, u₁, u₂} : Finset (Fin K.n)) →
      lkKp (Fin.castSucc v) = (lkK v).map (fun f => f.image Fin.castSucc) := by
    intro v hv_not5
    rw [hLkKp_eq (Fin.castSucc v)]
    dsimp only [tets_plus, lkK]
    rw [List.filter_flatMap, List.map_flatMap, List.map_map, hFilterMapFlatMap]
    refine List.flatMap_congr ?_
    intro t ht
    by_cases hSub : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t
    · simp only [hSub, ↓reduceIte]
      have hv_not_t : v ∉ zhTetFinset t := by
        intro hv_t
        rcases (hStarIff t ht).mp hSub with ht_eq | ht_eq
        · rw [ht_eq, hSet₁] at hv_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_t hv_not5
          tauto
        · rw [ht_eq, hSet₂] at hv_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_t hv_not5
          tauto
      have hv_not_subst : ∀ w : Fin K.n,
          Fin.castSucc v ∉ @zhTetFinset (K.n + 1) (zhRefMapTet4 (fc1spgSubstVert w) t) := by
        intro w hmem
        rw [hMapTet] at hmem
        obtain ⟨z, hzt, hzw⟩ := Finset.mem_image.mp hmem
        unfold fc1spgSubstVert at hzw
        by_cases h : z = w
        · simp only [h, ↓reduceIte] at hzw
          exact hNeLast v hzw.symm
        · simp only [h, ↓reduceIte] at hzw
          exact hv_not_t (hInjCS hzw ▸ hzt)
      simp only [decide_eq_false hv_not_t, Bool.false_eq_true, ↓reduceIte,
        decide_eq_false (hv_not_subst a), decide_eq_false (hv_not_subst b),
        decide_eq_false (hv_not_subst c), List.filter_cons_of_neg, not_false_eq_true,
        List.filter_nil, List.map_nil]
    · simp only [hSub, ↓reduceIte]
      by_cases hvt : v ∈ zhTetFinset t
      · have hvt' : Fin.castSucc v ∈ @zhTetFinset (K.n + 1) (zhRefMapTet4 Fin.castSucc t) := by
          rw [hMapTet]
          exact Finset.mem_image_of_mem Fin.castSucc hvt
        simp only [decide_eq_true hvt, ↓reduceIte, decide_eq_true hvt',
          List.filter_cons_of_pos, List.filter_nil, List.map_cons, List.map_nil,
          Function.comp_apply]
        rw [hMapTet, hImgSdiff1]
      · have hvt' : Fin.castSucc v ∉ @zhTetFinset (K.n + 1) (zhRefMapTet4 Fin.castSucc t) := by
          rw [hMapTet]
          intro hmem
          obtain ⟨z, hzt, hz⟩ := Finset.mem_image.mp hmem
          exact hvt (hInjCS hz ▸ hzt)
        simp only [decide_eq_false hvt, Bool.false_eq_true, ↓reduceIte,
          decide_eq_false hvt', List.filter_cons_of_neg, not_false_eq_true,
          List.filter_nil, List.map_nil]

  have hApex : ∀ (u u_oth : Fin K.n)
      (t_u t_oth : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      t_u ∈ K.tets →
      u ∉ ({a, b, c} : Finset (Fin K.n)) →
      u_oth ∉ ({a, b, c} : Finset (Fin K.n)) →
      u ≠ u_oth →
      zhTetFinset t_u = insert u {a, b, c} →
      zhTetFinset t_oth = insert u_oth {a, b, c} →
      (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ↔ t = t_u ∨ t = t_oth) →
      (∀ s_plus : Finset (Fin (K.n + 1)),
        s_plus ∈ tets_plus.map (@zhTetFinset (K.n + 1)) ↔
          (∃ t ∈ K.tets, t ≠ t_u ∧ t ≠ t_oth ∧ s_plus = (zhTetFinset t).image Fin.castSucc) ∨
          s_plus ∈ ([{v_last, Fin.castSucc u, b', c'},
                     {v_last, Fin.castSucc u, a', c'},
                     {v_last, Fin.castSucc u, a', b'},
                     {v_last, Fin.castSucc u_oth, b', c'},
                     {v_last, Fin.castSucc u_oth, a', c'},
                     {v_last, Fin.castSucc u_oth, a', b'}] :
                    List (Finset (Fin (K.n + 1))))) →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → u ∉ f_b) ∧
      ({a', b', c'} : Finset (Fin (K.n + 1))) ∈ (lkK u).map (fun f => f.image Fin.castSucc) ∧
      List.Perm (lkKp (Fin.castSucc u))
        ((((lkK u).map (fun f => f.image Fin.castSucc)).erase {a', b', c'}) ++
          [{v_last, a', b'}, {v_last, b', c'}, {v_last, c', a'}]) := by
    intro u u_oth t_u t_oth ht_u hu_not hu_oth_not hu_ne_oth hSet_u hSet_oth hStar_u hCones_u
    let u' := Fin.castSucc u
    let u_oth' := Fin.castSucc u_oth
    let L_u := (lkK u).map (fun f => f.image Fin.castSucc)
    let new3 : List (Finset (Fin (K.n + 1))) :=
      [{v_last, a', b'}, {v_last, b', c'}, {v_last, c', a'}]
    have hua' : u' ≠ a' := fun h => hu_not (hInjCS h ▸ mem3_1 a b c)
    have hub' : u' ≠ b' := fun h => hu_not (hInjCS h ▸ mem3_2 a b c)
    have huc' : u' ≠ c' := fun h => hu_not (hInjCS h ▸ mem3_3 a b c)
    have hu_oth_ne' : u' ≠ u_oth' := fun h => hu_ne_oth (hInjCS h)
    have hSub_tu : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t_u := by
      rw [hSet_u]; exact Finset.subset_insert _ _
    have hu_in_tu : u ∈ zhTetFinset t_u := by
      rw [hSet_u]; exact Finset.mem_insert_self _ _
    have hNoBdry_u : ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → u ∉ f_b :=
      hNoBdry t_u ht_u hSub_tu u hu_in_tu
    have hTuDiff : zhTetFinset t_u \ {u} = {a, b, c} := by
      rw [hSet_u, Finset.sdiff_singleton_eq_erase]
      exact Finset.erase_insert hu_not
    have habc_in_Lu : ({a', b', c'} : Finset (Fin (K.n + 1))) ∈ L_u := by
      dsimp only [L_u, lkK]
      rw [List.mem_map]
      refine ⟨{a, b, c}, ?_, hImgTri a b c⟩
      rw [hLkMem K.tets u]
      exact ⟨zhTetFinset t_u, List.mem_map_of_mem ht_u, hu_in_tu, hTuDiff.symm⟩
    have hLuNodup : L_u.Nodup := (hLkNodup K.tets hFC1.2.1 u).map hInjImg
    have hNew3Nodup : new3.Nodup := by
      dsimp only [new3]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h)
        · exact hNeOfSep (mem3_3 v_last b' c') (not_mem3 (hNeLast c) hca' hbc'.symm) h.symm
        · exact hNeOfSep (mem3_2 v_last c' a') (not_mem3 (hNeLast c) hca' hbc'.symm) h.symm
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_singleton _⟩
        simp only [List.mem_singleton]
        intro h
        exact hNeOfSep (mem3_2 v_last b' c') (not_mem3 (hNeLast b) hbc' hab'.symm) h
    have hRhsNodup : ((L_u.erase {a', b', c'}) ++ new3).Nodup := by
      rw [List.nodup_append]
      refine ⟨hLuNodup.erase _, hNew3Nodup, ?_⟩
      intro g hg h hh
      have hg_Lu : g ∈ L_u := List.mem_of_mem_erase hg
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg_Lu
      have hv_in_h : v_last ∈ h := by
        dsimp only [new3] at hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · exact mem3_1 _ _ _
        · exact mem3_1 _ _ _
        · exact mem3_1 _ _ _
      exact fun hEq => hLastNotImg f (hEq ▸ hv_in_h)
    have hvac_eq : ({v_last, a', c'} : Finset (Fin (K.n + 1))) = {v_last, c', a'} :=
      hSwap23_3 v_last c' a'
    rw [hLkKp_eq u']
    refine ⟨hNoBdry_u, habc_in_Lu,
      (List.perm_ext_iff_of_nodup (hLkNodup tets_plus hNodup_tp u') hRhsNodup).mpr ?_⟩
    intro g
    rw [hLkMem tets_plus u' g, List.mem_append, hLuNodup.mem_erase_iff]
    constructor
    · rintro ⟨s_plus, hs_mem, hu'_in, rfl⟩
      rcases (hCones_u s_plus).mp hs_mem with ⟨t, ht, hne_u, hne_oth, rfl⟩ | hCone6
      · left
        obtain ⟨z, hzt, hzu⟩ := Finset.mem_image.mp hu'_in
        have hut : u ∈ zhTetFinset t := hInjCS hzu ▸ hzt
        rw [← hImgSdiff1]
        refine ⟨?_, ?_⟩
        · intro hEqImg
          rw [← hImgTri a b c] at hEqImg
          have hEqDiff : zhTetFinset t \ {u} = {a, b, c} := hInjImg hEqImg
          have hSub_t : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
            rw [← hEqDiff]; exact Finset.sdiff_subset
          rcases (hStar_u t ht).mp hSub_t with ht_eq | ht_eq
          · exact hne_u ht_eq
          · exact hne_oth ht_eq
        · dsimp only [L_u, lkK]
          rw [List.mem_map]
          refine ⟨zhTetFinset t \ {u}, ?_, rfl⟩
          rw [hLkMem K.tets u]
          exact ⟨zhTetFinset t, List.mem_map_of_mem ht, hut, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCone6
        rcases hCone6 with rfl | rfl | rfl | rfl | rfl | rfl
        · right
          rw [hSdiff4_2 v_last u' b' c' (hNeLast u) hub' huc']
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · right
          rw [hSdiff4_2 v_last u' a' c' (hNeLast u) hua' huc', hvac_eq]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · right
          rw [hSdiff4_2 v_last u' a' b' (hNeLast u) hua' hub']
          exact List.mem_cons_self
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_in
          rcases hu'_in with h | h | h | h
          · exact hNeLast u h
          · exact hu_oth_ne' h
          · exact hub' h
          · exact huc' h
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_in
          rcases hu'_in with h | h | h | h
          · exact hNeLast u h
          · exact hu_oth_ne' h
          · exact hua' h
          · exact huc' h
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_in
          rcases hu'_in with h | h | h | h
          · exact hNeLast u h
          · exact hu_oth_ne' h
          · exact hua' h
          · exact hub' h
    · rintro (⟨hg_ne, hg_Lu⟩ | hg_new3)
      · dsimp only [L_u, lkK] at hg_Lu
        obtain ⟨f, hf_lk, rfl⟩ := List.mem_map.mp hg_Lu
        obtain ⟨s, hs_map, hus, rfl⟩ := (hLkMem K.tets u f).mp hf_lk
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs_map
        have hne_u : t ≠ t_u := by
          intro ht_eq
          exact hg_ne (by rw [ht_eq, hTuDiff, hImgTri])
        have hne_oth : t ≠ t_oth := by
          intro ht_eq
          rw [ht_eq, hSet_oth] at hus
          rcases Finset.mem_insert.mp hus with h_eq | hus_abc
          · exact hu_ne_oth h_eq
          · exact hu_not hus_abc
        refine ⟨(zhTetFinset t).image Fin.castSucc,
          (hCones_u _).mpr (Or.inl ⟨t, ht, hne_u, hne_oth, rfl⟩),
          Finset.mem_image_of_mem Fin.castSucc hus, hImgSdiff1 _ _⟩
      · dsimp only [new3] at hg_new3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new3
        rcases hg_new3 with rfl | rfl | rfl
        · exact ⟨{v_last, u', a', b'},
            (hCones_u _).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
            mem4_2 _ _ _ _,
            (hSdiff4_2 v_last u' a' b' (hNeLast u) hua' hub').symm⟩
        · exact ⟨{v_last, u', b', c'},
            (hCones_u _).mpr (Or.inr List.mem_cons_self),
            mem4_2 _ _ _ _,
            (hSdiff4_2 v_last u' b' c' (hNeLast u) hub' huc').symm⟩
        · rw [← hvac_eq]
          exact ⟨{v_last, u', a', c'},
            (hCones_u _).mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)),
            mem4_2 _ _ _ _,
            (hSdiff4_2 v_last u' a' c' (hNeLast u) hua' huc').symm⟩
  have hConj3 : ∀ u : Fin K.n, (u = u₁ ∨ u = u₂) →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → u ∉ f_b) ∧
      ({a', b', c'} : Finset (Fin (K.n + 1))) ∈ (lkK u).map (fun f => f.image Fin.castSucc) ∧
      List.Perm (lkKp (Fin.castSucc u))
        ((((lkK u).map (fun f => f.image Fin.castSucc)).erase {a', b', c'}) ++
          [{v_last, a', b'}, {v_last, b', c'}, {v_last, c', a'}]) := by
    intro u hu12
    rcases hu12 with hu_eq | hu_eq
    · rw [hu_eq]
      exact hApex u₁ u₂ t₁ t₂ ht₁ hu₁ hu₂ hu_ne hSet₁ hSet₂ hStarIff hConesABC
    · rw [hu_eq]
      refine hApex u₂ u₁ t₂ t₁ ht₂ hu₂ hu₁ hu_ne.symm hSet₂ hSet₁
        (fun t ht => (hStarIff t ht).trans or_comm) ?_
      intro s_plus
      rw [hConesABC s_plus]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨t, ht, h1, h2, hEq⟩ | (h | h | h | h | h | h))
        · exact Or.inl ⟨t, ht, h2, h1, hEq⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rintro (⟨t, ht, h2, h1, hEq⟩ | (h | h | h | h | h | h))
        · exact Or.inl ⟨t, ht, h1, h2, hEq⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

  have hConj4 : ∀ x y z : Fin K.n,
      ({x, y, z} : Finset (Fin K.n)) = {a, b, c} →
      x ≠ y → y ≠ z → z ≠ x →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → x ∉ f_b) ∧
      ({Fin.castSucc y, Fin.castSucc z} : Finset (Fin (K.n + 1))) ∈
        surf2Edges (K.n + 1) ((lkK x).map (fun f => f.image Fin.castSucc)) ∧
      List.Perm (lkKp (Fin.castSucc x))
        ((((lkK x).map (fun f => f.image Fin.castSucc)).filter
            (fun g => !decide (({Fin.castSucc y, Fin.castSucc z} : Finset (Fin (K.n + 1))) ⊆ g))) ++
         (((lkK x).map (fun f => f.image Fin.castSucc)).filter
            (fun g => decide (({Fin.castSucc y, Fin.castSucc z} : Finset (Fin (K.n + 1))) ⊆ g))).flatMap
           (fun g => [insert v_last (g \ {Fin.castSucc y}),
                      insert v_last (g \ {Fin.castSucc z})])) := by
    intro x y z hxyz hxy hyz hzx
    let x' := Fin.castSucc x
    let y' := Fin.castSucc y
    let z' := Fin.castSucc z
    let e' : Finset (Fin (K.n + 1)) := {y', z'}
    let L_x := (lkK x).map (fun f => f.image Fin.castSucc)
    let g₁ : Finset (Fin (K.n + 1)) := {u₁', y', z'}
    let g₂ : Finset (Fin (K.n + 1)) := {u₂', y', z'}
    let L_out := L_x.filter (fun g => !decide (e' ⊆ g))
    let L_in := L_x.filter (fun g => decide (e' ⊆ g))
    let emit2 := fun g : Finset (Fin (K.n + 1)) =>
      [insert v_last (g \ {y'}), insert v_last (g \ {z'})]
    have hu₁_xyz : u₁ ∉ ({x, y, z} : Finset (Fin K.n)) := hxyz ▸ hu₁
    have hu₂_xyz : u₂ ∉ ({x, y, z} : Finset (Fin K.n)) := hxyz ▸ hu₂
    have hu₁x : u₁ ≠ x := fun h => hu₁_xyz (h ▸ mem3_1 x y z)
    have hu₁y : u₁ ≠ y := fun h => hu₁_xyz (h ▸ mem3_2 x y z)
    have hu₁z : u₁ ≠ z := fun h => hu₁_xyz (h ▸ mem3_3 x y z)
    have hu₂x : u₂ ≠ x := fun h => hu₂_xyz (h ▸ mem3_1 x y z)
    have hu₂y : u₂ ≠ y := fun h => hu₂_xyz (h ▸ mem3_2 x y z)
    have hu₂z : u₂ ≠ z := fun h => hu₂_xyz (h ▸ mem3_3 x y z)
    have hxy' : x' ≠ y' := fun h => hxy (hInjCS h)
    have hyz' : y' ≠ z' := fun h => hyz (hInjCS h)
    have hzx' : z' ≠ x' := fun h => hzx (hInjCS h)
    have hu₁x' : u₁' ≠ x' := fun h => hu₁x (hInjCS h)
    have hu₁y' : u₁' ≠ y' := fun h => hu₁y (hInjCS h)
    have hu₁z' : u₁' ≠ z' := fun h => hu₁z (hInjCS h)
    have hu₂x' : u₂' ≠ x' := fun h => hu₂x (hInjCS h)
    have hu₂y' : u₂' ≠ y' := fun h => hu₂y (hInjCS h)
    have hu₂z' : u₂' ≠ z' := fun h => hu₂z (hInjCS h)
    have hSet₁_xyz : zhTetFinset t₁ = insert u₁ {x, y, z} :=
      hSet₁.trans (congrArg (insert u₁) hxyz.symm)
    have hSet₂_xyz : zhTetFinset t₂ = insert u₂ {x, y, z} :=
      hSet₂.trans (congrArg (insert u₂) hxyz.symm)
    have hx_in_abc : x ∈ ({a, b, c} : Finset (Fin K.n)) := hxyz ▸ mem3_1 x y z
    have hNoBdry_x : ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → x ∉ f_b :=
      hNoBdry t₁ ht₁ hSubabc1 x (hSubabc1 hx_in_abc)
    have ht1_diff_x : zhTetFinset t₁ \ {x} = {u₁, y, z} := by
      rw [hSet₁_xyz]; exact hSdiff4_2 u₁ x y z hu₁x.symm hxy hzx.symm
    have ht2_diff_x : zhTetFinset t₂ \ {x} = {u₂, y, z} := by
      rw [hSet₂_xyz]; exact hSdiff4_2 u₂ x y z hu₂x.symm hxy hzx.symm
    have hg1_Lx : g₁ ∈ L_x := by
      dsimp only [L_x, lkK, g₁]
      rw [List.mem_map]
      refine ⟨{u₁, y, z}, ?_, hImgTri u₁ y z⟩
      rw [hLkMem K.tets x]
      exact ⟨zhTetFinset t₁, List.mem_map_of_mem ht₁, hSubabc1 hx_in_abc, ht1_diff_x.symm⟩
    have hg2_Lx : g₂ ∈ L_x := by
      dsimp only [L_x, lkK, g₂]
      rw [List.mem_map]
      refine ⟨{u₂, y, z}, ?_, hImgTri u₂ y z⟩
      rw [hLkMem K.tets x]
      exact ⟨zhTetFinset t₂, List.mem_map_of_mem ht₂, hSubabc2 hx_in_abc, ht2_diff_x.symm⟩
    have he'_sub_g1 : e' ⊆ g₁ := Finset.subset_insert _ _
    have he'_sub_g2 : e' ⊆ g₂ := Finset.subset_insert _ _
    have hLxIn : ∀ g : Finset (Fin (K.n + 1)), (g ∈ L_x ∧ e' ⊆ g) ↔ g = g₁ ∨ g = g₂ := by
      intro g
      constructor
      · rintro ⟨hg_Lx, he_sub⟩
        dsimp only [L_x, lkK] at hg_Lx
        obtain ⟨f, hf_lk, rfl⟩ := List.mem_map.mp hg_Lx
        obtain ⟨s, hs_map, hxs, rfl⟩ := (hLkMem K.tets x f).mp hf_lk
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs_map
        have hy'_in : y' ∈ (zhTetFinset t \ {x}).image Fin.castSucc :=
          he_sub (Finset.mem_insert_self _ _)
        have hz'_in : z' ∈ (zhTetFinset t \ {x}).image Fin.castSucc :=
          he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨wy, hwy_s, hwy_eq⟩ := Finset.mem_image.mp hy'_in
        obtain ⟨wz, hwz_s, hwz_eq⟩ := Finset.mem_image.mp hz'_in
        have hyt : y ∈ zhTetFinset t := Finset.sdiff_subset (hInjCS hwy_eq ▸ hwy_s)
        have hzt : z ∈ zhTetFinset t := Finset.sdiff_subset (hInjCS hwz_eq ▸ hwz_s)
        have hSub_t : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
          rw [← hxyz]
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        rcases (hStarIff t ht).mp hSub_t with ht_eq | ht_eq
        · left; rw [ht_eq, ht1_diff_x, hImgTri]
        · right; rw [ht_eq, ht2_diff_x, hImgTri]
      · rintro (rfl | rfl)
        · exact ⟨hg1_Lx, he'_sub_g1⟩
        · exact ⟨hg2_Lx, he'_sub_g2⟩
    have he'_mem : e' ∈ surf2Edges (K.n + 1) L_x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hyz', g₁, hg1_Lx, he'_sub_g1⟩
    have hLinMem : ∀ g : Finset (Fin (K.n + 1)), g ∈ L_in ↔ g = g₁ ∨ g = g₂ := by
      intro g
      dsimp only [L_in]
      rw [List.mem_filter, decide_eq_true_eq]
      exact hLxIn g
    have hEmit_g1 : emit2 g₁ = [{v_last, u₁', z'}, {v_last, u₁', y'}] := by
      dsimp only [emit2, g₁]
      rw [hSdiff3_2 u₁' y' z' hu₁y'.symm hyz', hSdiff3_3 u₁' y' z' hu₁z'.symm hyz'.symm]
    have hEmit_g2 : emit2 g₂ = [{v_last, u₂', z'}, {v_last, u₂', y'}] := by
      dsimp only [emit2, g₂]
      rw [hSdiff3_2 u₂' y' z' hu₂y'.symm hyz', hSdiff3_3 u₂' y' z' hu₂z'.symm hyz'.symm]
    have hEmit1_nd : (emit2 g₁).Nodup := by
      rw [hEmit_g1, List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton]
      intro h
      exact hNeOfSep (mem3_3 v_last u₁' z') (not_mem3 (hNeLast z) hu₁z'.symm hyz'.symm) h
    have hEmit2_nd : (emit2 g₂).Nodup := by
      rw [hEmit_g2, List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton]
      intro h
      exact hNeOfSep (mem3_3 v_last u₂' z') (not_mem3 (hNeLast z) hu₂z'.symm hyz'.symm) h
    have hEmitDisj12 : ∀ h₁ ∈ emit2 g₁, ∀ h₂ ∈ emit2 g₂, h₁ ≠ h₂ := by
      intro h₁ hh₁ h₂ hh₂
      rw [hEmit_g1] at hh₁
      rw [hEmit_g2] at hh₂
      have hu1_in : u₁' ∈ h₁ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh₁
        rcases hh₁ with rfl | rfl <;> exact mem3_2 _ _ _
      have hu1_not : u₁' ∉ h₂ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh₂
        rcases hh₂ with rfl | rfl
        · exact not_mem3 (hNeLast u₁) hu_ne' hu₁z'
        · exact not_mem3 (hNeLast u₁) hu_ne' hu₁y'
      exact hNeOfSep hu1_in hu1_not
    have hFlatNodup : ∀ l : List (Finset (Fin (K.n + 1))),
        l.Nodup → (∀ g ∈ l, g = g₁ ∨ g = g₂) → (l.flatMap emit2).Nodup := by
      intro l hnd hsub
      induction l with
      | nil => exact List.nodup_nil
      | cons hd tl ih =>
        obtain ⟨hhd_not, htl_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.nodup_append]
        have hhd_12 : hd = g₁ ∨ hd = g₂ := hsub hd List.mem_cons_self
        refine ⟨?_, ih htl_nd (fun g hg => hsub g (List.mem_cons_of_mem hd hg)), ?_⟩
        · rcases hhd_12 with rfl | rfl <;> [exact hEmit1_nd; exact hEmit2_nd]
        · intro h₁ hh₁ h₂ hh₂
          obtain ⟨g', hg'_tl, hh₂_g'⟩ := List.mem_flatMap.mp hh₂
          have hne_g : hd ≠ g' := fun hEq => hhd_not (hEq ▸ hg'_tl)
          have hg'_12 : g' = g₁ ∨ g' = g₂ := hsub g' (List.mem_cons_of_mem hd hg'_tl)
          rcases hhd_12 with rfl | rfl <;> rcases hg'_12 with rfl | rfl
          · exact absurd rfl hne_g
          · exact hEmitDisj12 h₁ hh₁ h₂ hh₂_g'
          · exact (hEmitDisj12 h₂ hh₂_g' h₁ hh₁).symm
          · exact absurd rfl hne_g
    have hLxNodup : L_x.Nodup := (hLkNodup K.tets hFC1.2.1 x).map hInjImg
    have hRhsNodup4 : (L_out ++ L_in.flatMap emit2).Nodup := by
      rw [List.nodup_append]
      refine ⟨hLxNodup.filter _, hFlatNodup L_in (hLxNodup.filter _) (fun g hg => (hLinMem g).mp hg), ?_⟩
      intro h₁ hh₁ h₂ hh₂
      have hh₁_Lx : h₁ ∈ L_x := (List.mem_filter.mp hh₁).1
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hh₁_Lx
      obtain ⟨g, _, hh₂_g⟩ := List.mem_flatMap.mp hh₂
      have hv_in_h₂ : v_last ∈ h₂ := by
        dsimp only [emit2] at hh₂_g
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh₂_g
        rcases hh₂_g with rfl | rfl <;> exact Finset.mem_insert_self _ _
      exact fun hEq => hLastNotImg f (hEq ▸ hv_in_h₂)
    have hFlatMem : ∀ h : Finset (Fin (K.n + 1)),
        h ∈ L_in.flatMap emit2 ↔
          h ∈ ([{v_last, u₁', z'}, {v_last, u₁', y'},
                {v_last, u₂', z'}, {v_last, u₂', y'}] : List (Finset (Fin (K.n + 1)))) := by
      intro h
      rw [List.mem_flatMap]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨g, hg_in, hh_g⟩
        rcases (hLinMem g).mp hg_in with rfl | rfl
        · rw [hEmit_g1] at hh_g
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh_g
          rcases hh_g with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rw [hEmit_g2] at hh_g
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh_g
          rcases hh_g with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨g₁, (hLinMem g₁).mpr (Or.inl rfl), hEmit_g1 ▸ List.mem_cons_self⟩
        · exact ⟨g₁, (hLinMem g₁).mpr (Or.inl rfl), hEmit_g1 ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨g₂, (hLinMem g₂).mpr (Or.inr rfl), hEmit_g2 ▸ List.mem_cons_self⟩
        · exact ⟨g₂, (hLinMem g₂).mpr (Or.inr rfl), hEmit_g2 ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩
    have hCones_cur := hConesXYZ x y z hxyz hxy hyz hzx
    rw [hLkKp_eq x']
    refine ⟨hNoBdry_x, he'_mem,
      (List.perm_ext_iff_of_nodup (hLkNodup tets_plus hNodup_tp x') hRhsNodup4).mpr ?_⟩
    intro h
    rw [hLkMem tets_plus x' h, List.mem_append, hFlatMem]
    constructor
    · rintro ⟨s_plus, hs_mem, hx'_in, rfl⟩
      rcases (hCones_cur s_plus).mp hs_mem with ⟨t, ht, hne1, hne2, rfl⟩ | hCone6
      · left
        dsimp only [L_out]
        rw [List.mem_filter, ← hImgSdiff1]
        obtain ⟨wx, hwx_t, hwx_eq⟩ := Finset.mem_image.mp hx'_in
        have hxt : x ∈ zhTetFinset t := hInjCS hwx_eq ▸ hwx_t
        have hInLx : (zhTetFinset t \ {x}).image Fin.castSucc ∈ L_x := by
          dsimp only [L_x, lkK]
          rw [List.mem_map]
          refine ⟨zhTetFinset t \ {x}, ?_, rfl⟩
          rw [hLkMem K.tets x]
          exact ⟨zhTetFinset t, List.mem_map_of_mem ht, hxt, rfl⟩
        refine ⟨hInLx, ?_⟩
        suffices hNotSub : ¬ (e' ⊆ (zhTetFinset t \ {x}).image Fin.castSucc) by
          rw [decide_eq_false hNotSub]; rfl
        intro hSubE
        rcases (hLxIn _).mp ⟨hInLx, hSubE⟩ with hEq1 | hEq2
        · dsimp only [g₁, u₁', y', z'] at hEq1
          rw [← hImgTri u₁ y z] at hEq1
          have hDiffEq : zhTetFinset t \ {x} = {u₁, y, z} := hInjImg hEq1
          have hSub_t : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
            rw [← hxyz]
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hwx | hwy | hwz
            · exact hwx ▸ hxt
            · exact hwy ▸ Finset.sdiff_subset (hDiffEq ▸ mem3_2 u₁ y z)
            · exact hwz ▸ Finset.sdiff_subset (hDiffEq ▸ mem3_3 u₁ y z)
          rcases (hStarIff t ht).mp hSub_t with ht_eq | ht_eq
          · exact hne1 ht_eq
          · exact hne2 ht_eq
        · dsimp only [g₂, u₂', y', z'] at hEq2
          rw [← hImgTri u₂ y z] at hEq2
          have hDiffEq : zhTetFinset t \ {x} = {u₂, y, z} := hInjImg hEq2
          have hSub_t : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
            rw [← hxyz]
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hwx | hwy | hwz
            · exact hwx ▸ hxt
            · exact hwy ▸ Finset.sdiff_subset (hDiffEq ▸ mem3_2 u₂ y z)
            · exact hwz ▸ Finset.sdiff_subset (hDiffEq ▸ mem3_3 u₂ y z)
          rcases (hStarIff t ht).mp hSub_t with ht_eq | ht_eq
          · exact hne1 ht_eq
          · exact hne2 ht_eq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCone6
        rcases hCone6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_in
          rcases hx'_in with h | h | h | h
          · exact hNeLast x h
          · exact hu₁x'.symm h
          · exact hxy' h
          · exact hzx'.symm h
        · right
          rw [hSdiff4_3 v_last u₁' x' z' (hNeLast x) hu₁x'.symm hzx'.symm]
          exact List.mem_cons_self
        · right
          rw [hSdiff4_3 v_last u₁' x' y' (hNeLast x) hu₁x'.symm hxy']
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_in
          rcases hx'_in with h | h | h | h
          · exact hNeLast x h
          · exact hu₂x'.symm h
          · exact hxy' h
          · exact hzx'.symm h
        · right
          rw [hSdiff4_3 v_last u₂' x' z' (hNeLast x) hu₂x'.symm hzx'.symm]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · right
          rw [hSdiff4_3 v_last u₂' x' y' (hNeLast x) hu₂x'.symm hxy']
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rintro (hh_out | hh_in)
      · dsimp only [L_out] at hh_out
        obtain ⟨hh_Lx, hh_ndec⟩ := List.mem_filter.mp hh_out
        have hh_nsub : ¬ (e' ⊆ h) := by
          intro hsub; rw [decide_eq_true hsub] at hh_ndec; cases hh_ndec
        dsimp only [L_x, lkK] at hh_Lx
        obtain ⟨f, hf_lk, rfl⟩ := List.mem_map.mp hh_Lx
        obtain ⟨s, hs_map, hxs, rfl⟩ := (hLkMem K.tets x f).mp hf_lk
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs_map
        have hne1 : t ≠ t₁ := by
          intro ht_eq
          exact hh_nsub (by rw [ht_eq, ht1_diff_x, hImgTri]; exact he'_sub_g1)
        have hne2 : t ≠ t₂ := by
          intro ht_eq
          exact hh_nsub (by rw [ht_eq, ht2_diff_x, hImgTri]; exact he'_sub_g2)
        exact ⟨(zhTetFinset t).image Fin.castSucc,
          (hCones_cur _).mpr (Or.inl ⟨t, ht, hne1, hne2, rfl⟩),
          Finset.mem_image_of_mem Fin.castSucc hxs, hImgSdiff1 _ _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh_in
        rcases hh_in with rfl | rfl | rfl | rfl
        · exact ⟨{v_last, u₁', x', z'},
            (hCones_cur _).mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)),
            mem4_3 _ _ _ _,
            (hSdiff4_3 v_last u₁' x' z' (hNeLast x) hu₁x'.symm hzx'.symm).symm⟩
        · exact ⟨{v_last, u₁', x', y'},
            (hCones_cur _).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
            mem4_3 _ _ _ _,
            (hSdiff4_3 v_last u₁' x' y' (hNeLast x) hu₁x'.symm hxy').symm⟩
        · exact ⟨{v_last, u₂', x', z'},
            (hCones_cur _).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))),
            mem4_3 _ _ _ _,
            (hSdiff4_3 v_last u₂' x' z' (hNeLast x) hu₂x'.symm hzx'.symm).symm⟩
        · exact ⟨{v_last, u₂', x', y'},
            (hCones_cur _).mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))),
            mem4_3 _ _ _ _,
            (hSdiff4_3 v_last u₂' x' y' (hNeLast x) hu₂x'.symm hxy').symm⟩

  have hZeroLastBridge : ∀ (w : Fin (K.n + 1) → ℝ), w v_last = 0 →
      ∀ s : Finset (Fin K.n),
        w ∈ zhSimplexCarrier (K.n + 1) (s.image Fin.castSucc) ↔
          (fun u : Fin K.n => w (Fin.castSucc u)) ∈ zhSimplexCarrier K.n s := by
    intro w hw_last s
    constructor
    · rintro ⟨hw_nn, hw_sum, hw_supp⟩
      refine ⟨fun u => hw_nn (Fin.castSucc u), ?_, ?_⟩
      · have hsum := Fin.sum_univ_castSucc w
        change (∑ i : Fin (K.n + 1), w i) = (∑ u : Fin K.n, w (Fin.castSucc u)) + w v_last at hsum
        linarith
      · intro u hu_not
        refine hw_supp (Fin.castSucc u) ?_
        intro hmem
        obtain ⟨q, hqs, hqu⟩ := Finset.mem_image.mp hmem
        exact hu_not (hInjCS hqu ▸ hqs)
    · rintro ⟨hz_nn, hz_sum, hz_supp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · change 0 ≤ w v_last; linarith
        · intro u; exact hz_nn u
      · rw [Fin.sum_univ_castSucc]
        change (∑ u : Fin K.n, w (Fin.castSucc u)) + w v_last = 1
        linarith
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro _; exact hw_last
        · intro u hu_not
          exact hz_supp u (fun hus => hu_not (Finset.mem_image_of_mem Fin.castSucc hus))
  have hConj5 : ∀ v : Fin K.n, (∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ v ∈ f_b) →
      v ∉ ({a, b, c, u₁, u₂} : Finset (Fin K.n)) ∧
      K_plus.closedStar (Fin.castSucc v) ∩ K_plus.bdryCarrier =
        {w : Fin (K.n + 1) → ℝ | ∃ f_plus : Finset (Fin (K.n + 1)),
          K_plus.isBdryFace f_plus ∧ Fin.castSucc v ∈ f_plus ∧
          w ∈ zhSimplexCarrier (K.n + 1) f_plus} := by
    intro v hExBdry
    obtain ⟨f_b₀, hf_b₀, hv_fb₀⟩ := hExBdry
    have hv_not5 : v ∉ ({a, b, c, u₁, u₂} : Finset (Fin K.n)) := by
      intro hv5
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv5
      rcases hv5 with hva | hvb | hvc | hvu1 | hvu2
      · exact hNoBdry t₁ ht₁ hSubabc1 a (hSubabc1 (mem3_1 a b c)) f_b₀ hf_b₀ (hva ▸ hv_fb₀)
      · exact hNoBdry t₁ ht₁ hSubabc1 b (hSubabc1 (mem3_2 a b c)) f_b₀ hf_b₀ (hvb ▸ hv_fb₀)
      · exact hNoBdry t₁ ht₁ hSubabc1 c (hSubabc1 (mem3_3 a b c)) f_b₀ hf_b₀ (hvc ▸ hv_fb₀)
      · exact hNoBdry t₁ ht₁ hSubabc1 u₁ (hSet₁ ▸ Finset.mem_insert_self _ _) f_b₀ hf_b₀ (hvu1 ▸ hv_fb₀)
      · exact hNoBdry t₂ ht₂ hSubabc2 u₂ (hSet₂ ▸ Finset.mem_insert_self _ _) f_b₀ hf_b₀ (hvu2 ▸ hv_fb₀)
    refine ⟨hv_not5, ?_⟩
    change {w : Fin (K.n + 1) → ℝ |
        ∃ t_plus ∈ tets_plus,
          Fin.castSucc v ∈ @zhTetFinset (K.n + 1) t_plus ∧
          w ∈ zhSimplexCarrier (K.n + 1) (@zhTetFinset (K.n + 1) t_plus)} ∩
      {w : Fin (K.n + 1) → ℝ |
        ∃ g_plus : Finset (Fin (K.n + 1)),
          K_plus.isBdryFace g_plus ∧ w ∈ zhSimplexCarrier (K.n + 1) g_plus} =
      {w : Fin (K.n + 1) → ℝ | ∃ f_plus : Finset (Fin (K.n + 1)),
        K_plus.isBdryFace f_plus ∧ Fin.castSucc v ∈ f_plus ∧
        w ∈ zhSimplexCarrier (K.n + 1) f_plus}
    ext w
    constructor
    · rintro ⟨⟨t_plus, ht_p, hv'_tp, hw_tp⟩, ⟨g_plus, hg_p, hw_gp⟩⟩
      have hs_mem : @zhTetFinset (K.n + 1) t_plus ∈ tets_plus.map (@zhTetFinset (K.n + 1)) :=
        List.mem_map_of_mem ht_p
      have hUntouched : ∃ t ∈ K.tets,
          @zhTetFinset (K.n + 1) t_plus = (zhTetFinset t).image Fin.castSucc := by
        rcases (hConesABC (@zhTetFinset (K.n + 1) t_plus)).mp hs_mem with
          ⟨t, ht, _, _, hEq⟩ | hCone6
        · exact ⟨t, ht, hEq⟩
        · exfalso
          have hv_not_a : v ≠ a := fun h => hv_not5 (h ▸ Finset.mem_insert_self _ _)
          have hv_not_b : v ≠ b := fun h => hv_not5 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hv_not_c : v ≠ c := fun h => hv_not5 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          have hv_not_u1 : v ≠ u₁ := fun h => hv_not5 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
          have hv_not_u2 : v ≠ u₂ := fun h => hv_not5 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hCone6
          rcases hCone6 with hEq | hEq | hEq | hEq | hEq | hEq
          · rw [hEq] at hv'_tp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_tp
            rcases hv'_tp with h | h | h | h
            · exact hNeLast v h
            · exact hv_not_u1 (hInjCS h)
            · exact hv_not_b (hInjCS h)
            · exact hv_not_c (hInjCS h)
          · rw [hEq] at hv'_tp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_tp
            rcases hv'_tp with h | h | h | h
            · exact hNeLast v h
            · exact hv_not_u1 (hInjCS h)
            · exact hv_not_a (hInjCS h)
            · exact hv_not_c (hInjCS h)
          · rw [hEq] at hv'_tp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_tp
            rcases hv'_tp with h | h | h | h
            · exact hNeLast v h
            · exact hv_not_u1 (hInjCS h)
            · exact hv_not_a (hInjCS h)
            · exact hv_not_b (hInjCS h)
          · rw [hEq] at hv'_tp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_tp
            rcases hv'_tp with h | h | h | h
            · exact hNeLast v h
            · exact hv_not_u2 (hInjCS h)
            · exact hv_not_b (hInjCS h)
            · exact hv_not_c (hInjCS h)
          · rw [hEq] at hv'_tp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_tp
            rcases hv'_tp with h | h | h | h
            · exact hNeLast v h
            · exact hv_not_u2 (hInjCS h)
            · exact hv_not_a (hInjCS h)
            · exact hv_not_c (hInjCS h)
          · rw [hEq] at hv'_tp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_tp
            rcases hv'_tp with h | h | h | h
            · exact hNeLast v h
            · exact hv_not_u2 (hInjCS h)
            · exact hv_not_a (hInjCS h)
            · exact hv_not_b (hInjCS h)
      obtain ⟨t, ht, hEq_tp⟩ := hUntouched
      rw [hEq_tp] at hv'_tp hw_tp
      obtain ⟨vz, hvz_t, hvz_eq⟩ := Finset.mem_image.mp hv'_tp
      have hv_t : v ∈ zhTetFinset t := hInjCS hvz_eq ▸ hvz_t
      have hw_last : w v_last = 0 := hw_tp.2.2 v_last (hLastNotImg (zhTetFinset t))
      let z : Fin K.n → ℝ := fun u => w (Fin.castSucc u)
      have hz_t : z ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
        (hZeroLastBridge w hw_last (zhTetFinset t)).mp hw_tp
      have hz_star : z ∈ K.closedStar v := ⟨t, ht, hv_t, hz_t⟩
      obtain ⟨g, hg_b, rfl⟩ := (hBdryIff g_plus).mp hg_p
      have hz_g : z ∈ zhSimplexCarrier K.n g :=
        (hZeroLastBridge w hw_last g).mp hw_gp
      have hz_bdry : z ∈ K.bdryCarrier := ⟨g, hg_b, hz_g⟩
      have hBdryStar_K := ((hFC1.2.2.2.2.2.2 v).2 ⟨f_b₀, hf_b₀, hv_fb₀⟩).2.2
      have hz_mem : z ∈ K.closedStar v ∩ K.bdryCarrier := ⟨hz_star, hz_bdry⟩
      rw [hBdryStar_K] at hz_mem
      obtain ⟨f, hf_b, hv_f, hz_f⟩ := hz_mem
      exact ⟨f.image Fin.castSucc, (hBdryIff _).mpr ⟨f, hf_b, rfl⟩,
        Finset.mem_image_of_mem Fin.castSucc hv_f,
        (hZeroLastBridge w hw_last f).mpr hz_f⟩
    · rintro ⟨f_plus, hf_p, hv'_fp, hw_fp⟩
      refine ⟨?_, ⟨f_plus, hf_p, hw_fp⟩⟩
      have hlen1 : (tets_plus.filter (fun t_p => decide (f_plus ⊆ @zhTetFinset (K.n + 1) t_p))).length = 1 :=
        hf_p.2
      cases hfl : tets_plus.filter (fun t_p => decide (f_plus ⊆ @zhTetFinset (K.n + 1) t_p)) with
      | nil =>
        rw [hfl] at hlen1
        contradiction
      | cons t_plus rest =>
        have ht_mem : t_plus ∈ tets_plus.filter (fun t_p => decide (f_plus ⊆ @zhTetFinset (K.n + 1) t_p)) := by
          rw [hfl]; exact List.mem_cons_self
        obtain ⟨ht_p, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
        have hf_sub : f_plus ⊆ @zhTetFinset (K.n + 1) t_plus := of_decide_eq_true hf_sub_dec
        exact ⟨t_plus, ht_p, hf_sub hv'_fp,
          ⟨hw_fp.1, hw_fp.2.1, fun i hi => hw_fp.2.2 i (fun h => hi (hf_sub h))⟩⟩

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5⟩


theorem pecs_stage1_interior_stellar_fullness : (∀ (K : ZHCombMan3)
       (Q : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
       (a b : Fin K.n),
      IsFC1CombMan3 K →
      (∀ t ∈ Q, t ∈ K.tets) →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      (∀ t ∈ Q, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t)) →
      let K' := fc1iMidBisect K a b
      let Q' := Q.map (pbtcMapTet Fin.castSucc)
      let π_ab := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      IsFC1CombMan3 K' ∧
      Set.InjOn π_ab K'.carrier ∧
      π_ab '' K'.carrier = K.carrier ∧
      π_ab '' K'.bdryCarrier = K.bdryCarrier ∧
      (∀ t' ∈ Q', t' ∈ K'.tets) ∧
      π_ab '' {w' : Fin K'.n → ℝ |
          ∃ t' ∈ K'.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
        {w : Fin K.n → ℝ |
          ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} ∧
      (∀ i : Fin K.n, π_ab (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
      π_ab (Pi.single (Fin.last K.n) 1) =
        (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) →
    ∀ (K₀ : ZHCombMan3)
      (Q_buf : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)),
      IsFC1CombMan3 K₀ →
      (∀ t ∈ Q_buf, t ∈ K₀.tets) →
      (∀ t ∈ Q_buf, ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f) →
      ∃ (K₁ : ZHCombMan3)
        (ι₁ : Fin K₀.n → Fin K₁.n)
        (π₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
        Function.Injective ι₁ ∧
        (∀ v : Fin K₀.n, π₁ (Pi.single (ι₁ v) 1) = Pi.single v 1) ∧
        IsFC1CombMan3 K₁ ∧
        Set.InjOn π₁ K₁.carrier ∧
        π₁ '' K₁.carrier = K₀.carrier ∧
        π₁ '' K₁.bdryCarrier = K₀.bdryCarrier ∧
        (∀ t ∈ Q_buf, pbtcMapTet ι₁ t ∈ K₁.tets) ∧
        π₁ '' {w : Fin K₁.n → ℝ |
            ∃ t' ∈ K₁.tets, t' ∉ Q_buf.map (pbtcMapTet ι₁) ∧
              w ∈ zhSimplexCarrier K₁.n (zhTetFinset t')} =
          {w : Fin K₀.n → ℝ |
            ∃ t ∈ K₀.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)} ∧
        (∀ w ∈ K₁.carrier,
          ∑ x ∈ Finset.univ.filter (fun x : Fin K₁.n =>
            ∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, x = ι₁ v_q), w x = 1 →
          ∃ t_q ∈ Q_buf, w ∈ zhSimplexCarrier K₁.n (zhTetFinset (pbtcMapTet ι₁ t_q))) :=
by
  have hOriModel5 : ∀ m₁ ∈ ([(4, 1, 2, 3), (0, 4, 2, 3), (0, 1, 4, 3), (0, 1, 2, 4)] :
        List (Fin 5 × Fin 5 × Fin 5 × Fin 5)),
      ∀ m₂ ∈ ([(4, 1, 2, 3), (0, 4, 2, 3), (0, 1, 4, 3), (0, 1, 2, 4)] :
        List (Fin 5 × Fin 5 × Fin 5 × Fin 5)),
      m₁ ≠ m₂ → ∀ i j l : Fin 5,
        ¬ (zhTetHasOrientedFace m₁ i j l = true ∧ zhTetHasOrientedFace m₂ i j l = true) := by
    decide
  classical
  intro hEdgeStep K₀ Q_buf hFC1_0 hQ_sub_0 hQ_int_0

  
  
  
  have hTetStep :
      ∀ (K : ZHCombMan3)
        (Q : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
        (t_star : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        IsFC1CombMan3 K →
        (∀ t ∈ Q, t ∈ K.tets) →
        t_star ∈ K.tets →
        t_star ∉ Q →
        (∀ v ∈ zhTetFinset t_star, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) →
        let K' : ZHCombMan3 := {
          n := K.n + 1
          tets := K.tets.flatMap (fun t =>
            if t = t_star then
              [rimMapTet (rimSubst K.n t.1) t,
               rimMapTet (rimSubst K.n t.2.1) t,
               rimMapTet (rimSubst K.n t.2.2.1) t,
               rimMapTet (rimSubst K.n t.2.2.2) t]
            else
              [rimMapTet Fin.castSucc t])
        }
        let Q' := Q.map (pbtcMapTet Fin.castSucc)
        let π_tet := rimSubdivIncl K.n (zhTetFinset t_star)
        IsFC1CombMan3 K' ∧
        Set.InjOn π_tet K'.carrier ∧
        π_tet '' K'.carrier = K.carrier ∧
        π_tet '' K'.bdryCarrier = K.bdryCarrier ∧
        (∀ t' ∈ Q', t' ∈ K'.tets) ∧
        π_tet '' {w' : Fin K'.n → ℝ |
            ∃ t' ∈ K'.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
          {w : Fin K.n → ℝ |
            ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} ∧
        (∀ i : Fin K.n, π_tet (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
        π_tet (Pi.single (Fin.last K.n) 1) = simpBarycenter K.n (zhTetFinset t_star) := by
    intro K Q t_star hFC1 hQ ht_star ht_not_Q hInt_star K' Q' π_tet
    let a : Fin K.n := t_star.1
    let b : Fin K.n := t_star.2.1
    let c : Fin K.n := t_star.2.2.1
    let d : Fin K.n := t_star.2.2.2
    let σ : Finset (Fin K.n) := zhTetFinset t_star
    let b_last : Fin (K.n + 1) := Fin.last K.n
    have hb_ne : ∀ u : Fin K.n, Fin.castSucc u ≠ b_last := Fin.castSucc_ne_last
    have hb_ne_symm : ∀ u : Fin K.n, b_last ≠ Fin.castSucc u := fun u => (Fin.castSucc_ne_last u).symm
    have hσ_def : σ = {a, b, c, d} := rfl
    have hσ_card : σ.card = 4 := hFC1.2.2.1 t_star ht_star
    have hCard3_le : ∀ x y z : Fin K.n, ({x, y, z} : Finset (Fin K.n)).card ≤ 3 := by
      intro x y z
      calc ({x, y, z} : Finset (Fin K.n)).card
          ≤ ({y, z} : Finset (Fin K.n)).card + 1 := Finset.card_insert_le x {y, z}
        _ ≤ ({z} : Finset (Fin K.n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le y {z}) 1
        _ = 3 := by simp
    have hab : a ≠ b := by
      intro h
      have hEq : σ = {b, c, d} := by ext u; simp [hσ_def, h]
      have hle := hCard3_le b c d; rw [← hEq, hσ_card] at hle; omega
    have hac : a ≠ c := by
      intro h
      have hEq : σ = {b, c, d} := by ext u; simp [hσ_def, h]
      have hle := hCard3_le b c d; rw [← hEq, hσ_card] at hle; omega
    have had : a ≠ d := by
      intro h
      have hEq : σ = {b, c, d} := by ext u; simp [hσ_def, h]
      have hle := hCard3_le b c d; rw [← hEq, hσ_card] at hle; omega
    have hbc : b ≠ c := by
      intro h
      have hEq : σ = {a, c, d} := by ext u; simp [hσ_def, h]
      have hle := hCard3_le a c d; rw [← hEq, hσ_card] at hle; omega
    have hbd : b ≠ d := by
      intro h
      have hEq : σ = {a, c, d} := by ext u; simp [hσ_def, h]
      have hle := hCard3_le a c d; rw [← hEq, hσ_card] at hle; omega
    have hcd : c ≠ d := by
      intro h
      have hEq : σ = {a, b, d} := by ext u; simp [hσ_def, h]
      have hle := hCard3_le a b d; rw [← hEq, hσ_card] at hle; omega
    have hNodup4 : ([a, b, c, d] : List (Fin K.n)).Nodup := by
      simp [hab, hac, had, hbc, hbd, hcd]

    have hNodup_map : (K.tets.map zhTetFinset).Nodup := hFC1.2.1
    have hNodup_tets : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_map
    have hTetInj : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
      (List.nodup_map_iff_inj_on hNodup_tets).mp hNodup_map
    have hSubStarIff : ∀ t ∈ K.tets, σ ⊆ zhTetFinset t ↔ t = t_star := by
      intro t ht
      constructor
      · intro hsub
        have hEq : σ = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hσ_card, hFC1.2.2.1 t ht])
        exact hTetInj t ht t_star ht_star hEq.symm
      · rintro rfl; exact Finset.Subset.refl _

    have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    have hInjSubst : ∀ x : Fin K.n, Function.Injective (rimSubst K.n x) := by
      intro x u v huv
      dsimp [rimSubst] at huv
      split_ifs at huv with hux hvx
      · exact hux.trans hvx.symm
      · exact False.elim (Fin.castSucc_ne_last v huv.symm)
      · exact False.elim (Fin.castSucc_ne_last u huv)
      · exact hInjCS huv
    have hMapFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
        (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
        zhTetFinset (rimMapTet g t) = (zhTetFinset t).image g := by
      intro m₁ m₂ g t; ext w; simp [zhTetFinset, rimMapTet]
    have hChildFinset : ∀ x ∈ σ,
        σ.image (rimSubst K.n x) = insert b_last ((σ \ {x}).image Fin.castSucc) := by
      intro x hx
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, rimSubst]
      constructor
      · rintro ⟨u, hu, hEq⟩
        by_cases hux : u = x
        · rw [if_pos hux] at hEq; exact Or.inl hEq.symm
        · rw [if_neg hux] at hEq; exact Or.inr ⟨u, ⟨hu, hux⟩, hEq⟩
      · rintro (rfl | ⟨u, ⟨hu, hux⟩, rfl⟩)
        · exact ⟨x, hx, if_pos rfl⟩
        · exact ⟨u, hu, if_neg hux⟩
    have hCastInChild : ∀ x ∈ σ, ∀ y : Fin K.n,
        Fin.castSucc y ∈ σ.image (rimSubst K.n x) ↔ y ∈ σ ∧ y ≠ x := by
      intro x hx y
      rw [hChildFinset x hx]
      simp only [Finset.mem_insert, hb_ne, false_or, Finset.mem_image,
        Finset.mem_sdiff, Finset.mem_singleton, Fin.castSucc_inj, exists_eq_right]
    have hLastInChild : ∀ x ∈ σ, b_last ∈ σ.image (rimSubst K.n x) := by
      intro x hx; rw [hChildFinset x hx]; exact Finset.mem_insert_self _ _
    have hLastNotInCS : ∀ s : Finset (Fin K.n), b_last ∉ s.image Fin.castSucc := by
      intro s hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
      exact Fin.castSucc_ne_last u hu
    have hChildInjOn : ∀ x ∈ σ, ∀ y ∈ σ,
        σ.image (rimSubst K.n x) = σ.image (rimSubst K.n y) → x = y := by
      intro x hx y hy hEq
      by_contra hxy
      have h1 : Fin.castSucc y ∈ σ.image (rimSubst K.n x) :=
        (hCastInChild x hx y).mpr ⟨hy, Ne.symm hxy⟩
      rw [hEq, hCastInChild y hy y] at h1
      exact h1.2 rfl

    let emit : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
        List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
      fun t =>
        if t = t_star then
          [rimMapTet (rimSubst K.n t.1) t,
           rimMapTet (rimSubst K.n t.2.1) t,
           rimMapTet (rimSubst K.n t.2.2.1) t,
           rimMapTet (rimSubst K.n t.2.2.2) t]
        else
          [rimMapTet Fin.castSucc t]
    have hK'_tets : K'.tets = K.tets.flatMap emit := rfl
    have hEmit_star : emit t_star = [a, b, c, d].map (fun x => rimMapTet (rimSubst K.n x) t_star) := by
      simp [emit, a, b, c, d]
    have hMemList4_iff : ∀ x : Fin K.n, x ∈ ([a, b, c, d] : List (Fin K.n)) ↔ x ∈ σ := by
      intro x; simp [hσ_def]

    
    have hC1 : K'.tets ≠ [] := by
      intro hNil
      have hmem : rimMapTet (rimSubst K.n a) t_star ∈ K'.tets := by
        rw [hK'_tets]
        exact List.mem_flatMap.mpr ⟨t_star, ht_star, by simp [emit, a]⟩
      rw [hNil] at hmem
      exact List.not_mem_nil hmem

    
    have hC2 : (K'.tets.map zhTetFinset).Nodup := by
      rw [hK'_tets, List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t _
        by_cases hts : t = t_star
        · subst t
          rw [hEmit_star, List.map_map]
          refine (List.nodup_map_iff_inj_on hNodup4).mpr ?_
          intro x hx y hy hEq
          dsimp [Function.comp] at hEq
          rw [hMapFinset, hMapFinset] at hEq
          exact hChildInjOn x ((hMemList4_iff x).mp hx) y ((hMemList4_iff y).mp hy) hEq
        · simp [emit, hts]
      · have hPW_sets : List.Pairwise (fun t₁ t₂ => zhTetFinset t₁ ≠ zhTetFinset t₂) K.tets :=
          List.pairwise_map.mp hNodup_map
        refine hPW_sets.imp ?_
        intro t₁ t₂ hSetNe s hs₁ hs₂
        dsimp at hs₁ hs₂
        have hne : t₁ ≠ t₂ := fun h => hSetNe (h ▸ rfl)
        by_cases h1 : t₁ = t_star
        · subst t₁
          have h2 : t₂ ≠ t_star := hne.symm
          rw [hEmit_star, List.map_map] at hs₁
          rcases List.mem_map.mp hs₁ with ⟨x, hx, hEq₁⟩
          dsimp [Function.comp] at hEq₁
          simp only [emit, if_neg h2, List.map_cons, List.map_nil, List.mem_singleton,
            hMapFinset] at hs₂
          have hb1 : b_last ∈ σ.image (rimSubst K.n x) :=
            hLastInChild x ((hMemList4_iff x).mp hx)
          rw [← hMapFinset (rimSubst K.n x) t_star, hEq₁, hs₂] at hb1
          exact hLastNotInCS (zhTetFinset t₂) hb1
        · by_cases h2 : t₂ = t_star
          · subst t₂
            rw [hEmit_star, List.map_map] at hs₂
            rcases List.mem_map.mp hs₂ with ⟨x, hx, hEq₂⟩
            dsimp [Function.comp] at hEq₂
            simp only [emit, if_neg h1, List.map_cons, List.map_nil, List.mem_singleton,
              hMapFinset] at hs₁
            have hb2 : b_last ∈ σ.image (rimSubst K.n x) :=
              hLastInChild x ((hMemList4_iff x).mp hx)
            rw [← hMapFinset (rimSubst K.n x) t_star, hEq₂, hs₁] at hb2
            exact hLastNotInCS (zhTetFinset t₁) hb2
          · simp only [emit, if_neg h1, if_neg h2, List.map_cons, List.map_nil,
              List.mem_singleton, hMapFinset] at hs₁ hs₂
            have hImgEq : (zhTetFinset t₁).image Fin.castSucc = (zhTetFinset t₂).image Fin.castSucc :=
              hs₁.symm.trans hs₂
            exact hSetNe (Finset.image_injective hInjCS hImgEq)

    
    have hC3 : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := by
      intro t' ht'
      rw [hK'_tets, List.mem_flatMap] at ht'
      rcases ht' with ⟨t, ht, ht'_em⟩
      by_cases hts : t = t_star
      · subst t
        rw [hEmit_star] at ht'_em
        rcases List.mem_map.mp ht'_em with ⟨x, _, rfl⟩
        rw [hMapFinset, Finset.card_image_of_injective _ (hInjSubst x)]
        exact hσ_card
      · simp only [emit, if_neg hts, List.mem_singleton] at ht'_em
        subst t'
        rw [hMapFinset, Finset.card_image_of_injective _ hInjCS]
        exact hFC1.2.2.1 t ht

    
    have hC4 : ∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t' := by
      intro v'
      refine Fin.lastCases ?_ ?_ v'
      · refine ⟨rimMapTet (rimSubst K.n a) t_star, ?_, ?_⟩
        · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t_star, ht_star, by simp [emit, a]⟩
        · rw [hMapFinset]; exact hLastInChild a (by simp [hσ_def])
      · intro v
        obtain ⟨t, ht, hv_t⟩ := hFC1.2.2.2.1 v
        by_cases hts : t = t_star
        · subst t
          by_cases hva : v = a
          · subst v
            refine ⟨rimMapTet (rimSubst K.n b) t_star, ?_, ?_⟩
            · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t_star, ht_star, by simp [emit, b]⟩
            · rw [hMapFinset, hCastInChild b (by simp [hσ_def])]; exact ⟨hv_t, hab⟩
          · refine ⟨rimMapTet (rimSubst K.n a) t_star, ?_, ?_⟩
            · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t_star, ht_star, by simp [emit, a]⟩
            · rw [hMapFinset, hCastInChild a (by simp [hσ_def])]; exact ⟨hv_t, hva⟩
        · refine ⟨rimMapTet Fin.castSucc t, ?_, ?_⟩
          · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hts]⟩
          · rw [hMapFinset]; exact Finset.mem_image_of_mem _ hv_t

    
    have hLenFilterEqSum : ∀ {α : Type} (L : List α) (P : α → Bool),
        (L.filter P).length = (L.map (fun x => if P x then 1 else 0)).sum := by
      intro α L P
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases P hd <;> simp [ih] <;> omega

    have hSumPointMass : ∀ {α : Type} [DecidableEq α] (L : List α) (x₀ : α) (k : ℕ),
        L.Nodup → x₀ ∈ L → (L.map (fun x => if x = x₀ then k else 0)).sum = k := by
      intro α _ L x₀ k hnd hx₀
      induction L with
      | nil => exact False.elim (List.not_mem_nil hx₀)
      | cons hd tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨hhd_not, hnd_tl⟩
        rcases List.mem_cons.mp hx₀ with hEq | hx_tl
        · rw [hEq]
          simp only [List.map_cons, ↓reduceIte, List.sum_cons]
          have hZero : (tl.map (fun x => if x = hd then k else 0)).sum = 0 := by
            refine List.sum_eq_zero ?_
            intro m hm
            rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
            have hne : x ≠ hd := fun h => hhd_not (h ▸ hx)
            simp [hne]
          rw [hZero, add_zero]
        · have hne : hd ≠ x₀ := fun h => hhd_not (h ▸ hx_tl)
          simp only [List.map_cons, if_neg hne, List.sum_cons, zero_add]
          exact ih hnd_tl hx_tl

    have hPullCSFinset : ∀ (s' : Finset (Fin (K.n + 1))), b_last ∉ s' →
        ∃ s : Finset (Fin K.n), s' = s.image Fin.castSucc ∧ s.card = s'.card := by
      intro s' hb_not
      have hsub : s' ⊆ Finset.univ.image Fin.castSucc := by
        intro w
        refine Fin.lastCases ?_ ?_ w
        · intro hw; exact False.elim (hb_not hw)
        · intro u _; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      rcases Finset.subset_image_iff.mp hsub with ⟨s, _, rfl⟩
      exact ⟨s, rfl, (Finset.card_image_of_injective s hInjCS).symm⟩

    
    have hCountNoLast : ∀ (f : Finset (Fin K.n)), f.card = 3 →
        (K'.tets.filter (fun t' => decide (f.image Fin.castSucc ⊆ zhTetFinset t'))).length =
        (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      intro f hf_card
      let f' := f.image Fin.castSucc
      rw [hK'_tets, List.filter_flatMap, List.length_flatMap, hLenFilterEqSum K.tets]
      congr 1
      refine List.map_congr_left ?_
      intro t _
      by_cases hts : t = t_star
      · subst t
        rw [hEmit_star, List.filter_map, List.length_map, hLenFilterEqSum]
        have hSubChild : ∀ x ∈ σ,
            (f' ⊆ zhTetFinset (rimMapTet (rimSubst K.n x) t_star)) ↔ (f ⊆ σ ∧ x ∉ f) := by
          intro x hx
          rw [hMapFinset, hChildFinset x hx]
          constructor
          · intro hsub
            have hsub' : f' ⊆ (σ \ {x}).image Fin.castSucc := by
              intro w hw
              have h1 := hsub hw
              rcases Finset.mem_insert.mp h1 with rfl | h2
              · exfalso; exact hLastNotInCS f hw
              · exact h2
            have hsub0 : f ⊆ σ \ {x} := (Finset.image_subset_image_iff hInjCS).mp hsub'
            refine ⟨fun u hu => (Finset.mem_sdiff.mp (hsub0 hu)).1, ?_⟩
            intro hxf
            exact (Finset.mem_sdiff.mp (hsub0 hxf)).2 (Finset.mem_singleton_self x)
          · rintro ⟨hfσ, hx_not⟩
            have hsub0 : f ⊆ σ \ {x} := by
              intro u hu
              exact Finset.mem_sdiff.mpr ⟨hfσ hu, Finset.notMem_singleton.mpr (fun h => hx_not (h ▸ hu))⟩
            exact Finset.Subset.trans ((Finset.image_subset_image_iff hInjCS).mpr hsub0)
              (Finset.subset_insert _ _)
        dsimp only [Function.comp]
        change ([a, b, c, d].map (fun x =>
            if decide (f' ⊆ zhTetFinset (rimMapTet (rimSubst K.n x) t_star)) then 1 else 0)).sum =
          if decide (f ⊆ σ) then 1 else 0
        by_cases hfσ : f ⊆ σ
        · have hCardDiff : (σ \ f).card = 1 := by
            rw [Finset.card_sdiff_of_subset hfσ, hσ_card, hf_card]
          rcases Finset.card_eq_one.mp hCardDiff with ⟨x₀, hx₀_eq⟩
          have hx₀_in : x₀ ∈ σ :=
            (Finset.mem_sdiff.mp (hx₀_eq ▸ Finset.mem_singleton_self x₀)).1
          have hx₀_list : x₀ ∈ ([a, b, c, d] : List (Fin K.n)) := (hMemList4_iff x₀).mpr hx₀_in
          have hCongr : ([a, b, c, d].map (fun x =>
              if (decide (f' ⊆ zhTetFinset (rimMapTet (rimSubst K.n x) t_star))) then 1 else 0)) =
              ([a, b, c, d].map (fun x => if x = x₀ then 1 else 0)) := by
            refine List.map_congr_left ?_
            intro x hx_l
            have hx_σ : x ∈ σ := (hMemList4_iff x).mp hx_l
            have hIff : (f' ⊆ zhTetFinset (rimMapTet (rimSubst K.n x) t_star)) ↔ x = x₀ := by
              rw [hSubChild x hx_σ]
              constructor
              · rintro ⟨_, hx_nf⟩
                have hmem : x ∈ σ \ f := Finset.mem_sdiff.mpr ⟨hx_σ, hx_nf⟩
                rwa [hx₀_eq, Finset.mem_singleton] at hmem
              · intro hx_eq
                subst hx_eq
                refine ⟨hfσ, ?_⟩
                have hmem : x ∈ σ \ f := hx₀_eq ▸ Finset.mem_singleton_self x
                exact (Finset.mem_sdiff.mp hmem).2
            simp [hIff]
          have hDecTrue : (decide (f ⊆ σ) = true) := decide_eq_true hfσ
          rw [hCongr, hSumPointMass [a, b, c, d] x₀ 1 hNodup4 hx₀_list, if_pos hDecTrue]
        · have hDecFalse : ¬ (decide (f ⊆ σ) = true) := by simp [hfσ]
          rw [if_neg hDecFalse]
          refine List.sum_eq_zero ?_
          intro m hm
          rcases List.mem_map.mp hm with ⟨x, hx_l, rfl⟩
          have hx_σ : x ∈ σ := (hMemList4_iff x).mp hx_l
          have hFalse : ¬ (f' ⊆ zhTetFinset (rimMapTet (rimSubst K.n x) t_star)) := by
            rw [hSubChild x hx_σ]; exact fun h => hfσ h.1
          simp [hFalse]
      · simp only [emit, if_neg hts, List.filter_cons, List.filter_nil, hMapFinset,
          Finset.image_subset_image_iff hInjCS]
        by_cases hsub : f ⊆ zhTetFinset t <;> simp [hsub]

    
    have hCountWithLast : ∀ (f' : Finset (Fin (K.n + 1))), f'.card = 3 → b_last ∈ f' →
        (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
      intro f' hf'_card hb_in hex
      let e' := f'.erase b_last
      have hb_not_e' : b_last ∉ e' := Finset.notMem_erase b_last f'
      have hf'_ins : f' = insert b_last e' := (Finset.insert_erase hb_in).symm
      have he'_card : e'.card = 2 := by
        have h1 : e'.card = f'.card - 1 := Finset.card_erase_of_mem hb_in
        rw [h1, hf'_card]
      obtain ⟨e, he_eq, he_card⟩ := hPullCSFinset e' hb_not_e'
      have he_card2 : e.card = 2 := he_card.trans he'_card
      
      have he_sub_σ : e ⊆ σ := by
        rcases hex with ⟨t', ht', hsub'⟩
        rw [hK'_tets, List.mem_flatMap] at ht'
        rcases ht' with ⟨t, _, ht'_em⟩
        by_cases hts : t = t_star
        · subst t
          rw [hEmit_star] at ht'_em
          rcases List.mem_map.mp ht'_em with ⟨x, hx_l, rfl⟩
          have hx_σ : x ∈ σ := (hMemList4_iff x).mp hx_l
          rw [hMapFinset, hChildFinset x hx_σ] at hsub'
          intro u hu
          have hu_in : Fin.castSucc u ∈ f' := by
            rw [hf'_ins, he_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
          rcases Finset.mem_insert.mp (hsub' hu_in) with hEqLast | hInImg
          · exact False.elim (Fin.castSucc_ne_last u hEqLast)
          · rcases Finset.mem_image.mp hInImg with ⟨v, hv_sdiff, hv_eq⟩
            exact hInjCS hv_eq ▸ (Finset.mem_sdiff.mp hv_sdiff).1
        · simp only [emit, if_neg hts, List.mem_singleton] at ht'_em
          subst t'
          exfalso
          rw [hMapFinset] at hsub'
          exact hLastNotInCS (zhTetFinset t) (hsub' hb_in)
      have hDiff2 : (σ \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset he_sub_σ, hσ_card, he_card2]
      rcases Finset.card_eq_two.mp hDiff2 with ⟨u₁, u₂, hu_ne, hu_eq⟩
      have hu₁_sd : u₁ ∈ σ \ e := by rw [hu_eq]; simp
      have hu₂_sd : u₂ ∈ σ \ e := by rw [hu_eq]; simp
      have hu₁_σ : u₁ ∈ σ := (Finset.mem_sdiff.mp hu₁_sd).1
      have hu₂_σ : u₂ ∈ σ := (Finset.mem_sdiff.mp hu₂_sd).1
      rw [hK'_tets, List.filter_flatMap, List.length_flatMap]
      have hCongrTets : K.tets.map (fun t =>
          ((emit t).filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length) =
          K.tets.map (fun t => if t = t_star then 2 else 0) := by
        refine List.map_congr_left ?_
        intro t _
        by_cases hts : t = t_star
        · subst t
          rw [if_pos rfl, hEmit_star, List.filter_map, List.length_map, hLenFilterEqSum]
          have hSubChildE : ∀ x ∈ σ,
              (f' ⊆ zhTetFinset (rimMapTet (rimSubst K.n x) t_star)) ↔ (x = u₁ ∨ x = u₂) := by
            intro x hx
            rw [hf'_ins, he_eq, hMapFinset, hChildFinset x hx]
            constructor
            · intro hsub
              have hx_not_e : x ∉ e := by
                intro hxe
                have hmem : Fin.castSucc x ∈ insert b_last (e.image Fin.castSucc) :=
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxe)
                rcases Finset.mem_insert.mp (hsub hmem) with hL | hR
                · exact Fin.castSucc_ne_last x hL
                · rcases Finset.mem_image.mp hR with ⟨w, hw_sd, hw_eq⟩
                  exact (Finset.mem_sdiff.mp hw_sd).2 (Finset.mem_singleton.mpr (hInjCS hw_eq))
              have hmem_sd : x ∈ σ \ e := Finset.mem_sdiff.mpr ⟨hx, hx_not_e⟩
              rw [hu_eq] at hmem_sd
              simpa using hmem_sd
            · intro hxu
              have hx_sd : x ∈ σ \ e := by rw [hu_eq]; simpa using hxu
              have hx_not_e : x ∉ e := (Finset.mem_sdiff.mp hx_sd).2
              have he_sd : e ⊆ σ \ {x} := by
                intro w hw
                exact Finset.mem_sdiff.mpr ⟨he_sub_σ hw,
                  Finset.notMem_singleton.mpr (fun h => hx_not_e (h ▸ hw))⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz_img
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem
                  (((Finset.image_subset_image_iff hInjCS).mpr he_sd) hz_img)
          have hMapAdd : ([a, b, c, d].map (fun x =>
              if decide (f' ⊆ zhTetFinset (rimMapTet (rimSubst K.n x) t_star)) then 1 else 0)).sum =
              ([a, b, c, d].map (fun x => if x = u₁ then 1 else 0)).sum +
              ([a, b, c, d].map (fun x => if x = u₂ then 1 else 0)).sum := by
            have hListEq : ([a, b, c, d].map (fun x =>
                if decide (f' ⊆ zhTetFinset (rimMapTet (rimSubst K.n x) t_star)) then 1 else 0)) =
                ([a, b, c, d].map (fun x => (if x = u₁ then 1 else 0) + (if x = u₂ then 1 else 0))) := by
              refine List.map_congr_left ?_
              intro x hx_l
              have hx_σ : x ∈ σ := (hMemList4_iff x).mp hx_l
              have hiff := hSubChildE x hx_σ
              simp only [decide_eq_true_eq, hiff]
              by_cases h1 : x = u₁
              · subst x; simp [hu_ne]
              · by_cases h2 : x = u₂
                · subst x; simp [hu_ne.symm]
                · simp [h1, h2]
            rw [hListEq, List.sum_map_add]
          dsimp only [Function.comp]
          rw [hMapAdd,
            hSumPointMass [a, b, c, d] u₁ 1 hNodup4 ((hMemList4_iff u₁).mpr hu₁_σ),
            hSumPointMass [a, b, c, d] u₂ 1 hNodup4 ((hMemList4_iff u₂).mpr hu₂_σ)]
        · rw [if_neg hts]
          simp only [emit, if_neg hts, List.filter_cons, List.filter_nil]
          have hFalse : ¬ (f' ⊆ zhTetFinset (rimMapTet Fin.castSucc t)) := by
            rw [hMapFinset]
            exact fun h => hLastNotInCS (zhTetFinset t) (h hb_in)
          simp [hFalse]
      rw [hCongrTets]
      exact hSumPointMass K.tets t_star 2 hNodup_tets ht_star

    
    have hC5 : ∀ f' : Finset (Fin K'.n), f'.card = 3 →
        (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
      intro f' hf'_card hex
      by_cases hb_in : b_last ∈ f'
      · exact Or.inr (hCountWithLast f' hf'_card hb_in hex)
      · obtain ⟨f, hf_eq, hf_card0⟩ := hPullCSFinset f' hb_in
        have hf_card : f.card = 3 := hf_card0.trans hf'_card
        subst hf_eq
        rw [hCountNoLast f hf_card]
        have hPos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
          rw [← hCountNoLast f hf_card]
          rcases hex with ⟨t', ht', hsub'⟩
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht', decide_eq_true hsub'⟩)
        obtain ⟨t, ht_flt⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hPos)
        exact hFC1.2.2.2.2.1 f hf_card ⟨t, (List.mem_filter.mp ht_flt).1,
          of_decide_eq_true (List.mem_filter.mp ht_flt).2⟩

    have hBdryIff : ∀ f' : Finset (Fin (K.n + 1)),
        K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc := by
      intro f'
      constructor
      · rintro ⟨hf'_card, hlen1⟩
        by_cases hb_in : b_last ∈ f'
        · exfalso
          have hPos : 0 < (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length := by
            rw [hlen1]; exact Nat.zero_lt_one
          obtain ⟨t', ht'_flt⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hPos)
          have hlen2 := hCountWithLast f' hf'_card hb_in
            ⟨t', (List.mem_filter.mp ht'_flt).1, of_decide_eq_true (List.mem_filter.mp ht'_flt).2⟩
          rw [hlen1] at hlen2
          cases hlen2
        · obtain ⟨f, hf_eq, hf_card0⟩ := hPullCSFinset f' hb_in
          have hf_card : f.card = 3 := hf_card0.trans hf'_card
          subst hf_eq
          rw [hCountNoLast f hf_card] at hlen1
          exact ⟨f, ⟨hf_card, hlen1⟩, rfl⟩
      · rintro ⟨f, ⟨hf_card, hlen1⟩, rfl⟩
        refine ⟨(Finset.card_image_of_injective f hInjCS).trans hf_card, ?_⟩
        rwa [hCountNoLast f hf_card]

    
    have hOriPull : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂) (hg : Function.Injective g)
        (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (x y z : Fin m₁),
        zhTetHasOrientedFace (rimMapTet g t) (g x) (g y) (g z) = zhTetHasOrientedFace t x y z := by
      intro m₁ m₂ g hg t x y z
      simp only [zhTetHasOrientedFace, zhEvenCycle3, rimMapTet, hg.eq_iff]

    have hOriMem : ∀ {m : ℕ} (s : Fin m × Fin m × Fin m × Fin m) (p q r : Fin m),
        zhTetHasOrientedFace s p q r = true →
        p ∈ zhTetFinset s ∧ q ∈ zhTetFinset s ∧ r ∈ zhTetFinset s := by
      intro m s p q r h
      simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases h with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                     (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp

    have hPullEmitCS : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {s : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)}
        (hs : s ∈ emit t) (x y z : Fin K.n),
        zhTetHasOrientedFace s (Fin.castSucc x) (Fin.castSucc y) (Fin.castSucc z) = true →
        zhTetHasOrientedFace t x y z = true := by
      intro t s hs x y z hOri
      obtain ⟨hp, hq, hr⟩ := hOriMem s _ _ _ hOri
      by_cases hts : t = t_star
      · subst t
        rw [hEmit_star] at hs
        rcases List.mem_map.mp hs with ⟨w, hw_l, rfl⟩
        have hw_σ : w ∈ σ := (hMemList4_iff w).mp hw_l
        rw [hMapFinset] at hp hq hr
        have hx_ne : x ≠ w := ((hCastInChild w hw_σ x).mp hp).2
        have hy_ne : y ≠ w := ((hCastInChild w hw_σ y).mp hq).2
        have hz_ne : z ≠ w := ((hCastInChild w hw_σ z).mp hr).2
        have hgx : rimSubst K.n w x = Fin.castSucc x := if_neg hx_ne
        have hgy : rimSubst K.n w y = Fin.castSucc y := if_neg hy_ne
        have hgz : rimSubst K.n w z = Fin.castSucc z := if_neg hz_ne
        rw [← hgx, ← hgy, ← hgz, hOriPull (rimSubst K.n w) (hInjSubst w)] at hOri
        exact hOri
      · simp only [emit, if_neg hts, List.mem_singleton] at hs
        subst s
        rwa [hOriPull Fin.castSucc hInjCS] at hOri

    have hC6 : ∀ s₁ ∈ K'.tets, ∀ s₂ ∈ K'.tets, s₁ ≠ s₂ → ∀ p q r : Fin K'.n,
        ¬ (zhTetHasOrientedFace s₁ p q r = true ∧ zhTetHasOrientedFace s₂ p q r = true) := by
      rintro s₁ hs₁ s₂ hs₂ hs_ne p q r ⟨hO1, hO2⟩
      rw [hK'_tets, List.mem_flatMap] at hs₁ hs₂
      rcases hs₁ with ⟨t₁, ht₁, hs₁_em⟩
      rcases hs₂ with ⟨t₂, ht₂, hs₂_em⟩
      by_cases ht_eq : t₁ = t₂
      · subst t₂
        by_cases hts : t₁ = t_star
        · subst t₁
          let emb5 : Fin 5 → Fin (K.n + 1) :=
            ![Fin.castSucc a, Fin.castSucc b, Fin.castSucc c, Fin.castSucc d, b_last]
          have hInj5 : Function.Injective emb5 := by
            intro i j hij
            fin_cases i <;> fin_cases j <;>
              simp [emb5, Fin.castSucc_inj, hab, hac, had, hbc, hbd, hcd,
                hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
                hb_ne, hb_ne_symm] at hij ⊢
          have hEmit5 : emit t_star =
              ([(4, 1, 2, 3), (0, 4, 2, 3), (0, 1, 4, 3), (0, 1, 2, 4)] :
                List (Fin 5 × Fin 5 × Fin 5 × Fin 5)).map (rimMapTet emb5) := by
            simp [emit, rimMapTet, rimSubst, emb5, a, b, c, d, b_last,
              hab, hac, had, hbc, hbd, hcd,
              hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
          rw [hEmit5] at hs₁_em hs₂_em
          rcases List.mem_map.mp hs₁_em with ⟨m₁, hm₁, rfl⟩
          rcases List.mem_map.mp hs₂_em with ⟨m₂, hm₂, rfl⟩
          have hm_ne : m₁ ≠ m₂ := fun h => hs_ne (h ▸ rfl)
          obtain ⟨hp, hq, hr⟩ := hOriMem (rimMapTet emb5 m₁) p q r hO1
          rw [hMapFinset] at hp hq hr
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp hr with ⟨l, _, rfl⟩
          rw [hOriPull emb5 hInj5] at hO1 hO2
          exact hOriModel5 m₁ hm₁ m₂ hm₂ hm_ne i j l ⟨hO1, hO2⟩
        · simp only [emit, if_neg hts, List.mem_singleton] at hs₁_em hs₂_em
          exact hs_ne (hs₁_em.trans hs₂_em.symm)
      · have hGetCS : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
            {s : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
            t ≠ t_star → s ∈ emit t → zhTetHasOrientedFace s p q r = true →
            ∃ x y z : Fin K.n,
              p = Fin.castSucc x ∧ q = Fin.castSucc y ∧ r = Fin.castSucc z := by
          intro t s hne_s hs_em hO
          simp only [emit, if_neg hne_s, List.mem_singleton] at hs_em
          subst hs_em
          obtain ⟨hp, hq, hr⟩ := hOriMem (rimMapTet Fin.castSucc t) p q r hO
          rw [hMapFinset] at hp hq hr
          rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
          rcases Finset.mem_image.mp hr with ⟨z, _, rfl⟩
          exact ⟨x, y, z, rfl, rfl, rfl⟩
        have hExCS : ∃ x y z : Fin K.n,
            p = Fin.castSucc x ∧ q = Fin.castSucc y ∧ r = Fin.castSucc z := by
          by_cases h1 : t₁ = t_star
          · exact hGetCS (fun h2 => ht_eq (h1.trans h2.symm)) hs₂_em hO2
          · exact hGetCS h1 hs₁_em hO1
        rcases hExCS with ⟨x, y, z, rfl, rfl, rfl⟩
        exact hFC1.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_eq x y z
          ⟨hPullEmitCS hs₁_em x y z hO1, hPullEmitCS hs₂_em x y z hO2⟩

    
    obtain ⟨hSurfRelabel, _⟩ := fc1spg_surf2_perm_relabel_and_bipyramid
    have hLinks_K := hFC1.2.2.2.2.2.2

    have hLinkNodup : ∀ (M : ZHCombMan3), (M.tets.map zhTetFinset).Nodup →
        ∀ v : Fin M.n,
          ((M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {v})).Nodup := by
      intro M hNd v
      have hNd_tets : M.tets.Nodup := List.Nodup.of_map zhTetFinset hNd
      have hNd_flt : (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).Nodup :=
        hNd_tets.filter _
      refine (List.nodup_map_iff_inj_on hNd_flt).mpr ?_
      intro t₁ ht₁ t₂ ht₂ hEq
      have hv₁ : v ∈ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
      have hv₂ : v ∈ zhTetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
      have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
        ext w
        by_cases hwv : w = v
        · subst hwv; simp [hv₁, hv₂]
        · have h' := Finset.ext_iff.mp hEq w
          simp [hwv] at h'
          exact h'
      exact (List.nodup_map_iff_inj_on hNd_tets).mp hNd
        t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 hSetEq

    
    let tris4 : List (Finset (Fin 4)) := [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
    have hModelTet4 : IsClosedCombSurf2 4 tris4 ∧
        IsSimpleGraphConn (surf2Verts 4 tris4) tris4 ∧
        ((surf2Verts 4 tris4).card : ℤ) - ((surf2Edges 4 tris4).card : ℤ) +
          (tris4.length : ℤ) = 2 := by
      have hC_surf : tris4 ≠ [] ∧ tris4.Nodup ∧ (∀ f ∈ tris4, f.card = 3) ∧
          (∀ e ∈ surf2Edges 4 tris4, (tris4.filter (fun f => decide (e ⊆ f))).length = 2) ∧
          (((surf2Verts 4 tris4).card : ℤ) - ((surf2Edges 4 tris4).card : ℤ) +
            (tris4.length : ℤ) = 2) := by
        decide
      have hLkDeg4 : ∀ v ∈ surf2Verts 4 tris4,
          let lkEdges := (tris4.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        decide
      have hLkConn4 : ∀ v ∈ surf2Verts 4 tris4,
          let lkEdges := (tris4.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges := by
        intro v _
        fin_cases v
        · refine ⟨⟨1, by decide⟩, fun u hu w hw => ?_⟩
          fin_cases u <;> fin_cases w <;>
            first
            | exact absurd hu (by decide)
            | exact absurd hw (by decide)
            | exact .refl
            | exact .single ⟨{1, 2}, by decide, by decide, by decide⟩
            | exact .single ⟨{1, 3}, by decide, by decide, by decide⟩
            | exact .single ⟨{2, 3}, by decide, by decide, by decide⟩
        · refine ⟨⟨0, by decide⟩, fun u hu w hw => ?_⟩
          fin_cases u <;> fin_cases w <;>
            first
            | exact absurd hu (by decide)
            | exact absurd hw (by decide)
            | exact .refl
            | exact .single ⟨{0, 2}, by decide, by decide, by decide⟩
            | exact .single ⟨{0, 3}, by decide, by decide, by decide⟩
            | exact .single ⟨{2, 3}, by decide, by decide, by decide⟩
        · refine ⟨⟨0, by decide⟩, fun u hu w hw => ?_⟩
          fin_cases u <;> fin_cases w <;>
            first
            | exact absurd hu (by decide)
            | exact absurd hw (by decide)
            | exact .refl
            | exact .single ⟨{0, 1}, by decide, by decide, by decide⟩
            | exact .single ⟨{0, 3}, by decide, by decide, by decide⟩
            | exact .single ⟨{1, 3}, by decide, by decide, by decide⟩
        · refine ⟨⟨0, by decide⟩, fun u hu w hw => ?_⟩
          fin_cases u <;> fin_cases w <;>
            first
            | exact absurd hu (by decide)
            | exact absurd hw (by decide)
            | exact .refl
            | exact .single ⟨{0, 1}, by decide, by decide, by decide⟩
            | exact .single ⟨{0, 2}, by decide, by decide, by decide⟩
            | exact .single ⟨{1, 2}, by decide, by decide, by decide⟩
      have hSurfConn4 : IsSimpleGraphConn (surf2Verts 4 tris4) tris4 := by
        refine ⟨⟨0, by decide⟩, fun u _ w _ => ?_⟩
        fin_cases u <;> fin_cases w <;>
          first
          | exact .refl
          | exact .single ⟨{0, 1, 2}, by decide, by decide, by decide⟩
          | exact .single ⟨{0, 1, 3}, by decide, by decide, by decide⟩
          | exact .single ⟨{0, 2, 3}, by decide, by decide, by decide⟩
          | exact .single ⟨{1, 2, 3}, by decide, by decide, by decide⟩
      exact ⟨⟨hC_surf.1, hC_surf.2.1, hC_surf.2.2.1, hC_surf.2.2.2.1,
        fun v hv => ⟨hLkConn4 v hv, hLkDeg4 v hv⟩⟩, hSurfConn4, hC_surf.2.2.2.2⟩

    have hFlatMapStar : ∀ {α : Type} (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
        (M : List α), L.Nodup → t_star ∈ L →
        L.flatMap (fun t => if t = t_star then M else []) = M := by
      intro α L M hnd hmem
      induction L with
      | nil => exact False.elim (List.not_mem_nil hmem)
      | cons hd tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨hhd_not, hnd_tl⟩
        rcases List.mem_cons.mp hmem with hEq | htl
        · rw [hEq]
          simp only [List.flatMap_cons, ↓reduceIte]
          have hEmpty : tl.flatMap (fun t => if t = hd then M else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro t ht
            have hne : t ≠ hd := fun h => hhd_not (h ▸ ht)
            simp [hne]
          rw [hEmpty, List.append_nil]
        · have hne : hd ≠ t_star := fun h => hhd_not (h ▸ htl)
          simp only [List.flatMap_cons, if_neg hne, List.nil_append]
          exact ih hnd_tl htl

    
    have hLinkAtTetVert : ∀ (u x y z : Fin K.n),
        x ≠ y → y ≠ z → z ≠ x → u ≠ x → u ≠ y → u ≠ z →
        σ = {u, x, y, z} →
        let lkKp_u := (K'.tets.filter (fun t' => decide (Fin.castSucc u ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {Fin.castSucc u})
        IsClosedCombSurf2 K'.n lkKp_u ∧
        IsSimpleGraphConn (surf2Verts K'.n lkKp_u) lkKp_u ∧
        ((surf2Verts K'.n lkKp_u).card : ℤ) - ((surf2Edges K'.n lkKp_u).card : ℤ) +
          (lkKp_u.length : ℤ) = 2 := by
      intro u x y z hxy hyz hzx hux huy huz hσ_uxyz lkKp_u
      have hu_σ : u ∈ σ := by rw [hσ_uxyz]; simp
      have hx_σ : x ∈ σ := by rw [hσ_uxyz]; simp
      have hy_σ : y ∈ σ := by rw [hσ_uxyz]; simp
      have hz_σ : z ∈ σ := by rw [hσ_uxyz]; simp
      let lkK_u := (K.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {u})
      let tris_u' := lkK_u.map (fun f => f.image Fin.castSucc)
      have hSph_K := (hLinks_K u).1 (hInt_star u hu_σ)
      have hSph_u' := (hSurfRelabel K.n (K.n + 1) Fin.castSucc lkK_u tris_u' hInjCS
        (List.Perm.refl _)).1 hSph_K
      have hb_not_verts : b_last ∉ surf2Verts (K.n + 1) tris_u' := by
        intro hmem
        obtain ⟨_, ⟨g, hg_mem, hb_g⟩⟩ := Finset.mem_filter.mp hmem
        rcases List.mem_map.mp hg_mem with ⟨f, _, rfl⟩
        exact hLastNotInCS f hb_g
      let u' := Fin.castSucc u
      let x' := Fin.castSucc x
      let y' := Fin.castSucc y
      let z' := Fin.castSucc z
      have hxyz_sdiff : σ \ {u} = {x, y, z} := by
        ext w
        rw [hσ_uxyz]
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact False.elim (hne rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hux.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), huy.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huz.symm⟩
      have hTriIn_u' : ({x', y', z'} : Finset (Fin (K.n + 1))) ∈ tris_u' := by
        have hIn_K : ({x, y, z} : Finset (Fin K.n)) ∈ lkK_u := by
          rw [← hxyz_sdiff]
          exact List.mem_map.mpr ⟨t_star, List.mem_filter.mpr ⟨ht_star, decide_eq_true hu_σ⟩, rfl⟩
        have hImg : ({x, y, z} : Finset (Fin K.n)).image Fin.castSucc = {x', y', z'} := by
          simp [x', y', z']
        rw [← hImg]
        exact List.mem_map.mpr ⟨{x, y, z}, hIn_K, rfl⟩
      let target_u : List (Finset (Fin (K.n + 1))) :=
        (tris_u'.erase {x', y', z'}) ++ [{b_last, x', y'}, {b_last, y', z'}, {b_last, z', x'}]
      have hNd_lkKp : lkKp_u.Nodup := hLinkNodup K' hC2 u'
      have hNd_tris_u' : tris_u'.Nodup := hSph_u'.1.2.1
      have hNd_new3 : ([{b_last, x', y'}, {b_last, y', z'}, {b_last, z', x'}] :
          List (Finset (Fin (K.n + 1)))).Nodup := by
        have hne12 : ({b_last, x', y'} : Finset _) ≠ {b_last, y', z'} := by
          intro h
          have hz_in : z' ∈ ({b_last, x', y'} : Finset _) := by rw [h]; simp
          simp [x', y', z', Fin.castSucc_inj, hb_ne, hzx, hyz.symm] at hz_in
        have hne13 : ({b_last, x', y'} : Finset _) ≠ {b_last, z', x'} := by
          intro h
          have hz_in : z' ∈ ({b_last, x', y'} : Finset _) := by rw [h]; simp
          simp [x', y', z', Fin.castSucc_inj, hb_ne, hzx, hyz.symm] at hz_in
        have hne23 : ({b_last, y', z'} : Finset _) ≠ {b_last, z', x'} := by
          intro h
          have hx_in : x' ∈ ({b_last, y', z'} : Finset _) := by rw [h]; simp
          simp [x', y', z', Fin.castSucc_inj, hb_ne, hxy, hzx.symm] at hx_in
        simp [hne12, hne13, hne23]
      have hNd_target : target_u.Nodup := by
        refine List.Nodup.append (hNd_tris_u'.erase _) hNd_new3 ?_
        intro g hg₁ hg₂
        have hg_in_tris : g ∈ tris_u' := List.mem_of_mem_erase hg₁
        rcases List.mem_map.mp hg_in_tris with ⟨f, _, hfg⟩
        have hb_in_g : b_last ∈ g := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
          rcases hg₂ with rfl | rfl | rfl <;> simp
        rw [← hfg] at hb_in_g
        exact hLastNotInCS f hb_in_g
      have hChildFace_z : zhTetFinset (rimMapTet (rimSubst K.n z) t_star) \ {u'} = {b_last, x', y'} := by
        rw [hMapFinset, hChildFinset z hz_σ]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          hσ_uxyz]
        constructor
        · rintro ⟨rfl | ⟨w, ⟨rfl | rfl | rfl | rfl, hwz⟩, rfl⟩, hqu⟩
          · exact Or.inl rfl
          · exact False.elim (hqu rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact False.elim (hwz rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, (Fin.castSucc_ne_last u).symm⟩
          · exact ⟨Or.inr ⟨x, ⟨Or.inr (Or.inl rfl), hzx.symm⟩, rfl⟩, Fin.castSucc_inj.not.mpr hux.symm⟩
          · exact ⟨Or.inr ⟨y, ⟨Or.inr (Or.inr (Or.inl rfl)), hyz⟩, rfl⟩, Fin.castSucc_inj.not.mpr huy.symm⟩
      have hChildFace_x : zhTetFinset (rimMapTet (rimSubst K.n x) t_star) \ {u'} = {b_last, y', z'} := by
        rw [hMapFinset, hChildFinset x hx_σ]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          hσ_uxyz]
        constructor
        · rintro ⟨rfl | ⟨w, ⟨rfl | rfl | rfl | rfl, hwx⟩, rfl⟩, hqu⟩
          · exact Or.inl rfl
          · exact False.elim (hqu rfl)
          · exact False.elim (hwx rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, (Fin.castSucc_ne_last u).symm⟩
          · exact ⟨Or.inr ⟨y, ⟨Or.inr (Or.inr (Or.inl rfl)), hxy.symm⟩, rfl⟩, Fin.castSucc_inj.not.mpr huy.symm⟩
          · exact ⟨Or.inr ⟨z, ⟨Or.inr (Or.inr (Or.inr rfl)), hzx⟩, rfl⟩, Fin.castSucc_inj.not.mpr huz.symm⟩
      have hChildFace_y : zhTetFinset (rimMapTet (rimSubst K.n y) t_star) \ {u'} = {b_last, z', x'} := by
        rw [hMapFinset, hChildFinset y hy_σ]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          hσ_uxyz]
        constructor
        · rintro ⟨rfl | ⟨w, ⟨rfl | rfl | rfl | rfl, hwy⟩, rfl⟩, hqu⟩
          · exact Or.inl rfl
          · exact False.elim (hqu rfl)
          · exact Or.inr (Or.inr rfl)
          · exact False.elim (hwy rfl)
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, (Fin.castSucc_ne_last u).symm⟩
          · exact ⟨Or.inr ⟨z, ⟨Or.inr (Or.inr (Or.inr rfl)), hyz.symm⟩, rfl⟩, Fin.castSucc_inj.not.mpr huz.symm⟩
          · exact ⟨Or.inr ⟨x, ⟨Or.inr (Or.inl rfl), hxy⟩, rfl⟩, Fin.castSucc_inj.not.mpr hux.symm⟩
      have hPerm_u : List.Perm lkKp_u target_u := by
        rw [List.perm_ext_iff_of_nodup hNd_lkKp hNd_target]
        intro g
        constructor
        · intro hg_lk
          rcases List.mem_map.mp hg_lk with ⟨t', ht'_flt, hg_eq⟩
          have ht'_in : t' ∈ K'.tets := (List.mem_filter.mp ht'_flt).1
          have hu'_t' : u' ∈ zhTetFinset t' := of_decide_eq_true (List.mem_filter.mp ht'_flt).2
          rw [hK'_tets, List.mem_flatMap] at ht'_in
          rcases ht'_in with ⟨t, ht, ht'_em⟩
          rw [← hg_eq]
          dsimp only [target_u]
          rw [List.mem_append, hNd_tris_u'.mem_erase_iff]
          by_cases hts : t = t_star
          · subst t
            right
            rw [hEmit_star] at ht'_em
            rcases List.mem_map.mp ht'_em with ⟨w, hw_l, rfl⟩
            have hw_σ : w ∈ σ := (hMemList4_iff w).mp hw_l
            rw [hσ_uxyz] at hw_σ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_σ
            rcases hw_σ with hwu | hwx | hwy | hwz
            · subst w
              exfalso
              rw [hMapFinset] at hu'_t'
              exact ((hCastInChild u hu_σ u).mp hu'_t').2 rfl
            · subst w
              dsimp only [u'] at hChildFace_x
              rw [hChildFace_x]; simp
            · subst w
              dsimp only [u'] at hChildFace_y
              rw [hChildFace_y]; simp
            · subst w
              dsimp only [u'] at hChildFace_z
              rw [hChildFace_z]; simp
          · left
            simp only [emit, if_neg hts, List.mem_singleton] at ht'_em
            subst t'
            rw [hMapFinset] at hu'_t' ⊢
            rcases Finset.mem_image.mp hu'_t' with ⟨w₀, hw₀_t, hw₀_eq⟩
            have hu_t : u ∈ zhTetFinset t := hInjCS hw₀_eq ▸ hw₀_t
            have hSdiffImg : (zhTetFinset t).image Fin.castSucc \ {u'} =
                (zhTetFinset t \ {u}).image Fin.castSucc := by
              simpa only [Finset.image_singleton] using
                (Finset.image_sdiff (zhTetFinset t) {u} hInjCS).symm
            rw [hSdiffImg]
            refine ⟨?_, List.mem_map.mpr ⟨zhTetFinset t \ {u}, List.mem_map.mpr
              ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hu_t⟩, rfl⟩, rfl⟩⟩
            intro hEqTri
            have hImgEq : (zhTetFinset t \ {u}).image Fin.castSucc =
                ({x, y, z} : Finset (Fin K.n)).image Fin.castSucc := by
              simpa [x', y', z'] using hEqTri
            have hSdEq : zhTetFinset t \ {u} = {x, y, z} := Finset.image_injective hInjCS hImgEq
            have hFullEq : zhTetFinset t = σ := by
              ext q
              by_cases hqu : q = u
              · subst q; simp [hu_t, hu_σ]
              · have hq1 : q ∈ zhTetFinset t ↔ q ∈ zhTetFinset t \ {u} := by simp [hqu]
                rw [hq1, hSdEq, hσ_uxyz]
                simp [hqu]
            exact hts (hTetInj t ht t_star ht_star hFullEq)
        · intro hg_tgt
          dsimp only [target_u] at hg_tgt
          rcases List.mem_append.mp hg_tgt with hg_er | hg_new
          · obtain ⟨hg_ne, hg_in⟩ := (hNd_tris_u'.mem_erase_iff).mp hg_er
            rcases List.mem_map.mp hg_in with ⟨f, hf_lk, hf_eq⟩
            rcases List.mem_map.mp hf_lk with ⟨t, ht_flt, ht_eq⟩
            have ht : t ∈ K.tets := (List.mem_filter.mp ht_flt).1
            have hu_t : u ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_flt).2
            have hts : t ≠ t_star := by
              intro hEq
              subst t
              apply hg_ne
              rw [← hf_eq, ← ht_eq, hxyz_sdiff]
              simp [x', y', z']
            refine List.mem_map.mpr ⟨rimMapTet Fin.castSucc t, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
            · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hts]⟩
            · rw [decide_eq_true_iff, hMapFinset]; exact Finset.mem_image_of_mem _ hu_t
            · rw [← hf_eq, ← ht_eq, hMapFinset]
              simpa only [Finset.image_singleton] using
                (Finset.image_sdiff (zhTetFinset t) {u} hInjCS).symm
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
            rcases hg_new with rfl | rfl | rfl
            · refine List.mem_map.mpr ⟨rimMapTet (rimSubst K.n z) t_star,
                List.mem_filter.mpr ⟨?_, ?_⟩, hChildFace_z⟩
              · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t_star, ht_star, by
                  rw [hEmit_star]; exact List.mem_map_of_mem ((hMemList4_iff z).mpr hz_σ)⟩
              · rw [decide_eq_true_iff, hMapFinset, hCastInChild z hz_σ]; exact ⟨hu_σ, huz⟩
            · refine List.mem_map.mpr ⟨rimMapTet (rimSubst K.n x) t_star,
                List.mem_filter.mpr ⟨?_, ?_⟩, hChildFace_x⟩
              · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t_star, ht_star, by
                  rw [hEmit_star]; exact List.mem_map_of_mem ((hMemList4_iff x).mpr hx_σ)⟩
              · rw [decide_eq_true_iff, hMapFinset, hCastInChild x hx_σ]; exact ⟨hu_σ, hux⟩
            · refine List.mem_map.mpr ⟨rimMapTet (rimSubst K.n y) t_star,
                List.mem_filter.mpr ⟨?_, ?_⟩, hChildFace_y⟩
              · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t_star, ht_star, by
                  rw [hEmit_star]; exact List.mem_map_of_mem ((hMemList4_iff y).mpr hy_σ)⟩
              · rw [decide_eq_true_iff, hMapFinset, hCastInChild y hy_σ]; exact ⟨hu_σ, huy⟩
      exact (fc1spg_surf2_tri_and_edge_stellar (K.n + 1) tris_u' b_last
        hSph_u'.1 hSph_u'.2.1 hSph_u'.2.2 hb_not_verts).1 x' y' z' lkKp_u
        (Fin.castSucc_inj.not.mpr hxy) (Fin.castSucc_inj.not.mpr hyz)
        (Fin.castSucc_inj.not.mpr hzx) hTriIn_u' hPerm_u

    have hC7 : ∀ v_p : Fin K'.n,
        let lkTris := (K'.tets.filter (fun t => decide (v_p ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v_p})
        ((∀ f : Finset (Fin K'.n), K'.isBdryFace f → v_p ∉ f) →
          IsClosedCombSurf2 K'.n lkTris ∧
          IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
          ((surf2Verts K'.n lkTris).card : ℤ) - ((surf2Edges K'.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v_p ∈ f) →
          IsCombDisk2 K'.n lkTris ∧
          (∀ e : Finset (Fin K'.n),
            e ∈ surf2BdryEdges K'.n lkTris ↔
              (e.card = 2 ∧ v_p ∉ e ∧ K'.isBdryFace (insert v_p e))) ∧
          K'.closedStar v_p ∩ K'.bdryCarrier =
            {w : Fin K'.n → ℝ | ∃ f : Finset (Fin K'.n),
              K'.isBdryFace f ∧ v_p ∈ f ∧ w ∈ zhSimplexCarrier K'.n f}) := by
      intro v_p
      refine Fin.lastCases ?_ ?_ v_p
      · let lkLast := (K'.tets.filter (fun t => decide (b_last ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {b_last})
        constructor
        · intro _
          let emb4 : Fin 4 → Fin (K.n + 1) :=
            ![Fin.castSucc a, Fin.castSucc b, Fin.castSucc c, Fin.castSucc d]
          have hInj4 : Function.Injective emb4 := by
            intro i j hij
            fin_cases i <;> fin_cases j <;>
              simp [emb4, Fin.castSucc_inj, hab, hac, had, hbc, hbd, hcd,
                hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] at hij ⊢
          have hEqLkLast : lkLast = tris4.map (fun f => f.image emb4) := by
            dsimp only [lkLast]
            rw [hK'_tets, List.filter_flatMap, List.map_flatMap]
            have hCongr : K.tets.flatMap (fun t =>
                ((emit t).filter (fun t' => decide (b_last ∈ zhTetFinset t'))).map
                  (fun t' => zhTetFinset t' \ {b_last})) =
                K.tets.flatMap (fun t =>
                  if t = t_star then tris4.map (fun f => f.image emb4) else []) := by
              refine List.flatMap_congr fun t _ => ?_
              by_cases hts : t = t_star
              · subst t
                rw [if_pos rfl]
                have hSdiffChild : ∀ (u x y z : Fin K.n),
                    u ≠ x → u ≠ y → u ≠ z → σ = {u, x, y, z} →
                    zhTetFinset (rimMapTet (rimSubst K.n u) t_star) \ {b_last} =
                      {Fin.castSucc x, Fin.castSucc y, Fin.castSucc z} := by
                  intro u x y z hux huy huz hσ_eq
                  have hu_in : u ∈ σ := by rw [hσ_eq]; simp
                  rw [hMapFinset, hChildFinset u hu_in]
                  ext q
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                    Finset.mem_image, hσ_eq]
                  constructor
                  · rintro ⟨rfl | ⟨w, ⟨rfl | rfl | rfl | rfl, hwu⟩, rfl⟩, hqb⟩
                    · exact False.elim (hqb rfl)
                    · exact False.elim (hwu rfl)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr rfl)
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨Or.inr ⟨x, ⟨Or.inr (Or.inl rfl), hux.symm⟩, rfl⟩, hb_ne x⟩
                    · exact ⟨Or.inr ⟨y, ⟨Or.inr (Or.inr (Or.inl rfl)), huy.symm⟩, rfl⟩, hb_ne y⟩
                    · exact ⟨Or.inr ⟨z, ⟨Or.inr (Or.inr (Or.inr rfl)), huz.symm⟩, rfl⟩, hb_ne z⟩
                have hPerm_bacd : σ = {b, a, c, d} := by
                  ext w; rw [hσ_def]
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                         fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
                have hPerm_cabd : σ = {c, a, b, d} := by
                  ext w; rw [hσ_def]
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                         fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
                have hPerm_dabc : σ = {d, a, b, c} := by
                  ext w; rw [hσ_def]
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                         fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
                have hA := hSdiffChild a b c d hab hac had hσ_def
                have hB := hSdiffChild b a c d hab.symm hbc hbd hPerm_bacd
                have hC := hSdiffChild c a b d hac.symm hbc.symm hcd hPerm_cabd
                have hD := hSdiffChild d a b c had.symm hbd.symm hcd.symm hPerm_dabc
                have hmA : b_last ∈ zhTetFinset (rimMapTet (rimSubst K.n a) t_star) := by
                  rw [hMapFinset]; exact hLastInChild a (by simp [hσ_def])
                have hmB : b_last ∈ zhTetFinset (rimMapTet (rimSubst K.n b) t_star) := by
                  rw [hMapFinset]; exact hLastInChild b (by simp [hσ_def])
                have hmC : b_last ∈ zhTetFinset (rimMapTet (rimSubst K.n c) t_star) := by
                  rw [hMapFinset]; exact hLastInChild c (by simp [hσ_def])
                have hmD : b_last ∈ zhTetFinset (rimMapTet (rimSubst K.n d) t_star) := by
                  rw [hMapFinset]; exact hLastInChild d (by simp [hσ_def])
                dsimp only [emit, tris4]
                rw [if_pos rfl]
                change ([rimMapTet (rimSubst K.n a) t_star,
                         rimMapTet (rimSubst K.n b) t_star,
                         rimMapTet (rimSubst K.n c) t_star,
                         rimMapTet (rimSubst K.n d) t_star].filter
                        (fun t' => decide (b_last ∈ zhTetFinset t'))).map
                        (fun t' => zhTetFinset t' \ {b_last}) = _
                simp [hmA, hmB, hmC, hmD, hA, hB, hC, hD, emb4]
              · rw [if_neg hts]
                simp only [emit, if_neg hts, List.filter_cons, List.filter_nil, hMapFinset]
                have hNot : b_last ∉ (zhTetFinset t).image Fin.castSucc :=
                  hLastNotInCS (zhTetFinset t)
                simp [hNot]
            rw [hCongr]
            exact hFlatMapStar K.tets _ hNodup_tets ht_star
          exact (hSurfRelabel 4 (K.n + 1) emb4 tris4 lkLast hInj4
            (hEqLkLast ▸ List.Perm.refl _)).1 hModelTet4
        · rintro ⟨f', hf', hb_f'⟩
          exfalso
          rcases (hBdryIff f').mp hf' with ⟨f, _, rfl⟩
          exact hLastNotInCS f hb_f'
      · intro v
        let lkK_v := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        let lkKp_v := (K'.tets.filter (fun t => decide (Fin.castSucc v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {Fin.castSucc v})
        by_cases hv_σ : v ∈ σ
        · constructor
          · intro _
            rw [hσ_def] at hv_σ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_σ
            rcases hv_σ with rfl | rfl | rfl | rfl
            · exact hLinkAtTetVert a b c d hbc hcd hbd.symm hab hac had rfl
            · exact hLinkAtTetVert b a c d hac hcd had.symm hab.symm hbc hbd
                (by ext w; rw [hσ_def]; simp only [Finset.mem_insert, Finset.mem_singleton];
                    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                           fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
            · exact hLinkAtTetVert c a b d hab hbd had.symm hac.symm hbc.symm hcd
                (by ext w; rw [hσ_def]; simp only [Finset.mem_insert, Finset.mem_singleton];
                    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                           fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
            · exact hLinkAtTetVert d a b c hab hbc hac.symm had.symm hbd.symm hcd.symm
                (by ext w; rw [hσ_def]; simp only [Finset.mem_insert, Finset.mem_singleton];
                    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                           fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
          · rintro ⟨f', hf', hv_f'⟩
            exfalso
            rcases (hBdryIff f').mp hf' with ⟨f, hf, rfl⟩
            rcases Finset.mem_image.mp hv_f' with ⟨w, hw_f, hw_eq⟩
            exact hInt_star v hv_σ f hf (hInjCS hw_eq ▸ hw_f)
        · let tris_v' := lkK_v.map (fun f => f.image Fin.castSucc)
          have hEqLk_v : lkKp_v = tris_v' := by
            dsimp only [lkKp_v, tris_v', lkK_v]
            rw [hK'_tets, List.filter_flatMap, List.map_flatMap, List.map_map]
            have hFlat : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
                (∀ t ∈ L, ((emit t).filter (fun t' => decide (Fin.castSucc v ∈ zhTetFinset t'))).map
                  (fun t' => zhTetFinset t' \ {Fin.castSucc v}) =
                  if decide (v ∈ zhTetFinset t) then [(zhTetFinset t \ {v}).image Fin.castSucc] else []) →
                L.flatMap (fun t =>
                  ((emit t).filter (fun t' => decide (Fin.castSucc v ∈ zhTetFinset t'))).map
                    (fun t' => zhTetFinset t' \ {Fin.castSucc v})) =
                (L.filter (fun t => decide (v ∈ zhTetFinset t))).map
                  ((fun f => f.image Fin.castSucc) ∘ fun t => zhTetFinset t \ {v}) := by
              intro L hStep
              induction L with
              | nil => rfl
              | cons hd tl ih =>
                simp only [List.flatMap_cons, hStep hd List.mem_cons_self, List.filter_cons]
                by_cases hv_hd : v ∈ zhTetFinset hd
                · simp [hv_hd, ih (fun t ht => hStep t (List.mem_cons_of_mem _ ht))]
                · simp [hv_hd, ih (fun t ht => hStep t (List.mem_cons_of_mem _ ht))]
            refine hFlat K.tets (fun t _ => ?_)
            by_cases hts : t = t_star
            · subst t
              rw [if_neg (show ¬ (decide (v ∈ σ) = true) by simp [hv_σ]), hEmit_star]
              have hFilterNil : ([a, b, c, d].map (fun x => rimMapTet (rimSubst K.n x) t_star)).filter
                  (fun t' => decide (Fin.castSucc v ∈ zhTetFinset t')) = [] := by
                rw [List.filter_eq_nil_iff]
                intro t' ht'
                rcases List.mem_map.mp ht' with ⟨x, hx_l, rfl⟩
                have hx_σ : x ∈ σ := (hMemList4_iff x).mp hx_l
                rw [decide_eq_true_iff, hMapFinset, hCastInChild x hx_σ]
                exact fun h => hv_σ h.1
              rw [hFilterNil]; rfl
            · simp only [emit, if_neg hts, List.filter_cons, List.filter_nil, hMapFinset]
              have hMemIff : Fin.castSucc v ∈ (zhTetFinset t).image Fin.castSucc ↔ v ∈ zhTetFinset t := by
                simp [Fin.castSucc_inj]
              by_cases hv_t : v ∈ zhTetFinset t
              · have hv_img : Fin.castSucc v ∈ (zhTetFinset t).image Fin.castSucc := hMemIff.mpr hv_t
                simp only [hv_img, hv_t, decide_true, ↓reduceIte, List.map_cons, List.map_nil]
                congr 1
                rw [hMapFinset]
                simpa only [Finset.image_singleton] using
                  (Finset.image_sdiff (zhTetFinset t) {v} hInjCS).symm
              · have hv_img : Fin.castSucc v ∉ (zhTetFinset t).image Fin.castSucc :=
                  fun h => hv_t (hMemIff.mp h)
                simp [hv_img, hv_t]
          constructor
          · intro hNoBdry_vp
            have hNoBdry_v : ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
              intro f_b hf_b hv_in
              have hf_p : K'.isBdryFace (f_b.image Fin.castSucc) :=
                (hBdryIff _).mpr ⟨f_b, hf_b, rfl⟩
              exact hNoBdry_vp _ hf_p (Finset.mem_image_of_mem _ hv_in)
            exact (hSurfRelabel K.n (K.n + 1) Fin.castSucc lkK_v lkKp_v hInjCS
              (hEqLk_v ▸ List.Perm.refl _)).1 ((hLinks_K v).1 hNoBdry_v)
          · rintro ⟨f_p, hf_p, hv_in_fp⟩
            rcases (hBdryIff f_p).mp hf_p with ⟨f_b, hf_b, rfl⟩
            rcases Finset.mem_image.mp hv_in_fp with ⟨v₀, hv₀_mem, hv₀_eq⟩
            have hv_in_fb : v ∈ f_b := hInjCS hv₀_eq ▸ hv₀_mem
            obtain ⟨hDisk_v, hBdryEdges_v, hStarEq_v⟩ := (hLinks_K v).2 ⟨f_b, hf_b, hv_in_fb⟩
            obtain ⟨hDisk_vp, hBdryEdges_img⟩ :=
              (hSurfRelabel K.n (K.n + 1) Fin.castSucc lkK_v lkKp_v hInjCS
                (hEqLk_v ▸ List.Perm.refl _)).2 hDisk_v
            refine ⟨hDisk_vp, ?_, ?_⟩
            · intro e_p
              constructor
              · intro hep_mem
                change e_p ∈ surf2BdryEdges (K.n + 1) lkKp_v at hep_mem
                rw [hBdryEdges_img] at hep_mem
                rcases Finset.mem_image.mp hep_mem with ⟨e, he_mem, rfl⟩
                obtain ⟨he_card, hv_not_e, hIns_K⟩ := (hBdryEdges_v e).mp he_mem
                refine ⟨(Finset.card_image_of_injective e hInjCS).trans he_card, ?_, ?_⟩
                · intro hv_img
                  rcases Finset.mem_image.mp hv_img with ⟨w, hw_e, hw_eq⟩
                  exact hv_not_e (hInjCS hw_eq ▸ hw_e)
                · exact (hBdryIff _).mpr ⟨insert v e, hIns_K, by simp only [Finset.image_insert]⟩
              · rintro ⟨hep_card, hv_not_ep, hIns_Kp⟩
                rcases (hBdryIff _).mp hIns_Kp with ⟨f, hf_bdry, hEq_f⟩
                have hv_in_img : Fin.castSucc v ∈ f.image Fin.castSucc := by
                  rw [← hEq_f]; exact Finset.mem_insert_self _ _
                rcases Finset.mem_image.mp hv_in_img with ⟨w, hw_f, hw_eq⟩
                have hv_f : v ∈ f := hInjCS hw_eq ▸ hw_f
                let e : Finset (Fin K.n) := f.erase v
                have hIns_ve : insert v e = f := Finset.insert_erase hv_f
                have hv_not_e : v ∉ e := Finset.notMem_erase v f
                have hv_not_e_img : Fin.castSucc v ∉ e.image Fin.castSucc := by
                  intro hmem
                  rcases Finset.mem_image.mp hmem with ⟨u, hu_e, hu_eq⟩
                  exact hv_not_e (hInjCS hu_eq ▸ hu_e)
                have hIns_eq : insert (Fin.castSucc v) e_p =
                    insert (Fin.castSucc v) (e.image Fin.castSucc) :=
                  hEq_f.trans (by rw [← hIns_ve]; simp)
                have hep_eq : e_p = e.image Fin.castSucc := by
                  calc e_p = (insert (Fin.castSucc v) e_p).erase (Fin.castSucc v) :=
                        (Finset.erase_insert hv_not_ep).symm
                    _ = (insert (Fin.castSucc v) (e.image Fin.castSucc)).erase (Fin.castSucc v) := by
                        rw [hIns_eq]
                    _ = e.image Fin.castSucc := Finset.erase_insert hv_not_e_img
                have he_card : e.card = 2 := by
                  rw [← Finset.card_image_of_injective e hInjCS, ← hep_eq]; exact hep_card
                have he_mem : e ∈ surf2BdryEdges K.n lkK_v :=
                  (hBdryEdges_v e).mpr ⟨he_card, hv_not_e, hIns_ve.symm ▸ hf_bdry⟩
                change e_p ∈ surf2BdryEdges (K.n + 1) lkKp_v
                rw [hBdryEdges_img, hep_eq]
                exact Finset.mem_image_of_mem _ he_mem
            · ext w'
              constructor
              · rintro ⟨⟨t', ht', hv_t', hw'_t'⟩, ⟨g', hg'_bdry, hw'_g'⟩⟩
                rcases (hBdryIff g').mp hg'_bdry with ⟨g, hg_bdry, rfl⟩
                have hw'_last : w' b_last = 0 :=
                  hw'_g'.2.2 b_last (hLastNotInCS g)
                rw [hK'_tets, List.mem_flatMap] at ht'
                rcases ht' with ⟨t, ht, ht'_em⟩
                have hts : t ≠ t_star := by
                  intro hEq; subst t
                  rw [hEmit_star] at ht'_em
                  rcases List.mem_map.mp ht'_em with ⟨x, hx_l, rfl⟩
                  rw [hMapFinset, hCastInChild x ((hMemList4_iff x).mp hx_l)] at hv_t'
                  exact hv_σ hv_t'.1
                simp only [emit, if_neg hts, List.mem_singleton] at ht'_em
                subst t'
                rw [hMapFinset] at hv_t' hw'_t'
                rcases Finset.mem_image.mp hv_t' with ⟨u₀, hu₀_t, hu₀_eq⟩
                have hv_t : v ∈ zhTetFinset t := hInjCS hu₀_eq ▸ hu₀_t
                let w₀ : Fin K.n → ℝ := fun i => w' (Fin.castSucc i)
                have hw₀_sum : ∑ i : Fin K.n, w₀ i = 1 := by
                  have htot := hw'_t'.2.1
                  rw [Fin.sum_univ_castSucc] at htot
                  dsimp [w₀]; linarith [hw'_last]
                have hw₀_star : w₀ ∈ K.closedStar v := by
                  refine ⟨t, ht, hv_t, fun i => hw'_t'.1 (Fin.castSucc i), hw₀_sum, ?_⟩
                  intro i hi
                  exact hw'_t'.2.2 (Fin.castSucc i) (by simpa [Fin.castSucc_inj] using hi)
                have hw₀_bdry : w₀ ∈ K.bdryCarrier := by
                  refine ⟨g, hg_bdry, fun i => hw'_g'.1 (Fin.castSucc i), hw₀_sum, ?_⟩
                  intro i hi
                  exact hw'_g'.2.2 (Fin.castSucc i) (by simpa [Fin.castSucc_inj] using hi)
                have hw₀_mem : w₀ ∈ K.closedStar v ∩ K.bdryCarrier := ⟨hw₀_star, hw₀_bdry⟩
                rw [hStarEq_v] at hw₀_mem
                rcases hw₀_mem with ⟨f, hf_bdry, hv_f, hw₀_f⟩
                refine ⟨f.image Fin.castSucc, (hBdryIff _).mpr ⟨f, hf_bdry, rfl⟩,
                  Finset.mem_image_of_mem _ hv_f, hw'_t'.1, hw'_t'.2.1, ?_⟩
                intro j
                refine Fin.lastCases ?_ ?_ j
                · intro _; exact hw'_last
                · intro i hi
                  exact hw₀_f.2.2 i (fun hif => hi (Finset.mem_image_of_mem _ hif))
              · rintro ⟨f', hf'_bdry, hv'_f', hw'_f'⟩
                refine ⟨?_, ⟨f', hf'_bdry, hw'_f'⟩⟩
                rcases (hBdryIff f').mp hf'_bdry with ⟨f, hf_bdry, rfl⟩
                have hPos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
                  rw [hf_bdry.2]; exact Nat.zero_lt_one
                obtain ⟨t, ht_flt⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hPos)
                have ht : t ∈ K.tets := (List.mem_filter.mp ht_flt).1
                have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_flt).2
                have hts : t ≠ t_star := by
                  intro hEq; subst t
                  have hf_ne : f.Nonempty := Finset.card_pos.mp (by rw [hf_bdry.1]; exact by decide)
                  rcases hf_ne with ⟨u₀, hu₀_f⟩
                  exact hInt_star u₀ (hf_sub hu₀_f) f hf_bdry hu₀_f
                refine ⟨rimMapTet Fin.castSucc t, ?_, ?_, ?_⟩
                · rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hts]⟩
                · rw [hMapFinset]
                  exact ((Finset.image_subset_image_iff hInjCS).mpr hf_sub) hv'_f'
                · refine ⟨hw'_f'.1, hw'_f'.2.1, ?_⟩
                  intro j hj
                  rw [hMapFinset] at hj
                  exact hw'_f'.2.2 j
                    (fun hj_f => hj (((Finset.image_subset_image_iff hInjCS).mpr hf_sub) hj_f))

    have hFC1_K' : IsFC1CombMan3 K' := ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩

    
    have hBary_apply : ∀ i : Fin K.n, simpBarycenter K.n σ i = if i ∈ σ then (1 / 4 : ℝ) else 0 := by
      intro i
      simp [simpBarycenter, hσ_card]
    have hPi_apply : ∀ (w : Fin (K.n + 1) → ℝ) (i : Fin K.n),
        π_tet w i = w (Fin.castSucc i) + w b_last * (if i ∈ σ then (1 / 4 : ℝ) else 0) := by
      intro w i
      change w (Fin.castSucc i) + w (Fin.last K.n) * simpBarycenter K.n σ i = _
      rw [hBary_apply i]
    have hPi_cast : ∀ i : Fin K.n, π_tet (Pi.single (Fin.castSucc i) 1) = Pi.single i 1 := by
      intro i
      ext j
      rw [hPi_apply]
      have hlast0 : (Pi.single (Fin.castSucc i) (1 : ℝ) : Fin (K.n + 1) → ℝ) b_last = 0 := by
        simp [Pi.single_apply, hb_ne_symm]
      rw [hlast0, zero_mul, add_zero]
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_apply, hij, Fin.castSucc_inj.not.mpr hij]
    have hPi_last : π_tet (Pi.single b_last 1) = simpBarycenter K.n σ := by
      ext j
      rw [hPi_apply, hBary_apply]
      have hcs0 : (Pi.single b_last (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc j) = 0 := by
        simp [Pi.single_apply, hb_ne]
      rw [hcs0, zero_add]
      simp [b_last]

    have hσ_ne : σ.Nonempty := ⟨a, by simp [hσ_def]⟩
    let m_tet : (Fin K.n → ℝ) → ℝ := fun z => σ.inf' hσ_ne (fun u => z u)
    let σ_tet : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) :=
      fun z => Fin.lastCases (4 * m_tet z) (fun i => if i ∈ σ then z i - m_tet z else z i)
    have hSigma_last : ∀ z : Fin K.n → ℝ, σ_tet z b_last = 4 * m_tet z := by
      intro z; simp [σ_tet, b_last]
    have hSigma_cast : ∀ (z : Fin K.n → ℝ) (i : Fin K.n),
        σ_tet z (Fin.castSucc i) = if i ∈ σ then z i - m_tet z else z i := by
      intro z i; simp [σ_tet]
    have hPiSigma : ∀ z : Fin K.n → ℝ, π_tet (σ_tet z) = z := by
      intro z
      ext i
      rw [hPi_apply, hSigma_cast, hSigma_last]
      by_cases hi : i ∈ σ <;> simp [hi] <;> ring

    have hSumIteσ : ∑ i : Fin K.n, (if i ∈ σ then (1 : ℝ) else 0) = 4 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hσ_card]
      norm_num
    have hSigma_sum : ∀ z : Fin K.n → ℝ,
        ∑ j : Fin (K.n + 1), σ_tet z j = ∑ i : Fin K.n, z i := by
      intro z
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin K.n, σ_tet z (Fin.castSucc i)) + σ_tet z b_last = ∑ i : Fin K.n, z i
      rw [hSigma_last]
      have hSplit : ∀ i : Fin K.n,
          σ_tet z (Fin.castSucc i) = z i - m_tet z * (if i ∈ σ then (1 : ℝ) else 0) := by
        intro i; rw [hSigma_cast]; by_cases hi : i ∈ σ <;> simp [hi]
      simp_rw [hSplit]
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, hSumIteσ]
      ring
    have hPi_sum : ∀ w : Fin (K.n + 1) → ℝ,
        ∑ i : Fin K.n, π_tet w i = ∑ j : Fin (K.n + 1), w j := by
      intro w
      simp_rw [hPi_apply]
      have hFactor : ∀ i : Fin K.n,
          w b_last * (if i ∈ σ then (1 / 4 : ℝ) else 0) =
          (w b_last * (1 / 4 : ℝ)) * (if i ∈ σ then (1 : ℝ) else 0) := by
        intro i; by_cases hi : i ∈ σ <;> simp [hi]
      simp_rw [hFactor]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumIteσ]
      rw [Fin.sum_univ_castSucc]
      dsimp only [b_last]
      ring

    have hFwdUnsplit : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        t ∈ K.tets → t ≠ t_star →
        ∀ z ∈ zhSimplexCarrier K.n (zhTetFinset t),
          σ_tet z ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset (rimMapTet Fin.castSucc t)) := by
      intro t ht hts z hz
      have hNotSub : ¬ (σ ⊆ zhTetFinset t) := fun h => hts ((hSubStarIff t ht).mp h)
      rcases Finset.not_subset.mp hNotSub with ⟨u₀, hu₀_σ, hu₀_not⟩
      have hm_le : m_tet z ≤ 0 := by
        have h1 : m_tet z ≤ z u₀ := Finset.inf'_le (fun u => z u) hu₀_σ
        rw [hz.2.2 u₀ hu₀_not] at h1; exact h1
      have hm_ge : 0 ≤ m_tet z := Finset.le_inf' hσ_ne (fun u => z u) (fun u _ => hz.1 u)
      have hm0 : m_tet z = 0 := le_antisymm hm_le hm_ge
      refine ⟨?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · change 0 ≤ σ_tet z b_last; rw [hSigma_last, hm0]; norm_num
        · intro i; rw [hSigma_cast, hm0]; simp [hz.1 i]
      · rw [hSigma_sum, hz.2.1]
      · intro j
        rw [hMapFinset]
        refine Fin.lastCases ?_ ?_ j
        · intro _; change σ_tet z b_last = 0; rw [hSigma_last, hm0]; ring
        · intro i hi
          have hi_not : i ∉ zhTetFinset t := fun hit => hi (Finset.mem_image_of_mem _ hit)
          rw [hSigma_cast, hm0, hz.2.2 i hi_not]; simp

    have hFwdStar : ∀ z ∈ zhSimplexCarrier K.n σ,
        ∃ x ∈ ([a, b, c, d] : List (Fin K.n)),
          σ_tet z ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset (rimMapTet (rimSubst K.n x) t_star)) := by
      intro z hz
      obtain ⟨x, hx_σ, hx_eq⟩ := Finset.exists_mem_eq_inf' hσ_ne (fun u => z u)
      have hm_nn : 0 ≤ m_tet z := Finset.le_inf' hσ_ne (fun u => z u) (fun u _ => hz.1 u)
      refine ⟨x, (hMemList4_iff x).mpr hx_σ, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · change 0 ≤ σ_tet z b_last; rw [hSigma_last]; linarith
        · intro i
          rw [hSigma_cast]
          by_cases hi : i ∈ σ
          · rw [if_pos hi]; linarith [Finset.inf'_le (fun u => z u) hi]
          · rw [if_neg hi]; exact hz.1 i
      · rw [hSigma_sum, hz.2.1]
      · intro j
        rw [hMapFinset, hChildFinset x hx_σ]
        refine Fin.lastCases ?_ ?_ j
        · intro h; exact False.elim (h (Finset.mem_insert_self _ _))
        · intro i hi
          rw [hSigma_cast]
          by_cases hi_σ : i ∈ σ
          · have hix : i = x := by
              by_contra hne
              exact hi (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hi_σ, Finset.notMem_singleton.mpr hne⟩)))
            subst i
            rw [if_pos hx_σ]
            change z x - m_tet z = 0
            linarith [hx_eq]
          · rw [if_neg hi_σ]; exact hz.2.2 i hi_σ

    have hBwdUnsplit : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        t ∈ K.tets → t ≠ t_star →
        ∀ w' ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset (rimMapTet Fin.castSucc t)),
          π_tet w' ∈ zhSimplexCarrier K.n (zhTetFinset t) ∧ σ_tet (π_tet w') = w' := by
      intro t ht hts w' hw'
      rw [hMapFinset] at hw'
      have hw'_last : w' b_last = 0 := hw'.2.2 b_last (hLastNotInCS (zhTetFinset t))
      have hPi_cs : ∀ i : Fin K.n, π_tet w' i = w' (Fin.castSucc i) := by
        intro i; rw [hPi_apply, hw'_last]; ring
      have hPi_mem : π_tet w' ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
        refine ⟨fun i => by rw [hPi_cs]; exact hw'.1 _, by rw [hPi_sum, hw'.2.1], ?_⟩
        intro i hi
        rw [hPi_cs]
        exact hw'.2.2 (Fin.castSucc i) (by simpa [Fin.castSucc_inj] using hi)
      have hNotSub : ¬ (σ ⊆ zhTetFinset t) := fun h => hts ((hSubStarIff t ht).mp h)
      rcases Finset.not_subset.mp hNotSub with ⟨u₀, hu₀_σ, hu₀_not⟩
      have hm_le : m_tet (π_tet w') ≤ 0 := by
        have h1 : m_tet (π_tet w') ≤ π_tet w' u₀ := Finset.inf'_le _ hu₀_σ
        rw [hPi_mem.2.2 u₀ hu₀_not] at h1; exact h1
      have hm_ge : 0 ≤ m_tet (π_tet w') :=
        Finset.le_inf' hσ_ne _ (fun u _ => hPi_mem.1 u)
      have hm0 : m_tet (π_tet w') = 0 := le_antisymm hm_le hm_ge
      refine ⟨hPi_mem, ?_⟩
      ext j
      refine Fin.lastCases ?_ ?_ j
      · change σ_tet (π_tet w') b_last = w' b_last; rw [hSigma_last, hm0, hw'_last]; ring
      · intro i; rw [hSigma_cast, hm0, hPi_cs]; simp

    have hBwdStar : ∀ x ∈ σ,
        ∀ w' ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset (rimMapTet (rimSubst K.n x) t_star)),
          π_tet w' ∈ zhSimplexCarrier K.n σ ∧ σ_tet (π_tet w') = w' := by
      intro x hx_σ w' hw'
      rw [hMapFinset] at hw'
      have hw'_x0 : w' (Fin.castSucc x) = 0 := by
        refine hw'.2.2 (Fin.castSucc x) ?_
        rw [hCastInChild x hx_σ]; exact fun h => h.2 rfl
      have hPi_mem : π_tet w' ∈ zhSimplexCarrier K.n σ := by
        refine ⟨?_, by rw [hPi_sum, hw'.2.1], ?_⟩
        · intro i
          rw [hPi_apply]
          have h1 := hw'.1 (Fin.castSucc i)
          have h2 := hw'.1 b_last
          by_cases hi : i ∈ σ <;> simp [hi] <;> linarith
        · intro i hi
          rw [hPi_apply, if_neg hi, mul_zero, add_zero]
          refine hw'.2.2 (Fin.castSucc i) ?_
          rw [hCastInChild x hx_σ]; exact fun h => hi h.1
      have hm_eq : m_tet (π_tet w') = (1 / 4 : ℝ) * w' b_last := by
        refine le_antisymm ?_ ?_
        · have hle : m_tet (π_tet w') ≤ π_tet w' x := Finset.inf'_le _ hx_σ
          rw [hPi_apply, if_pos hx_σ, hw'_x0] at hle
          linarith
        · refine Finset.le_inf' hσ_ne _ (fun u hu => ?_)
          rw [hPi_apply, if_pos hu]
          linarith [hw'.1 (Fin.castSucc u)]
      refine ⟨hPi_mem, ?_⟩
      ext j
      refine Fin.lastCases ?_ ?_ j
      · change σ_tet (π_tet w') b_last = w' b_last; rw [hSigma_last, hm_eq]; ring
      · intro i
        rw [hSigma_cast, hPi_apply, hm_eq]
        by_cases hi : i ∈ σ <;> simp [hi] <;> ring

    have hCarrPull : ∀ w' ∈ K'.carrier, π_tet w' ∈ K.carrier ∧ σ_tet (π_tet w') = w' := by
      rintro w' ⟨t', ht', hw'⟩
      rw [hK'_tets, List.mem_flatMap] at ht'
      rcases ht' with ⟨t, ht, ht'_em⟩
      by_cases hts : t = t_star
      · subst t
        rw [hEmit_star] at ht'_em
        rcases List.mem_map.mp ht'_em with ⟨x, hx_l, rfl⟩
        obtain ⟨h1, h2⟩ := hBwdStar x ((hMemList4_iff x).mp hx_l) w' hw'
        exact ⟨⟨t_star, ht_star, h1⟩, h2⟩
      · simp only [emit, if_neg hts, List.mem_singleton] at ht'_em
        subst t'
        obtain ⟨h1, h2⟩ := hBwdUnsplit t ht hts w' hw'
        exact ⟨⟨t, ht, h1⟩, h2⟩

    have hInj_π : Set.InjOn π_tet K'.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = σ_tet (π_tet w₁) := (hCarrPull w₁ hw₁).2.symm
        _ = σ_tet (π_tet w₂) := by rw [hEq]
        _ = w₂ := (hCarrPull w₂ hw₂).2

    have hImg_carr : π_tet '' K'.carrier = K.carrier := by
      ext z
      constructor
      · rintro ⟨w', hw', rfl⟩; exact (hCarrPull w' hw').1
      · rintro ⟨t, ht, hz⟩
        by_cases hts : t = t_star
        · subst t
          obtain ⟨x, hx_l, hσz⟩ := hFwdStar z hz
          refine ⟨σ_tet z, ⟨rimMapTet (rimSubst K.n x) t_star, ?_, hσz⟩, hPiSigma z⟩
          rw [hK'_tets]
          exact List.mem_flatMap.mpr ⟨t_star, ht_star, by
            rw [hEmit_star]; exact List.mem_map_of_mem hx_l⟩
        · refine ⟨σ_tet z, ⟨rimMapTet Fin.castSucc t, ?_, hFwdUnsplit t ht hts z hz⟩, hPiSigma z⟩
          rw [hK'_tets]; exact List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hts]⟩

    have hImg_bdry : π_tet '' K'.bdryCarrier = K.bdryCarrier := by
      ext z
      constructor
      · rintro ⟨w', ⟨f', hf'_bdry, hw'⟩, rfl⟩
        rcases (hBdryIff f').mp hf'_bdry with ⟨f, hf_bdry, rfl⟩
        have hw'_last : w' b_last = 0 := hw'.2.2 b_last (hLastNotInCS f)
        have hPi_cs : ∀ i : Fin K.n, π_tet w' i = w' (Fin.castSucc i) := by
          intro i; rw [hPi_apply, hw'_last]; ring
        refine ⟨f, hf_bdry, fun i => by rw [hPi_cs]; exact hw'.1 _, by rw [hPi_sum, hw'.2.1], ?_⟩
        intro i hi
        rw [hPi_cs]; exact hw'.2.2 (Fin.castSucc i) (by simpa [Fin.castSucc_inj] using hi)
      · rintro ⟨f, hf_bdry, hz⟩
        let w' : Fin (K.n + 1) → ℝ := Fin.lastCases 0 z
        have hw'_mem : w' ∈ zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc) := by
          refine ⟨?_, ?_, ?_⟩
          · intro j; refine Fin.lastCases (by simp [w']) (fun i => by simp [w', hz.1 i]) j
          · rw [Fin.sum_univ_castSucc]; simp [w', hz.2.1]
          · intro j
            refine Fin.lastCases ?_ ?_ j
            · intro _; simp [w']
            · intro i hi
              simp only [w', Fin.lastCases_castSucc]
              exact hz.2.2 i (fun hif => hi (Finset.mem_image_of_mem _ hif))
        refine ⟨w', ⟨f.image Fin.castSucc, (hBdryIff _).mpr ⟨f, hf_bdry, rfl⟩, hw'_mem⟩, ?_⟩
        ext i; rw [hPi_apply]; simp [w', b_last]

    have hQ'_in : ∀ t' ∈ Q', t' ∈ K'.tets := by
      intro t' ht'
      rcases List.mem_map.mp ht' with ⟨q, hq, rfl⟩
      have hq_ne : q ≠ t_star := fun h => ht_not_Q (h ▸ hq)
      rw [hK'_tets]
      exact List.mem_flatMap.mpr ⟨q, hQ q hq, by simp [emit, hq_ne, pbtcMapTet, rimMapTet]⟩

    have hMapTetInj : Function.Injective
        (pbtcMapTet (Fin.castSucc : Fin K.n → Fin (K.n + 1))) := by
      rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
      simp only [pbtcMapTet, Prod.mk.injEq, Fin.castSucc_inj] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

    have hImg_Eext : π_tet '' {w' : Fin K'.n → ℝ |
          ∃ t' ∈ K'.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
        {w : Fin K.n → ℝ |
          ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} := by
      ext z
      constructor
      · rintro ⟨w', ⟨t', ht', ht'_not_Q', hw'⟩, rfl⟩
        rw [hK'_tets, List.mem_flatMap] at ht'
        rcases ht' with ⟨t, ht, ht'_em⟩
        by_cases hts : t = t_star
        · subst t
          rw [hEmit_star] at ht'_em
          rcases List.mem_map.mp ht'_em with ⟨x, hx_l, rfl⟩
          exact ⟨t_star, ht_star, ht_not_Q,
            (hBwdStar x ((hMemList4_iff x).mp hx_l) w' hw').1⟩
        · simp only [emit, if_neg hts, List.mem_singleton] at ht'_em
          subst t'
          have ht_not_Q0 : t ∉ Q := fun htQ =>
            ht'_not_Q' (List.mem_map.mpr ⟨t, htQ, rfl⟩)
          exact ⟨t, ht, ht_not_Q0, (hBwdUnsplit t ht hts w' hw').1⟩
      · rintro ⟨t, ht, ht_not_Q0, hz⟩
        by_cases hts : t = t_star
        · subst t
          obtain ⟨x, hx_l, hσz⟩ := hFwdStar z hz
          let c_x := rimMapTet (rimSubst K.n x) t_star
          have hcx_in : c_x ∈ K'.tets := by
            rw [hK'_tets]
            exact List.mem_flatMap.mpr ⟨t_star, ht_star, by
              rw [hEmit_star]; exact List.mem_map_of_mem hx_l⟩
          have hcx_not_Q' : c_x ∉ Q' := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨q, _, hq_eq⟩
            have hb1 : b_last ∈ zhTetFinset c_x := by
              dsimp [c_x]; rw [hMapFinset]
              exact hLastInChild x ((hMemList4_iff x).mp hx_l)
            rw [← hq_eq] at hb1
            change b_last ∈ zhTetFinset (rimMapTet Fin.castSucc q) at hb1
            rw [hMapFinset] at hb1
            exact hLastNotInCS (zhTetFinset q) hb1
          exact ⟨σ_tet z, ⟨c_x, hcx_in, hcx_not_Q', hσz⟩, hPiSigma z⟩
        · let t' := rimMapTet Fin.castSucc t
          have ht'_in : t' ∈ K'.tets := by
            rw [hK'_tets]
            exact List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hts, t']⟩
          have ht'_not_Q' : t' ∉ Q' := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨q, hq, hq_eq⟩
            exact ht_not_Q0 ((hMapTetInj hq_eq) ▸ hq)
          exact ⟨σ_tet z, ⟨t', ht'_in, ht'_not_Q', hFwdUnsplit t ht hts z hz⟩, hPiSigma z⟩

    exact ⟨hFC1_K', hInj_π, hImg_carr, hImg_bdry, hQ'_in, hImg_Eext, hPi_cast, hPi_last⟩

  
  
  
  have hTriStep : ∀ (K : ZHCombMan3)
      (Q : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
      (a b c : Fin K.n),
      IsFC1CombMan3 K →
      (∀ t ∈ Q, t ∈ K.tets) →
      a ≠ b → b ≠ c → c ≠ a →
      (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) →
      (∀ t ∈ Q, ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t)) →
      (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) →
      let K' := fc1spgStellarTri K a b c
      let Q' := Q.map (pbtcMapTet Fin.castSucc)
      let π_tri := fc1spgPiStep a b c
      IsFC1CombMan3 K' ∧
      Set.InjOn π_tri K'.carrier ∧
      π_tri '' K'.carrier = K.carrier ∧
      π_tri '' K'.bdryCarrier = K.bdryCarrier ∧
      (∀ t' ∈ Q', t' ∈ K'.tets) ∧
      π_tri '' {w' : Fin K'.n → ℝ |
          ∃ t' ∈ K'.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
        {w : Fin K.n → ℝ |
          ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} ∧
      (∀ i : Fin K.n, π_tri (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
      π_tri (Pi.single (Fin.last K.n) 1) =
        (1 / 3 : ℝ) • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) := by
    intro K Q a b c hFC1 hQ hab hbc hca hEx hNoQ hNoBdry K_plus Q' π_tri
    have hLinks_K := hFC1.2.2.2.2.2.2
    obtain ⟨hStarEx, _, hNeEmpty, hNodup_plus, hCard4, hVertCover,
        hFaceMult, hOrient, hBdryIff, _⟩ :=
      fc1spg_star_facets_bdry_and_orient K a b c hFC1 hab hbc hca hEx hNoBdry
    obtain ⟨t₁, ht₁, t₂, ht₂, u₁, u₂, ht_ne, hu_ne, hu₁, hu₂, hSet₁, hSet₂, hStarIff⟩ := hStarEx
    obtain ⟨⟨hNodup5, hPerm_last⟩, hLk_untouched, hLk_apex, hLk_face, hBdryStar⟩ :=
      fc1spg_link_strata_and_bdry_star K a b c t₁ t₂ u₁ u₂ hFC1 hab hbc hca hNoBdry
        ht₁ ht₂ ht_ne hu_ne hu₁ hu₂ hSet₁ hSet₂ hStarIff hNodup_plus hBdryIff
    obtain ⟨hSurfRelabel, hBipSphere⟩ := fc1spg_surf2_perm_relabel_and_bipyramid
    have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    let v_last : Fin (K.n + 1) := Fin.last K.n
    have hb_ne : ∀ u : Fin K.n, Fin.castSucc u ≠ v_last := Fin.castSucc_ne_last
    have hb_ne_symm : ∀ u : Fin K.n, v_last ≠ Fin.castSucc u := fun u => (Fin.castSucc_ne_last u).symm
    have hLinks_plus : ∀ v_p : Fin (K.n + 1),
        let lkTris := (K_plus.tets.filter (fun t => decide (v_p ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v_p})
        ((∀ f : Finset (Fin (K.n + 1)), K_plus.isBdryFace f → v_p ∉ f) →
          IsClosedCombSurf2 (K.n + 1) lkTris ∧
          IsSimpleGraphConn (surf2Verts (K.n + 1) lkTris) lkTris ∧
          ((surf2Verts (K.n + 1) lkTris).card : ℤ) - ((surf2Edges (K.n + 1) lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((∃ f : Finset (Fin (K.n + 1)), K_plus.isBdryFace f ∧ v_p ∈ f) →
          IsCombDisk2 (K.n + 1) lkTris ∧
          (∀ e : Finset (Fin (K.n + 1)),
            e ∈ surf2BdryEdges (K.n + 1) lkTris ↔
              (e.card = 2 ∧ v_p ∉ e ∧ K_plus.isBdryFace (insert v_p e))) ∧
          K_plus.closedStar v_p ∩ K_plus.bdryCarrier =
            {w : Fin (K.n + 1) → ℝ | ∃ f : Finset (Fin (K.n + 1)),
              K_plus.isBdryFace f ∧ v_p ∈ f ∧ w ∈ zhSimplexCarrier (K.n + 1) f}) := by
      intro v_p
      refine Fin.lastCases ?_ ?_ v_p
      · constructor
        · intro _
          exact hBipSphere (K.n + 1) (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc c)
            (Fin.castSucc u₁) (Fin.castSucc u₂) _ hNodup5 hPerm_last
        · rintro ⟨f_p, hf_p, hv_in⟩
          exfalso
          obtain ⟨f, _, rfl⟩ := (hBdryIff f_p).mp hf_p
          obtain ⟨w, _, hw_eq⟩ := Finset.mem_image.mp hv_in
          exact Fin.castSucc_ne_last w hw_eq
      · intro v
        let lkK_v := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        let lkKp_v := (K_plus.tets.filter (fun t => decide (Fin.castSucc v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {Fin.castSucc v})
        let tris_v' := lkK_v.map (fun f => f.image Fin.castSucc)
        constructor
        · intro hNoBdry_vp
          have hNoBdry_v : ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
            intro f_b hf_b hv_in
            have hf_p : K_plus.isBdryFace (f_b.image Fin.castSucc) :=
              (hBdryIff _).mpr ⟨f_b, hf_b, rfl⟩
            exact hNoBdry_vp _ hf_p (Finset.mem_image_of_mem Fin.castSucc hv_in)
          have hSph_K := (hLinks_K v).1 hNoBdry_v
          have hSph_v' :=
            (hSurfRelabel K.n (K.n + 1) Fin.castSucc lkK_v tris_v' hInjCS
              (List.Perm.refl _)).1 hSph_K
          have hv_last_not : v_last ∉ surf2Verts (K.n + 1) tris_v' := by
            intro hmem
            obtain ⟨_, ⟨g, hg_mem, hv_g⟩⟩ := Finset.mem_filter.mp hmem
            obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg_mem
            obtain ⟨w, _, hw_eq⟩ := Finset.mem_image.mp hv_g
            exact Fin.castSucc_ne_last w hw_eq
          obtain ⟨hTriStel, hEdgeStel⟩ :=
            fc1spg_surf2_tri_and_edge_stellar (K.n + 1) tris_v' v_last
              hSph_v'.1 hSph_v'.2.1 hSph_v'.2.2 hv_last_not
          by_cases hva : v = a
          · obtain ⟨_, hEdgeMem, hPermLk⟩ :=
              hLk_face v b c (by rw [hva]) (hva ▸ hab) hbc (hva ▸ hca)
            exact hEdgeStel (Fin.castSucc b) (Fin.castSucc c) lkKp_v
              (fun h => hbc (hInjCS h)) hEdgeMem hPermLk
          · by_cases hvb : v = b
            · have hSet_bca : ({v, c, a} : Finset (Fin K.n)) = {a, b, c} := by
                rw [hvb]; ext w
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                       fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
              obtain ⟨_, hEdgeMem, hPermLk⟩ :=
                hLk_face v c a hSet_bca (hvb ▸ hbc) hca (hvb ▸ hab)
              exact hEdgeStel (Fin.castSucc c) (Fin.castSucc a) lkKp_v
                (fun h => hca (hInjCS h)) hEdgeMem hPermLk
            · by_cases hvc : v = c
              · have hSet_cab : ({v, a, b} : Finset (Fin K.n)) = {a, b, c} := by
                  rw [hvc]; ext w
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                         fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
                obtain ⟨_, hEdgeMem, hPermLk⟩ :=
                  hLk_face v a b hSet_cab (hvc ▸ hca) hab (hvc ▸ hbc)
                exact hEdgeStel (Fin.castSucc a) (Fin.castSucc b) lkKp_v
                  (fun h => hab (hInjCS h)) hEdgeMem hPermLk
              · by_cases hvu : v = u₁ ∨ v = u₂
                · obtain ⟨_, hTriMem, hPermLk⟩ := hLk_apex v hvu
                  exact hTriStel (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc c) lkKp_v
                    (fun h => hab (hInjCS h)) (fun h => hbc (hInjCS h)) (fun h => hca (hInjCS h))
                    hTriMem hPermLk
                · have hv_not5 : v ∉ ({a, b, c, u₁, u₂} : Finset (Fin K.n)) := by
                    simp [hva, hvb, hvc, not_or.mp hvu]
                  have hEqLk : lkKp_v = tris_v' := hLk_untouched v hv_not5
                  change IsClosedCombSurf2 (K.n + 1) lkKp_v ∧
                    IsSimpleGraphConn (surf2Verts (K.n + 1) lkKp_v) lkKp_v ∧
                    ((surf2Verts (K.n + 1) lkKp_v).card : ℤ) -
                      ((surf2Edges (K.n + 1) lkKp_v).card : ℤ) + (lkKp_v.length : ℤ) = 2
                  rw [hEqLk]
                  exact hSph_v'
        · rintro ⟨f_p, hf_p, hv_in_fp⟩
          obtain ⟨f_b, hf_b, rfl⟩ := (hBdryIff f_p).mp hf_p
          obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.mem_image.mp hv_in_fp
          have hv_in_fb : v ∈ f_b := hInjCS hv₀_eq ▸ hv₀_mem
          have hExBdry_v : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f :=
            ⟨f_b, hf_b, hv_in_fb⟩
          obtain ⟨hDisk_v, hBdryEdges_v, _⟩ := (hLinks_K v).2 hExBdry_v
          obtain ⟨hv_not5, hStarEq_vp⟩ := hBdryStar v hExBdry_v
          have hEqLk : lkKp_v = tris_v' := hLk_untouched v hv_not5
          obtain ⟨hDisk_vp, hBdryEdges_img⟩ :=
            (hSurfRelabel K.n (K.n + 1) Fin.castSucc lkK_v lkKp_v hInjCS
              (hEqLk ▸ List.Perm.refl _)).2 hDisk_v
          refine ⟨hDisk_vp, ?_, hStarEq_vp⟩
          intro e_p
          constructor
          · intro hep_mem
            change e_p ∈ surf2BdryEdges (K.n + 1) lkKp_v at hep_mem
            rw [hBdryEdges_img] at hep_mem
            obtain ⟨e, he_mem, rfl⟩ := Finset.mem_image.mp hep_mem
            obtain ⟨he_card, hv_not_e, hIns_K⟩ := (hBdryEdges_v e).mp he_mem
            refine ⟨(Finset.card_image_of_injective e hInjCS).trans he_card, ?_, ?_⟩
            · intro hv_img
              obtain ⟨w, hw_e, hw_eq⟩ := Finset.mem_image.mp hv_img
              exact hv_not_e (hInjCS hw_eq ▸ hw_e)
            · exact (hBdryIff _).mpr ⟨insert v e, hIns_K, by simp only [Finset.image_insert]; rfl⟩
          · rintro ⟨hep_card, hv_not_ep, hIns_Kp⟩
            obtain ⟨f, hf_bdry, hEq_f⟩ := (hBdryIff _).mp hIns_Kp
            have hv_in_img : Fin.castSucc v ∈ f.image Fin.castSucc := by
              rw [← hEq_f]; exact Finset.mem_insert_self _ _
            obtain ⟨w, hw_f, hw_eq⟩ := Finset.mem_image.mp hv_in_img
            have hv_f : v ∈ f := hInjCS hw_eq ▸ hw_f
            let e : Finset (Fin K.n) := f.erase v
            have hIns_ve : insert v e = f := Finset.insert_erase hv_f
            have hv_not_e : v ∉ e := Finset.notMem_erase v f
            have hv_not_e_img : Fin.castSucc v ∉ e.image Fin.castSucc := by
              intro hmem
              obtain ⟨u, hu_e, hu_eq⟩ := Finset.mem_image.mp hmem
              exact hv_not_e (hInjCS hu_eq ▸ hu_e)
            have hIns_eq : insert (Fin.castSucc v) e_p =
                insert (Fin.castSucc v) (e.image Fin.castSucc) :=
              hEq_f.trans (by rw [← hIns_ve]; simp)
            have hep_eq : e_p = e.image Fin.castSucc := by
              calc e_p = (insert (Fin.castSucc v) e_p).erase (Fin.castSucc v) :=
                    (Finset.erase_insert hv_not_ep).symm
                _ = (insert (Fin.castSucc v) (e.image Fin.castSucc)).erase (Fin.castSucc v) := by
                    rw [hIns_eq]
                _ = e.image Fin.castSucc := Finset.erase_insert hv_not_e_img
            have he_card : e.card = 2 := by
              rw [← Finset.card_image_of_injective e hInjCS, ← hep_eq]; exact hep_card
            have he_mem : e ∈ surf2BdryEdges K.n lkK_v :=
              (hBdryEdges_v e).mpr ⟨he_card, hv_not_e, hIns_ve.symm ▸ hf_bdry⟩
            change e_p ∈ surf2BdryEdges (K.n + 1) lkKp_v
            rw [hBdryEdges_img, hep_eq]
            exact Finset.mem_image_of_mem _ he_mem
    have hFC1_plus : IsFC1CombMan3 K_plus :=
      ⟨hNeEmpty, hNodup_plus, hCard4, hVertCover, hFaceMult, hOrient, hLinks_plus⟩

    
    let σ3 : Finset (Fin K.n) := {a, b, c}
    have hσ3_card : σ3.card = 3 := by
      have ha_not : a ∉ ({b, c} : Finset (Fin K.n)) := by simp [hab, hca.symm]
      have hb_not : b ∉ ({c} : Finset (Fin K.n)) := by simp [hbc]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
        Finset.card_singleton]
    have hSumSingle : ∀ (w : Fin (K.n + 1) → ℝ) (u : Fin K.n),
        (∑ v : Fin K.n, w (Fin.castSucc v) • (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) u =
          w (Fin.castSucc u) := by
      intro w u
      rw [Finset.sum_apply, Finset.sum_eq_single u]
      · simp [Pi.single_eq_same]
      · intro v _ hvu; simp [Pi.single_eq_of_ne hvu.symm]
      · intro hu_not; exact absurd (Finset.mem_univ u) hu_not
    have hTriSingle : ∀ u : Fin K.n,
        (Pi.single a (1 : ℝ) : Fin K.n → ℝ) u +
          (Pi.single b (1 : ℝ) : Fin K.n → ℝ) u +
          (Pi.single c (1 : ℝ) : Fin K.n → ℝ) u =
          if u ∈ σ3 then 1 else 0 := by
      intro u
      by_cases hua : u = a
      · subst u; simp [σ3, Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hca.symm]
      · by_cases hub : u = b
        · subst u; simp [σ3, Pi.single_eq_of_ne hab.symm, Pi.single_eq_same, Pi.single_eq_of_ne hbc]
        · by_cases huc : u = c
          · subst u; simp [σ3, Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]
          · simp [σ3, hua, hub, huc, Pi.single_eq_of_ne]
    have hPi_apply : ∀ (w : Fin (K.n + 1) → ℝ) (u : Fin K.n),
        π_tri w u = w (Fin.castSucc u) + w v_last * (if u ∈ σ3 then (1 / 3 : ℝ) else 0) := by
      intro w u
      change (((∑ v : Fin K.n, w (Fin.castSucc v) • (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) +
        w v_last • ((1 / 3 : ℝ) •
          (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ) :
            Fin K.n → ℝ))) : Fin K.n → ℝ) u = _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hSumSingle w u, hTriSingle u]
      split_ifs <;> ring
    have hPi_cast : ∀ i : Fin K.n, π_tri (Pi.single (Fin.castSucc i) 1) = Pi.single i 1 := by
      intro i; ext j
      rw [hPi_apply]
      have hlast0 : (Pi.single (Fin.castSucc i) (1 : ℝ) : Fin (K.n + 1) → ℝ) v_last = 0 := by
        simp [hb_ne_symm]
      rw [hlast0, zero_mul, add_zero]
      by_cases hij : j = i
      · subst j; simp
      · simp [hij, Fin.castSucc_inj.not.mpr hij]
    have hPi_last : π_tri (Pi.single v_last 1) =
        (1 / 3 : ℝ) • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) := by
      change (∑ v : Fin K.n,
          ((Pi.single v_last (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc v)) •
            (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) +
        ((Pi.single v_last (1 : ℝ) : Fin (K.n + 1) → ℝ) v_last) •
          ((1 / 3 : ℝ) •
            (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ) : Fin K.n → ℝ)) = _
      have hSumZero : (∑ v : Fin K.n,
          ((Pi.single v_last (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc v)) •
            (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) = 0 := by
        refine Finset.sum_eq_zero (fun v _ => ?_)
        have h0 : (Pi.single v_last (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc v) = 0 := by
          simp [hb_ne]
        rw [h0, zero_smul]
      rw [hSumZero, zero_add, Pi.single_eq_same, one_smul]

    have hσ3_ne : σ3.Nonempty := ⟨a, by simp [σ3]⟩
    let m_tri : (Fin K.n → ℝ) → ℝ := fun z => σ3.inf' hσ3_ne (fun u => z u)
    let σ_tri : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) :=
      fun z => Fin.lastCases (3 * m_tri z) (fun i => if i ∈ σ3 then z i - m_tri z else z i)
    have hSigma_last : ∀ z : Fin K.n → ℝ, σ_tri z v_last = 3 * m_tri z := by
      intro z; simp [σ_tri, v_last]
    have hSigma_cast : ∀ (z : Fin K.n → ℝ) (i : Fin K.n),
        σ_tri z (Fin.castSucc i) = if i ∈ σ3 then z i - m_tri z else z i := by
      intro z i; simp [σ_tri]
    have hPiSigma : ∀ z : Fin K.n → ℝ, π_tri (σ_tri z) = z := by
      intro z; ext i
      rw [hPi_apply, hSigma_cast, hSigma_last]
      by_cases hi : i ∈ σ3 <;> simp [hi] <;> ring
    have hSumIte3 : ∑ i : Fin K.n, (if i ∈ σ3 then (1 : ℝ) else 0) = 3 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hσ3_card]
      norm_num
    have hPi_sum : ∀ w : Fin (K.n + 1) → ℝ,
        ∑ i : Fin K.n, π_tri w i = ∑ j : Fin (K.n + 1), w j := by
      intro w
      simp_rw [hPi_apply]
      have hFactor : ∀ i : Fin K.n,
          w v_last * (if i ∈ σ3 then (1 / 3 : ℝ) else 0) =
          (w v_last * (1 / 3 : ℝ)) * (if i ∈ σ3 then (1 : ℝ) else 0) := by
        intro i; by_cases hi : i ∈ σ3 <;> simp [hi]
      simp_rw [hFactor]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumIte3]
      rw [Fin.sum_univ_castSucc]; dsimp only [v_last]; ring
    have hSigma_sum : ∀ z : Fin K.n → ℝ,
        ∑ j : Fin (K.n + 1), σ_tri z j = ∑ i : Fin K.n, z i := by
      intro z; rw [← hPi_sum (σ_tri z), hPiSigma z]

    have hMapRef : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
        (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
        zhTetFinset (zhRefMapTet4 g t) = (zhTetFinset t).image g := by
      intro m₁ m₂ g t; ext w; simp [zhTetFinset, zhRefMapTet4]
    have hChildSet3 : ∀ (s : Finset (Fin K.n)) (x : Fin K.n), x ∈ s →
        s.image (fc1spgSubstVert x) = insert v_last ((s \ {x}).image Fin.castSucc) := by
      intro s x hx; ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton, fc1spgSubstVert]
      constructor
      · rintro ⟨u, hu, hEq⟩
        by_cases hux : u = x
        · rw [if_pos hux] at hEq; exact Or.inl hEq.symm
        · rw [if_neg hux] at hEq; exact Or.inr ⟨u, ⟨hu, hux⟩, hEq⟩
      · rintro (rfl | ⟨u, ⟨hu, hux⟩, rfl⟩)
        · exact ⟨x, hx, if_pos rfl⟩
        · exact ⟨u, hu, if_neg hux⟩
    have hLastNotInCS3 : ∀ s : Finset (Fin K.n), v_last ∉ s.image Fin.castSucc := by
      intro s hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
      exact Fin.castSucc_ne_last u hu

    have hFwdUnsplit3 : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ¬ (σ3 ⊆ zhTetFinset t) →
        ∀ z ∈ zhSimplexCarrier K.n (zhTetFinset t),
          σ_tri z ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset (zhRefMapTet4 Fin.castSucc t)) := by
      intro t hNotSub z hz
      rcases Finset.not_subset.mp hNotSub with ⟨u₀, hu₀_σ, hu₀_not⟩
      have hm_le : m_tri z ≤ 0 := by
        have h1 : m_tri z ≤ z u₀ := Finset.inf'_le (fun u => z u) hu₀_σ
        rw [hz.2.2 u₀ hu₀_not] at h1; exact h1
      have hm_ge : 0 ≤ m_tri z := Finset.le_inf' hσ3_ne (fun u => z u) (fun u _ => hz.1 u)
      have hm0 : m_tri z = 0 := le_antisymm hm_le hm_ge
      refine ⟨?_, by rw [hSigma_sum, hz.2.1], ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · change 0 ≤ σ_tri z v_last; rw [hSigma_last, hm0]; norm_num
        · intro i; rw [hSigma_cast, hm0]; simp [hz.1 i]
      · intro j
        rw [hMapRef]
        refine Fin.lastCases ?_ ?_ j
        · intro _; change σ_tri z v_last = 0; rw [hSigma_last, hm0]; ring
        · intro i hi
          have hi_not : i ∉ zhTetFinset t := fun hit => hi (Finset.mem_image_of_mem _ hit)
          rw [hSigma_cast, hm0, hz.2.2 i hi_not]; simp

    have hFwdSplit3 : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        σ3 ⊆ zhTetFinset t →
        ∀ z ∈ zhSimplexCarrier K.n (zhTetFinset t),
          ∃ x ∈ ([a, b, c] : List (Fin K.n)),
            σ_tri z ∈ zhSimplexCarrier (K.n + 1)
              (zhTetFinset (zhRefMapTet4 (fc1spgSubstVert x) t)) := by
      intro t hSub z hz
      obtain ⟨x, hx_σ, hx_eq⟩ := Finset.exists_mem_eq_inf' hσ3_ne (fun u => z u)
      have hm_nn : 0 ≤ m_tri z := Finset.le_inf' hσ3_ne (fun u => z u) (fun u _ => hz.1 u)
      have hx_list : x ∈ ([a, b, c] : List (Fin K.n)) := by simpa [σ3] using hx_σ
      refine ⟨x, hx_list, ?_, by rw [hSigma_sum, hz.2.1], ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · change 0 ≤ σ_tri z v_last; rw [hSigma_last]; linarith
        · intro i
          rw [hSigma_cast]
          by_cases hi : i ∈ σ3
          · rw [if_pos hi]; linarith [Finset.inf'_le (fun u => z u) hi]
          · rw [if_neg hi]; exact hz.1 i
      · intro j
        rw [hMapRef, hChildSet3 (zhTetFinset t) x (hSub hx_σ)]
        refine Fin.lastCases ?_ ?_ j
        · intro h; exact False.elim (h (Finset.mem_insert_self _ _))
        · intro i hi
          rw [hSigma_cast]
          by_cases hi_t : i ∈ zhTetFinset t
          · have hix : i = x := by
              by_contra hne
              exact hi (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
                  ⟨hi_t, Finset.notMem_singleton.mpr hne⟩)))
            subst i
            rw [if_pos hx_σ]
            change z x - m_tri z = 0
            linarith [hx_eq]
          · have hi_not_σ : i ∉ σ3 := fun hiσ => hi_t (hSub hiσ)
            rw [if_neg hi_not_σ]; exact hz.2.2 i hi_t

    have hBwdUnsplit3 : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ¬ (σ3 ⊆ zhTetFinset t) →
        ∀ w' ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset (zhRefMapTet4 Fin.castSucc t)),
          π_tri w' ∈ zhSimplexCarrier K.n (zhTetFinset t) ∧ σ_tri (π_tri w') = w' := by
      intro t hNotSub w' hw'
      rw [hMapRef] at hw'
      have hw'_last : w' v_last = 0 := hw'.2.2 v_last (hLastNotInCS3 (zhTetFinset t))
      have hPi_cs : ∀ i : Fin K.n, π_tri w' i = w' (Fin.castSucc i) := by
        intro i; rw [hPi_apply, hw'_last]; ring
      have hPi_mem : π_tri w' ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
        refine ⟨fun i => by rw [hPi_cs]; exact hw'.1 _, by rw [hPi_sum, hw'.2.1], ?_⟩
        intro i hi; rw [hPi_cs]
        exact hw'.2.2 (Fin.castSucc i) (by simpa [Fin.castSucc_inj] using hi)
      rcases Finset.not_subset.mp hNotSub with ⟨u₀, hu₀_σ, hu₀_not⟩
      have hm_le : m_tri (π_tri w') ≤ 0 := by
        have h1 : m_tri (π_tri w') ≤ π_tri w' u₀ := Finset.inf'_le _ hu₀_σ
        rw [hPi_mem.2.2 u₀ hu₀_not] at h1; exact h1
      have hm_ge : 0 ≤ m_tri (π_tri w') :=
        Finset.le_inf' hσ3_ne _ (fun u _ => hPi_mem.1 u)
      have hm0 : m_tri (π_tri w') = 0 := le_antisymm hm_le hm_ge
      refine ⟨hPi_mem, ?_⟩
      ext j
      refine Fin.lastCases ?_ ?_ j
      · change σ_tri (π_tri w') v_last = w' v_last; rw [hSigma_last, hm0, hw'_last]; ring
      · intro i; rw [hSigma_cast, hm0, hPi_cs]; simp

    have hBwdSplit3 : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        σ3 ⊆ zhTetFinset t → ∀ x ∈ σ3,
        ∀ w' ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset (zhRefMapTet4 (fc1spgSubstVert x) t)),
          π_tri w' ∈ zhSimplexCarrier K.n (zhTetFinset t) ∧ σ_tri (π_tri w') = w' := by
      intro t hSub x hx_σ w' hw'
      rw [hMapRef, hChildSet3 (zhTetFinset t) x (hSub hx_σ)] at hw'
      have hx_not_child : Fin.castSucc x ∉ insert v_last ((zhTetFinset t \ {x}).image Fin.castSucc) := by
        simp [hb_ne]
      have hw'_x0 : w' (Fin.castSucc x) = 0 := hw'.2.2 (Fin.castSucc x) hx_not_child
      have hPi_mem : π_tri w' ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
        refine ⟨?_, by rw [hPi_sum, hw'.2.1], ?_⟩
        · intro i; rw [hPi_apply]
          have h1 := hw'.1 (Fin.castSucc i)
          have h2 := hw'.1 v_last
          by_cases hi : i ∈ σ3 <;> simp [hi] <;> linarith
        · intro i hi_not_t
          have hi_not_σ : i ∉ σ3 := fun hiσ => hi_not_t (hSub hiσ)
          rw [hPi_apply, if_neg hi_not_σ, mul_zero, add_zero]
          refine hw'.2.2 (Fin.castSucc i) ?_
          simp [hb_ne]
          intro h1; exact False.elim (hi_not_t h1)
      have hm_eq : m_tri (π_tri w') = (1 / 3 : ℝ) * w' v_last := by
        refine le_antisymm ?_ ?_
        · have hle : m_tri (π_tri w') ≤ π_tri w' x := Finset.inf'_le _ hx_σ
          rw [hPi_apply, if_pos hx_σ, hw'_x0] at hle; linarith
        · refine Finset.le_inf' hσ3_ne _ (fun u hu => ?_)
          rw [hPi_apply, if_pos hu]; linarith [hw'.1 (Fin.castSucc u)]
      refine ⟨hPi_mem, ?_⟩
      ext j
      refine Fin.lastCases ?_ ?_ j
      · change σ_tri (π_tri w') v_last = w' v_last; rw [hSigma_last, hm_eq]; ring
      · intro i; rw [hSigma_cast, hPi_apply, hm_eq]
        by_cases hi : i ∈ σ3 <;> simp [hi] <;> ring

    have hCarrPull3 : ∀ w' ∈ K_plus.carrier, π_tri w' ∈ K.carrier ∧ σ_tri (π_tri w') = w' := by
      dsimp only [K_plus, ZHCombMan3.carrier, fc1spgStellarTri]
      rintro w' ⟨t', ht', hw'⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      by_cases hSub : σ3 ⊆ zhTetFinset t
      · simp only [σ3] at hSub
        rw [if_pos hSub] at ht'_em
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
        rcases ht'_em with rfl | rfl | rfl
        · obtain ⟨h1, h2⟩ := hBwdSplit3 t hSub a (by simp [σ3]) w' hw'
          exact ⟨⟨t, ht, h1⟩, h2⟩
        · obtain ⟨h1, h2⟩ := hBwdSplit3 t hSub b (by simp [σ3]) w' hw'
          exact ⟨⟨t, ht, h1⟩, h2⟩
        · obtain ⟨h1, h2⟩ := hBwdSplit3 t hSub c (by simp [σ3]) w' hw'
          exact ⟨⟨t, ht, h1⟩, h2⟩
      · have hNotSub' : ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) := hSub
        rw [if_neg hNotSub', List.mem_singleton] at ht'_em
        subst t'
        obtain ⟨h1, h2⟩ := hBwdUnsplit3 t hSub w' hw'
        exact ⟨⟨t, ht, h1⟩, h2⟩

    have hInj_π3 : Set.InjOn π_tri K_plus.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = σ_tri (π_tri w₁) := (hCarrPull3 w₁ hw₁).2.symm
        _ = σ_tri (π_tri w₂) := by rw [hEq]
        _ = w₂ := (hCarrPull3 w₂ hw₂).2

    have hImg_carr3 : π_tri '' K_plus.carrier = K.carrier := by
      ext z
      constructor
      · rintro ⟨w', hw', rfl⟩; exact (hCarrPull3 w' hw').1
      · rintro ⟨t, ht, hz⟩
        by_cases hSub : σ3 ⊆ zhTetFinset t
        · obtain ⟨x, hx_l, hσz⟩ := hFwdSplit3 t hSub z hz
          refine ⟨σ_tri z, ⟨zhRefMapTet4 (fc1spgSubstVert x) t, ?_, hσz⟩, hPiSigma z⟩
          dsimp [K_plus, fc1spgStellarTri]
          refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          have hSub' : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t := hSub
          rw [if_pos hSub']
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_l ⊢
          rcases hx_l with rfl | rfl | rfl <;> simp
        · refine ⟨σ_tri z, ⟨zhRefMapTet4 Fin.castSucc t, ?_, hFwdUnsplit3 t hSub z hz⟩, hPiSigma z⟩
          dsimp [K_plus, fc1spgStellarTri]
          have hNotSub' : ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) := hSub
          exact List.mem_flatMap.mpr ⟨t, ht, by simp [hNotSub']⟩

    have hImg_bdry3 : π_tri '' K_plus.bdryCarrier = K.bdryCarrier := by
      ext z
      constructor
      · rintro ⟨w', ⟨f', hf'_bdry, hw'⟩, rfl⟩
        rcases (hBdryIff f').mp hf'_bdry with ⟨f, hf_bdry, rfl⟩
        dsimp only [K_plus, fc1spgStellarTri] at w' hw'
        have hw'_last : w' v_last = 0 := hw'.2.2 v_last (hLastNotInCS3 f)
        have hPi_cs : ∀ i : Fin K.n, π_tri w' i = w' (Fin.castSucc i) := by
          intro i; rw [hPi_apply, hw'_last]; ring
        refine ⟨f, hf_bdry, fun i => by rw [hPi_cs]; exact hw'.1 _, by rw [hPi_sum, hw'.2.1], ?_⟩
        intro i hi; rw [hPi_cs]
        exact hw'.2.2 (Fin.castSucc i) (by simpa [Fin.castSucc_inj] using hi)
      · rintro ⟨f, hf_bdry, hz⟩
        let w' : Fin (K.n + 1) → ℝ := Fin.lastCases 0 z
        have hw'_mem : w' ∈ zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc) := by
          refine ⟨?_, ?_, ?_⟩
          · intro j; refine Fin.lastCases (by simp [w']) (fun i => by simp [w', hz.1 i]) j
          · rw [Fin.sum_univ_castSucc]; simp [w', hz.2.1]
          · intro j
            refine Fin.lastCases ?_ ?_ j
            · intro _; simp [w']
            · intro i hi
              simp only [w', Fin.lastCases_castSucc]
              exact hz.2.2 i (fun hif => hi (Finset.mem_image_of_mem _ hif))
        refine ⟨w', ⟨f.image Fin.castSucc, (hBdryIff _).mpr ⟨f, hf_bdry, rfl⟩, hw'_mem⟩, ?_⟩
        ext i; rw [hPi_apply]; simp [w', v_last]

    have hQ'_in3 : ∀ t' ∈ Q', t' ∈ K_plus.tets := by
      intro t' ht'
      rcases List.mem_map.mp ht' with ⟨q, hq, rfl⟩
      have hNotSub : ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset q) := hNoQ q hq
      dsimp [K_plus, fc1spgStellarTri]
      exact List.mem_flatMap.mpr ⟨q, hQ q hq, by simp [hNotSub, pbtcMapTet, zhRefMapTet4]⟩

    have hMapTetInj3 : Function.Injective
        (pbtcMapTet (Fin.castSucc : Fin K.n → Fin (K.n + 1))) := by
      rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
      simp only [pbtcMapTet, Prod.mk.injEq, Fin.castSucc_inj] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

    have hImg_Eext3 : π_tri '' {w' : Fin K_plus.n → ℝ |
          ∃ t' ∈ K_plus.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K_plus.n (zhTetFinset t')} =
        {w : Fin K.n → ℝ |
          ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} := by
      dsimp only [K_plus, fc1spgStellarTri]
      ext z
      constructor
      · rintro ⟨w', ⟨t', ht', ht'_not_Q', hw'⟩, rfl⟩
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        by_cases hSub : σ3 ⊆ zhTetFinset t
        · have hSub' : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t := hSub
          have ht_not_Q0 : t ∉ Q := fun htQ => hNoQ t htQ hSub'
          rw [if_pos hSub'] at ht'_em
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
          rcases ht'_em with rfl | rfl | rfl
          · exact ⟨t, ht, ht_not_Q0, (hBwdSplit3 t hSub a (by simp [σ3]) w' hw').1⟩
          · exact ⟨t, ht, ht_not_Q0, (hBwdSplit3 t hSub b (by simp [σ3]) w' hw').1⟩
          · exact ⟨t, ht, ht_not_Q0, (hBwdSplit3 t hSub c (by simp [σ3]) w' hw').1⟩
        · have hNotSub' : ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) := hSub
          rw [if_neg hNotSub', List.mem_singleton] at ht'_em
          subst t'
          have ht_not_Q0 : t ∉ Q := fun htQ =>
            ht'_not_Q' (List.mem_map.mpr ⟨t, htQ, rfl⟩)
          exact ⟨t, ht, ht_not_Q0, (hBwdUnsplit3 t hSub w' hw').1⟩
      · rintro ⟨t, ht, ht_not_Q0, hz⟩
        by_cases hSub : σ3 ⊆ zhTetFinset t
        · obtain ⟨x, hx_l, hσz⟩ := hFwdSplit3 t hSub z hz
          have hx_σ : x ∈ σ3 := by simpa [σ3] using hx_l
          let c_x := zhRefMapTet4 (fc1spgSubstVert x) t
          have hcx_in : c_x ∈ K_plus.tets := by
            dsimp [K_plus, fc1spgStellarTri, c_x]
            refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            have hSub' : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t := hSub
            rw [if_pos hSub']
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_l ⊢
            rcases hx_l with rfl | rfl | rfl <;> simp
          have hcx_not_Q' : c_x ∉ Q' := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨q, _, hq_eq⟩
            have hb1 : v_last ∈ zhTetFinset c_x := by
              dsimp [c_x]; rw [hMapRef, hChildSet3 (zhTetFinset t) x (hSub hx_σ)]
              exact Finset.mem_insert_self _ _
            rw [← hq_eq] at hb1
            change v_last ∈ zhTetFinset (zhRefMapTet4 Fin.castSucc q) at hb1
            rw [hMapRef] at hb1
            exact hLastNotInCS3 (zhTetFinset q) hb1
          exact ⟨σ_tri z, ⟨c_x, hcx_in, hcx_not_Q', hσz⟩, hPiSigma z⟩
        · let t' := zhRefMapTet4 Fin.castSucc t
          have ht'_in : t' ∈ K_plus.tets := by
            dsimp [K_plus, fc1spgStellarTri, t']
            have hNotSub' : ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) := hSub
            exact List.mem_flatMap.mpr ⟨t, ht, by simp [hNotSub']⟩
          have ht'_not_Q' : t' ∉ Q' := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨q, hq, hq_eq⟩
            exact ht_not_Q0 ((hMapTetInj3 hq_eq) ▸ hq)
          exact ⟨σ_tri z, ⟨t', ht'_in, ht'_not_Q', hFwdUnsplit3 t hSub z hz⟩, hPiSigma z⟩

    exact ⟨hFC1_plus, hInj_π3, hImg_carr3, hImg_bdry3, hQ'_in3, hImg_Eext3, hPi_cast, hPi_last⟩

  
  
  
  let V_Q0 : Finset (Fin K₀.n) :=
    Finset.univ.filter (fun v₀ => ∃ t_q ∈ Q_buf, v₀ ∈ zhTetFinset t_q)
  let I_Q : ∀ (K : ZHCombMan3), (Fin K₀.n → Fin K.n) → Finset (Fin K.n) :=
    fun _ ι => V_Q0.image ι
  let V_bdry : ∀ (K : ZHCombMan3), Finset (Fin K.n) :=
    fun K => Finset.univ.filter (fun v => ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f)

  let RelState : ∀ (K : ZHCombMan3), (Fin K₀.n → Fin K.n) →
      ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)) → Prop :=
    fun K ι π =>
      Function.Injective ι ∧
      (∀ v : Fin K₀.n, π (Pi.single (ι v) 1) = Pi.single v 1) ∧
      IsFC1CombMan3 K ∧
      Set.InjOn π K.carrier ∧
      π '' K.carrier = K₀.carrier ∧
      π '' K.bdryCarrier = K₀.bdryCarrier ∧
      (∀ t ∈ Q_buf, pbtcMapTet ι t ∈ K.tets) ∧
      π '' {w : Fin K.n → ℝ |
          ∃ t' ∈ K.tets, t' ∉ Q_buf.map (pbtcMapTet ι) ∧
            w ∈ zhSimplexCarrier K.n (zhTetFinset t')} =
        {w : Fin K₀.n → ℝ |
          ∃ t ∈ K₀.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)}

  let BdryIsol : ∀ (K : ZHCombMan3), (Fin K₀.n → Fin K.n) → Prop :=
    fun K ι =>
      ∀ t ∈ K.tets, (∃ x ∈ zhTetFinset t, x ∈ I_Q K ι) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f

  have hMapPbtcFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (pbtcMapTet g t) = (zhTetFinset t).image g := by
    intro m₁ m₂ g t; ext w; simp [zhTetFinset, pbtcMapTet]

  have hPbtcComp : ∀ {m₁ m₂ m₃ : ℕ} (g₂ : Fin m₂ → Fin m₃) (g₁ : Fin m₁ → Fin m₂),
      pbtcMapTet (g₂ ∘ g₁) = pbtcMapTet g₂ ∘ pbtcMapTet g₁ := by
    intro m₁ m₂ m₃ g₂ g₁; funext t; rfl

  have hRel_init : RelState K₀ id LinearMap.id := by
    have hMapId : Q_buf.map (pbtcMapTet (id : Fin K₀.n → Fin K₀.n)) = Q_buf := by
      have hId : pbtcMapTet (id : Fin K₀.n → Fin K₀.n) = id := by funext ⟨a, b, c, d⟩; rfl
      rw [hId, List.map_id]
    refine ⟨Function.injective_id, fun _ => rfl, hFC1_0, fun _ _ _ _ h => h,
      Set.image_id _, Set.image_id _, hQ_sub_0, ?_⟩
    rw [hMapId]
    exact Set.image_id _

  have hRel_step : ∀ {K : ZHCombMan3} {ι : Fin K₀.n → Fin K.n}
      {π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)}
      (tets' : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)))
      (π_step : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
      RelState K ι π →
      let K' : ZHCombMan3 := ⟨K.n + 1, tets'⟩
      let Q := Q_buf.map (pbtcMapTet ι)
      let Q' := Q.map (pbtcMapTet Fin.castSucc)
      IsFC1CombMan3 K' →
      Set.InjOn π_step K'.carrier →
      π_step '' K'.carrier = K.carrier →
      π_step '' K'.bdryCarrier = K.bdryCarrier →
      (∀ t' ∈ Q', t' ∈ K'.tets) →
      π_step '' {w' : Fin K'.n → ℝ |
          ∃ t' ∈ K'.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
        {w : Fin K.n → ℝ |
          ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} →
      (∀ i : Fin K.n, π_step (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) →
      RelState K' (Fin.castSucc ∘ ι) (π.comp π_step) := by
    intro K ι π tets' π_step hRel K' Q Q' hFC1' hInj' hCarr' hBdry' hQ'' hEext' hCast'
    have hQ_eq : Q_buf.map (pbtcMapTet (Fin.castSucc ∘ ι)) = Q' := by
      dsimp [Q', Q]
      rw [hPbtcComp, List.map_map]
    refine ⟨(Fin.castSucc_injective K.n).comp hRel.1, ?_, hFC1', ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      simp only [Function.comp_apply, LinearMap.comp_apply]
      rw [hCast' (ι v), hRel.2.1 v]
    · exact hRel.2.2.2.1.comp hInj' (fun w hw => by rw [← hCarr']; exact ⟨w, hw, rfl⟩)
    · rw [LinearMap.coe_comp, Set.image_comp, hCarr', hRel.2.2.2.2.1]
    · rw [LinearMap.coe_comp, Set.image_comp, hBdry', hRel.2.2.2.2.2.1]
    · intro t ht
      exact hQ'' _ (List.mem_map_of_mem (List.mem_map_of_mem ht))
    · rw [hQ_eq, LinearMap.coe_comp, Set.image_comp, hEext', hRel.2.2.2.2.2.2.2]

  have hVertSimplex : ∀ {n : ℕ} (s : Finset (Fin n)) (v : Fin n),
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiv : i = v
      · subst i; simp
      · simp [hiv]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; simp [hbv]
      · intro hv_not; exact absurd (Finset.mem_univ v) hv_not
    · intro i hi
      have hiv : i ≠ v := fun h => hi (h ▸ hv)
      simp [hiv]

  have hIQ_int : ∀ {K : ZHCombMan3} {ι : Fin K₀.n → Fin K.n}
      {π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)},
      RelState K ι π →
      ∀ x ∈ I_Q K ι, ∀ f : Finset (Fin K.n), K.isBdryFace f → x ∉ f := by
    intro K ι π hRel x hx f hf hx_in_f
    rcases Finset.mem_image.mp hx with ⟨v₀, hv₀_VQ, rfl⟩
    obtain ⟨_, ⟨t_q, ht_q, hv₀_tq⟩⟩ := Finset.mem_filter.mp hv₀_VQ
    have hInBdryK : (Pi.single (ι v₀) (1 : ℝ) : Fin K.n → ℝ) ∈ K.bdryCarrier :=
      ⟨f, hf, hVertSimplex f (ι v₀) hx_in_f⟩
    have hInBdry0 : (Pi.single v₀ (1 : ℝ) : Fin K₀.n → ℝ) ∈ K₀.bdryCarrier := by
      rw [← hRel.2.2.2.2.2.1, ← hRel.2.1 v₀]
      exact ⟨Pi.single (ι v₀) 1, hInBdryK, rfl⟩
    rcases hInBdry0 with ⟨f₀, hf₀, hv₀_car⟩
    have hv₀_in_f₀ : v₀ ∈ f₀ := by
      by_contra hnot
      have h0 := hv₀_car.2.2 v₀ hnot
      simp at h0
    exact hQ_int_0 t_q ht_q v₀ hv₀_tq f₀ hf₀ hv₀_in_f₀

  have hBdryShrink : ∀ {K : ZHCombMan3} {ι : Fin K₀.n → Fin K.n}
      {π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)}
      (tets' : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)))
      (π_step : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
      RelState K ι π →
      let K' : ZHCombMan3 := ⟨K.n + 1, tets'⟩
      π_step '' K'.bdryCarrier = K.bdryCarrier →
      (∀ i : Fin K.n, π_step (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) →
      (∃ a₀ ∈ I_Q K ι, 0 < π_step (Pi.single (Fin.last K.n) 1) a₀) →
      V_bdry K' ⊆ (V_bdry K).image Fin.castSucc := by
    intro K ι π tets' π_step hRel K' hBdryEq hCast ⟨a₀, ha₀_IQ, ha₀_pos⟩ v' hv'_bdry
    obtain ⟨_, ⟨f', hf', hv'_f'⟩⟩ := Finset.mem_filter.mp hv'_bdry
    have hMem' : (Pi.single v' (1 : ℝ) : Fin (K.n + 1) → ℝ) ∈ K'.bdryCarrier :=
      ⟨f', hf', hVertSimplex f' v' hv'_f'⟩
    have hMemK : π_step (Pi.single v' 1) ∈ K.bdryCarrier := by
      rw [← hBdryEq]; exact ⟨Pi.single v' 1, hMem', rfl⟩
    rcases hMemK with ⟨f, hf, hSimp⟩
    revert hv'_bdry hv'_f' hMem' hSimp
    refine Fin.lastCases ?_ ?_ v'
    · intro _ _ _ hSimp
      exfalso
      have ha₀_in_f : a₀ ∈ f := by
        by_contra hnot
        have h0 := hSimp.2.2 a₀ hnot
        linarith
      exact hIQ_int hRel a₀ ha₀_IQ f hf ha₀_in_f
    · intro u _ _ _ hSimp
      rw [hCast u] at hSimp
      have hu_in_f : u ∈ f := by
        by_contra hnot
        have h0 := hSimp.2.2 u hnot
        simp at h0
      exact Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨f, hf, hu_in_f⟩⟩)

  let E_ib : ∀ (K : ZHCombMan3), (Fin K₀.n → Fin K.n) → Finset (Fin K.n × Fin K.n) :=
    fun K ι => ((I_Q K ι) ×ˢ (V_bdry K)).filter
      (fun p => ∃ t ∈ K.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t)

  have hPass0_rec : ∀ (m : ℕ) (K : ZHCombMan3) (ι : Fin K₀.n → Fin K.n)
      (π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
      RelState K ι π → (E_ib K ι).card = m →
      ∃ (K_p0 : ZHCombMan3) (ι_p0 : Fin K₀.n → Fin K_p0.n)
        (π_p0 : (Fin K_p0.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
        RelState K_p0 ι_p0 π_p0 ∧ BdryIsol K_p0 ι_p0 := by
    intro m
    refine Nat.strongRecOn m (fun m ih K ι π hRel hCard => ?_)
    by_cases hEmpty : (E_ib K ι).Nonempty
    · obtain ⟨⟨a, b⟩, hab_mem⟩ := hEmpty
      obtain ⟨hab_prod, hex_t⟩ := Finset.mem_filter.mp hab_mem
      obtain ⟨ha_IQ, hb_bdry⟩ := Finset.mem_product.mp hab_prod
      obtain ⟨_, ⟨f_b, hf_b, hb_fb⟩⟩ := Finset.mem_filter.mp hb_bdry
      have hab_ne : a ≠ b := fun h => hIQ_int hRel a ha_IQ f_b hf_b (h ▸ hb_fb)
      let Q := Q_buf.map (pbtcMapTet ι)
      have hQ_sub : ∀ q ∈ Q, q ∈ K.tets := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨t_q, ht_q, rfl⟩
        exact hRel.2.2.2.2.2.2.1 t_q ht_q
      have hNoQ : ∀ q ∈ Q, ¬ (a ∈ zhTetFinset q ∧ b ∈ zhTetFinset q) := by
        rintro q hq ⟨_, hb_q⟩
        rcases List.mem_map.mp hq with ⟨t_q, ht_q, rfl⟩
        rw [hMapPbtcFinset] at hb_q
        rcases Finset.mem_image.mp hb_q with ⟨v₀, hv₀_tq, hv₀_eq⟩
        have hb_IQ : b ∈ I_Q K ι :=
          Finset.mem_image.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, ⟨t_q, ht_q, hv₀_tq⟩⟩, hv₀_eq⟩
        exact hIQ_int hRel b hb_IQ f_b hf_b hb_fb
      obtain ⟨hFC1', hInj', hCarr', hBdry', hQ'', hEext', hCast', hLast'⟩ :=
        hEdgeStep K Q a b hRel.2.2.1 hQ_sub hab_ne hex_t hNoQ
      let K' := fc1iMidBisect K a b
      let ι' : Fin K₀.n → Fin K'.n := Fin.castSucc ∘ ι
      let π_ab := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      let π' := π.comp π_ab
      have hRel' : RelState K' ι' π' :=
        hRel_step K'.tets π_ab hRel hFC1' hInj' hCarr' hBdry' hQ'' hEext' hCast'
      have ha_pos : 0 < π_ab (Pi.single (Fin.last K.n) 1) a := by
        rw [hLast']
        simp [hab_ne]
      have hBdrySub : V_bdry K' ⊆ (V_bdry K).image Fin.castSucc :=
        hBdryShrink K'.tets π_ab hRel hBdry' hCast' ⟨a, ha_IQ, ha_pos⟩
      have hIQ_eq : I_Q K' ι' = (I_Q K ι).image Fin.castSucc := by
        dsimp only [I_Q, ι', K', fc1iMidBisect]
        ext x; simp
      have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
        Fin.castSucc_injective K.n
      have hMapFC1i : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
          (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
          zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
        intro m₁ m₂ g t; ext w; simp [zhTetFinset, fc1iMapTet4]
      have hCS_in_rep : ∀ (target u : Fin K.n) (s : Finset (Fin K.n)),
          Fin.castSucc u ∈ s.image (fc1iRepVert target) → u ∈ s ∧ u ≠ target := by
        intro target u s hmem
        rcases Finset.mem_image.mp hmem with ⟨w, hw_s, hw_eq⟩
        dsimp [fc1iRepVert] at hw_eq
        by_cases hwt : w = target
        · rw [if_pos hwt] at hw_eq
          exact False.elim (Fin.castSucc_ne_last u hw_eq.symm)
        · rw [if_neg hwt] at hw_eq
          have hwu : w = u := hInjCS hw_eq
          exact ⟨hwu ▸ hw_s, hwu ▸ hwt⟩
      have hEib_sub : E_ib K' ι' ⊆
          ((E_ib K ι).erase (a, b)).image (Prod.map Fin.castSucc Fin.castSucc) := by
        rintro ⟨a', b'⟩ hp'
        obtain ⟨hp'_prod, ⟨t', ht', ha'_t', hb'_t'⟩⟩ := Finset.mem_filter.mp hp'
        obtain ⟨ha'_IQ, hb'_bdry⟩ := Finset.mem_product.mp hp'_prod
        rw [hIQ_eq] at ha'_IQ
        rcases Finset.mem_image.mp ha'_IQ with ⟨u, hu_IQ, rfl⟩
        rcases Finset.mem_image.mp (hBdrySub hb'_bdry) with ⟨v, hv_bdry, rfl⟩
        dsimp [K', fc1iMidBisect] at t' ht' ha'_t' hb'_t'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        have huv_t_ne : (u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t) ∧ (u, v) ≠ (a, b) := by
          by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
          · rw [if_pos hab_t] at ht'_em
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
            rcases ht'_em with rfl | rfl
            · rw [hMapFC1i] at ha'_t' hb'_t'
              obtain ⟨hu_t, _⟩ := hCS_in_rep b u (zhTetFinset t) ha'_t'
              obtain ⟨hv_t, hvb⟩ := hCS_in_rep b v (zhTetFinset t) hb'_t'
              exact ⟨⟨hu_t, hv_t⟩, fun hEq => hvb (Prod.mk.inj hEq).2⟩
            · rw [hMapFC1i] at ha'_t' hb'_t'
              obtain ⟨hu_t, hua⟩ := hCS_in_rep a u (zhTetFinset t) ha'_t'
              obtain ⟨hv_t, _⟩ := hCS_in_rep a v (zhTetFinset t) hb'_t'
              exact ⟨⟨hu_t, hv_t⟩, fun hEq => hua (Prod.mk.inj hEq).1⟩
          · rw [if_neg hab_t, List.mem_singleton] at ht'_em
            subst t'
            rw [hMapFC1i] at ha'_t' hb'_t'
            rcases Finset.mem_image.mp ha'_t' with ⟨u₀, hu₀_t, hu₀_eq⟩
            rcases Finset.mem_image.mp hb'_t' with ⟨v₀, hv₀_t, hv₀_eq⟩
            have hu_t : u ∈ zhTetFinset t := hInjCS hu₀_eq ▸ hu₀_t
            have hv_t : v ∈ zhTetFinset t := hInjCS hv₀_eq ▸ hv₀_t
            refine ⟨⟨hu_t, hv_t⟩, ?_⟩
            intro hEq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact hab_t ⟨hu_t, hv_t⟩
        have huv_mem : (u, v) ∈ (E_ib K ι).erase (a, b) :=
          Finset.mem_erase.mpr ⟨huv_t_ne.2,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_IQ, hv_bdry⟩,
              ⟨t, ht, huv_t_ne.1⟩⟩⟩
        exact Finset.mem_image.mpr ⟨(u, v), huv_mem, rfl⟩
      have hLt : (E_ib K' ι').card < m := by
        calc (E_ib K' ι').card
            ≤ (((E_ib K ι).erase (a, b)).image (Prod.map Fin.castSucc Fin.castSucc)).card :=
              Finset.card_le_card hEib_sub
          _ ≤ ((E_ib K ι).erase (a, b)).card := Finset.card_image_le
          _ < (E_ib K ι).card := Finset.card_erase_lt_of_mem hab_mem
          _ = m := hCard
      exact ih (E_ib K' ι').card hLt K' ι' π' hRel' rfl
    · refine ⟨K, ι, π, hRel, ?_⟩
      intro t ht ⟨x, hx_t, hx_IQ⟩ v hv_t f hf hv_f
      have hv_bdry : v ∈ V_bdry K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨f, hf, hv_f⟩⟩
      have hxv_mem : (x, v) ∈ E_ib K ι :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx_IQ, hv_bdry⟩, ⟨t, ht, hx_t, hv_t⟩⟩
      exact hEmpty ⟨(x, v), hxv_mem⟩

  obtain ⟨K_p0, ι_p0, π_p0, hRel_p0, hIsol_p0⟩ :=
    hPass0_rec (E_ib K₀ id).card K₀ id LinearMap.id hRel_init rfl

  
  
  
  let Chords : ℕ → ∀ (K : ZHCombMan3), (Fin K₀.n → Fin K.n) → Finset (Finset (Fin K.n)) :=
    fun k K ι =>
      ((I_Q K ι).powersetCard k).filter (fun σ =>
        (∃ t ∈ K.tets, σ ⊆ zhTetFinset t) ∧
        (∀ q ∈ Q_buf.map (pbtcMapTet ι), ¬ (σ ⊆ zhTetFinset q)))

  have hStellarInvar : ∀ {K : ZHCombMan3} {ι : Fin K₀.n → Fin K.n}
      (tets' : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)))
      (σ₀ : Finset (Fin K.n)) (a₀ : Fin K.n),
      let K' : ZHCombMan3 := ⟨K.n + 1, tets'⟩
      let ι' : Fin K₀.n → Fin (K.n + 1) := Fin.castSucc ∘ ι
      BdryIsol K ι →
      σ₀ ⊆ I_Q K ι →
      a₀ ∈ σ₀ →
      V_bdry K' ⊆ (V_bdry K).image Fin.castSucc →
      (∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
        (¬ (σ₀ ⊆ zhTetFinset t) ∧ t' = pbtcMapTet Fin.castSucc t) ∨
        (σ₀ ⊆ zhTetFinset t ∧ ∃ x ∈ σ₀,
          zhTetFinset t' = insert (Fin.last K.n) ((zhTetFinset t \ {x}).image Fin.castSucc))) →
      BdryIsol K' ι' ∧
      (∀ m : ℕ, Chords m K' ι' ⊆
        ((Chords m K ι).erase σ₀).image (fun τ => τ.image Fin.castSucc)) := by
    intro K ι tets' σ₀ a₀ K' ι' hIsol hσ₀_IQ ha₀_σ₀ hBdrySub hDichot
    have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    have hIQ_eq : I_Q K' ι' = (I_Q K ι).image Fin.castSucc := by
      dsimp [I_Q, ι']; rw [Finset.image_image]
    have hQ_eq : Q_buf.map (pbtcMapTet ι') =
        (Q_buf.map (pbtcMapTet ι)).map (pbtcMapTet Fin.castSucc) := by
      dsimp [ι']; rw [hPbtcComp, List.map_map]
    constructor
    · intro t' ht' ⟨y', hy'_t', hy'_IQ'⟩ v' hv'_t' f' hf' hv'_f'
      have hv'_bdry : v' ∈ V_bdry K' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v', ⟨f', hf', hv'_f'⟩⟩
      rcases Finset.mem_image.mp (hBdrySub hv'_bdry) with ⟨v, hv_bdry, rfl⟩
      obtain ⟨_, ⟨f, hf, hv_f⟩⟩ := Finset.mem_filter.mp hv_bdry
      rcases hDichot t' ht' with ⟨t, ht, ⟨_, rfl⟩ | ⟨hσ_sub, x, _, hSetEq⟩⟩
      · rw [hMapPbtcFinset] at hy'_t' hv'_t'
        rw [hIQ_eq] at hy'_IQ'
        rcases Finset.mem_image.mp hy'_IQ' with ⟨y, hy_IQ, rfl⟩
        rcases Finset.mem_image.mp hy'_t' with ⟨y₀, hy₀_t, hy₀_eq⟩
        rcases Finset.mem_image.mp hv'_t' with ⟨v₀, hv₀_t, hv₀_eq⟩
        exact hIsol t ht ⟨y, hInjCS hy₀_eq ▸ hy₀_t, hy_IQ⟩
          v (hInjCS hv₀_eq ▸ hv₀_t) f hf hv_f
      · rw [hSetEq] at hv'_t'
        rcases Finset.mem_insert.mp hv'_t' with hEqLast | hv_img
        · exact Fin.castSucc_ne_last v hEqLast
        · rcases Finset.mem_image.mp hv_img with ⟨v₀, hv₀_sd, hv₀_eq⟩
          have hv_t : v ∈ zhTetFinset t :=
            hInjCS hv₀_eq ▸ (Finset.mem_sdiff.mp hv₀_sd).1
          exact hIsol t ht ⟨a₀, hσ_sub ha₀_σ₀, hσ₀_IQ ha₀_σ₀⟩ v hv_t f hf hv_f
    · intro m τ' hτ'
      obtain ⟨hτ'_pow, ⟨t', ht', hτ'_sub⟩, hτ'_noQ⟩ := Finset.mem_filter.mp hτ'
      obtain ⟨hτ'_IQ', hτ'_card⟩ := Finset.mem_powersetCard.mp hτ'_pow
      rw [hIQ_eq] at hτ'_IQ'
      rcases Finset.subset_image_iff.mp hτ'_IQ' with ⟨τ, hτ_IQ, rfl⟩
      have hτ_card : τ.card = m :=
        (Finset.card_image_of_injective τ hInjCS).symm.trans hτ'_card
      have hτ_t_ne : (∃ t ∈ K.tets, τ ⊆ zhTetFinset t) ∧ τ ≠ σ₀ := by
        rcases hDichot t' ht' with ⟨t, ht, ⟨hNotSub, rfl⟩ | ⟨_, x, hx_σ₀, hSetEq⟩⟩
        · rw [hMapPbtcFinset] at hτ'_sub
          have hsub : τ ⊆ zhTetFinset t :=
            (Finset.image_subset_image_iff hInjCS).mp hτ'_sub
          exact ⟨⟨t, ht, hsub⟩, fun hEq => hNotSub (hEq ▸ hsub)⟩
        · rw [hSetEq] at hτ'_sub
          have hsub_img : τ.image Fin.castSucc ⊆ (zhTetFinset t \ {x}).image Fin.castSucc := by
            intro z hz
            rcases Finset.mem_insert.mp (hτ'_sub hz) with rfl | h2
            · rcases Finset.mem_image.mp hz with ⟨u, _, hu⟩
              exact False.elim (Fin.castSucc_ne_last u hu)
            · exact h2
          have hsub_sd : τ ⊆ zhTetFinset t \ {x} :=
            (Finset.image_subset_image_iff hInjCS).mp hsub_img
          refine ⟨⟨t, ht, fun u hu => (Finset.mem_sdiff.mp (hsub_sd hu)).1⟩, ?_⟩
          intro hEq
          have hx_in_τ : x ∈ τ := hEq.symm ▸ hx_σ₀
          exact (Finset.mem_sdiff.mp (hsub_sd hx_in_τ)).2 (Finset.mem_singleton_self x)
      have hτ_noQ : ∀ q ∈ Q_buf.map (pbtcMapTet ι), ¬ (τ ⊆ zhTetFinset q) := by
        intro q hq hsub_q
        have hq' : pbtcMapTet Fin.castSucc q ∈ Q_buf.map (pbtcMapTet ι') := by
          rw [hQ_eq]; exact List.mem_map_of_mem hq
        refine hτ'_noQ (pbtcMapTet Fin.castSucc q) hq' ?_
        rw [hMapPbtcFinset]
        exact (Finset.image_subset_image_iff hInjCS).mpr hsub_q
      have hτ_mem : τ ∈ (Chords m K ι).erase σ₀ :=
        Finset.mem_erase.mpr ⟨hτ_t_ne.2, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hτ_IQ, hτ_card⟩, hτ_t_ne.1, hτ_noQ⟩⟩
      exact Finset.mem_image.mpr ⟨τ, hτ_mem, rfl⟩

  have hSubstImage : ∀ {n : ℕ} (s : Finset (Fin n)) (x : Fin n) (hx : x ∈ s),
      s.image (fun u => if u = x then Fin.last n else Fin.castSucc u) =
      insert (Fin.last n) ((s \ {x}).image Fin.castSucc) := by
    intro n s x hx; ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, hEq⟩
      by_cases hux : u = x
      · rw [if_pos hux] at hEq; exact Or.inl hEq.symm
      · rw [if_neg hux] at hEq; exact Or.inr ⟨u, ⟨hu, hux⟩, hEq⟩
    · rintro (rfl | ⟨u, ⟨hu, hux⟩, rfl⟩)
      · exact ⟨x, hx, if_pos rfl⟩
      · exact ⟨u, hu, if_neg hux⟩

  
  have hPass1A : ∀ (m : ℕ) (K : ZHCombMan3) (ι : Fin K₀.n → Fin K.n)
      (π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
      RelState K ι π → BdryIsol K ι → (Chords 4 K ι).card = m →
      ∃ (K_a : ZHCombMan3) (ι_a : Fin K₀.n → Fin K_a.n)
        (π_a : (Fin K_a.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
        RelState K_a ι_a π_a ∧ BdryIsol K_a ι_a ∧ Chords 4 K_a ι_a = ∅ := by
    intro m
    refine Nat.strongRecOn m (fun m ih K ι π hRel hIsol hCard => ?_)
    by_cases hNe : (Chords 4 K ι).Nonempty
    · obtain ⟨σ₀, hσ₀_mem⟩ := hNe
      obtain ⟨hσ₀_pow, ⟨t_star, ht_star, hσ₀_sub⟩, hσ₀_noQ⟩ := Finset.mem_filter.mp hσ₀_mem
      obtain ⟨hσ₀_IQ, hσ₀_card4⟩ := Finset.mem_powersetCard.mp hσ₀_pow
      have hFC1 := hRel.2.2.1
      have hσ₀_eq : σ₀ = zhTetFinset t_star :=
        Finset.eq_of_subset_of_card_le hσ₀_sub (by rw [hσ₀_card4, hFC1.2.2.1 t_star ht_star])
      let Q := Q_buf.map (pbtcMapTet ι)
      have hQ_sub : ∀ q ∈ Q, q ∈ K.tets := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨t_q, ht_q, rfl⟩
        exact hRel.2.2.2.2.2.2.1 t_q ht_q
      have ht_not_Q : t_star ∉ Q := fun hq =>
        hσ₀_noQ t_star hq (hσ₀_eq ▸ Finset.Subset.refl _)
      have ha₀_in_t : t_star.1 ∈ zhTetFinset t_star := by simp [zhTetFinset]
      have ha₀_σ₀ : t_star.1 ∈ σ₀ := hσ₀_eq.symm ▸ ha₀_in_t
      have hInt_star : ∀ v ∈ zhTetFinset t_star, ∀ f_b : Finset (Fin K.n),
          K.isBdryFace f_b → v ∉ f_b :=
        hIsol t_star ht_star ⟨t_star.1, ha₀_in_t, hσ₀_IQ ha₀_σ₀⟩
      obtain ⟨hFC1', hInj', hCarr', hBdry', hQ'', hEext', hCast', hLast'⟩ :=
        hTetStep K Q t_star hFC1 hQ_sub ht_star ht_not_Q hInt_star
      let tets' := K.tets.flatMap (fun t =>
        if t = t_star then
          [rimMapTet (rimSubst K.n t.1) t,
           rimMapTet (rimSubst K.n t.2.1) t,
           rimMapTet (rimSubst K.n t.2.2.1) t,
           rimMapTet (rimSubst K.n t.2.2.2) t]
        else
          [rimMapTet Fin.castSucc t])
      let K' : ZHCombMan3 := ⟨K.n + 1, tets'⟩
      let ι' : Fin K₀.n → Fin K'.n := Fin.castSucc ∘ ι
      let π_tet := rimSubdivIncl K.n (zhTetFinset t_star)
      let π' := π.comp π_tet
      have hRel' : RelState K' ι' π' :=
        hRel_step tets' π_tet hRel hFC1' hInj' hCarr' hBdry' hQ'' hEext' hCast'
      have ha₀_pos : 0 < π_tet (Pi.single (Fin.last K.n) 1) t_star.1 := by
        rw [hLast']
        simp [simpBarycenter, ha₀_in_t, hFC1.2.2.1 t_star ht_star]
      have hBdrySub : V_bdry K' ⊆ (V_bdry K).image Fin.castSucc :=
        hBdryShrink tets' π_tet hRel hBdry' hCast' ⟨t_star.1, hσ₀_IQ ha₀_σ₀, ha₀_pos⟩
      have hTetInj : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
        (List.nodup_map_iff_inj_on (List.Nodup.of_map zhTetFinset hFC1.2.1)).mp hFC1.2.1
      have hDichot : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
          (¬ (σ₀ ⊆ zhTetFinset t) ∧ t' = pbtcMapTet Fin.castSucc t) ∨
          (σ₀ ⊆ zhTetFinset t ∧ ∃ x ∈ σ₀,
            zhTetFinset t' = insert (Fin.last K.n) ((zhTetFinset t \ {x}).image Fin.castSucc)) := by
        intro t' ht'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        refine ⟨t, ht, ?_⟩
        by_cases hts : t = t_star
        · subst t
          right
          rw [if_pos rfl] at ht'_em
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
          have hMapR : ∀ x : Fin K.n,
              zhTetFinset (rimMapTet (rimSubst K.n x) t_star) =
              (zhTetFinset t_star).image (fun u => if u = x then Fin.last K.n else Fin.castSucc u) := by
            intro x; ext w; simp [zhTetFinset, rimMapTet, rimSubst]
          refine ⟨hσ₀_eq ▸ Finset.Subset.refl _, ?_⟩
          rcases ht'_em with rfl | rfl | rfl | rfl
          · have hx : t_star.1 ∈ zhTetFinset t_star := by simp [zhTetFinset]
            exact ⟨t_star.1, hσ₀_eq.symm ▸ hx, (hMapR t_star.1).trans (hSubstImage _ _ hx)⟩
          · have hx : t_star.2.1 ∈ zhTetFinset t_star := by simp [zhTetFinset]
            exact ⟨t_star.2.1, hσ₀_eq.symm ▸ hx, (hMapR t_star.2.1).trans (hSubstImage _ _ hx)⟩
          · have hx : t_star.2.2.1 ∈ zhTetFinset t_star := by simp [zhTetFinset]
            exact ⟨t_star.2.2.1, hσ₀_eq.symm ▸ hx, (hMapR t_star.2.2.1).trans (hSubstImage _ _ hx)⟩
          · have hx : t_star.2.2.2 ∈ zhTetFinset t_star := by simp [zhTetFinset]
            exact ⟨t_star.2.2.2, hσ₀_eq.symm ▸ hx, (hMapR t_star.2.2.2).trans (hSubstImage _ _ hx)⟩
        · left
          rw [if_neg hts, List.mem_singleton] at ht'_em
          refine ⟨?_, ht'_em⟩
          intro hSub
          have hSetEq : σ₀ = zhTetFinset t :=
            Finset.eq_of_subset_of_card_le hSub (by rw [hσ₀_card4, hFC1.2.2.1 t ht])
          exact hts (hTetInj t ht t_star ht_star (hSetEq.symm.trans hσ₀_eq))
      obtain ⟨hIsol', hChordsSub⟩ :=
        hStellarInvar tets' σ₀ t_star.1 hIsol hσ₀_IQ ha₀_σ₀ hBdrySub hDichot
      have hLt : (Chords 4 K' ι').card < m := by
        calc (Chords 4 K' ι').card
            ≤ (((Chords 4 K ι).erase σ₀).image (fun τ => τ.image Fin.castSucc)).card :=
              Finset.card_le_card (hChordsSub 4)
          _ ≤ ((Chords 4 K ι).erase σ₀).card := Finset.card_image_le
          _ < (Chords 4 K ι).card := Finset.card_erase_lt_of_mem hσ₀_mem
          _ = m := hCard
      exact ih (Chords 4 K' ι').card hLt K' ι' π' hRel' hIsol' rfl
    · exact ⟨K, ι, π, hRel, hIsol, Finset.not_nonempty_iff_eq_empty.mp hNe⟩

  obtain ⟨K_a, ι_a, π_a, hRel_a, hIsol_a, hC4_a⟩ :=
    hPass1A (Chords 4 K_p0 ι_p0).card K_p0 ι_p0 π_p0 hRel_p0 hIsol_p0 rfl

  
  have hPass1B : ∀ (m : ℕ) (K : ZHCombMan3) (ι : Fin K₀.n → Fin K.n)
      (π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
      RelState K ι π → BdryIsol K ι → Chords 4 K ι = ∅ → (Chords 3 K ι).card = m →
      ∃ (K_b : ZHCombMan3) (ι_b : Fin K₀.n → Fin K_b.n)
        (π_b : (Fin K_b.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
        RelState K_b ι_b π_b ∧ BdryIsol K_b ι_b ∧
        Chords 4 K_b ι_b = ∅ ∧ Chords 3 K_b ι_b = ∅ := by
    intro m
    refine Nat.strongRecOn m (fun m ih K ι π hRel hIsol hC4 hCard => ?_)
    by_cases hNe : (Chords 3 K ι).Nonempty
    · obtain ⟨σ₀, hσ₀_mem⟩ := hNe
      obtain ⟨hσ₀_pow, hσ₀_ex, hσ₀_noQ⟩ := Finset.mem_filter.mp hσ₀_mem
      obtain ⟨hσ₀_IQ, hσ₀_card3⟩ := Finset.mem_powersetCard.mp hσ₀_pow
      rcases Finset.card_eq_three.mp hσ₀_card3 with ⟨a, b, c, hab, hac, hbc, hσ₀_eq⟩
      have ha_σ₀ : a ∈ σ₀ := by rw [hσ₀_eq]; simp
      let Q := Q_buf.map (pbtcMapTet ι)
      have hQ_sub : ∀ q ∈ Q, q ∈ K.tets := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨t_q, ht_q, rfl⟩
        exact hRel.2.2.2.2.2.2.1 t_q ht_q
      have hEx3 : ∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t :=
        hσ₀_eq ▸ hσ₀_ex
      have hNoQ3 : ∀ q ∈ Q, ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset q) :=
        hσ₀_eq ▸ hσ₀_noQ
      have hNoBdry3 : ∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t →
          ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
        intro t ht hSub
        exact hIsol t ht ⟨a, hSub (by simp), hσ₀_IQ ha_σ₀⟩
      obtain ⟨hFC1', hInj', hCarr', hBdry', hQ'', hEext', hCast', hLast'⟩ :=
        hTriStep K Q a b c hRel.2.2.1 hQ_sub hab hbc hac.symm hEx3 hNoQ3 hNoBdry3
      let K' := fc1spgStellarTri K a b c
      let ι' : Fin K₀.n → Fin K'.n := Fin.castSucc ∘ ι
      let π_tri := fc1spgPiStep a b c
      let π' := π.comp π_tri
      have hRel' : RelState K' ι' π' :=
        hRel_step K'.tets π_tri hRel hFC1' hInj' hCarr' hBdry' hQ'' hEext' hCast'
      have ha_pos : 0 < π_tri (Pi.single (Fin.last K.n) 1) a := by
        rw [hLast']
        simp [hab, hac]
      have hBdrySub : V_bdry K' ⊆ (V_bdry K).image Fin.castSucc :=
        hBdryShrink K'.tets π_tri hRel hBdry' hCast' ⟨a, hσ₀_IQ ha_σ₀, ha_pos⟩
      have hDichot : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
          (¬ (σ₀ ⊆ zhTetFinset t) ∧ t' = pbtcMapTet Fin.castSucc t) ∨
          (σ₀ ⊆ zhTetFinset t ∧ ∃ x ∈ σ₀,
            zhTetFinset t' = insert (Fin.last K.n) ((zhTetFinset t \ {x}).image Fin.castSucc)) := by
        dsimp [K', fc1spgStellarTri]
        intro t' ht'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        refine ⟨t, ht, ?_⟩
        by_cases hSub : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t
        · right
          rw [if_pos hSub] at ht'_em
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
          have hMapR : ∀ x : Fin K.n,
              zhTetFinset (zhRefMapTet4 (fc1spgSubstVert x) t) =
              (zhTetFinset t).image (fun u => if u = x then Fin.last K.n else Fin.castSucc u) := by
            intro x; ext w; simp [zhTetFinset, zhRefMapTet4, fc1spgSubstVert]
          refine ⟨hσ₀_eq.symm ▸ hSub, ?_⟩
          rcases ht'_em with rfl | rfl | rfl
          · have hx : a ∈ zhTetFinset t := hSub (by simp)
            exact ⟨a, by rw [hσ₀_eq]; simp, (hMapR a).trans (hSubstImage _ _ hx)⟩
          · have hx : b ∈ zhTetFinset t := hSub (by simp)
            exact ⟨b, by rw [hσ₀_eq]; simp, (hMapR b).trans (hSubstImage _ _ hx)⟩
          · have hx : c ∈ zhTetFinset t := hSub (by simp)
            exact ⟨c, by rw [hσ₀_eq]; simp, (hMapR c).trans (hSubstImage _ _ hx)⟩
        · left
          rw [if_neg hSub, List.mem_singleton] at ht'_em
          exact ⟨hσ₀_eq.symm ▸ hSub, ht'_em⟩
      obtain ⟨hIsol', hChordsSub⟩ :=
        hStellarInvar K'.tets σ₀ a hIsol hσ₀_IQ ha_σ₀ hBdrySub hDichot
      have hC4' : Chords 4 K' ι' = ∅ := by
        ext τ'
        constructor
        · intro hτ'
          have hmem := hChordsSub 4 hτ'
          rw [hC4, Finset.erase_empty, Finset.image_empty] at hmem
          exact False.elim (Finset.notMem_empty _ hmem)
        · intro hτ'
          exact False.elim (Finset.notMem_empty _ hτ')
      have hLt : (Chords 3 K' ι').card < m := by
        calc (Chords 3 K' ι').card
            ≤ (((Chords 3 K ι).erase σ₀).image (fun τ => τ.image Fin.castSucc)).card :=
              Finset.card_le_card (hChordsSub 3)
          _ ≤ ((Chords 3 K ι).erase σ₀).card := Finset.card_image_le
          _ < (Chords 3 K ι).card := Finset.card_erase_lt_of_mem hσ₀_mem
          _ = m := hCard
      exact ih (Chords 3 K' ι').card hLt K' ι' π' hRel' hIsol' hC4' rfl
    · exact ⟨K, ι, π, hRel, hIsol, hC4, Finset.not_nonempty_iff_eq_empty.mp hNe⟩

  obtain ⟨K_b, ι_b, π_b, hRel_b, hIsol_b, hC4_b, hC3_b⟩ :=
    hPass1B (Chords 3 K_a ι_a).card K_a ι_a π_a hRel_a hIsol_a hC4_a rfl

  
  have hPass1C : ∀ (m : ℕ) (K : ZHCombMan3) (ι : Fin K₀.n → Fin K.n)
      (π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
      RelState K ι π → BdryIsol K ι →
      Chords 4 K ι = ∅ → Chords 3 K ι = ∅ → (Chords 2 K ι).card = m →
      ∃ (K₁ : ZHCombMan3) (ι₁ : Fin K₀.n → Fin K₁.n)
        (π₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
        RelState K₁ ι₁ π₁ ∧
        Chords 4 K₁ ι₁ = ∅ ∧ Chords 3 K₁ ι₁ = ∅ ∧ Chords 2 K₁ ι₁ = ∅ := by
    intro m
    refine Nat.strongRecOn m (fun m ih K ι π hRel hIsol hC4 hC3 hCard => ?_)
    by_cases hNe : (Chords 2 K ι).Nonempty
    · obtain ⟨σ₀, hσ₀_mem⟩ := hNe
      obtain ⟨hσ₀_pow, ⟨t_ex, ht_ex, hσ₀_sub_ex⟩, hσ₀_noQ⟩ := Finset.mem_filter.mp hσ₀_mem
      obtain ⟨hσ₀_IQ, hσ₀_card2⟩ := Finset.mem_powersetCard.mp hσ₀_pow
      rcases Finset.card_eq_two.mp hσ₀_card2 with ⟨a, b, hab, hσ₀_eq⟩
      have ha_σ₀ : a ∈ σ₀ := by rw [hσ₀_eq]; simp
      have hb_σ₀ : b ∈ σ₀ := by rw [hσ₀_eq]; simp
      let Q := Q_buf.map (pbtcMapTet ι)
      have hQ_sub : ∀ q ∈ Q, q ∈ K.tets := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨t_q, ht_q, rfl⟩
        exact hRel.2.2.2.2.2.2.1 t_q ht_q
      have hPairIff : ∀ s : Finset (Fin K.n), (a ∈ s ∧ b ∈ s) ↔ σ₀ ⊆ s := by
        intro s
        rw [hσ₀_eq]
        constructor
        · rintro ⟨has, hbs⟩ u hu
          rcases Finset.mem_insert.mp hu with rfl | hu2
          · exact has
          · exact Finset.mem_singleton.mp hu2 ▸ hbs
        · intro hsub
          exact ⟨hsub (by simp), hsub (by simp)⟩
      have hEx2 : ∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t :=
        ⟨t_ex, ht_ex, (hPairIff _).mpr hσ₀_sub_ex⟩
      have hNoQ2 : ∀ q ∈ Q, ¬ (a ∈ zhTetFinset q ∧ b ∈ zhTetFinset q) := by
        intro q hq hab_q
        exact hσ₀_noQ q hq ((hPairIff _).mp hab_q)
      obtain ⟨hFC1', hInj', hCarr', hBdry', hQ'', hEext', hCast', hLast'⟩ :=
        hEdgeStep K Q a b hRel.2.2.1 hQ_sub hab hEx2 hNoQ2
      let K' := fc1iMidBisect K a b
      let ι' : Fin K₀.n → Fin K'.n := Fin.castSucc ∘ ι
      let π_ab := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      let π' := π.comp π_ab
      have hRel' : RelState K' ι' π' :=
        hRel_step K'.tets π_ab hRel hFC1' hInj' hCarr' hBdry' hQ'' hEext' hCast'
      have ha_pos : 0 < π_ab (Pi.single (Fin.last K.n) 1) a := by
        rw [hLast']
        simp [hab]
      have hBdrySub : V_bdry K' ⊆ (V_bdry K).image Fin.castSucc :=
        hBdryShrink K'.tets π_ab hRel hBdry' hCast' ⟨a, hσ₀_IQ ha_σ₀, ha_pos⟩
      have hDichot : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
          (¬ (σ₀ ⊆ zhTetFinset t) ∧ t' = pbtcMapTet Fin.castSucc t) ∨
          (σ₀ ⊆ zhTetFinset t ∧ ∃ x ∈ σ₀,
            zhTetFinset t' = insert (Fin.last K.n) ((zhTetFinset t \ {x}).image Fin.castSucc)) := by
        dsimp [K', fc1iMidBisect]
        intro t' ht'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        refine ⟨t, ht, ?_⟩
        by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · right
          rw [if_pos hab_t] at ht'_em
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
          have hMapR : ∀ x : Fin K.n,
              zhTetFinset (fc1iMapTet4 (fc1iRepVert x) t) =
              (zhTetFinset t).image (fun u => if u = x then Fin.last K.n else Fin.castSucc u) := by
            intro x; ext w; simp [zhTetFinset, fc1iMapTet4, fc1iRepVert]
          refine ⟨(hPairIff _).mp hab_t, ?_⟩
          rcases ht'_em with rfl | rfl
          · exact ⟨b, hb_σ₀, (hMapR b).trans (hSubstImage _ _ hab_t.2)⟩
          · exact ⟨a, ha_σ₀, (hMapR a).trans (hSubstImage _ _ hab_t.1)⟩
        · left
          rw [if_neg hab_t, List.mem_singleton] at ht'_em
          exact ⟨fun hSub => hab_t ((hPairIff _).mpr hSub), ht'_em⟩
      obtain ⟨hIsol', hChordsSub⟩ :=
        hStellarInvar K'.tets σ₀ a hIsol hσ₀_IQ ha_σ₀ hBdrySub hDichot
      have hC4' : Chords 4 K' ι' = ∅ := by
        ext τ'
        constructor
        · intro hτ'
          have hmem := hChordsSub 4 hτ'
          rw [hC4, Finset.erase_empty, Finset.image_empty] at hmem
          exact False.elim (Finset.notMem_empty _ hmem)
        · intro hτ'
          exact False.elim (Finset.notMem_empty _ hτ')
      have hC3' : Chords 3 K' ι' = ∅ := by
        ext τ'
        constructor
        · intro hτ'
          have hmem := hChordsSub 3 hτ'
          rw [hC3, Finset.erase_empty, Finset.image_empty] at hmem
          exact False.elim (Finset.notMem_empty _ hmem)
        · intro hτ'
          exact False.elim (Finset.notMem_empty _ hτ')
      have hLt : (Chords 2 K' ι').card < m := by
        calc (Chords 2 K' ι').card
            ≤ (((Chords 2 K ι).erase σ₀).image (fun τ => τ.image Fin.castSucc)).card :=
              Finset.card_le_card (hChordsSub 2)
          _ ≤ ((Chords 2 K ι).erase σ₀).card := Finset.card_image_le
          _ < (Chords 2 K ι).card := Finset.card_erase_lt_of_mem hσ₀_mem
          _ = m := hCard
      exact ih (Chords 2 K' ι').card hLt K' ι' π' hRel' hIsol' hC4' hC3' rfl
    · exact ⟨K, ι, π, hRel, hC4, hC3, Finset.not_nonempty_iff_eq_empty.mp hNe⟩

  obtain ⟨K₁, ι₁, π₁, hRel₁, hC4_1, hC3_1, hC2_1⟩ :=
    hPass1C (Chords 2 K_b ι_b).card K_b ι_b π_b hRel_b hIsol_b hC4_b hC3_b rfl

  
  
  
  refine ⟨K₁, ι₁, π₁, hRel₁.1, hRel₁.2.1, hRel₁.2.2.1, hRel₁.2.2.2.1,
    hRel₁.2.2.2.2.1, hRel₁.2.2.2.2.2.1, hRel₁.2.2.2.2.2.2.1, hRel₁.2.2.2.2.2.2.2, ?_⟩
  intro w hw_carr hw_sum1
  have hFilterEqIQ : Finset.univ.filter (fun x : Fin K₁.n =>
      ∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, x = ι₁ v_q) = I_Q K₁ ι₁ := by
    ext x
    simp only [I_Q, V_Q0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨t_q, ht_q, v_q, hv_q, rfl⟩
      exact ⟨v_q, ⟨t_q, ht_q, hv_q⟩, rfl⟩
    · rintro ⟨v_q, ⟨t_q, ht_q, hv_q⟩, rfl⟩
      exact ⟨t_q, ht_q, v_q, hv_q, rfl⟩
  rw [hFilterEqIQ] at hw_sum1
  rcases hw_carr with ⟨t', ht', hw_t'⟩
  have hSumComp0 : ∑ x ∈ Finset.univ \ I_Q K₁ ι₁, w x = 0 := by
    have hSd := Finset.sum_sdiff (f := w) (Finset.subset_univ (I_Q K₁ ι₁))
    linarith [hw_t'.2.1, hw_sum1]
  have hZeroOutsideIQ : ∀ x : Fin K₁.n, x ∉ I_Q K₁ ι₁ → w x = 0 := by
    intro x hx_not
    have hAll := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw_t'.1 y)).mp hSumComp0
    exact hAll x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩)
  let s : Finset (Fin K₁.n) := zhTetFinset t' ∩ I_Q K₁ ι₁
  have hw_s : w ∈ zhSimplexCarrier K₁.n s := by
    refine ⟨hw_t'.1, hw_t'.2.1, ?_⟩
    intro i hi_not_s
    by_cases hi_t : i ∈ zhTetFinset t'
    · have hi_not_IQ : i ∉ I_Q K₁ ι₁ := fun hi_IQ =>
        hi_not_s (Finset.mem_inter.mpr ⟨hi_t, hi_IQ⟩)
      exact hZeroOutsideIQ i hi_not_IQ
    · exact hw_t'.2.2 i hi_t
  have hs_ne : s.Nonempty := by
    by_contra hNotNe
    have hs_emp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNotNe
    have hAllZero : ∀ i : Fin K₁.n, w i = 0 := fun i =>
      hw_s.2.2 i (by rw [hs_emp]; exact Finset.notMem_empty i)
    have hSum0 : ∑ i : Fin K₁.n, w i = 0 :=
      Finset.sum_eq_zero (fun i _ => hAllZero i)
    linarith [hw_s.2.1]
  have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
  have hs_le4 : s.card ≤ 4 := by
    calc s.card ≤ (zhTetFinset t').card := Finset.card_le_card Finset.inter_subset_left
      _ = 4 := hRel₁.2.2.1.2.2.1 t' ht'
  have hs_sub_t' : s ⊆ zhTetFinset t' := Finset.inter_subset_left
  have hs_sub_IQ : s ⊆ I_Q K₁ ι₁ := Finset.inter_subset_right
  have hSubSimplex : ∀ {s₁ s₂ : Finset (Fin K₁.n)}, s₁ ⊆ s₂ →
      w ∈ zhSimplexCarrier K₁.n s₁ → w ∈ zhSimplexCarrier K₁.n s₂ := by
    intro s₁ s₂ hsub hw₁
    exact ⟨hw₁.1, hw₁.2.1, fun i hi => hw₁.2.2 i (fun hi₁ => hi (hsub hi₁))⟩
  by_cases hc1 : s.card = 1
  · rcases Finset.card_eq_one.mp hc1 with ⟨x₀, hx₀_eq⟩
    have hx₀_IQ : x₀ ∈ I_Q K₁ ι₁ := hs_sub_IQ (by rw [hx₀_eq]; simp)
    rcases Finset.mem_image.mp hx₀_IQ with ⟨v_q, hv_q_VQ, rfl⟩
    obtain ⟨_, ⟨t_q, ht_q, hv_q_tq⟩⟩ := Finset.mem_filter.mp hv_q_VQ
    refine ⟨t_q, ht_q, hSubSimplex ?_ hw_s⟩
    rw [hx₀_eq, hMapPbtcFinset, Finset.singleton_subset_iff]
    exact Finset.mem_image_of_mem _ hv_q_tq
  · have hEmpty_s : Chords s.card K₁ ι₁ = ∅ := by
      have hCases : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
      rcases hCases with h2 | h3 | h4
      · rw [h2]; exact hC2_1
      · rw [h3]; exact hC3_1
      · rw [h4]; exact hC4_1
    have hExQ : ∃ q ∈ Q_buf.map (pbtcMapTet ι₁), s ⊆ zhTetFinset q := by
      by_contra hNotEx
      simp only [not_exists, not_and] at hNotEx
      have hs_mem : s ∈ Chords s.card K₁ ι₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hs_sub_IQ, rfl⟩,
          ⟨t', ht', hs_sub_t'⟩, hNotEx⟩
      rw [hEmpty_s] at hs_mem
      exact Finset.notMem_empty s hs_mem
    rcases hExQ with ⟨q, hq_mem, hs_sub_q⟩
    rcases List.mem_map.mp hq_mem with ⟨t_q, ht_q, rfl⟩
    exact ⟨t_q, ht_q, hSubSimplex hs_sub_q hw_s⟩


theorem pecs_dyadic_isolation_and_apollonius_sweeps : (∀ (K : ZHCombMan3)
       (Q : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
       (a b : Fin K.n),
      IsFC1CombMan3 K →
      (∀ t ∈ Q, t ∈ K.tets) →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      (∀ t ∈ Q, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t)) →
      let K' := fc1iMidBisect K a b
      let Q' := Q.map (pbtcMapTet Fin.castSucc)
      let π_ab := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      IsFC1CombMan3 K' ∧
      Set.InjOn π_ab K'.carrier ∧
      π_ab '' K'.carrier = K.carrier ∧
      π_ab '' K'.bdryCarrier = K.bdryCarrier ∧
      (∀ t' ∈ Q', t' ∈ K'.tets) ∧
      π_ab '' {w' : Fin K'.n → ℝ |
          ∃ t' ∈ K'.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
        {w : Fin K.n → ℝ |
          ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} ∧
      (∀ i : Fin K.n, π_ab (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
      π_ab (Pi.single (Fin.last K.n) 1) =
        (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) →
    ∀ (K₀ K₁ : ZHCombMan3)
      (Q_buf : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (ι₁ : Fin K₀.n → Fin K₁.n)
      (π₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
      (δ_uc γ₀ : ℝ),
      Function.Injective ι₁ →
      (∀ v : Fin K₀.n, π₁ (Pi.single (ι₁ v) 1) = Pi.single v 1) →
      IsFC1CombMan3 K₁ →
      Set.InjOn π₁ K₁.carrier →
      π₁ '' K₁.carrier = K₀.carrier →
      π₁ '' K₁.bdryCarrier = K₀.bdryCarrier →
      (∀ t ∈ Q_buf, pbtcMapTet ι₁ t ∈ K₁.tets) →
      π₁ '' {w : Fin K₁.n → ℝ |
          ∃ t' ∈ K₁.tets, t' ∉ Q_buf.map (pbtcMapTet ι₁) ∧
            w ∈ zhSimplexCarrier K₁.n (zhTetFinset t')} =
        {w : Fin K₀.n → ℝ |
          ∃ t ∈ K₀.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)} →
      0 < δ_uc →
      0 ≤ γ₀ →
      γ₀ < 1 →
      ∃ (K_fine : ZHCombMan3)
        (ι_rel : Fin K₁.n → Fin K_fine.n)
        (π_rel : (Fin K_fine.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        let ι_fine := ι_rel ∘ ι₁
        let π_fine := π₁.comp π_rel
        Function.Injective ι_fine ∧
        (∀ v : Fin K₀.n, π_fine (Pi.single (ι_fine v) 1) = Pi.single v 1) ∧
        IsFC1CombMan3 K_fine ∧
        Set.InjOn π_fine K_fine.carrier ∧
        π_fine '' K_fine.carrier = K₀.carrier ∧
        π_fine '' K_fine.bdryCarrier = K₀.bdryCarrier ∧
        π_rel '' K_fine.carrier = K₁.carrier ∧
        (∀ t ∈ Q_buf, pbtcMapTet ι_fine t ∈ K_fine.tets) ∧
        π_fine '' {w : Fin K_fine.n → ℝ |
            ∃ t' ∈ K_fine.tets, t' ∉ Q_buf.map (pbtcMapTet ι_fine) ∧
              w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t')} =
          {w : Fin K₀.n → ℝ |
            ∃ t ∈ K₀.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)} ∧
        (∀ t ∈ K_fine.tets,
          (∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, ι_fine v_q ∈ zhTetFinset t) →
          ∀ w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
            γ₀ < ∑ x ∈ Finset.univ.filter (fun x : Fin K₁.n =>
              ∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, x = ι₁ v_q), (π_rel w) x) ∧
        (∀ t ∈ K_fine.tets,
          (∀ t_q ∈ Q_buf, ∀ v_q ∈ zhTetFinset t_q, ι_fine v_q ∉ zhTetFinset t) →
          ∀ w₁ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
            ∀ w₂ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
              ‖π_fine w₁ - π_fine w₂‖ < δ_uc) :=
by
  intro hEdgeStep K₀ K₁ Q_buf ι₁ π₁ δ_uc γ₀
    hInj_ι₁ hπ₁_single hFC1_1 hInj_π₁ hImg_π₁ hBdryImg_π₁ hQ_in₁ hEext₁
    hδ_uc _hγ₀_nn hγ₀_lt1
  let Q₁ : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
    Q_buf.map (pbtcMapTet ι₁)
  let V₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun x : Fin K₁.n =>
    ∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, x = ι₁ v_q)
  have hMem_V₁ : ∀ x : Fin K₁.n,
      x ∈ V₁ ↔ ∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, x = ι₁ v_q := by
    intro x
    simp [V₁]
  classical

  
  have hMapTet_id : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      pbtcMapTet id t = t := by
    rintro m ⟨a, b, c, d⟩
    rfl

  have hMapTet_comp : ∀ {m₁ m₂ m₃ : ℕ} (g : Fin m₂ → Fin m₃) (f : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      pbtcMapTet g (pbtcMapTet f t) = pbtcMapTet (g ∘ f) t := by
    rintro m₁ m₂ m₃ g f ⟨a, b, c, d⟩
    rfl

  have hMapTet_finset : ∀ {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (pbtcMapTet f t) = (zhTetFinset t).image f := by
    intro m₁ m₂ f t
    ext y
    simp [zhTetFinset, pbtcMapTet]

  have hFc1iMapTet_finset : ∀ {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 f t) = (zhTetFinset t).image f := by
    intro m₁ m₂ f t
    ext y
    simp [zhTetFinset, fc1iMapTet4]

  have hQ₁_in : ∀ q₁ ∈ Q₁, q₁ ∈ K₁.tets := by
    intro q₁ hq₁
    rcases List.mem_map.mp hq₁ with ⟨t_q, ht_q, rfl⟩
    exact hQ_in₁ t_q ht_q

  have hQ₁_sub_V₁ : ∀ q₁ ∈ Q₁, zhTetFinset q₁ ⊆ V₁ := by
    intro q₁ hq₁ x hx
    rcases List.mem_map.mp hq₁ with ⟨t_q, ht_q, rfl⟩
    rw [hMapTet_finset] at hx
    rcases Finset.mem_image.mp hx with ⟨v_q, hv_q, rfl⟩
    exact (hMem_V₁ (ι₁ v_q)).mpr ⟨t_q, ht_q, v_q, hv_q, rfl⟩

  
  let RelState : ∀ (K : ZHCombMan3),
      (Fin K₁.n → Fin K.n) → ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) → Prop :=
    fun K ι_rel π_rel =>
      Function.Injective ι_rel ∧
      (∀ x : Fin K₁.n, π_rel (Pi.single (ι_rel x) 1) = Pi.single x 1) ∧
      IsFC1CombMan3 K ∧
      Set.InjOn π_rel K.carrier ∧
      π_rel '' K.carrier = K₁.carrier ∧
      π_rel '' K.bdryCarrier = K₁.bdryCarrier ∧
      (∀ q₁ ∈ Q₁, pbtcMapTet ι_rel q₁ ∈ K.tets) ∧
      π_rel '' {w : Fin K.n → ℝ |
          ∃ t' ∈ K.tets, t' ∉ Q₁.map (pbtcMapTet ι_rel) ∧
            w ∈ zhSimplexCarrier K.n (zhTetFinset t')} =
        {w : Fin K₁.n → ℝ |
          ∃ t' ∈ K₁.tets, t' ∉ Q₁ ∧ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t')}

  let u_K : ∀ {K : ZHCombMan3}, ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) → Fin K.n → ℝ :=
    fun {_} π_rel z => ∑ x ∈ V₁, (π_rel (Pi.single z 1)) x

  let p_K : ∀ {K : ZHCombMan3},
      ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) → Fin K.n → (Fin K₀.n → ℝ) :=
    fun {_} π_rel z => π₁ (π_rel (Pi.single z 1))

  have hRel_init : RelState K₁ id LinearMap.id := by
    refine ⟨Function.injective_id, fun _ => rfl, hFC1_1, fun _ _ _ _ h => h,
      by simp, by simp, ?_, ?_⟩
    · intro q₁ hq₁
      rw [hMapTet_id]
      exact hQ₁_in q₁ hq₁
    · have hQ_id : Q₁.map (pbtcMapTet id) = Q₁ := by
        have hfn : (pbtcMapTet id :
            Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n → _) = id :=
          funext hMapTet_id
        rw [hfn, List.map_id]
      rw [hQ_id]
      simp

  have hu_on_V : ∀ {K : ZHCombMan3} {ι_rel : Fin K₁.n → Fin K.n}
      {π_rel : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)},
      RelState K ι_rel π_rel →
      ∀ z ∈ V₁.image ι_rel, u_K π_rel z = 1 := by
    intro K ι_rel π_rel hRel z hz
    rcases Finset.mem_image.mp hz with ⟨x₀, hx₀, rfl⟩
    dsimp only [u_K]
    rw [hRel.2.1 x₀, Finset.sum_eq_single x₀]
    · simp
    · intro x _ hxx₀
      simp [Pi.single_eq_of_ne hxx₀]
    · intro hx₀_not
      exact absurd hx₀ hx₀_not

  have hBisectStep : ∀ (K : ZHCombMan3)
      (ι_rel : Fin K₁.n → Fin K.n)
      (π_rel : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (a b : Fin K.n),
      RelState K ι_rel π_rel →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      b ∉ V₁.image ι_rel →
      let K' : ZHCombMan3 := fc1iMidBisect K a b
      let π_ab : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) :=
        fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      let ι_rel' : Fin K₁.n → Fin K'.n := Fin.castSucc ∘ ι_rel
      let π_rel' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := π_rel.comp π_ab
      RelState K' ι_rel' π_rel' ∧
      (∀ z' : Fin K'.n,
        z' = (Fin.last K.n : Fin K'.n) ∨ ∃ c : Fin K.n, z' = (Fin.castSucc c : Fin K'.n)) ∧
      (∀ i : Fin K.n, (Fin.castSucc i : Fin K'.n) ∈ V₁.image ι_rel' ↔ i ∈ V₁.image ι_rel) ∧
      (Fin.last K.n : Fin K'.n) ∉ V₁.image ι_rel' ∧
      (∀ i : Fin K.n, u_K π_rel' (Fin.castSucc i : Fin K'.n) = u_K π_rel i) ∧
      u_K π_rel' (Fin.last K.n : Fin K'.n) =
        (1 / 2 : ℝ) * u_K π_rel a + (1 / 2 : ℝ) * u_K π_rel b ∧
      (∀ i : Fin K.n, p_K π_rel' (Fin.castSucc i : Fin K'.n) = p_K π_rel i) ∧
      p_K π_rel' (Fin.last K.n : Fin K'.n) =
        (1 / 2 : ℝ) • p_K π_rel a + (1 / 2 : ℝ) • p_K π_rel b ∧
      (∀ τ ∈ K'.tets, ∃ t ∈ K.tets,
        (∀ i : Fin K.n, (Fin.castSucc i : Fin K'.n) ∈ zhTetFinset τ → i ∈ zhTetFinset t) ∧
        ((Fin.last K.n : Fin K'.n) ∈ zhTetFinset τ → a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
        ¬ ((Fin.castSucc a : Fin K'.n) ∈ zhTetFinset τ ∧
            (Fin.castSucc b : Fin K'.n) ∈ zhTetFinset τ)) := by
    intro K ι_rel π_rel a b hRel hab_ne hab_edge hb_notV
    rcases hRel with ⟨hInj, hSingle, hFC1, hInj_π, hCarr, hBdry, hQ_in, hEext⟩
    let Q_K := Q₁.map (pbtcMapTet ι_rel)
    have hQK_in : ∀ q ∈ Q_K, q ∈ K.tets := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨q₁, hq₁, rfl⟩
      exact hQ_in q₁ hq₁
    have hQK_no_ab : ∀ q ∈ Q_K, ¬ (a ∈ zhTetFinset q ∧ b ∈ zhTetFinset q) := by
      rintro q hq ⟨_, hb_q⟩
      rcases List.mem_map.mp hq with ⟨q₁, hq₁, rfl⟩
      rw [hMapTet_finset] at hb_q
      rcases Finset.mem_image.mp hb_q with ⟨v, hv, h_eq⟩
      exact hb_notV (h_eq ▸ Finset.mem_image_of_mem ι_rel (hQ₁_sub_V₁ q₁ hq₁ hv))
    obtain ⟨hFC1', hInj_ab, hCarr_ab, hBdry_ab, hQK'_in, hEext_ab, hAb_old, hAb_last⟩ :=
      hEdgeStep K Q_K a b hFC1 hQK_in hab_ne hab_edge hQK_no_ab
    let K' : ZHCombMan3 := fc1iMidBisect K a b
    let π_ab : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) :=
      fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
    let ι_rel' : Fin K₁.n → Fin K'.n := Fin.castSucc ∘ ι_rel
    let π_rel' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := π_rel.comp π_ab
    have hQK'_eq :
        Q_K.map (pbtcMapTet (Fin.castSucc : Fin K.n → Fin K'.n)) = Q₁.map (pbtcMapTet ι_rel') := by
      dsimp only [Q_K, ι_rel']
      rw [List.map_map]
      exact List.map_congr_left (fun q₁ _ => hMapTet_comp (Fin.castSucc : Fin K.n → Fin K'.n) ι_rel q₁)
    have hπ'_old : ∀ i : Fin K.n,
        π_rel' (Pi.single (Fin.castSucc i : Fin K'.n) 1) = π_rel (Pi.single i 1) :=
      fun i => congrArg π_rel (hAb_old i)
    have hπ'_last : π_rel' (Pi.single (Fin.last K.n : Fin K'.n) 1) =
        (1 / 2 : ℝ) • π_rel (Pi.single a 1) + (1 / 2 : ℝ) • π_rel (Pi.single b 1) :=
      (congrArg π_rel hAb_last).trans (by rw [map_add, map_smul, map_smul])
    have hMaps_ab : Set.MapsTo π_ab K'.carrier K.carrier := by
      intro w hw
      have hw' : π_ab w ∈ (fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b) ''
          (fc1iMidBisect K a b).carrier := ⟨w, hw, rfl⟩
      rwa [hCarr_ab] at hw'
    have hSet_eq : {w : Fin K'.n → ℝ |
          ∃ t' ∈ K'.tets, t' ∉ Q₁.map (pbtcMapTet ι_rel') ∧
            w ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
        {w' : Fin (fc1iMidBisect K a b).n → ℝ |
          ∃ t' ∈ (fc1iMidBisect K a b).tets,
            t' ∉ Q_K.map (pbtcMapTet Fin.castSucc) ∧
            w' ∈ zhSimplexCarrier (fc1iMidBisect K a b).n (zhTetFinset t')} := by
      rw [← hQK'_eq]
      rfl
    have hRel' : RelState K' ι_rel' π_rel' := by
      refine ⟨(Fin.castSucc_injective K.n).comp hInj, ?_, hFC1', ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        change π_rel' (Pi.single (Fin.castSucc (ι_rel x) : Fin K'.n) 1) = Pi.single x 1
        rw [hπ'_old (ι_rel x), hSingle x]
      · rw [LinearMap.coe_comp]
        exact hInj_π.comp hInj_ab hMaps_ab
      · calc π_rel' '' K'.carrier
            = π_rel '' (π_ab '' K'.carrier) := by rw [LinearMap.coe_comp, Set.image_comp]
          _ = π_rel '' K.carrier := congrArg (Set.image π_rel) hCarr_ab
          _ = K₁.carrier := hCarr
      · calc π_rel' '' K'.bdryCarrier
            = π_rel '' (π_ab '' K'.bdryCarrier) := by rw [LinearMap.coe_comp, Set.image_comp]
          _ = π_rel '' K.bdryCarrier := congrArg (Set.image π_rel) hBdry_ab
          _ = K₁.bdryCarrier := hBdry
      · intro q₁ hq₁
        have hmem : pbtcMapTet ι_rel' q₁ ∈ Q₁.map (pbtcMapTet ι_rel') :=
          List.mem_map_of_mem hq₁
        rw [← hQK'_eq] at hmem
        exact hQK'_in _ hmem
      · calc π_rel' '' {w : Fin K'.n → ℝ |
              ∃ t' ∈ K'.tets, t' ∉ Q₁.map (pbtcMapTet ι_rel') ∧
                w ∈ zhSimplexCarrier K'.n (zhTetFinset t')}
            = π_rel '' (π_ab '' {w : Fin K'.n → ℝ |
                ∃ t' ∈ K'.tets, t' ∉ Q₁.map (pbtcMapTet ι_rel') ∧
                  w ∈ zhSimplexCarrier K'.n (zhTetFinset t')}) := by
                rw [LinearMap.coe_comp, Set.image_comp]
          _ = π_rel '' ((fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b) ''
                {w' : Fin (fc1iMidBisect K a b).n → ℝ |
                  ∃ t' ∈ (fc1iMidBisect K a b).tets,
                    t' ∉ Q_K.map (pbtcMapTet Fin.castSucc) ∧
                    w' ∈ zhSimplexCarrier (fc1iMidBisect K a b).n (zhTetFinset t')}) :=
                congrArg (fun S => π_rel '' (π_ab '' S)) hSet_eq
          _ = π_rel '' {w : Fin K.n → ℝ |
                ∃ t ∈ K.tets, t ∉ Q_K ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} :=
                congrArg (Set.image π_rel) hEext_ab
          _ = {w : Fin K₁.n → ℝ |
                ∃ t' ∈ K₁.tets, t' ∉ Q₁ ∧ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t')} := hEext
    have hFinCases : ∀ z' : Fin K'.n,
        z' = (Fin.last K.n : Fin K'.n) ∨ ∃ c : Fin K.n, z' = (Fin.castSucc c : Fin K'.n) := by
      intro z'
      by_cases hz : z' = (Fin.last K.n : Fin K'.n)
      · exact Or.inl hz
      · refine Or.inr ⟨⟨z'.val, ?_⟩, Fin.ext rfl⟩
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z'.isLt) (fun hv => hz (Fin.ext hv))
    have hV_old : ∀ i : Fin K.n,
        (Fin.castSucc i : Fin K'.n) ∈ V₁.image ι_rel' ↔ i ∈ V₁.image ι_rel := by
      intro i
      constructor
      · intro hi
        rcases Finset.mem_image.mp hi with ⟨x, hx, heq⟩
        have hix : ι_rel x = i := Fin.castSucc_inj.mp heq
        exact hix ▸ Finset.mem_image_of_mem ι_rel hx
      · intro hi
        rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
        exact Finset.mem_image_of_mem ι_rel' hx
    have hV_last : (Fin.last K.n : Fin K'.n) ∉ V₁.image ι_rel' := by
      intro hlast
      rcases Finset.mem_image.mp hlast with ⟨x, _, heq⟩
      exact Fin.castSucc_ne_last (ι_rel x) heq
    have hu_old : ∀ i : Fin K.n, u_K π_rel' (Fin.castSucc i : Fin K'.n) = u_K π_rel i := by
      intro i
      dsimp only [u_K]
      rw [hπ'_old i]
    have hu_last : u_K π_rel' (Fin.last K.n : Fin K'.n) =
        (1 / 2 : ℝ) * u_K π_rel a + (1 / 2 : ℝ) * u_K π_rel b := by
      dsimp only [u_K]
      rw [hπ'_last]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hp_old : ∀ i : Fin K.n, p_K π_rel' (Fin.castSucc i : Fin K'.n) = p_K π_rel i := by
      intro i
      dsimp only [p_K]
      rw [hπ'_old i]
    have hp_last : p_K π_rel' (Fin.last K.n : Fin K'.n) =
        (1 / 2 : ℝ) • p_K π_rel a + (1 / 2 : ℝ) • p_K π_rel b := by
      dsimp only [p_K]
      rw [hπ'_last, map_add, map_smul, map_smul]
    have hRep_cast : ∀ (tgt i x : Fin K.n),
        fc1iRepVert tgt x = Fin.castSucc i → x = i := by
      intro tgt i x h
      unfold fc1iRepVert at h
      split_ifs at h with hxt
      · exact absurd h.symm (Fin.castSucc_ne_last i)
      · exact Fin.castSucc_inj.mp h
    have hRep_not_tgt : ∀ (tgt x : Fin K.n),
        fc1iRepVert tgt x ≠ Fin.castSucc tgt := by
      intro tgt x h
      unfold fc1iRepVert at h
      split_ifs at h with hxt
      · exact Fin.castSucc_ne_last tgt h.symm
      · exact hxt (Fin.castSucc_inj.mp h)
    have hParent_aux : ∀ τ : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
        τ ∈ K.tets.flatMap (fun t =>
          if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
            [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
          else
            [fc1iMapTet4 Fin.castSucc t]) →
        ∃ t ∈ K.tets,
          (∀ i : Fin K.n, Fin.castSucc i ∈ zhTetFinset τ → i ∈ zhTetFinset t) ∧
          (Fin.last K.n ∈ zhTetFinset τ → a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
          ¬ (Fin.castSucc a ∈ zhTetFinset τ ∧ Fin.castSucc b ∈ zhTetFinset τ) := by
      intro τ hτ
      rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_in⟩
      refine ⟨t, ht, ?_⟩
      split_ifs at hτ_in with hab_t
      · rcases List.mem_cons.mp hτ_in with rfl | hτ_in2
        · refine ⟨?_, fun _ => hab_t, ?_⟩
          · intro i hi
            rw [hFc1iMapTet_finset] at hi
            rcases Finset.mem_image.mp hi with ⟨x, hx, heq⟩
            exact (hRep_cast b i x heq) ▸ hx
          · rintro ⟨_, hb'⟩
            rw [hFc1iMapTet_finset] at hb'
            rcases Finset.mem_image.mp hb' with ⟨x, _, heq⟩
            exact hRep_not_tgt b x heq
        · rw [List.mem_singleton] at hτ_in2
          subst hτ_in2
          refine ⟨?_, fun _ => hab_t, ?_⟩
          · intro i hi
            rw [hFc1iMapTet_finset] at hi
            rcases Finset.mem_image.mp hi with ⟨x, hx, heq⟩
            exact (hRep_cast a i x heq) ▸ hx
          · rintro ⟨ha', _⟩
            rw [hFc1iMapTet_finset] at ha'
            rcases Finset.mem_image.mp ha' with ⟨x, _, heq⟩
            exact hRep_not_tgt a x heq
      · rw [List.mem_singleton] at hτ_in
        subst hτ_in
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          rw [hFc1iMapTet_finset] at hi
          rcases Finset.mem_image.mp hi with ⟨x, hx, heq⟩
          exact (Fin.castSucc_inj.mp heq) ▸ hx
        · intro hlast
          rw [hFc1iMapTet_finset] at hlast
          rcases Finset.mem_image.mp hlast with ⟨x, _, heq⟩
          exact absurd heq (Fin.castSucc_ne_last x)
        · rintro ⟨ha', hb'⟩
          rw [hFc1iMapTet_finset] at ha' hb'
          rcases Finset.mem_image.mp ha' with ⟨xa, hxa, heqa⟩
          rcases Finset.mem_image.mp hb' with ⟨xb, hxb, heqb⟩
          exact hab_t ⟨(Fin.castSucc_inj.mp heqa) ▸ hxa, (Fin.castSucc_inj.mp heqb) ▸ hxb⟩
    exact ⟨hRel', hFinCases, hV_old, hV_last, hu_old, hu_last, hp_old, hp_last, hParent_aux⟩

  
  let StarInv : ℝ → ∀ (K : ZHCombMan3),
      (Fin K₁.n → Fin K.n) → ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) → Prop :=
    fun β K ι_rel π_rel =>
      ∀ t ∈ K.tets, (∃ v ∈ zhTetFinset t, v ∈ V₁.image ι_rel) →
        ∀ u ∈ zhTetFinset t, u ∉ V₁.image ι_rel → β ≤ u_K π_rel u

  let E_cross : ℝ → ∀ (K : ZHCombMan3),
      (Fin K₁.n → Fin K.n) → ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) →
      Finset (Fin K.n × Fin K.n) :=
    fun β' K ι_rel π_rel =>
      Finset.univ.filter (fun p : Fin K.n × Fin K.n =>
        (∃ t ∈ K.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t) ∧
        p.1 ∈ V₁.image ι_rel ∧ p.2 ∉ V₁.image ι_rel ∧ u_K π_rel p.2 < β')

  have hStage2_round : ∀ (β : ℝ), β ≤ 1 →
      ∀ (k : ℕ) (K : ZHCombMan3) (ι_rel : Fin K₁.n → Fin K.n)
        (π_rel : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        (E_cross ((1 + β) / 2) K ι_rel π_rel).card = k →
        RelState K ι_rel π_rel →
        StarInv β K ι_rel π_rel →
        ∃ (K_r : ZHCombMan3) (ι_r : Fin K₁.n → Fin K_r.n)
          (π_r : (Fin K_r.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
          RelState K_r ι_r π_r ∧ StarInv ((1 + β) / 2) K_r ι_r π_r := by
    intro β hβ_le1 k
    refine Nat.strongRecOn k ?_
    clear k
    intro k ih K ι_rel π_rel hk_eq hRel hStar
    let β' : ℝ := (1 + β) / 2
    by_cases hNe : (E_cross β' K ι_rel π_rel).Nonempty
    · obtain ⟨⟨a, b⟩, hab_mem⟩ := hNe
      have hab_prop := (Finset.mem_filter.mp hab_mem).2
      rcases hab_prop with ⟨hab_edge, ha_V, hb_notV, hb_lt⟩
      have hab_ne : a ≠ b := fun heq => hb_notV (heq ▸ ha_V)
      rcases hab_edge with ⟨t_ab, ht_ab, ha_tab, hb_tab⟩
      have hβ_le_b : β ≤ u_K π_rel b := hStar t_ab ht_ab ⟨a, ha_tab, ha_V⟩ b hb_tab hb_notV
      have hu_a : u_K π_rel a = 1 := hu_on_V hRel a ha_V
      obtain ⟨hRel', hFinCases, hV_old, hV_last, hu_old, hu_last, _, _, hParent⟩ :=
        hBisectStep K ι_rel π_rel a b hRel hab_ne ⟨t_ab, ht_ab, ha_tab, hb_tab⟩ hb_notV
      let K' : ZHCombMan3 := fc1iMidBisect K a b
      let π_ab : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) :=
        fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      let ι_rel' : Fin K₁.n → Fin K'.n := Fin.castSucc ∘ ι_rel
      let π_rel' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := π_rel.comp π_ab
      have hMid_ge_β' : β' ≤ u_K π_rel' (Fin.last K.n : Fin K'.n) := by
        rw [hu_last, hu_a]
        dsimp only [β']
        linarith
      have hStar' : StarInv β K' ι_rel' π_rel' := by
        intro τ hτ ⟨v', hv'_τ, hv'_V⟩ u' hu'_τ hu'_notV
        rcases hFinCases v' with rfl | ⟨v, rfl⟩
        · exact absurd hv'_V hV_last
        · have hv_V : v ∈ V₁.image ι_rel := (hV_old v).mp hv'_V
          obtain ⟨t, ht, hP1, _, _⟩ := hParent τ hτ
          have hv_t : v ∈ zhTetFinset t := hP1 v hv'_τ
          rcases hFinCases u' with rfl | ⟨u, rfl⟩
          · have hβ_le_β' : β ≤ β' := by dsimp only [β']; linarith
            exact le_trans hβ_le_β' hMid_ge_β'
          · have hu_t : u ∈ zhTetFinset t := hP1 u hu'_τ
            have hu_notV : u ∉ V₁.image ι_rel := fun huV => hu'_notV ((hV_old u).mpr huV)
            rw [hu_old u]
            exact hStar t ht ⟨v, hv_t, hv_V⟩ u hu_t hu_notV
      let embPair : Fin K.n × Fin K.n → Fin K'.n × Fin K'.n :=
        fun p => ((Fin.castSucc p.1 : Fin K'.n), (Fin.castSucc p.2 : Fin K'.n))
      have hInj_pair : Function.Injective embPair := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.castSucc_inj.mp h1) (Fin.castSucc_inj.mp h2)
      have hSub : E_cross β' K' ι_rel' π_rel' ⊆
          ((E_cross β' K ι_rel π_rel).erase (a, b)).image embPair := by
        rintro ⟨v', u'⟩ hvu'
        rcases (Finset.mem_filter.mp hvu').2 with ⟨⟨τ, hτ, hv'_τ, hu'_τ⟩, hv'_V, hu'_notV, hu'_lt⟩
        rcases hFinCases v' with rfl | ⟨v, rfl⟩
        · exact absurd hv'_V hV_last
        · rcases hFinCases u' with rfl | ⟨u, rfl⟩
          · exact absurd hu'_lt (not_lt_of_ge hMid_ge_β')
          · obtain ⟨t, ht, hP1, _, hP3⟩ := hParent τ hτ
            have hv_V : v ∈ V₁.image ι_rel := (hV_old v).mp hv'_V
            have hu_notV : u ∉ V₁.image ι_rel := fun huV => hu'_notV ((hV_old u).mpr huV)
            rw [hu_old u] at hu'_lt
            have hvu_ne : (v, u) ≠ (a, b) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hP3 ⟨hv'_τ, hu'_τ⟩
            have hvu_in : (v, u) ∈ E_cross β' K ι_rel π_rel :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, hP1 v hv'_τ, hP1 u hu'_τ⟩,
                hv_V, hu_notV, hu'_lt⟩
            exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_erase.mpr ⟨hvu_ne, hvu_in⟩, rfl⟩
      have hCard_lt : (E_cross β' K' ι_rel' π_rel').card < k := by
        calc (E_cross β' K' ι_rel' π_rel').card
            ≤ (((E_cross β' K ι_rel π_rel).erase (a, b)).image embPair).card :=
              Finset.card_le_card hSub
          _ = ((E_cross β' K ι_rel π_rel).erase (a, b)).card :=
              Finset.card_image_of_injective _ hInj_pair
          _ < (E_cross β' K ι_rel π_rel).card := Finset.card_erase_lt_of_mem hab_mem
          _ = k := hk_eq
      exact ih _ hCard_lt K' ι_rel' π_rel' rfl hRel' hStar'
    · refine ⟨K, ι_rel, π_rel, hRel, ?_⟩
      intro t ht ⟨v, hv_t, hv_V⟩ u hu_t hu_notV
      by_contra hNotLe
      have hlt : u_K π_rel u < β' := lt_of_not_ge hNotLe
      have hmem : (v, u) ∈ E_cross β' K ι_rel π_rel :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, hv_t, hu_t⟩, hv_V, hu_notV, hlt⟩
      exact hNe ⟨(v, u), hmem⟩

  have hStage2_iter : ∀ r : ℕ,
      ∃ (K_r : ZHCombMan3) (ι_r : Fin K₁.n → Fin K_r.n)
        (π_r : (Fin K_r.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        RelState K_r ι_r π_r ∧ StarInv (1 - (1 / 2 : ℝ) ^ r) K_r ι_r π_r := by
    intro r
    induction r with
    | zero =>
      refine ⟨K₁, id, LinearMap.id, hRel_init, ?_⟩
      intro t _ _ u _ _
      simp only [pow_zero, sub_self]
      dsimp only [u_K]
      refine Finset.sum_nonneg (fun x _ => ?_)
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [Pi.single_eq_of_ne hxu]
    | succ r ih =>
      obtain ⟨K_r, ι_r, π_r, hRel_r, hStar_r⟩ := ih
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := pow_nonneg (by norm_num) r
      have hβ_le1 : 1 - (1 / 2 : ℝ) ^ r ≤ 1 := by linarith
      obtain ⟨K_next, ι_next, π_next, hRel_next, hStar_next⟩ :=
        hStage2_round (1 - (1 / 2 : ℝ) ^ r) hβ_le1 _ K_r ι_r π_r rfl hRel_r hStar_r
      have hβ_eq : (1 + (1 - (1 / 2 : ℝ) ^ r)) / 2 = 1 - (1 / 2 : ℝ) ^ (r + 1) := by ring
      rw [hβ_eq] at hStar_next
      exact ⟨K_next, ι_next, π_next, hRel_next, hStar_next⟩

  obtain ⟨R, hR_lt⟩ :=
    exists_pow_lt_of_lt_one (by linarith : 0 < 1 - γ₀) (by norm_num : (1 / 2 : ℝ) < 1)
  let β_star : ℝ := 1 - (1 / 2 : ℝ) ^ R
  have hγ₀_lt_β : γ₀ < β_star := by dsimp only [β_star]; linarith
  have hβ_le1 : β_star ≤ 1 := by
    dsimp only [β_star]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) R]
  obtain ⟨K₂, ι_rel₂, π_rel₂, hRel₂, hStarInv₂⟩ := hStage2_iter R

  let StarAll : ∀ (K : ZHCombMan3),
      (Fin K₁.n → Fin K.n) → ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) → Prop :=
    fun K ι_rel π_rel =>
      ∀ t ∈ K.tets, (∃ v ∈ zhTetFinset t, v ∈ V₁.image ι_rel) →
        ∀ z ∈ zhTetFinset t, β_star ≤ u_K π_rel z

  have hStarAll₂ : StarAll K₂ ι_rel₂ π_rel₂ := by
    intro t ht hex z hz
    by_cases hz_V : z ∈ V₁.image ι_rel₂
    · rw [hu_on_V hRel₂ z hz_V]
      exact hβ_le1
    · exact hStarInv₂ t ht hex z hz hz_V

  
  let sqDist : (Fin K₀.n → ℝ) → (Fin K₀.n → ℝ) → ℝ :=
    fun p q => ∑ i : Fin K₀.n, (p i - q i) ^ 2

  have hSqDist_self : ∀ p : Fin K₀.n → ℝ, sqDist p p = 0 := by
    intro p
    simp [sqDist]

  have hSqDist_nonneg : ∀ p q : Fin K₀.n → ℝ, 0 ≤ sqDist p q :=
    fun p q => Finset.sum_nonneg (fun i _ => sq_nonneg (p i - q i))

  have hSqDist_comm : ∀ p q : Fin K₀.n → ℝ, sqDist p q = sqDist q p :=
    fun p q => Finset.sum_congr rfl (fun i _ => by ring)

  have hApollonius : ∀ p q c : Fin K₀.n → ℝ,
      sqDist c ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) =
        (1 / 2 : ℝ) * sqDist c p + (1 / 2 : ℝ) * sqDist c q - (1 / 4 : ℝ) * sqDist p q := by
    intro p q c
    calc sqDist c ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
        = ∑ i : Fin K₀.n, (c i - ((1 / 2 : ℝ) * p i + (1 / 2 : ℝ) * q i)) ^ 2 := by
            simp only [sqDist, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∑ i : Fin K₀.n,
            ((1 / 2 : ℝ) * (c i - p i) ^ 2 + (1 / 2 : ℝ) * (c i - q i) ^ 2 -
             (1 / 4 : ℝ) * (p i - q i) ^ 2) :=
            Finset.sum_congr rfl (fun i _ => by ring)
      _ = (1 / 2 : ℝ) * sqDist c p + (1 / 2 : ℝ) * sqDist c q - (1 / 4 : ℝ) * sqDist p q := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

  let A_ord : ∀ (K : ZHCombMan3), (Fin K₁.n → Fin K.n) → Finset (Fin K.n × Fin K.n) :=
    fun K ι_rel =>
      Finset.univ.filter (fun p : Fin K.n × Fin K.n =>
        p.1 < p.2 ∧
        (∃ t ∈ K.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t) ∧
        p.1 ∉ V₁.image ι_rel ∧ p.2 ∉ V₁.image ι_rel)

  let B_heavy : ∀ (K : ZHCombMan3),
      (Fin K₁.n → Fin K.n) → ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) → ℝ →
      Finset (Fin K.n × Fin K.n) :=
    fun K ι_rel π_rel S₀ =>
      (A_ord K ι_rel).filter (fun p => (5 / 6 : ℝ) * S₀ < sqDist (p_K π_rel p.1) (p_K π_rel p.2))

  have hStage3_sweep : ∀ (S₀ : ℝ), 0 < S₀ →
      ∀ (k : ℕ) (K : ZHCombMan3) (ι_rel : Fin K₁.n → Fin K.n)
        (π_rel : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        (B_heavy K ι_rel π_rel S₀).card = k →
        RelState K ι_rel π_rel →
        StarAll K ι_rel π_rel →
        (∀ p ∈ A_ord K ι_rel, sqDist (p_K π_rel p.1) (p_K π_rel p.2) ≤ S₀) →
        ∃ (K_s : ZHCombMan3) (ι_s : Fin K₁.n → Fin K_s.n)
          (π_s : (Fin K_s.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
          RelState K_s ι_s π_s ∧
          StarAll K_s ι_s π_s ∧
          (∀ p ∈ A_ord K_s ι_s, sqDist (p_K π_s p.1) (p_K π_s p.2) ≤ (5 / 6 : ℝ) * S₀) := by
    intro S₀ hS₀ k
    refine Nat.strongRecOn k ?_
    clear k
    intro k ih K ι_rel π_rel hk_eq hRel hStarAll hUp
    by_cases hNe : (B_heavy K ι_rel π_rel S₀).Nonempty
    · obtain ⟨⟨a, b⟩, hab_B⟩ := hNe
      rcases Finset.mem_filter.mp hab_B with ⟨hab_A, hab_gt⟩
      rcases (Finset.mem_filter.mp hab_A).2 with ⟨hab_lt, hab_edge, ha_notV, hb_notV⟩
      have hab_ne : a ≠ b := ne_of_lt hab_lt
      obtain ⟨hRel', hFinCases, hV_old, hV_last, hu_old, hu_last, hp_old, hp_last, hParent⟩ :=
        hBisectStep K ι_rel π_rel a b hRel hab_ne hab_edge hb_notV
      let K' : ZHCombMan3 := fc1iMidBisect K a b
      let π_ab : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) :=
        fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      let ι_rel' : Fin K₁.n → Fin K'.n := Fin.castSucc ∘ ι_rel
      let π_rel' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := π_rel.comp π_ab
      have hStarAll' : StarAll K' ι_rel' π_rel' := by
        intro τ hτ ⟨v', hv'_τ, hv'_V⟩ z' hz'_τ
        rcases hFinCases v' with rfl | ⟨v, rfl⟩
        · exact absurd hv'_V hV_last
        · have hv_V : v ∈ V₁.image ι_rel := (hV_old v).mp hv'_V
          obtain ⟨t, ht, hP1, hP2, _⟩ := hParent τ hτ
          have hv_t : v ∈ zhTetFinset t := hP1 v hv'_τ
          rcases hFinCases z' with rfl | ⟨z, rfl⟩
          · obtain ⟨ha_t, hb_t⟩ := hP2 hz'_τ
            have h1 := hStarAll t ht ⟨v, hv_t, hv_V⟩ a ha_t
            have h2 := hStarAll t ht ⟨v, hv_t, hv_V⟩ b hb_t
            rw [hu_last]
            linarith
          · rw [hu_old z]
            exact hStarAll t ht ⟨v, hv_t, hv_V⟩ z (hP1 z hz'_τ)
      have hUp_symm : ∀ t ∈ K.tets, ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
          u ∉ V₁.image ι_rel → v ∉ V₁.image ι_rel →
          sqDist (p_K π_rel u) (p_K π_rel v) ≤ S₀ := by
        intro t ht u hu v hv hu_notV hv_notV
        rcases lt_trichotomy u v with huv | rfl | hvu
        · exact hUp (u, v) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, huv, ⟨t, ht, hu, hv⟩, hu_notV, hv_notV⟩)
        · rw [hSqDist_self]
          exact le_of_lt hS₀
        · rw [hSqDist_comm]
          exact hUp (v, u) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hvu, ⟨t, ht, hv, hu⟩, hv_notV, hu_notV⟩)
      have hEdge_analysis : ∀ x' y' : Fin K'.n, (x', y') ∈ A_ord K' ι_rel' →
          sqDist (p_K π_rel' x') (p_K π_rel' y') ≤ S₀ ∧
          ((5 / 6 : ℝ) * S₀ < sqDist (p_K π_rel' x') (p_K π_rel' y') →
            ∃ c d : Fin K.n,
              x' = (Fin.castSucc c : Fin K'.n) ∧
              y' = (Fin.castSucc d : Fin K'.n) ∧
              (c, d) ∈ (B_heavy K ι_rel π_rel S₀).erase (a, b)) := by
        intro x' y' hxy'
        rcases (Finset.mem_filter.mp hxy').2 with ⟨hxy'_lt, ⟨τ, hτ, hx'_τ, hy'_τ⟩, hx'_notV, hy'_notV⟩
        rcases hFinCases x' with rfl | ⟨c, rfl⟩
        · exfalso
          exact not_lt_of_ge (Fin.le_last y') hxy'_lt
        · obtain ⟨t, ht, hP1, hP2, hP3⟩ := hParent τ hτ
          have hc_t : c ∈ zhTetFinset t := hP1 c hx'_τ
          have hc_notV : c ∉ V₁.image ι_rel := fun hcV => hx'_notV ((hV_old c).mpr hcV)
          rcases hFinCases y' with rfl | ⟨d, rfl⟩
          · obtain ⟨ha_t, hb_t⟩ := hP2 hy'_τ
            have hca : sqDist (p_K π_rel c) (p_K π_rel a) ≤ S₀ :=
              hUp_symm t ht c hc_t a ha_t hc_notV ha_notV
            have hcb : sqDist (p_K π_rel c) (p_K π_rel b) ≤ S₀ :=
              hUp_symm t ht c hc_t b hb_t hc_notV hb_notV
            rw [hp_old c, hp_last, hApollonius]
            have hlt_56 : (1 / 2 : ℝ) * sqDist (p_K π_rel c) (p_K π_rel a) +
                (1 / 2 : ℝ) * sqDist (p_K π_rel c) (p_K π_rel b) -
                (1 / 4 : ℝ) * sqDist (p_K π_rel a) (p_K π_rel b) < (5 / 6 : ℝ) * S₀ := by
              linarith
            exact ⟨by linarith, fun hgt => absurd hgt (not_lt_of_gt hlt_56)⟩
          · have hcd_lt : c < d := Fin.castSucc_lt_castSucc_iff.mp hxy'_lt
            have hd_t : d ∈ zhTetFinset t := hP1 d hy'_τ
            have hd_notV : d ∉ V₁.image ι_rel := fun hdV => hy'_notV ((hV_old d).mpr hdV)
            have hcd_A : (c, d) ∈ A_ord K ι_rel :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd_lt, ⟨t, ht, hc_t, hd_t⟩, hc_notV, hd_notV⟩
            rw [hp_old c, hp_old d]
            refine ⟨hUp (c, d) hcd_A, ?_⟩
            intro hgt
            have hcd_ne : (c, d) ≠ (a, b) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hP3 ⟨hx'_τ, hy'_τ⟩
            exact ⟨c, d, rfl, rfl,
              Finset.mem_erase.mpr ⟨hcd_ne, Finset.mem_filter.mpr ⟨hcd_A, hgt⟩⟩⟩
      have hUp' : ∀ p' ∈ A_ord K' ι_rel', sqDist (p_K π_rel' p'.1) (p_K π_rel' p'.2) ≤ S₀ :=
        fun ⟨x', y'⟩ hp' => (hEdge_analysis x' y' hp').1
      let embPair : Fin K.n × Fin K.n → Fin K'.n × Fin K'.n :=
        fun p => ((Fin.castSucc p.1 : Fin K'.n), (Fin.castSucc p.2 : Fin K'.n))
      have hInj_pair : Function.Injective embPair := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.castSucc_inj.mp h1) (Fin.castSucc_inj.mp h2)
      have hSub_B : B_heavy K' ι_rel' π_rel' S₀ ⊆
          ((B_heavy K ι_rel π_rel S₀).erase (a, b)).image embPair := by
        rintro ⟨x', y'⟩ hpB'
        rcases Finset.mem_filter.mp hpB' with ⟨hpA', hgt'⟩
        obtain ⟨c, d, rfl, rfl, hcd_er⟩ := (hEdge_analysis x' y' hpA').2 hgt'
        exact Finset.mem_image.mpr ⟨(c, d), hcd_er, rfl⟩
      have hCard_lt : (B_heavy K' ι_rel' π_rel' S₀).card < k := by
        calc (B_heavy K' ι_rel' π_rel' S₀).card
            ≤ (((B_heavy K ι_rel π_rel S₀).erase (a, b)).image embPair).card :=
              Finset.card_le_card hSub_B
          _ = ((B_heavy K ι_rel π_rel S₀).erase (a, b)).card :=
              Finset.card_image_of_injective _ hInj_pair
          _ < (B_heavy K ι_rel π_rel S₀).card := Finset.card_erase_lt_of_mem hab_B
          _ = k := hk_eq
      exact ih _ hCard_lt K' ι_rel' π_rel' rfl hRel' hStarAll' hUp'
    · refine ⟨K, ι_rel, π_rel, hRel, hStarAll, ?_⟩
      intro p hpA
      by_contra hNotLe
      have hgt : (5 / 6 : ℝ) * S₀ < sqDist (p_K π_rel p.1) (p_K π_rel p.2) :=
        lt_of_not_ge hNotLe
      exact hNe ⟨p, Finset.mem_filter.mpr ⟨hpA, hgt⟩⟩

  let S_init : ℝ := 1 + ∑ p ∈ A_ord K₂ ι_rel₂, sqDist (p_K π_rel₂ p.1) (p_K π_rel₂ p.2)
  have hS_init_pos : 0 < S_init := by
    have hsum_nn : 0 ≤ ∑ p ∈ A_ord K₂ ι_rel₂, sqDist (p_K π_rel₂ p.1) (p_K π_rel₂ p.2) :=
      Finset.sum_nonneg (fun p _ => hSqDist_nonneg _ _)
    dsimp only [S_init]
    linarith

  have hStage3_iter : ∀ r : ℕ,
      ∃ (K_r : ZHCombMan3) (ι_r : Fin K₁.n → Fin K_r.n)
        (π_r : (Fin K_r.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        RelState K_r ι_r π_r ∧
        StarAll K_r ι_r π_r ∧
        (∀ p ∈ A_ord K_r ι_r, sqDist (p_K π_r p.1) (p_K π_r p.2) ≤ (5 / 6 : ℝ) ^ r * S_init) := by
    intro r
    induction r with
    | zero =>
      refine ⟨K₂, ι_rel₂, π_rel₂, hRel₂, hStarAll₂, ?_⟩
      intro p hp
      rw [pow_zero, one_mul]
      have hle_sum : sqDist (p_K π_rel₂ p.1) (p_K π_rel₂ p.2) ≤
          ∑ q ∈ A_ord K₂ ι_rel₂, sqDist (p_K π_rel₂ q.1) (p_K π_rel₂ q.2) :=
        Finset.single_le_sum
          (f := fun q => sqDist (p_K π_rel₂ q.1) (p_K π_rel₂ q.2))
          (fun q _ => hSqDist_nonneg _ _) hp
      dsimp only [S_init]
      linarith
    | succ r ih =>
      obtain ⟨K_r, ι_r, π_r, hRel_r, hStar_r, hUp_r⟩ := ih
      have hSr_pos : 0 < (5 / 6 : ℝ) ^ r * S_init :=
        mul_pos (pow_pos (by norm_num) r) hS_init_pos
      obtain ⟨K_next, ι_next, π_next, hRel_next, hStar_next, hUp_next⟩ :=
        hStage3_sweep ((5 / 6 : ℝ) ^ r * S_init) hSr_pos _ K_r ι_r π_r rfl hRel_r hStar_r hUp_r
      have hmul_eq : (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ r * S_init) = (5 / 6 : ℝ) ^ (r + 1) * S_init := by
        ring
      refine ⟨K_next, ι_next, π_next, hRel_next, hStar_next, ?_⟩
      intro p hp
      rw [← hmul_eq]
      exact hUp_next p hp

  obtain ⟨L, hL_lt⟩ :=
    exists_pow_lt_of_lt_one (div_pos (sq_pos_of_pos hδ_uc) hS_init_pos) (by norm_num : (5 / 6 : ℝ) < 1)
  have hL_bound : (5 / 6 : ℝ) ^ L * S_init < δ_uc ^ 2 := (lt_div_iff₀ hS_init_pos).mp hL_lt
  obtain ⟨K_fine, ι_rel, π_rel, hRel_fine, hStar_fine, hUp_fine⟩ := hStage3_iter L

  
  rcases hRel_fine with
    ⟨hInj_rel, hSingle_rel, hFC1_fine, hInj_π_rel, hCarr_rel, hBdry_rel, hQ_rel, hEext_rel⟩
  let ι_fine : Fin K₀.n → Fin K_fine.n := ι_rel ∘ ι₁
  let π_fine : (Fin K_fine.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) := π₁.comp π_rel

  have hSimpDecomp : ∀ (s : Finset (Fin K_fine.n)) (w : Fin K_fine.n → ℝ),
      w ∈ zhSimplexCarrier K_fine.n s →
      (∑ z ∈ s, w z = 1) ∧ (w = ∑ z ∈ s, w z • Pi.single z (1 : ℝ)) := by
    intro s w hw
    have hSumS : ∑ z ∈ s, w z = 1 := by
      calc ∑ z ∈ s, w z
          = ∑ z : Fin K_fine.n, w z :=
            Finset.sum_subset (Finset.subset_univ s) (fun z _ hz => hw.2.2 z hz)
        _ = 1 := hw.2.1
    refine ⟨hSumS, ?_⟩
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i]
      · simp
      · intro z _ hzi
        have hiz : i ≠ z := Ne.symm hzi
        simp [Pi.single_eq_of_ne hiz]
      · intro his
        exact absurd hi his
    · rw [hw.2.2 i hi]
      symm
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hiz : i ≠ z := fun heq => hi (heq ▸ hz)
      simp [Pi.single_eq_of_ne hiz]

  have hMaps_rel : Set.MapsTo π_rel K_fine.carrier K₁.carrier := by
    intro w hw
    rw [← hCarr_rel]
    exact ⟨w, hw, rfl⟩

  have hQ_map_eq : Q₁.map (pbtcMapTet ι_rel) = Q_buf.map (pbtcMapTet ι_fine) := by
    dsimp only [Q₁, ι_fine]
    rw [List.map_map]
    exact List.map_congr_left (fun t _ => hMapTet_comp ι_rel ι₁ t)

  refine ⟨K_fine, ι_rel, π_rel, hInj_rel.comp hInj_ι₁, ?_, hFC1_fine, ?_, ?_, ?_,
    hCarr_rel, ?_, ?_, ?_, ?_⟩
  · intro v
    change π₁ (π_rel (Pi.single (ι_rel (ι₁ v)) 1)) = Pi.single v 1
    rw [hSingle_rel (ι₁ v), hπ₁_single v]
  · rw [LinearMap.coe_comp]
    exact hInj_π₁.comp hInj_π_rel hMaps_rel
  · rw [LinearMap.coe_comp, Set.image_comp, hCarr_rel, hImg_π₁]
  · rw [LinearMap.coe_comp, Set.image_comp, hBdry_rel, hBdryImg_π₁]
  · intro t ht
    have hq₁ : pbtcMapTet ι₁ t ∈ Q₁ := List.mem_map_of_mem ht
    have hmem := hQ_rel (pbtcMapTet ι₁ t) hq₁
    rwa [hMapTet_comp] at hmem
  · change (π₁.comp π_rel) '' {w : Fin K_fine.n → ℝ |
        ∃ t' ∈ K_fine.tets, t' ∉ Q_buf.map (pbtcMapTet ι_fine) ∧
          w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t')} = _
    rw [← hQ_map_eq, LinearMap.coe_comp, Set.image_comp, hEext_rel, hEext₁]
  · 
    intro t ht ⟨t_q, ht_q, v_q, hv_q, hv_in⟩ w hw
    have hv_V₁ : ι₁ v_q ∈ V₁ := (hMem_V₁ (ι₁ v_q)).mpr ⟨t_q, ht_q, v_q, hv_q, rfl⟩
    have hv_img : (ι_rel ∘ ι₁) v_q ∈ V₁.image ι_rel := Finset.mem_image_of_mem ι_rel hv_V₁
    have hVert_ge : ∀ z ∈ zhTetFinset t, β_star ≤ u_K π_rel z :=
      hStar_fine t ht ⟨(ι_rel ∘ ι₁) v_q, hv_in, hv_img⟩
    obtain ⟨hSumS, hEqW⟩ := hSimpDecomp (zhTetFinset t) w hw
    have hπw : π_rel w = ∑ z ∈ zhTetFinset t, w z • π_rel (Pi.single z (1 : ℝ)) := by
      conv_lhs => rw [hEqW]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun z _ => map_smul π_rel (w z) _)
    have hSum_ge : β_star ≤ ∑ x ∈ V₁, (π_rel w) x := by
      calc β_star
          = (∑ z ∈ zhTetFinset t, w z) * β_star := by rw [hSumS, one_mul]
        _ = ∑ z ∈ zhTetFinset t, w z * β_star := Finset.sum_mul _ _ _
        _ ≤ ∑ z ∈ zhTetFinset t, w z * u_K π_rel z :=
            Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hVert_ge z hz) (hw.1 z))
        _ = ∑ z ∈ zhTetFinset t, ∑ x ∈ V₁, w z * (π_rel (Pi.single z (1 : ℝ))) x :=
            Finset.sum_congr rfl (fun z _ => Finset.mul_sum _ _ _)
        _ = ∑ x ∈ V₁, ∑ z ∈ zhTetFinset t, w z * (π_rel (Pi.single z (1 : ℝ))) x :=
            Finset.sum_comm
        _ = ∑ x ∈ V₁, (π_rel w) x := by
            rw [hπw]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact lt_of_lt_of_le hγ₀_lt_β hSum_ge
  · 
    intro t ht hDisj w₁ hw₁ w₂ hw₂
    let S := zhTetFinset t
    have hS_ne : S.Nonempty := ⟨t.1, by simp [S, zhTetFinset]⟩
    have hS_disj : ∀ z ∈ S, z ∉ V₁.image ι_rel := by
      intro z hz hz_V
      rcases Finset.mem_image.mp hz_V with ⟨x, hx_V₁, rfl⟩
      rcases (hMem_V₁ x).mp hx_V₁ with ⟨t_q, ht_q, v_q, hv_q, rfl⟩
      exact hDisj t_q ht_q v_q hv_q hz
    have hCoord_pair : ∀ u ∈ S, ∀ v ∈ S, ∀ i : Fin K₀.n,
        |p_K π_rel u i - p_K π_rel v i| < δ_uc := by
      intro u hu v hv i
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have huv_A : (u, v) ∈ A_ord K_fine ι_rel :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ⟨t, ht, hu, hv⟩, hS_disj u hu, hS_disj v hv⟩
        have hsq_lt : sqDist (p_K π_rel u) (p_K π_rel v) < δ_uc ^ 2 :=
          lt_of_le_of_lt (hUp_fine (u, v) huv_A) hL_bound
        have hterm_le : (p_K π_rel u i - p_K π_rel v i) ^ 2 ≤ sqDist (p_K π_rel u) (p_K π_rel v) :=
          Finset.single_le_sum
            (f := fun j : Fin K₀.n => (p_K π_rel u j - p_K π_rel v j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt hterm_le hsq_lt) (le_of_lt hδ_uc)
      · simp [hδ_uc]
      · have hvu_A : (v, u) ∈ A_ord K_fine ι_rel :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, ⟨t, ht, hv, hu⟩, hS_disj v hv, hS_disj u hu⟩
        have hsq_lt : sqDist (p_K π_rel v) (p_K π_rel u) < δ_uc ^ 2 :=
          lt_of_le_of_lt (hUp_fine (v, u) hvu_A) hL_bound
        have hterm_le : (p_K π_rel v i - p_K π_rel u i) ^ 2 ≤ sqDist (p_K π_rel v) (p_K π_rel u) :=
          Finset.single_le_sum
            (f := fun j : Fin K₀.n => (p_K π_rel v j - p_K π_rel u j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [abs_sub_comm]
        exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt hterm_le hsq_lt) (le_of_lt hδ_uc)
    have hEval_πfine : ∀ w ∈ zhSimplexCarrier K_fine.n S, ∀ i : Fin K₀.n,
        (π_fine w) i = ∑ z ∈ S, w z * p_K π_rel z i := by
      intro w hw i
      obtain ⟨_, hEqW⟩ := hSimpDecomp S w hw
      have hπ : π_fine w = ∑ z ∈ S, w z • p_K π_rel z := by
        conv_lhs => rw [hEqW]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun z _ => map_smul π_fine (w z) _)
      rw [hπ]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (pi_norm_lt_iff hδ_uc).mpr ?_
    intro i
    obtain ⟨u_lo, hu_lo, hMin⟩ := Finset.exists_min_image S (fun z => p_K π_rel z i) hS_ne
    obtain ⟨u_hi, hu_hi, hMax⟩ := Finset.exists_max_image S (fun z => p_K π_rel z i) hS_ne
    have hEncl : ∀ w ∈ zhSimplexCarrier K_fine.n S,
        p_K π_rel u_lo i ≤ (π_fine w) i ∧ (π_fine w) i ≤ p_K π_rel u_hi i := by
      intro w hw
      obtain ⟨hSumS, _⟩ := hSimpDecomp S w hw
      rw [hEval_πfine w hw i]
      refine ⟨?_, ?_⟩
      · calc p_K π_rel u_lo i
            = (∑ z ∈ S, w z) * p_K π_rel u_lo i := by rw [hSumS, one_mul]
          _ = ∑ z ∈ S, w z * p_K π_rel u_lo i := Finset.sum_mul _ _ _
          _ ≤ ∑ z ∈ S, w z * p_K π_rel z i :=
              Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hMin z hz) (hw.1 z))
      · calc ∑ z ∈ S, w z * p_K π_rel z i
            ≤ ∑ z ∈ S, w z * p_K π_rel u_hi i :=
              Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hMax z hz) (hw.1 z))
          _ = (∑ z ∈ S, w z) * p_K π_rel u_hi i := (Finset.sum_mul _ _ _).symm
          _ = p_K π_rel u_hi i := by rw [hSumS, one_mul]
    obtain ⟨hw₁_lo, hw₁_hi⟩ := hEncl w₁ hw₁
    obtain ⟨hw₂_lo, hw₂_hi⟩ := hEncl w₂ hw₂
    have hPair_lt : |p_K π_rel u_hi i - p_K π_rel u_lo i| < δ_uc :=
      hCoord_pair u_hi hu_hi u_lo hu_lo i
    have hDiff_le : |(π_fine w₁) i - (π_fine w₂) i| ≤ p_K π_rel u_hi i - p_K π_rel u_lo i :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    change |(π_fine w₁) i - (π_fine w₂) i| < δ_uc
    exact lt_of_le_of_lt (le_trans hDiff_le (le_abs_self _)) hPair_lt


theorem pecs_rel_barycentric_buffer_isolation_and_mesh : ∀ (K₀ : ZHCombMan3)
      (Q_buf : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (ψ_buf : R3 → (Fin K₀.n → ℝ))
      (φ_buf : (Fin K₀.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (Φ₀ : (Fin K₀.n → ℝ) → Torus3),
      IsZHOrientablePLMan3 K₀ →
      IsPBTCValidBuffer K₀ Q_buf t₀ ψ_buf φ_buf A_t0 →
      ContinuousOn Φ₀ K₀.carrier →
      (∀ t ∈ Q_buf, ∀ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t),
        Φ₀ w ∉ pbtcOpenPuncture3 (1 / 4)) →
      ∃ (K_fine : ZHCombMan3)
        (ι_fine : Fin K₀.n → Fin K_fine.n)
        (π_fine : (Fin K_fine.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
        (φ_buf_fine : (Fin K_fine.n → ℝ) → R3),
        Function.Injective ι_fine ∧
        (∀ v : Fin K₀.n, π_fine (Pi.single (ι_fine v) 1) = Pi.single v 1) ∧
        IsZHOrientablePLMan3 K_fine ∧
        Set.InjOn π_fine K_fine.carrier ∧
        π_fine '' K_fine.carrier = K₀.carrier ∧
        π_fine '' K_fine.bdryCarrier = K₀.bdryCarrier ∧
        IsPBTCValidBuffer K_fine (Q_buf.map (pbtcMapTet ι_fine)) (pbtcMapTet ι_fine t₀)
          (pbtcPushLinear ι_fine ∘ ψ_buf) φ_buf_fine A_t0 ∧
        (∀ t ∈ K_fine.tets,
          (∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, ι_fine v_q ∈ zhTetFinset t) →
          ∀ w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
            15 / 64 < pecsPunctureDist (Φ₀ (π_fine w))) ∧
        (∀ t ∈ K_fine.tets,
          (∃ w₀ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
            pecsPunctureDist (Φ₀ (π_fine w₀)) ≤ 15 / 64) →
          ∀ w₁ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
            ∀ w₂ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
              |pecsPunctureDist (Φ₀ (π_fine w₁)) - pecsPunctureDist (Φ₀ (π_fine w₂))| < 1 / 512) :=
by
  classical
  intro K₀ Q_buf t₀ ψ_buf φ_buf A_t0 Φ₀ hMan₀ hBuf₀ hCont_Φ₀ hBuf_out₀

  have hSingle_nn : ∀ {n₀ : ℕ} (v i : Fin n₀), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
    intro n₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n₀ : ℕ} (v : Fin n₀),
      ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
    intro n₀ v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSimp_single : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun heq => hi (heq ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  have hDecomp_vec : ∀ {m₀ : ℕ} (u : Fin m₀ → ℝ),
      u = ∑ i : Fin m₀, u i • Pi.single i (1 : ℝ) := by
    intro m₀ u
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hPush_single : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀) (i : Fin m₀),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro m₀ n₀ ι i
    change (∑ k : Fin m₀, ((Pi.single i (1 : ℝ) : Fin m₀ → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin n₀ → ℝ)) =
      (Pi.single (ι i) (1 : ℝ) : Fin n₀ → ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hMapSimplex_pull : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀)
      (π : (Fin b₀ → ℝ) →ₗ[ℝ] (Fin a₀ → ℝ))
      (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀),
      Function.Injective ι →
      (∀ v : Fin a₀, π (Pi.single (ι v) 1) = Pi.single v 1) →
      ∀ w ∈ zhSimplexCarrier b₀ (zhTetFinset (pbtcMapTet ι t)),
        π w ∈ zhSimplexCarrier a₀ (zhTetFinset t) ∧ pbtcPushLinear ι (π w) = w := by
    intro a₀ b₀ ι π t hInj hSingle w hw
    have hTetEq : zhTetFinset (pbtcMapTet ι t) = (zhTetFinset t).image ι := by
      ext x; simp [zhTetFinset, pbtcMapTet]
    have hw_decomp : w = ∑ i ∈ zhTetFinset (pbtcMapTet ι t), w i • Pi.single i (1 : ℝ) := by
      conv_lhs => rw [hDecomp_vec w]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      rw [hw.2.2 i hi, zero_smul]
    rw [hTetEq, Finset.sum_image (fun x _ y _ hxy => hInj hxy)] at hw_decomp
    have hπw : π w = ∑ v ∈ zhTetFinset t, w (ι v) • Pi.single v (1 : ℝ) := by
      conv_lhs => rw [hw_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun v _ => by rw [map_smul, hSingle v])
    have hsum1 : ∑ v ∈ zhTetFinset t, w (ι v) = 1 := by
      rw [← Finset.sum_image (fun x _ y _ hxy => hInj hxy), ← hTetEq]
      calc ∑ i ∈ zhTetFinset (pbtcMapTet ι t), w i
          = ∑ i : Fin b₀, w i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
        _ = 1 := hw.2.1
    refine ⟨?_, ?_⟩
    · rw [hπw]
      refine ⟨?_, ?_, ?_⟩
      · intro j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg (fun v _ => mul_nonneg (hw.1 (ι v)) (hSingle_nn v j))
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        calc ∑ x ∈ zhTetFinset t, ∑ y : Fin a₀, w (ι x) * (Pi.single x (1 : ℝ) : Fin a₀ → ℝ) y
            = ∑ x ∈ zhTetFinset t, w (ι x) * ∑ y : Fin a₀, (Pi.single x (1 : ℝ) : Fin a₀ → ℝ) y :=
              Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
          _ = ∑ x ∈ zhTetFinset t, w (ι x) := by simp only [hSingle_sum, mul_one]
          _ = 1 := hsum1
      · intro j hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero (fun v hv => ?_)
        have hne : j ≠ v := fun heq => hj (heq ▸ hv)
        simp [Pi.single_eq_of_ne hne]
    · rw [hπw, map_sum]
      conv_rhs => rw [hw_decomp]
      exact Finset.sum_congr rfl (fun v _ => by rw [map_smul, hPush_single])

  have hMapSimplex_push : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀)
      (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀)
      {z : Fin a₀ → ℝ},
      z ∈ zhSimplexCarrier a₀ (zhTetFinset t) →
      pbtcPushLinear ι z ∈ zhSimplexCarrier b₀ (zhTetFinset (pbtcMapTet ι t)) := by
    intro a₀ b₀ ι t z hz
    change (∑ i : Fin a₀, z i • (Pi.single (ι i) (1 : ℝ) : Fin b₀ → ℝ)) ∈
      zhSimplexCarrier b₀ (zhTetFinset (pbtcMapTet ι t))
    refine ⟨?_, ?_, ?_⟩
    · intro k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hz.1 i) (hSingle_nn (ι i) k))
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ i : Fin a₀, ∑ k : Fin b₀, z i * (Pi.single (ι i) (1 : ℝ) : Fin b₀ → ℝ) k
          = ∑ i : Fin a₀, z i * ∑ k : Fin b₀, (Pi.single (ι i) (1 : ℝ) : Fin b₀ → ℝ) k :=
            Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ i : Fin a₀, z i := by simp only [hSingle_sum, mul_one]
        _ = 1 := hz.2.1
    · intro k hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases hi : i ∈ zhTetFinset t
      · have hmem : ι i ∈ zhTetFinset (pbtcMapTet ι t) := by
          simp only [zhTetFinset, pbtcMapTet, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl | rfl <;> simp
        have hne : k ≠ ι i := fun heq => hk (heq ▸ hmem)
        simp [Pi.single_eq_of_ne hne]
      · rw [hz.2.2 i hi, zero_mul]

  have hDist_out : ∀ p : Torus3, p ∉ pbtcOpenPuncture3 (1 / 4) → pecsPunctureDist p = 1 / 4 := by
    intro p hp_not
    unfold pecsPunctureDist
    have hno : ¬ ∃ x : R3, (∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4) ∧ torus3Proj x = p := by
      rintro ⟨x, hx, rfl⟩
      exact hp_not ⟨x, hx, rfl⟩
    simp only [hno, ↓reduceDIte]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hCont_proj : Continuous torus3Proj :=
    (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))

  have hUniq_le_lt : ∀ (u v : ℝ),
      |u - (1 / 2 : ℝ)| ≤ 1 / 4 →
      |v - (1 / 2 : ℝ)| < 1 / 4 →
      (QuotientAddGroup.mk v : AddCircle (1 : ℝ)) = QuotientAddGroup.mk u →
      v = u := by
    intro u v hu hv heq
    have hmem : -v + u ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp heq
    rw [AddSubgroup.mem_zmultiples_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    have hk' : (k : ℝ) = u - v := by
      have h1 : k • (1 : ℝ) = (k : ℝ) := by simp
      linarith
    have hbd1 : (-1 : ℝ) < (k : ℝ) := by
      rw [hk']; linarith [(abs_le.mp hu).1, (abs_lt.mp hv).2]
    have hbd2 : (k : ℝ) < (1 : ℝ) := by
      rw [hk']; linarith [(abs_le.mp hu).2, (abs_lt.mp hv).1]
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hbd1
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hbd2
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hk'
    linarith

  let B_cl : Set R3 := {x : R3 | ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| ≤ 1 / 4}
  let g_box : R3 → ℝ := fun x =>
    max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|))
  have hCont_gbox : Continuous g_box :=
    (((hCont_coord 0).sub continuous_const).abs).max
      ((((hCont_coord 1).sub continuous_const).abs).max
        (((hCont_coord 2).sub continuous_const).abs))

  have hEval_Bcl : ∀ x ∈ B_cl, pecsPunctureDist (torus3Proj x) = g_box x := by
    intro x hx
    unfold pecsPunctureDist
    split_ifs with hp
    · set y := Classical.choose hp
      obtain ⟨hy, heq⟩ := Classical.choose_spec hp
      have h0 : y 0 = x 0 := hUniq_le_lt (x 0) (y 0) (hx 0) (hy 0) (congrArg Prod.fst heq)
      have h1 : y 1 = x 1 :=
        hUniq_le_lt (x 1) (y 1) (hx 1) (hy 1) (congrArg (Prod.fst ∘ Prod.snd) heq)
      have h2 : y 2 = x 2 :=
        hUniq_le_lt (x 2) (y 2) (hx 2) (hy 2) (congrArg (Prod.snd ∘ Prod.snd) heq)
      dsimp only [g_box]
      rw [h0, h1, h2]
    · have hle : g_box x ≤ 1 / 4 := max_le (hx 0) (max_le (hx 1) (hx 2))
      have hnot_all : ¬ ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4 :=
        fun hall => hp ⟨x, hall, rfl⟩
      rw [not_forall] at hnot_all
      rcases hnot_all with ⟨i₀, hi₀_not⟩
      have hi₀ : 1 / 4 ≤ |x i₀ - (1 / 2 : ℝ)| := not_lt.mp hi₀_not
      have hge : 1 / 4 ≤ g_box x := by
        fin_cases i₀
        · exact le_trans hi₀ (le_max_left _ _)
        · exact le_trans hi₀ (le_trans (le_max_left _ _) (le_max_right _ _))
        · exact le_trans hi₀ (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith

  have hCl_Bcl : IsClosed B_cl := by
    have hEq : B_cl = ⋂ i : Fin 3, {x : R3 | |x i - (1 / 2 : ℝ)| ≤ 1 / 4} := by
      ext x; simp [B_cl]
    rw [hEq]
    exact isClosed_iInter (fun i =>
      isClosed_le (((hCont_coord i).sub continuous_const).abs) continuous_const)

  have hComp_Bcl : IsCompact B_cl := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl_Bcl ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi := abs_le.mp (hx i)
      have h1 : |x i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hs0 := hsq 0; have hs1 := hsq 1; have hs2 := hsq 2
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  let P_cl : Set Torus3 := torus3Proj '' B_cl
  have hComp_Pcl : IsCompact P_cl := hComp_Bcl.image hCont_proj
  have hCl_Pcl : IsClosed P_cl := hComp_Pcl.isClosed

  have hContOn_Pcl : ContinuousOn pecsPunctureDist P_cl := by
    rw [continuousOn_iff_isClosed]
    intro S hS
    let T : Set Torus3 := torus3Proj '' (B_cl ∩ g_box ⁻¹' S)
    have hComp_T : IsCompact T :=
      (hComp_Bcl.inter_right (hS.preimage hCont_gbox)).image hCont_proj
    refine ⟨T, hComp_T.isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hp_S, x, hx_B, rfl⟩
      refine ⟨⟨x, ⟨hx_B, ?_⟩, rfl⟩, ⟨x, hx_B, rfl⟩⟩
      change pecsPunctureDist (torus3Proj x) ∈ S at hp_S
      rwa [hEval_Bcl x hx_B] at hp_S
    · rintro ⟨⟨x, ⟨hx_B, hx_g⟩, rfl⟩, _⟩
      refine ⟨?_, ⟨x, hx_B, rfl⟩⟩
      change pecsPunctureDist (torus3Proj x) ∈ S
      rwa [hEval_Bcl x hx_B]

  have hOpen_punc14 : IsOpen (pbtcOpenPuncture3 (1 / 4)) := by
    let I_open : Set (AddCircle (1 : ℝ)) := q1 '' Set.Ioo (1 / 4 : ℝ) (3 / 4)
    have hOpen_I : IsOpen I_open := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hEq_prod : pbtcOpenPuncture3 (1 / 4) = I_open ×ˢ (I_open ×ˢ I_open) := by
      ext p
      rcases p with ⟨a₀, a₁, a₂⟩
      constructor
      · rintro ⟨x, hx, hproj⟩
        have h0 := abs_lt.mp (hx 0)
        have h1 := abs_lt.mp (hx 1)
        have h2 := abs_lt.mp (hx 2)
        have hp0 : q1 (x 0) = a₀ := congrArg Prod.fst hproj
        have hp1 : q1 (x 1) = a₁ := congrArg (Prod.fst ∘ Prod.snd) hproj
        have hp2 : q1 (x 2) = a₂ := congrArg (Prod.snd ∘ Prod.snd) hproj
        exact ⟨⟨x 0, ⟨by linarith, by linarith⟩, hp0⟩,
          ⟨x 1, ⟨by linarith, by linarith⟩, hp1⟩,
          ⟨x 2, ⟨by linarith, by linarith⟩, hp2⟩⟩
      · rintro ⟨⟨x₀, hx₀, rfl⟩, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
        refine ⟨BraidClosure.mkR3 x₀ x₁ x₂, ?_, ?_⟩
        · intro i
          fin_cases i <;> simp [BraidClosure.mkR3] <;>
            exact abs_lt.mpr ⟨by linarith [hx₀.1, hx₁.1, hx₂.1], by linarith [hx₀.2, hx₁.2, hx₂.2]⟩
        · simp [torus3Proj, BraidClosure.mkR3, q1]
    rw [hEq_prod]
    exact hOpen_I.prod (hOpen_I.prod hOpen_I)

  have hCl_compl : IsClosed (pbtcOpenPuncture3 (1 / 4))ᶜ := hOpen_punc14.isClosed_compl
  have hContOn_compl : ContinuousOn pecsPunctureDist (pbtcOpenPuncture3 (1 / 4))ᶜ :=
    continuousOn_const.congr (fun p hp => hDist_out p hp)

  have hCont_dist : Continuous pecsPunctureDist := by
    rw [← continuousOn_univ]
    have hUniv : (Set.univ : Set Torus3) = P_cl ∪ (pbtcOpenPuncture3 (1 / 4))ᶜ := by
      ext p
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_cases hp : p ∈ pbtcOpenPuncture3 (1 / 4)
      · left
        rcases hp with ⟨x, hx, rfl⟩
        exact ⟨x, fun i => le_of_lt (hx i), rfl⟩
      · exact Or.inr hp
    rw [hUniv]
    exact ContinuousOn.union_of_isClosed hContOn_Pcl hContOn_compl hCl_Pcl hCl_compl

  have hComp_simp : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    let box : Set (Fin n₀ → ℝ) := Set.univ.pi (fun _ : Fin n₀ => Set.Icc (0 : ℝ) 1)
    have hBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl1 : IsClosed {w : Fin n₀ → ℝ | ∀ i : Fin n₀, 0 ≤ w i} := by
      have hEq : {w : Fin n₀ → ℝ | ∀ i : Fin n₀, 0 ≤ w i} = ⋂ i : Fin n₀, {w | 0 ≤ w i} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have hCl2 : IsClosed {w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    have hCl3 : IsClosed {w : Fin n₀ → ℝ | ∀ i : Fin n₀, i ∉ s → w i = 0} := by
      have hEq : {w : Fin n₀ → ℝ | ∀ i : Fin n₀, i ∉ s → w i = 0} =
          ⋂ i : Fin n₀, ⋂ (_ : i ∉ s), {w | w i = 0} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
        isClosed_eq (continuous_apply i) continuous_const))
    have hCl : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          ({w | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1}) ∩ {w | ∀ i, i ∉ s → w i = 0} := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      exact (hCl1.inter hCl2).inter hCl3
    refine IsCompact.of_isClosed_subset hBox hCl ?_
    intro w hw
    rw [Set.mem_univ_pi]
    intro i
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hComp_man : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.finite_toSet.isCompact_biUnion (fun t _ => hComp_simp K.n (zhTetFinset t))

  have hCont_comp0 : ContinuousOn (fun z => pecsPunctureDist (Φ₀ z)) K₀.carrier :=
    hCont_dist.comp_continuousOn hCont_Φ₀
  obtain ⟨δ_uc, hδ_uc, hδ_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((hComp_man K₀).uniformContinuousOn_of_continuous hCont_comp0) (1 / 512) (by norm_num)
  have hOsc_uc : ∀ z₁ ∈ K₀.carrier, ∀ z₂ ∈ K₀.carrier,
      ‖z₁ - z₂‖ < δ_uc → |pecsPunctureDist (Φ₀ z₁) - pecsPunctureDist (Φ₀ z₂)| < 1 / 512 := by
    intro z₁ hz₁ z₂ hz₂ hnorm
    have hdist : dist z₁ z₂ < δ_uc := by rwa [dist_eq_norm]
    simpa only [Real.dist_eq] using hδ_spec z₁ hz₁ z₂ hz₂ hdist

  have hFC1_iff := fc1_comb_links_iff_orientable_pl_man3 comb_disk2_square_pl_param
  have hFC1_0 : IsFC1CombMan3 K₀ := (hFC1_iff K₀).mp hMan₀

  obtain ⟨hQ_in₀, ht₀_in, hDisj_bdry₀, hPA_ψ₀, hCont_φ₀, hMaps_ψ₀, hMaps_φ₀,
      hLeft_φ₀, hRight_φ₀, hInter_BE₀, hInj_At0, hSub_At0, hEmbed_At0⟩ := hBuf₀

  have hNoBdry_Q : ∀ t ∈ Q_buf, ∀ v ∈ zhTetFinset t,
      ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f := by
    intro t ht v hv f hf hv_f
    exact Set.disjoint_left.mp hDisj_bdry₀
      ⟨t, ht, hSimp_single hv⟩ ⟨f, hf, hSimp_single hv_f⟩

  obtain ⟨K₁, ι₁, π₁, hInj_ι₁, hπ₁_single, hFC1_1, hInj_π₁,
      hImg_π₁, hBdryImg_π₁, hQ_in₁, hEext₁, hFull₁⟩ :=
    pecs_stage1_interior_stellar_fullness pecs_unconditional_edge_mid_bisect_step
      K₀ Q_buf hFC1_0 hQ_in₀ hNoBdry_Q

  let I_Q1 : Finset (Fin K₁.n) := Finset.univ.filter (fun x : Fin K₁.n =>
    ∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, x = ι₁ v_q)
  let F₁ : (Fin K₁.n → ℝ) → ℝ := fun z => pecsPunctureDist (Φ₀ (π₁ z))
  let G₁ : (Fin K₁.n → ℝ) → ℝ := fun z => ∑ x ∈ I_Q1, z x

  have hMaps_π₁ : Set.MapsTo π₁ K₁.carrier K₀.carrier := by
    intro z hz; rw [← hImg_π₁]; exact ⟨z, hz, rfl⟩
  have hCont_F₁ : ContinuousOn F₁ K₁.carrier :=
    hCont_dist.comp_continuousOn
      (hCont_Φ₀.comp π₁.continuous_of_finiteDimensional.continuousOn hMaps_π₁)
  have hCont_G₁ : Continuous G₁ :=
    continuous_finsetSum I_Q1 (fun x _ => continuous_apply x)

  have hG₁_lt1 : ∀ z ∈ K₁.carrier, F₁ z ≤ 15 / 64 → G₁ z < 1 := by
    intro z hz hF_le
    rcases hz with ⟨t', ht', hz_t'⟩
    have hG_le1 : G₁ z ≤ 1 := by
      calc G₁ z = ∑ x ∈ I_Q1, z x := rfl
        _ ≤ ∑ x : Fin K₁.n, z x := Finset.sum_le_univ_sum_of_nonneg (fun i => hz_t'.1 i)
        _ = 1 := hz_t'.2.1
    refine lt_of_le_of_ne hG_le1 ?_
    intro hG_eq1
    obtain ⟨t_q, ht_q, hz_q⟩ := hFull₁ z ⟨t', ht', hz_t'⟩ hG_eq1
    have hπ₁_z_mem : π₁ z ∈ zhSimplexCarrier K₀.n (zhTetFinset t_q) :=
      (hMapSimplex_pull ι₁ π₁ t_q hInj_ι₁ hπ₁_single z hz_q).1
    have hOut := hBuf_out₀ t_q ht_q (π₁ z) hπ₁_z_mem
    have hEq14 : F₁ z = 1 / 4 := hDist_out (Φ₀ (π₁ z)) hOut
    linarith

  obtain ⟨T_near, hCl_Tnear, hInter_Tnear⟩ :=
    continuousOn_iff_isClosed.mp hCont_F₁ (Set.Iic (15 / 64 : ℝ)) isClosed_Iic
  let C_near : Set (Fin K₁.n → ℝ) := {z ∈ K₁.carrier | F₁ z ≤ 15 / 64}
  have hComp_near : IsCompact C_near := by
    have hEq_near : C_near = K₁.carrier ∩ T_near := by
      ext z
      have hz := Set.ext_iff.mp hInter_Tnear z
      simp only [C_near, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic] at hz ⊢
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hz.mp ⟨h2, h1⟩).1⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (hz.mpr ⟨h2, h1⟩).1⟩⟩
    rw [hEq_near]
    exact (hComp_man K₁).inter_right hCl_Tnear

  have hExists_γ₀ : ∃ γ₀ : ℝ, 0 ≤ γ₀ ∧ γ₀ < 1 ∧
      ∀ z ∈ K₁.carrier, γ₀ < G₁ z → 15 / 64 < F₁ z := by
    by_cases hNe : C_near.Nonempty
    · obtain ⟨z_star, hz_star, hMax⟩ :=
        hComp_near.exists_isMaxOn hNe hCont_G₁.continuousOn
      have hMax' : ∀ z ∈ C_near, G₁ z ≤ G₁ z_star := isMaxOn_iff.mp hMax
      have hG_lt1 : G₁ z_star < 1 := hG₁_lt1 z_star hz_star.1 hz_star.2
      refine ⟨max 0 (G₁ z_star), le_max_left _ _, max_lt (by norm_num) hG_lt1, ?_⟩
      intro z hz hG_gt
      by_contra hNotGt
      have hG_le : G₁ z ≤ G₁ z_star := hMax' z ⟨hz, not_lt.mp hNotGt⟩
      linarith [le_max_right 0 (G₁ z_star)]
    · rw [Set.not_nonempty_iff_eq_empty] at hNe
      refine ⟨0, le_rfl, by norm_num, ?_⟩
      intro z hz _
      by_contra hNotGt
      have hMem : z ∈ C_near := ⟨hz, not_lt.mp hNotGt⟩
      rw [hNe] at hMem
      exact hMem
  obtain ⟨γ₀, hγ₀_nn, hγ₀_lt1, hγ₀_sep⟩ := hExists_γ₀

  obtain ⟨K_fine, ι_rel, π_rel,
      hInj_ι_fine, hπ_fine_single, hFC1_fine, hInj_π_fine,
      hImg_fine, hBdryImg_fine, hImg_rel, hQ_in_fine, hEext_fine,
      hStarIsol_fine, hActiveDiam_fine⟩ :=
    pecs_dyadic_isolation_and_apollonius_sweeps pecs_unconditional_edge_mid_bisect_step
      K₀ K₁ Q_buf ι₁ π₁ δ_uc γ₀
      hInj_ι₁ hπ₁_single hFC1_1 hInj_π₁ hImg_π₁ hBdryImg_π₁ hQ_in₁ hEext₁
      hδ_uc hγ₀_nn hγ₀_lt1

  let ι_fine : Fin K₀.n → Fin K_fine.n := ι_rel ∘ ι₁
  let π_fine : (Fin K_fine.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) := π₁.comp π_rel
  let φ_buf_fine : (Fin K_fine.n → ℝ) → R3 := fun w => φ_buf (π_fine w)

  have hMan_fine : IsZHOrientablePLMan3 K_fine := (hFC1_iff K_fine).mpr hFC1_fine

  let Q_fine := Q_buf.map (pbtcMapTet ι_fine)
  let t₀_fine := pbtcMapTet ι_fine t₀
  let ψ_fine := pbtcPushLinear ι_fine ∘ ψ_buf
  let B_buf₀ := {w : Fin K₀.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)}
  let E_ext₀ := {w : Fin K₀.n → ℝ |
    ∃ t ∈ K₀.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)}
  let B_buf_fine := {w : Fin K_fine.n → ℝ |
    ∃ t' ∈ Q_fine, w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t')}
  let E_ext_fine := {w : Fin K_fine.n → ℝ |
    ∃ t' ∈ K_fine.tets, t' ∉ Q_fine ∧ w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t')}

  have hπ_push : ∀ z : Fin K₀.n → ℝ, π_fine (pbtcPushLinear ι_fine z) = z := by
    intro z
    change π_fine (∑ v : Fin K₀.n, z v • (Pi.single (ι_fine v) (1 : ℝ) : Fin K_fine.n → ℝ)) = z
    rw [map_sum]
    conv_rhs => rw [hDecomp_vec z]
    exact Finset.sum_congr rfl (fun v _ => by rw [map_smul, hπ_fine_single v])

  have hBbuf_pull : ∀ w ∈ B_buf_fine,
      π_fine w ∈ B_buf₀ ∧ pbtcPushLinear ι_fine (π_fine w) = w := by
    rintro w ⟨t', ht', hw⟩
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    obtain ⟨hmem₀, hpush_eq⟩ :=
      hMapSimplex_pull ι_fine π_fine t hInj_ι_fine hπ_fine_single w hw
    exact ⟨⟨t, ht, hmem₀⟩, hpush_eq⟩

  have hMaps_π_Bbuf : Set.MapsTo π_fine B_buf_fine B_buf₀ :=
    fun w hw => (hBbuf_pull w hw).1

  have hMaps_push_Bbuf : Set.MapsTo (pbtcPushLinear ι_fine) B_buf₀ B_buf_fine := by
    rintro z ⟨t, ht, hz⟩
    exact ⟨pbtcMapTet ι_fine t, List.mem_map_of_mem ht, hMapSimplex_push ι_fine t hz⟩

  have hQ_sub_fine : ∀ t' ∈ Q_fine, t' ∈ K_fine.tets := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    exact hQ_in_fine t ht

  have hBbuf_sub_carr : B_buf_fine ⊆ K_fine.carrier := by
    rintro w ⟨t', ht', hw⟩
    exact ⟨t', hQ_sub_fine t' ht', hw⟩

  have hEext_sub_carr : E_ext_fine ⊆ K_fine.carrier := by
    rintro w ⟨t', ht', _, hw⟩
    exact ⟨t', ht', hw⟩

  have hBuf_fine : IsPBTCValidBuffer K_fine Q_fine t₀_fine ψ_fine φ_buf_fine A_t0 := by
    refine ⟨hQ_sub_fine, List.mem_map_of_mem ht₀_in, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hInj_At0, hSub_At0, ?_⟩
    · rw [Set.disjoint_left]
      intro w hw_buf hw_bdry
      have hπ_bdry : π_fine w ∈ K₀.bdryCarrier := by
        rw [← hBdryImg_fine]; exact ⟨w, hw_bdry, rfl⟩
      exact Set.disjoint_left.mp hDisj_bdry₀ (hMaps_π_Bbuf hw_buf) hπ_bdry
    · obtain ⟨hCont_ψ₀, cells, hPart, hAff_cells⟩ := hPA_ψ₀
      refine ⟨(pbtcPushLinear ι_fine).continuous_of_finiteDimensional.comp_continuousOn hCont_ψ₀,
        cells, hPart, ?_⟩
      intro H hH
      obtain ⟨A_H, hEq_H⟩ := hAff_cells H hH
      refine ⟨(pbtcPushLinear ι_fine).toAffineMap.comp A_H, ?_⟩
      intro x hx
      change pbtcPushLinear ι_fine (ψ_buf x) = pbtcPushLinear ι_fine (A_H x)
      rw [hEq_H hx]
    · exact hCont_φ₀.comp π_fine.continuous_of_finiteDimensional.continuousOn hMaps_π_Bbuf
    · exact hMaps_push_Bbuf.comp hMaps_ψ₀
    · exact hMaps_φ₀.comp hMaps_π_Bbuf
    · intro x hx
      change φ_buf (π_fine (pbtcPushLinear ι_fine (ψ_buf x))) = x
      rw [hπ_push (ψ_buf x)]
      exact hLeft_φ₀ x hx
    · intro w hw
      change pbtcPushLinear ι_fine (ψ_buf (φ_buf (π_fine w))) = w
      rw [hRight_φ₀ (π_fine w) (hMaps_π_Bbuf hw)]
      exact (hBbuf_pull w hw).2
    · ext w
      constructor
      · rintro ⟨hw_buf, hw_ext⟩
        have hπ_ext : π_fine w ∈ E_ext₀ := by
          dsimp only [E_ext₀]
          rw [← hEext_fine]
          exact ⟨w, hw_ext, rfl⟩
        have hπ_inter : π_fine w ∈ B_buf₀ ∩ E_ext₀ := ⟨hMaps_π_Bbuf hw_buf, hπ_ext⟩
        rw [hInter_BE₀] at hπ_inter
        rcases hπ_inter with ⟨x, hx, hψ_eq⟩
        refine ⟨x, hx, ?_⟩
        change pbtcPushLinear ι_fine (ψ_buf x) = w
        rw [hψ_eq]
        exact (hBbuf_pull w hw_buf).2
      · rintro ⟨x, hx, rfl⟩
        have hw_buf : ψ_fine x ∈ B_buf_fine := hMaps_push_Bbuf (hMaps_ψ₀ hx.1)
        have hψ_inter : ψ_buf x ∈ B_buf₀ ∩ E_ext₀ := by
          rw [hInter_BE₀]; exact ⟨x, hx, rfl⟩
        have hψ_ext : ψ_buf x ∈ π_fine '' E_ext_fine := by
          rw [hEext_fine]; exact hψ_inter.2
        rcases hψ_ext with ⟨w', hw'_ext, hπ_w'⟩
        have hw_eq : ψ_fine x = w' := by
          refine hInj_π_fine (hBbuf_sub_carr hw_buf) (hEext_sub_carr hw'_ext) ?_
          change π_fine (pbtcPushLinear ι_fine (ψ_buf x)) = π_fine w'
          rw [hπ_push (ψ_buf x), hπ_w']
        exact ⟨hw_buf, hw_eq ▸ hw'_ext⟩
    · intro u hu
      change pbtcPushLinear ι_fine (ψ_buf (A_t0 u)) = zhStdTetEmbed K_fine.n t₀_fine u
      rw [hEmbed_At0 u hu]
      dsimp only [zhStdTetEmbed, zhTetBaryComb, t₀_fine, pbtcMapTet]
      simp only [map_add, map_smul, hPush_single]

  have hGoal_star : ∀ t ∈ K_fine.tets,
      (∃ t_q ∈ Q_buf, ∃ v_q ∈ zhTetFinset t_q, ι_fine v_q ∈ zhTetFinset t) →
      ∀ w ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
        15 / 64 < pecsPunctureDist (Φ₀ (π_fine w)) := by
    intro t ht hex w hw
    have hw_rel : π_rel w ∈ K₁.carrier := by
      rw [← hImg_rel]; exact ⟨w, ⟨t, ht, hw⟩, rfl⟩
    have hG_gt : γ₀ < G₁ (π_rel w) := hStarIsol_fine t ht hex w hw
    exact hγ₀_sep (π_rel w) hw_rel hG_gt

  have hGoal_osc : ∀ t ∈ K_fine.tets,
      (∃ w₀ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
        pecsPunctureDist (Φ₀ (π_fine w₀)) ≤ 15 / 64) →
      ∀ w₁ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
        ∀ w₂ ∈ zhSimplexCarrier K_fine.n (zhTetFinset t),
          |pecsPunctureDist (Φ₀ (π_fine w₁)) - pecsPunctureDist (Φ₀ (π_fine w₂))| < 1 / 512 := by
    rintro t ht ⟨w₀, hw₀, hLe₀⟩ w₁ hw₁ w₂ hw₂
    have hDisj_Q : ∀ t_q ∈ Q_buf, ∀ v_q ∈ zhTetFinset t_q, ι_fine v_q ∉ zhTetFinset t := by
      intro t_q ht_q v_q hv_q hv_in
      have hGt₀ := hGoal_star t ht ⟨t_q, ht_q, v_q, hv_q, hv_in⟩ w₀ hw₀
      linarith
    have hNorm_lt : ‖π_fine w₁ - π_fine w₂‖ < δ_uc :=
      hActiveDiam_fine t ht hDisj_Q w₁ hw₁ w₂ hw₂
    have hw₁_0 : π_fine w₁ ∈ K₀.carrier := by
      rw [← hImg_fine]; exact ⟨w₁, ⟨t, ht, hw₁⟩, rfl⟩
    have hw₂_0 : π_fine w₂ ∈ K₀.carrier := by
      rw [← hImg_fine]; exact ⟨w₂, ⟨t, ht, hw₂⟩, rfl⟩
    exact hOsc_uc (π_fine w₁) hw₁_0 (π_fine w₂) hw₂_0 hNorm_lt

  exact ⟨K_fine, ι_fine, π_fine, φ_buf_fine,
    hInj_ι_fine, hπ_fine_single, hMan_fine, hInj_π_fine,
    hImg_fine, hBdryImg_fine, hBuf_fine, hGoal_star, hGoal_osc⟩

