import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem hyperplane_staircase_refinement : ∀ (M : Set R3) (K : CombMan3),
      IsValidCombMan3 M K →
      ∀ (planes : List (Fin K.n → ℝ)),
        ∃ (K_cut : CombMan3)
          (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
          (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
          IsCarrierManifoldRefinement M K K_cut ι_cut Ψ_cut ∧
          IsSignDefiniteOnPlanes K K_cut ι_cut planes :=
by
  have h_part1 : ∀ (M : Set R3) (K : CombMan3)
      (hValid : IsValidCombMan3 M K)
      (a b : Fin K.n) (lam : ℝ)
      (hab : a ≠ b) (hEdge : K.isSimplexOf {a, b})
      (hlam0 : 0 < lam) (hlam1 : lam < 1),
      let K' := stellarBisectMan K a b lam
      let ι := stellarBisectIncl K a b lam
      let Ψ := stellarBisectInv K a b lam
      K'.tets ≠ [] ∧
      (K'.tets.map tetFinset).Nodup ∧
      (∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ tetFinset t') ∧
      (∀ t' ∈ K'.tets,
        0 < det3Vec (K'.pos t'.2.1 - K'.pos t'.1)
          (K'.pos t'.2.2.1 - K'.pos t'.1) (K'.pos t'.2.2.2 - K'.pos t'.1)) ∧
      (∀ v : Fin K'.n, Set.InjOn K'.geomMap (K'.closedStar v)) ∧
      IsPreconnected K'.carrier ∧
      Set.MapsTo K'.geomMap K'.carrier M ∧
      Set.MapsTo ι K'.carrier K.carrier ∧
      Set.MapsTo Ψ K.carrier K'.carrier ∧
      (∀ w ∈ K'.carrier, Ψ (ι w) = w) ∧
      (∀ z ∈ K.carrier, ι (Ψ z) = z) ∧
      (∀ w : Fin K'.n → ℝ, K.geomMap (ι w) = K'.geomMap w) ∧
      (∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
        ι '' (simplexCarrier K'.n (tetFinset t')) ⊆ simplexCarrier K.n (tetFinset t)) ∧
      (∀ i : Fin K.n, ι (Pi.single i.castSucc 1) = Pi.single i 1) ∧
      ι (Pi.single (Fin.last K.n) 1) = lam • Pi.single a 1 + (1 - lam) • Pi.single b 1 ∧
      ¬ K'.isSimplexOf {a.castSucc, b.castSucc} ∧
      (∀ u v : Fin K.n, K'.isSimplexOf {u.castSucc, v.castSucc} → K.isSimplexOf {u, v}) := by
    intro M K hValid a b lam hab hEdge hlam0 hlam1 K' ι Ψ
    rcases hValid with ⟨hTets_ne, hTets_nodup, hVert_cov, hDet_pos, hInj_star,
      _, _, _, hPreconn, hMaps_geom, _⟩
    have h1lam0 : 0 < 1 - lam := by linarith
    have htet_map : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
        (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
        tetFinset (mapTet4 φ t) = (tetFinset t).image φ := by
      intro n₁ n₂ φ t
      simp only [tetFinset, mapTet4, Finset.image_insert, Finset.image_singleton]
    have hphi_inj : ∀ (oldV : Fin K.n), Function.Injective (phiBisect oldV) := by
      intro oldV u v huv
      dsimp only [phiBisect] at huv
      by_cases hu : u = oldV <;> by_cases hv : v = oldV
      · rw [hu, hv]
      · simp only [hu, hv, ↓reduceIte] at huv
        exact absurd huv.symm (Fin.castSucc_ne_last v)
      · simp only [hu, hv, ↓reduceIte] at huv
        exact absurd huv (Fin.castSucc_ne_last u)
      · simp only [hu, hv, ↓reduceIte] at huv
        exact Fin.castSucc_injective K.n huv
    have hmem_cast : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        Fin.last K.n ∉ tetFinset (mapTet4 Fin.castSucc t) ∧
        ∀ i : Fin K.n, i.castSucc ∈ tetFinset (mapTet4 Fin.castSucc t) ↔ i ∈ tetFinset t := by
      intro t
      rw [htet_map]
      refine ⟨?_, ?_⟩
      · intro h
        rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
        exact Fin.castSucc_ne_last u hu
      · intro i
        exact ⟨fun h => by
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          rwa [← Fin.castSucc_injective K.n heq],
          fun h => Finset.mem_image_of_mem _ h⟩
    have hmem_phi : ∀ (oldV : Fin K.n) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        (Fin.last K.n ∈ tetFinset (mapTet4 (phiBisect oldV) t) ↔ oldV ∈ tetFinset t) ∧
        ∀ i : Fin K.n,
          i.castSucc ∈ tetFinset (mapTet4 (phiBisect oldV) t) ↔ (i ∈ tetFinset t ∧ i ≠ oldV) := by
      intro oldV t
      rw [htet_map]
      refine ⟨?_, ?_⟩
      · constructor
        · intro h
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          dsimp only [phiBisect] at heq
          by_cases huo : u = oldV
          · rwa [← huo]
          · simp only [huo, ↓reduceIte] at heq
            exact absurd heq (Fin.castSucc_ne_last u)
        · intro h
          refine Finset.mem_image.mpr ⟨oldV, h, ?_⟩
          simp [phiBisect]
      · intro i
        constructor
        · intro h
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          dsimp only [phiBisect] at heq
          by_cases huo : u = oldV
          · simp only [huo, ↓reduceIte] at heq
            exact absurd heq.symm (Fin.castSucc_ne_last i)
          · simp only [huo, ↓reduceIte] at heq
            have hiu : u = i := Fin.castSucc_injective K.n heq
            subst hiu
            exact ⟨hu, huo⟩
        · rintro ⟨hi, hne⟩
          refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
          simp [phiBisect, hne]
    have hEmit_split : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        a ∈ tetFinset t ∧ b ∈ tetFinset t →
        stellarBisectEmitTet a b t = [mapTet4 (phiBisect b) t, mapTet4 (phiBisect a) t] := by
      intro t h
      unfold stellarBisectEmitTet
      rw [if_pos (decide_eq_true h)]
    have hEmit_unsplit : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) →
        stellarBisectEmitTet a b t = [mapTet4 Fin.castSucc t] := by
      intro t h
      unfold stellarBisectEmitTet
      rw [if_neg (by simpa only [decide_eq_true_eq] using h)]
    have hEmit_props : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
        t' ∈ stellarBisectEmitTet a b t →
        (∀ i : Fin K.n, i.castSucc ∈ tetFinset t' → i ∈ tetFinset t) ∧
        ¬ (a.castSucc ∈ tetFinset t' ∧ b.castSucc ∈ tetFinset t') ∧
        (Fin.last K.n ∈ tetFinset t' → a ∈ tetFinset t ∧ b ∈ tetFinset t) := by
      intro t t' ht'
      by_cases hsplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · rw [hEmit_split t hsplit, List.mem_cons, List.mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · refine ⟨fun i hi => ((hmem_phi b t).2 i |>.mp hi).1, ?_, fun _ => hsplit⟩
          rintro ⟨_, hb'⟩
          exact ((hmem_phi b t).2 b |>.mp hb').2 rfl
        · refine ⟨fun i hi => ((hmem_phi a t).2 i |>.mp hi).1, ?_, fun _ => hsplit⟩
          rintro ⟨ha', _⟩
          exact ((hmem_phi a t).2 a |>.mp ha').2 rfl
      · rw [hEmit_unsplit t hsplit, List.mem_singleton] at ht'
        rcases ht' with rfl
        refine ⟨fun i hi => (hmem_cast t).2 i |>.mp hi, ?_, ?_⟩
        · rintro ⟨ha', hb'⟩
          exact hsplit ⟨(hmem_cast t).2 a |>.mp ha', (hmem_cast t).2 b |>.mp hb'⟩
        · intro hm
          exact absurd hm (hmem_cast t).1
    have hK'_ne : K'.tets ≠ [] := by
      cases hKt : K.tets with
      | nil => exact absurd hKt hTets_ne
      | cons t₀ rest =>
        change (K.tets.flatMap (stellarBisectEmitTet a b)) ≠ []
        rw [hKt, List.flatMap_cons]
        intro hnil
        have h0 : stellarBisectEmitTet a b t₀ = [] := (List.append_eq_nil_iff.mp hnil).1
        by_cases hsp : a ∈ tetFinset t₀ ∧ b ∈ tetFinset t₀
        · rw [hEmit_split t₀ hsp] at h0; simp at h0
        · rw [hEmit_unsplit t₀ hsp] at h0; simp at h0
    have hK'_nodup : (K'.tets.map tetFinset).Nodup := by
      let recoverParent : Finset (Fin (K.n + 1)) → Finset (Fin K.n) := fun S' =>
        if Fin.last K.n ∈ S' then
          Finset.univ.filter (fun i : Fin K.n => i.castSucc ∈ S') ∪ {a, b}
        else
          Finset.univ.filter (fun i : Fin K.n => i.castSucc ∈ S')
      have hRec : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
          (S' : Finset (Fin (K.n + 1))),
          S' ∈ (stellarBisectEmitTet a b t).map tetFinset →
          recoverParent S' = tetFinset t := by
        intro t S' hS'
        rcases List.mem_map.mp hS' with ⟨t', ht', rfl⟩
        by_cases hsplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
        · rw [hEmit_split t hsplit, List.mem_cons, List.mem_singleton] at ht'
          rcases ht' with rfl | rfl
          · have hm : Fin.last K.n ∈ tetFinset (mapTet4 (phiBisect b) t) :=
              (hmem_phi b t).1.mpr hsplit.2
            dsimp only [recoverParent]
            simp only [hm, ↓reduceIte]
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, (hmem_phi b t).2 i]
            constructor
            · rintro (⟨hi, _⟩ | rfl | rfl)
              · exact hi
              · exact hsplit.1
              · exact hsplit.2
            · intro hi
              by_cases hib : i = b
              · exact Or.inr (Or.inr hib)
              · exact Or.inl ⟨hi, hib⟩
          · have hm : Fin.last K.n ∈ tetFinset (mapTet4 (phiBisect a) t) :=
              (hmem_phi a t).1.mpr hsplit.1
            dsimp only [recoverParent]
            simp only [hm, ↓reduceIte]
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, (hmem_phi a t).2 i]
            constructor
            · rintro (⟨hi, _⟩ | rfl | rfl)
              · exact hi
              · exact hsplit.1
              · exact hsplit.2
            · intro hi
              by_cases hia : i = a
              · exact Or.inr (Or.inl hia)
              · exact Or.inl ⟨hi, hia⟩
        · rw [hEmit_unsplit t hsplit, List.mem_singleton] at ht'
          rcases ht' with rfl
          have hm : Fin.last K.n ∉ tetFinset (mapTet4 Fin.castSucc t) := (hmem_cast t).1
          dsimp only [recoverParent]
          simp only [hm, ↓reduceIte]
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hmem_cast t).2 i]
      have hEmit_nodup : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
          ((stellarBisectEmitTet a b t).map tetFinset).Nodup := by
        intro t
        by_cases hsplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
        · rw [hEmit_split t hsplit]
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
          intro heq
          have ha_in : a.castSucc ∈ tetFinset (mapTet4 (phiBisect b) t) :=
            (hmem_phi b t).2 a |>.mpr ⟨hsplit.1, hab⟩
          rw [heq] at ha_in
          exact ((hmem_phi a t).2 a |>.mp ha_in).2 rfl
        · rw [hEmit_unsplit t hsplit, List.map_singleton]
          exact List.nodup_singleton _
      have hFlatNodup : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
          (L.map tetFinset).Nodup →
          ((L.flatMap (stellarBisectEmitTet a b)).map tetFinset).Nodup := by
        intro L hLN
        induction L with
        | nil => simp
        | cons t rest ih =>
          rw [List.map_cons, List.nodup_cons] at hLN
          rw [List.flatMap_cons, List.map_append, List.nodup_append]
          refine ⟨hEmit_nodup t, ih hLN.2, ?_⟩
          intro S₁ hS1 S₂ hS2 hEqS
          subst hEqS
          rw [List.map_flatMap, List.mem_flatMap] at hS2
          rcases hS2 with ⟨t₂, ht₂, hS2'⟩
          have hEqT : tetFinset t = tetFinset t₂ := by
            rw [← hRec t S₁ hS1, hRec t₂ S₁ hS2']
          exact hLN.1 (hEqT ▸ List.mem_map_of_mem ht₂)
      exact hFlatNodup K.tets hTets_nodup
    have hK'_cov : ∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ tetFinset t' := by
      intro v
      refine Fin.lastCases ?_ ?_ v
      · obtain ⟨_, t₀, ht₀, hab_sub⟩ := hEdge
        have ha₀ : a ∈ tetFinset t₀ := hab_sub (Finset.mem_insert_self _ _)
        have hb₀ : b ∈ tetFinset t₀ := hab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hsp : a ∈ tetFinset t₀ ∧ b ∈ tetFinset t₀ := ⟨ha₀, hb₀⟩
        refine ⟨mapTet4 (phiBisect b) t₀, ?_, (hmem_phi b t₀).1.mpr hb₀⟩
        refine List.mem_flatMap.mpr ⟨t₀, ht₀, ?_⟩
        rw [hEmit_split t₀ hsp]
        exact List.mem_cons_self
      · intro i
        obtain ⟨t, ht, hi⟩ := hVert_cov i
        by_cases hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t
        · by_cases hib : i = b
          · subst i
            refine ⟨mapTet4 (phiBisect a) t, ?_, (hmem_phi a t).2 b |>.mpr ⟨hi, hab.symm⟩⟩
            refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            rw [hEmit_split t hsp]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · refine ⟨mapTet4 (phiBisect b) t, ?_, (hmem_phi b t).2 i |>.mpr ⟨hi, hib⟩⟩
            refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            rw [hEmit_split t hsp]
            exact List.mem_cons_self
        · refine ⟨mapTet4 Fin.castSucc t, ?_, (hmem_cast t).2 i |>.mpr hi⟩
          refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          rw [hEmit_unsplit t hsp]
          exact List.mem_cons_self
    have hScaleDet : ∀ (p : Fin 4 → R3) (k j : Fin 4), k ≠ j → ∀ (μ : ℝ),
        let q : Fin 4 → R3 := fun r => if r = k then (1 - μ) • p j + μ • p k else p r
        det3Vec (q 1 - q 0) (q 2 - q 0) (q 3 - q 0) =
          μ * det3Vec (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) := by
      intro p k j hkj μ
      dsimp only
      fin_cases k <;> fin_cases j
      all_goals
        simp only [Fin.ext_iff] at hkj
        try omega
      all_goals
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        unfold det3Vec
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    have hParentInj : ∀ t ∈ K.tets,
        Function.Injective (![t.1, t.2.1, t.2.2.1, t.2.2.2] : Fin 4 → Fin K.n) := by
      intro t ht r₁ r₂ heq
      have hD := hDet_pos t ht
      by_contra hne
      have hZero : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        fin_cases r₁ <;> fin_cases r₂
        all_goals
          simp at hne
        all_goals
          simp at heq
          rw [heq]
          unfold det3Vec
          simp only [PiLp.sub_apply]
          ring
      linarith
    have hK'_det : ∀ t' ∈ K'.tets,
        0 < det3Vec (K'.pos t'.2.1 - K'.pos t'.1)
          (K'.pos t'.2.2.1 - K'.pos t'.1) (K'.pos t'.2.2.2 - K'.pos t'.1) := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      have hD := hDet_pos t ht
      have hv_inj := hParentInj t ht
      let v : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      have hMemSlot : ∀ x ∈ tetFinset t, ∃ r : Fin 4, v r = x := by
        intro x hx
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      have hPos_cast : ∀ u : Fin K.n, K'.pos u.castSucc = K.pos u := by
        intro u
        dsimp only [K', stellarBisectMan, stellarBisectPos]
        exact Fin.lastCases_castSucc u
      have hPos_last : K'.pos (Fin.last K.n) = lam • K.pos a + (1 - lam) • K.pos b := by
        dsimp only [K', stellarBisectMan, stellarBisectPos]
        exact Fin.lastCases_last
      by_cases hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · rw [hEmit_split t hsp, List.mem_cons, List.mem_singleton] at ht'_em
        obtain ⟨ka, hka⟩ := hMemSlot a hsp.1
        obtain ⟨kb, hkb⟩ := hMemSlot b hsp.2
        have hkab : ka ≠ kb := fun heq => hab (hka ▸ hkb ▸ congrArg v heq)
        let p : Fin 4 → R3 := fun r => K.pos (v r)
        rcases ht'_em with rfl | rfl
        · let q : Fin 4 → R3 := fun r =>
            if r = kb then (1 - (1 - lam)) • p ka + (1 - lam) • p kb else p r
          have hq_eq : ∀ r : Fin 4, K'.pos (phiBisect b (v r)) = q r := by
            intro r
            dsimp only [phiBisect, q, p]
            by_cases hrb : r = kb
            · subst r
              simp only [hkb, ↓reduceIte, hPos_last, hka]
              have h1 : 1 - (1 - lam) = lam := by ring
              rw [h1]
            · have hvrb : v r ≠ b := fun he => hrb (hv_inj (he.trans hkb.symm))
              simp only [hvrb, hrb, ↓reduceIte, hPos_cast]
          have ht0 : K'.pos (mapTet4 (phiBisect b) t).1 = q 0 := hq_eq 0
          have ht1 : K'.pos (mapTet4 (phiBisect b) t).2.1 = q 1 := hq_eq 1
          have ht2 : K'.pos (mapTet4 (phiBisect b) t).2.2.1 = q 2 := hq_eq 2
          have ht3 : K'.pos (mapTet4 (phiBisect b) t).2.2.2 = q 3 := hq_eq 3
          rw [ht0, ht1, ht2, ht3, hScaleDet p kb ka hkab.symm (1 - lam)]
          exact mul_pos h1lam0 hD
        · let q : Fin 4 → R3 := fun r =>
            if r = ka then (1 - lam) • p kb + lam • p ka else p r
          have hq_eq : ∀ r : Fin 4, K'.pos (phiBisect a (v r)) = q r := by
            intro r
            dsimp only [phiBisect, q, p]
            by_cases hra : r = ka
            · subst r
              simp only [hka, ↓reduceIte, hPos_last, hkb]
              exact add_comm _ _
            · have hvra : v r ≠ a := fun he => hra (hv_inj (he.trans hka.symm))
              simp only [hvra, hra, ↓reduceIte, hPos_cast]
          have ht0 : K'.pos (mapTet4 (phiBisect a) t).1 = q 0 := hq_eq 0
          have ht1 : K'.pos (mapTet4 (phiBisect a) t).2.1 = q 1 := hq_eq 1
          have ht2 : K'.pos (mapTet4 (phiBisect a) t).2.2.1 = q 2 := hq_eq 2
          have ht3 : K'.pos (mapTet4 (phiBisect a) t).2.2.2 = q 3 := hq_eq 3
          rw [ht0, ht1, ht2, ht3, hScaleDet p ka kb hkab lam]
          exact mul_pos hlam0 hD
      · rw [hEmit_unsplit t hsp, List.mem_singleton] at ht'_em
        rcases ht'_em with rfl
        dsimp only [mapTet4]
        rw [hPos_cast, hPos_cast, hPos_cast, hPos_cast]
        exact hD
    let cCoeff : Fin K.n → ℝ := fun i => if i = a then lam else if i = b then 1 - lam else 0
    have hc_split : ∀ i : Fin K.n,
        cCoeff i = (if i = a then lam else 0) + (if i = b then 1 - lam else 0) := by
      intro i
      dsimp only [cCoeff]
      by_cases hia : i = a
      · subst i; simp [hab]
      · by_cases hib : i = b
        · subst i; simp [hab.symm]
        · simp [hia, hib]
    have hc_nonneg : ∀ i : Fin K.n, 0 ≤ cCoeff i := by
      intro i
      dsimp only [cCoeff]
      split_ifs <;> linarith
    have hc_sum : ∑ i : Fin K.n, cCoeff i = 1 := by
      simp_rw [hc_split]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hBas_cast : ∀ i : Fin K.n, ι (Pi.single i.castSucc 1) = Pi.single i 1 := by
      intro i
      ext j
      simp only [ι, stellarBisectIncl, LinearMap.coe_mk, AddHom.coe_mk]
      have hlast0 : (Pi.single i.castSucc (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n) = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm 1
      rw [hlast0, zero_mul, add_zero]
      by_cases hij : j = i
      · subst j; simp
      · rw [Pi.single_eq_of_ne (fun h => hij (Fin.castSucc_injective K.n h)) 1,
          Pi.single_eq_of_ne hij 1]
    have hBas_last : ι (Pi.single (Fin.last K.n) 1) =
        lam • Pi.single a 1 + (1 - lam) • Pi.single b 1 := by
      ext j
      simp only [ι, stellarBisectIncl, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j) 1, Pi.single_eq_same, zero_add, one_mul]
      change cCoeff j = _
      rw [hc_split j]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
    have hGeom_eq : ∀ w : Fin K'.n → ℝ, K.geomMap (ι w) = K'.geomMap w := by
      intro w
      change ∑ i : Fin K.n, (w i.castSucc + w (Fin.last K.n) * cCoeff i) • K.pos i =
        ∑ u : Fin (K.n + 1), w u • stellarBisectPos K a b lam u
      rw [Fin.sum_univ_castSucc]
      simp only [stellarBisectPos, Fin.lastCases_castSucc, Fin.lastCases_last,
        add_smul, Finset.sum_add_distrib]
      congr 1
      simp_rw [hc_split, mul_add, add_smul]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ x : Fin K.n, (w (Fin.last K.n) * if x = a then lam else 0) • K.pos x) =
          (w (Fin.last K.n) * lam) • K.pos a := by
        have hterm : ∀ x : Fin K.n, (w (Fin.last K.n) * if x = a then lam else 0) • K.pos x =
            if x = a then (w (Fin.last K.n) * lam) • K.pos a else 0 := by
          intro x
          by_cases hx : x = a
          · subst x; simp
          · simp [hx]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : (∑ x : Fin K.n, (w (Fin.last K.n) * if x = b then 1 - lam else 0) • K.pos x) =
          (w (Fin.last K.n) * (1 - lam)) • K.pos b := by
        have hterm : ∀ x : Fin K.n, (w (Fin.last K.n) * if x = b then 1 - lam else 0) • K.pos x =
            if x = b then (w (Fin.last K.n) * (1 - lam)) • K.pos b else 0 := by
          intro x
          by_cases hx : x = b
          · subst x; simp
          · simp [hx]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2, smul_add, mul_smul, mul_smul]
    have hSimp_emit : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
        t' ∈ stellarBisectEmitTet a b t →
        ∀ w ∈ simplexCarrier K'.n (tetFinset t'), ι w ∈ simplexCarrier K.n (tetFinset t) := by
      intro t t' ht' w hw
      obtain ⟨h1, _, h3⟩ := hEmit_props t t' ht'
      refine ⟨?_, ?_, ?_⟩
      · intro i
        exact add_nonneg (hw.1 i.castSucc) (mul_nonneg (hw.1 (Fin.last K.n)) (hc_nonneg i))
      · change ∑ i : Fin K.n, (w i.castSucc + w (Fin.last K.n) * cCoeff i) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum, mul_one,
          ← Fin.sum_univ_castSucc]
        exact hw.2.1
      · intro i hi_not
        have hi'_not : i.castSucc ∉ tetFinset t' := fun h => hi_not (h1 i h)
        change w i.castSucc + w (Fin.last K.n) * cCoeff i = 0
        rw [hw.2.2 i.castSucc hi'_not, zero_add]
        by_cases hm : Fin.last K.n ∈ tetFinset t'
        · obtain ⟨ha_t, hb_t⟩ := h3 hm
          have hia : i ≠ a := fun heq => hi_not (heq ▸ ha_t)
          have hib : i ≠ b := fun heq => hi_not (heq ▸ hb_t)
          dsimp only [cCoeff]
          simp [hia, hib]
        · rw [hw.2.2 (Fin.last K.n) hm, zero_mul]
    have hSimp_inc : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
        ι '' (simplexCarrier K'.n (tetFinset t')) ⊆ simplexCarrier K.n (tetFinset t) := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      refine ⟨t, ht, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hSimp_emit t t' ht'_em w hw
    have hMaps_ι : Set.MapsTo ι K'.carrier K.carrier := by
      rintro w ⟨t', ht', hw⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      exact ⟨t, ht, hSimp_emit t t' ht'_em w hw⟩
    have hMaps_geom' : Set.MapsTo K'.geomMap K'.carrier M := by
      intro w hw
      rw [← hGeom_eq w]
      exact hMaps_geom (hMaps_ι hw)
    have hRight_inv : ∀ z ∈ K.carrier, ι (Ψ z) = z := by
      intro z _
      ext i
      let theta : ℝ := max 0 (min (z a / lam) (z b / (1 - lam)))
      change (Fin.lastCases theta (fun j => z j - cCoeff j * theta) i.castSucc) +
        (Fin.lastCases theta (fun j => z j - cCoeff j * theta) (Fin.last K.n)) * cCoeff i = z i
      rw [Fin.lastCases_castSucc, Fin.lastCases_last]
      ring
    have hMaps_Ψ : Set.MapsTo Ψ K.carrier K'.carrier := by
      rintro z ⟨t, ht, hz⟩
      let theta : ℝ := max 0 (min (z a / lam) (z b / (1 - lam)))
      have hza0 : 0 ≤ z a / lam := div_nonneg (hz.1 a) (le_of_lt hlam0)
      have hzb0 : 0 ≤ z b / (1 - lam) := div_nonneg (hz.1 b) (le_of_lt h1lam0)
      have hmin0 : 0 ≤ min (z a / lam) (z b / (1 - lam)) := le_min hza0 hzb0
      have htheta_eq : theta = min (z a / lam) (z b / (1 - lam)) := max_eq_right hmin0
      have hΨ_last : Ψ z (Fin.last K.n) = theta := by
        dsimp only [Ψ, stellarBisectInv]
        exact Fin.lastCases_last
      have hΨ_cast : ∀ i : Fin K.n, Ψ z i.castSucc = z i - cCoeff i * theta := by
        intro i
        dsimp only [Ψ, stellarBisectInv]
        exact Fin.lastCases_castSucc i
      have hΨ_nonneg : ∀ u : Fin (K.n + 1), 0 ≤ Ψ z u := by
        intro u
        refine Fin.lastCases ?_ ?_ u
        · rw [hΨ_last]; exact le_max_left _ _
        · intro i
          rw [hΨ_cast i]
          dsimp only [cCoeff]
          by_cases hia : i = a
          · subst i
            simp only [↓reduceIte]
            have hth_le : theta ≤ z a / lam := by rw [htheta_eq]; exact min_le_left _ _
            have hmul_le : lam * theta ≤ z a := by
              have := (le_div_iff₀' hlam0).mp hth_le; linarith
            linarith
          · by_cases hib : i = b
            · subst i
              simp only [hia, ↓reduceIte]
              have hth_le : theta ≤ z b / (1 - lam) := by rw [htheta_eq]; exact min_le_right _ _
              have hmul_le : (1 - lam) * theta ≤ z b := by
                have := (le_div_iff₀' h1lam0).mp hth_le; linarith
              linarith
            · simp only [hia, hib, ↓reduceIte, zero_mul, sub_zero]
              exact hz.1 i
      have hΨ_sum : ∑ u : Fin (K.n + 1), Ψ z u = 1 := by
        rw [Fin.sum_univ_castSucc, hΨ_last]
        simp_rw [hΨ_cast, Finset.sum_sub_distrib, ← Finset.sum_mul, hc_sum, hz.2.1]
        ring
      by_cases hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · rcases le_total (z a / lam) (z b / (1 - lam)) with hle | hge
        · refine ⟨mapTet4 (phiBisect a) t, ?_, hΨ_nonneg, hΨ_sum, ?_⟩
          · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            rw [hEmit_split t hsp]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · intro u
            refine Fin.lastCases ?_ ?_ u
            · intro hm_not
              exact absurd ((hmem_phi a t).1.mpr hsp.1) hm_not
            · intro i hi_not
              rw [hΨ_cast i]
              by_cases hia : i = a
              · subst i
                have hth_val : theta = z a / lam := by rw [htheta_eq, min_eq_left hle]
                dsimp only [cCoeff]
                simp only [↓reduceIte, hth_val]
                rw [mul_div_cancel₀ _ (ne_of_gt hlam0), sub_self]
              · have hi_not_t : i ∉ tetFinset t := fun hi_t =>
                  hi_not ((hmem_phi a t).2 i |>.mpr ⟨hi_t, hia⟩)
                have hib : i ≠ b := fun heq => hi_not_t (heq ▸ hsp.2)
                dsimp only [cCoeff]
                simp only [hia, hib, ↓reduceIte, zero_mul, sub_zero]
                exact hz.2.2 i hi_not_t
        · refine ⟨mapTet4 (phiBisect b) t, ?_, hΨ_nonneg, hΨ_sum, ?_⟩
          · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
            rw [hEmit_split t hsp]
            exact List.mem_cons_self
          · intro u
            refine Fin.lastCases ?_ ?_ u
            · intro hm_not
              exact absurd ((hmem_phi b t).1.mpr hsp.2) hm_not
            · intro i hi_not
              rw [hΨ_cast i]
              by_cases hib : i = b
              · subst i
                have hth_val : theta = z b / (1 - lam) := by rw [htheta_eq, min_eq_right hge]
                dsimp only [cCoeff]
                simp only [hab.symm, ↓reduceIte, hth_val]
                rw [mul_div_cancel₀ _ (ne_of_gt h1lam0), sub_self]
              · have hi_not_t : i ∉ tetFinset t := fun hi_t =>
                  hi_not ((hmem_phi b t).2 i |>.mpr ⟨hi_t, hib⟩)
                have hia : i ≠ a := fun heq => hi_not_t (heq ▸ hsp.1)
                dsimp only [cCoeff]
                simp only [hia, hib, ↓reduceIte, zero_mul, sub_zero]
                exact hz.2.2 i hi_not_t
      · have htheta0 : theta = 0 := by
          rw [htheta_eq]
          by_cases ha_t : a ∈ tetFinset t
          · have hb_not : b ∉ tetFinset t := fun hb_t => hsp ⟨ha_t, hb_t⟩
            rw [hz.2.2 b hb_not, zero_div, min_eq_right hza0]
          · rw [hz.2.2 a ha_t, zero_div, min_eq_left hzb0]
        refine ⟨mapTet4 Fin.castSucc t, ?_, hΨ_nonneg, hΨ_sum, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          rw [hEmit_unsplit t hsp]
          exact List.mem_cons_self
        · intro u
          refine Fin.lastCases ?_ ?_ u
          · intro _; rw [hΨ_last, htheta0]
          · intro i hi_not
            rw [hΨ_cast i, htheta0, mul_zero, sub_zero]
            exact hz.2.2 i (fun hi_t => hi_not ((hmem_cast t).2 i |>.mpr hi_t))
    have hLeft_inv : ∀ w ∈ K'.carrier, Ψ (ι w) = w := by
      rintro w ⟨t', ht', hw⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_em⟩
      obtain ⟨_, hno_ab, _⟩ := hEmit_props t t' ht'_em
      have hwa_or_wb : w a.castSucc = 0 ∨ w b.castSucc = 0 := by
        by_cases ha' : a.castSucc ∈ tetFinset t'
        · exact Or.inr (hw.2.2 b.castSucc fun hb' => hno_ab ⟨ha', hb'⟩)
        · exact Or.inl (hw.2.2 a.castSucc ha')
      have hdiv_a : ι w a / lam = w a.castSucc / lam + w (Fin.last K.n) := by
        change (w a.castSucc + w (Fin.last K.n) * cCoeff a) / lam = _
        dsimp only [cCoeff]
        simp only [↓reduceIte]
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlam0)]
      have hdiv_b : ι w b / (1 - lam) = w b.castSucc / (1 - lam) + w (Fin.last K.n) := by
        change (w b.castSucc + w (Fin.last K.n) * cCoeff b) / (1 - lam) = _
        dsimp only [cCoeff]
        simp only [hab.symm, ↓reduceIte]
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt h1lam0)]
      have hmin_eq : min (ι w a / lam) (ι w b / (1 - lam)) = w (Fin.last K.n) := by
        rw [hdiv_a, hdiv_b]
        have h1 : 0 ≤ w a.castSucc / lam := div_nonneg (hw.1 a.castSucc) (le_of_lt hlam0)
        have h2 : 0 ≤ w b.castSucc / (1 - lam) := div_nonneg (hw.1 b.castSucc) (le_of_lt h1lam0)
        rcases hwa_or_wb with hwa | hwb
        · rw [hwa, zero_div, zero_add]
          exact min_eq_left (by linarith)
        · rw [hwb, zero_div, zero_add]
          exact min_eq_right (by linarith)
      have htheta_w : max 0 (min (ι w a / lam) (ι w b / (1 - lam))) = w (Fin.last K.n) := by
        rw [hmin_eq]
        exact max_eq_right (hw.1 (Fin.last K.n))
      ext u
      refine Fin.lastCases ?_ ?_ u
      · dsimp only [Ψ, stellarBisectInv]
        rw [Fin.lastCases_last]
        exact htheta_w
      · intro i
        dsimp only [Ψ, stellarBisectInv]
        rw [Fin.lastCases_castSucc]
        change (w i.castSucc + w (Fin.last K.n) * cCoeff i) -
          cCoeff i * max 0 (min (ι w a / lam) (ι w b / (1 - lam))) = w i.castSucc
        rw [htheta_w]
        ring
    have hK'_star : ∀ v : Fin K'.n, Set.InjOn K'.geomMap (K'.closedStar v) := by
      intro v
      have hStar_sub : ∃ v₀ : Fin K.n, ∀ w ∈ K'.closedStar v, ι w ∈ K.closedStar v₀ := by
        refine Fin.lastCases ?_ ?_ v
        · refine ⟨a, ?_⟩
          rintro w ⟨t', ht', hm_t', hw⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          obtain ⟨_, _, h3⟩ := hEmit_props t t' ht'_em
          exact ⟨t, ht, (h3 hm_t').1, hSimp_emit t t' ht'_em w hw⟩
        · intro i
          refine ⟨i, ?_⟩
          rintro w ⟨t', ht', hi_t', hw⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          obtain ⟨h1, _, _⟩ := hEmit_props t t' ht'_em
          exact ⟨t, ht, h1 i hi_t', hSimp_emit t t' ht'_em w hw⟩
      obtain ⟨v₀, hv₀⟩ := hStar_sub
      intro w₁ hw₁ w₂ hw₂ hEqG
      have hw₁_c : w₁ ∈ K'.carrier := by rcases hw₁ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
      have hw₂_c : w₂ ∈ K'.carrier := by rcases hw₂ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
      have hEq_ι : ι w₁ = ι w₂ := by
        refine hInj_star v₀ (hv₀ w₁ hw₁) (hv₀ w₂ hw₂) ?_
        rw [hGeom_eq w₁, hGeom_eq w₂, hEqG]
      rw [← hLeft_inv w₁ hw₁_c, ← hLeft_inv w₂ hw₂_c, hEq_ι]
    have hK'_preconn : IsPreconnected K'.carrier := by
      have hca : Continuous (fun z : Fin K.n → ℝ => z a) := continuous_apply a
      have hcb : Continuous (fun z : Fin K.n → ℝ => z b) := continuous_apply b
      have hCont_a : Continuous (fun z : Fin K.n → ℝ => z a / lam) := hca.div_const lam
      have hCont_b : Continuous (fun z : Fin K.n → ℝ => z b / (1 - lam)) := hcb.div_const (1 - lam)
      have hCont_theta : Continuous (fun z : Fin K.n → ℝ =>
          max (0 : ℝ) (min (z a / lam) (z b / (1 - lam)))) :=
        continuous_const.max (hCont_a.min hCont_b)
      have hCont_Ψ : Continuous Ψ := by
        refine continuous_pi fun u => ?_
        refine Fin.lastCases ?_ ?_ u
        · simpa only [Ψ, stellarBisectInv, Fin.lastCases_last] using hCont_theta
        · intro i
          have hfn : (fun z : Fin K.n → ℝ => Ψ z i.castSucc) =
              (fun z : Fin K.n → ℝ =>
                z i - (if i = a then lam else if i = b then 1 - lam else 0) *
                  max 0 (min (z a / lam) (z b / (1 - lam)))) := by
            funext z
            dsimp only [Ψ, stellarBisectInv]
            exact Fin.lastCases_castSucc i
          rw [hfn]
          exact (continuous_apply i).sub (continuous_const.mul hCont_theta)
      have hImg_eq : K'.carrier = Ψ '' K.carrier := by
        ext w
        constructor
        · intro hw
          exact ⟨ι w, hMaps_ι hw, hLeft_inv w hw⟩
        · rintro ⟨z, hz, rfl⟩
          exact hMaps_Ψ hz
      rw [hImg_eq]
      exact hPreconn.image Ψ hCont_Ψ.continuousOn
    have hNo_ab : ¬ K'.isSimplexOf {a.castSucc, b.castSucc} := by
      rintro ⟨_, t', ht', hsub⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_em⟩
      exact (hEmit_props t t' ht'_em).2.1
        ⟨hsub (Finset.mem_insert_self _ _),
         hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hLift_uv : ∀ u v : Fin K.n,
        K'.isSimplexOf {u.castSucc, v.castSucc} → K.isSimplexOf {u, v} := by
      intro u v ⟨_, t', ht', hsub⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      obtain ⟨h1, _, _⟩ := hEmit_props t t' ht'_em
      refine ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1 x (hsub (Finset.mem_insert_self _ _))
      · exact h1 x (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨hK'_ne, hK'_nodup, hK'_cov, hK'_det, hK'_star, hK'_preconn, hMaps_geom',
      hMaps_ι, hMaps_Ψ, hLeft_inv, hRight_inv, hGeom_eq, hSimp_inc,
      hBas_cast, hBas_last, hNo_ab, hLift_uv⟩
  have h_part2 : ∀ (M : Set R3) (K : CombMan3)
      (hValid : IsValidCombMan3 M K)
      (a b : Fin K.n) (lam : ℝ)
      (hab : a ≠ b) (hEdge : K.isSimplexOf {a, b})
      (hlam0 : 0 < lam) (hlam1 : lam < 1),
      let K' := stellarBisectMan K a b lam
      let ι := stellarBisectIncl K a b lam
      (∀ f : Finset (Fin K'.n), f.card = 3 → K'.isSimplexOf f →
        (K'.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K'.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
      (∀ e : Finset (Fin K'.n), e.card = 2 → K'.isSimplexOf e →
        let lkEdges := (K'.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      (∀ w ∈ K'.carrier, ι w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier) ∧
      (∀ t ∈ K.tets, (tetFinset t).card = 4) ∧
      (∀ f' : Finset (Fin K'.n),
        K'.isBdryFace f' ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ ¬ (a ∈ f₀ ∧ b ∈ f₀) ∧
            f' = f₀.image Fin.castSucc) ∨
          (∃ F₀ : Finset (Fin K.n), K.isBdryFace F₀ ∧ a ∈ F₀ ∧ b ∈ F₀ ∧
            f' = F₀.image (phiBisect b)) ∨
          (∃ F₀ : Finset (Fin K.n), K.isBdryFace F₀ ∧ a ∈ F₀ ∧ b ∈ F₀ ∧
            f' = F₀.image (phiBisect a))) := by
    clear h_part1
    intro M K hValid a b lam hab hEdge hlam0 hlam1 K' ι
    rcases hValid with ⟨_, hTets_nodup, _, hDet_pos, _, hFace_deg, hEdge_lk, _, _, _, _⟩
    have h1lam0 : 0 < 1 - lam := by linarith
    let m : Fin (K.n + 1) := Fin.last K.n
    have htet_map : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
        (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
        tetFinset (mapTet4 φ t) = (tetFinset t).image φ := by
      intro n₁ n₂ φ t
      simp only [tetFinset, mapTet4, Finset.image_insert, Finset.image_singleton]
    have hphi_inj : ∀ (oldV : Fin K.n), Function.Injective (phiBisect oldV) := by
      intro oldV u v huv
      dsimp only [phiBisect] at huv
      by_cases hu : u = oldV <;> by_cases hv : v = oldV
      · rw [hu, hv]
      · simp only [hu, hv, ↓reduceIte] at huv
        exact absurd huv.symm (Fin.castSucc_ne_last v)
      · simp only [hu, hv, ↓reduceIte] at huv
        exact absurd huv (Fin.castSucc_ne_last u)
      · simp only [hu, hv, ↓reduceIte] at huv
        exact Fin.castSucc_injective K.n huv
    have hmem_cast : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        m ∉ tetFinset (mapTet4 Fin.castSucc t) ∧
        ∀ i : Fin K.n, i.castSucc ∈ tetFinset (mapTet4 Fin.castSucc t) ↔ i ∈ tetFinset t := by
      intro t
      rw [htet_map]
      refine ⟨?_, ?_⟩
      · intro h
        rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
        exact Fin.castSucc_ne_last u hu
      · intro i
        exact ⟨fun h => by
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          rwa [← Fin.castSucc_injective K.n heq],
          fun h => Finset.mem_image_of_mem _ h⟩
    have hmem_phi : ∀ (oldV : Fin K.n) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        (m ∈ tetFinset (mapTet4 (phiBisect oldV) t) ↔ oldV ∈ tetFinset t) ∧
        ∀ i : Fin K.n,
          i.castSucc ∈ tetFinset (mapTet4 (phiBisect oldV) t) ↔ (i ∈ tetFinset t ∧ i ≠ oldV) := by
      intro oldV t
      rw [htet_map]
      refine ⟨?_, ?_⟩
      · constructor
        · intro h
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          dsimp only [phiBisect] at heq
          by_cases huo : u = oldV
          · rwa [← huo]
          · simp only [huo, ↓reduceIte] at heq
            exact absurd heq (Fin.castSucc_ne_last u)
        · intro h
          refine Finset.mem_image.mpr ⟨oldV, h, ?_⟩
          simp [phiBisect, m]
      · intro i
        constructor
        · intro h
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          dsimp only [phiBisect] at heq
          by_cases huo : u = oldV
          · simp only [huo, ↓reduceIte] at heq
            exact absurd heq.symm (Fin.castSucc_ne_last i)
          · simp only [huo, ↓reduceIte] at heq
            have hiu : u = i := Fin.castSucc_injective K.n heq
            subst u
            exact ⟨hu, huo⟩
        · rintro ⟨hi, hne⟩
          refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
          simp [phiBisect, hne]
    have hEmit_split : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        a ∈ tetFinset t ∧ b ∈ tetFinset t →
        stellarBisectEmitTet a b t = [mapTet4 (phiBisect b) t, mapTet4 (phiBisect a) t] := by
      intro t h
      unfold stellarBisectEmitTet
      rw [ite_eq_left_iff.mpr fun hn => absurd (decide_eq_true h) hn]
    have hEmit_unsplit : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) →
        stellarBisectEmitTet a b t = [mapTet4 Fin.castSucc t] := by
      intro t h
      unfold stellarBisectEmitTet
      rw [ite_eq_right_iff.mpr fun hp => absurd (of_decide_eq_true hp) h]
    have hEmit_props : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
        t' ∈ stellarBisectEmitTet a b t →
        (∀ i : Fin K.n, i.castSucc ∈ tetFinset t' → i ∈ tetFinset t) ∧
        ¬ (a.castSucc ∈ tetFinset t' ∧ b.castSucc ∈ tetFinset t') ∧
        (m ∈ tetFinset t' → a ∈ tetFinset t ∧ b ∈ tetFinset t) := by
      intro t t' ht'
      by_cases hsplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · rw [hEmit_split t hsplit, List.mem_cons, List.mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · refine ⟨fun i hi => ((hmem_phi b t).2 i |>.mp hi).1, ?_, fun _ => hsplit⟩
          rintro ⟨_, hb'⟩
          exact ((hmem_phi b t).2 b |>.mp hb').2 rfl
        · refine ⟨fun i hi => ((hmem_phi a t).2 i |>.mp hi).1, ?_, fun _ => hsplit⟩
          rintro ⟨ha', _⟩
          exact ((hmem_phi a t).2 a |>.mp ha').2 rfl
      · rw [hEmit_unsplit t hsplit, List.mem_singleton] at ht'
        rcases ht' with rfl
        refine ⟨fun i hi => (hmem_cast t).2 i |>.mp hi, ?_, ?_⟩
        · rintro ⟨ha', hb'⟩
          exact hsplit ⟨(hmem_cast t).2 a |>.mp ha', (hmem_cast t).2 b |>.mp hb'⟩
        · intro hm
          exact absurd hm (hmem_cast t).1
    have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := by
      intro t ht
      let v : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      have hv_inj : Function.Injective v := by
        intro r₁ r₂ heq
        have hD := hDet_pos t ht
        by_contra hne
        have hZero : det3Vec (K.pos t.2.1 - K.pos t.1)
            (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
          fin_cases r₁ <;> fin_cases r₂
          all_goals simp at hne
          all_goals
            simp [v] at heq
            rw [heq]
            unfold det3Vec
            simp only [PiLp.sub_apply]
            ring
        linarith
      have hImg : (Finset.univ : Finset (Fin 4)).image v = tetFinset t := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, tetFinset,
          Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue,
          IsEmpty.exists_iff, or_false]
        tauto
      rw [← hImg, Finset.card_image_of_injective _ hv_inj]
      rfl
    have hFlatFilterLen : ∀ {α β : Type} (L : List α) (g : α → List β) (q : β → Bool)
        (p : α → Bool) (k : ℕ),
        (∀ x ∈ L, ((g x).filter q).length = if p x then k else 0) →
        ((L.flatMap g).filter q).length = k * (L.filter p).length := by
      intro α β L g q p k hstep
      induction L with
      | nil => simp
      | cons x rest ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          hstep x List.mem_cons_self, ih (fun y hy => hstep y (List.mem_cons_of_mem _ hy)),
          List.filter_cons]
        by_cases hpx : p x = true
        · simp only [hpx, ↓reduceIte, List.length_cons]; ring
        · simp only [hpx, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hNodupSingle4 : ∀ (T₀ : Finset (Fin K.n)), T₀.card = 4 → K.isSimplexOf T₀ →
        (K.tets.filter (fun t => decide (T₀ ⊆ tetFinset t))).length = 1 := by
      intro T₀ hcard4 ⟨_, t₀, ht₀, hsub₀⟩
      have hEq₀ : tetFinset t₀ = T₀ :=
        (Finset.eq_of_subset_of_card_le hsub₀ (by rw [hTetCard4 t₀ ht₀, hcard4])).symm
      have hAux : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
          (L.map tetFinset).Nodup →
          (∀ t ∈ L, T₀ ⊆ tetFinset t → tetFinset t = T₀) →
          t₀ ∈ L →
          (L.filter (fun t => decide (T₀ ⊆ tetFinset t))).length = 1 := by
        intro L hN hAll hMem
        induction L with
        | nil => simp at hMem
        | cons x rest ih =>
          rw [List.map_cons, List.nodup_cons] at hN
          rw [List.mem_cons] at hMem
          rcases hMem with rfl | hMem_rest
          · have hEmpty : rest.filter (fun t => decide (T₀ ⊆ tetFinset t)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy
              simp only [decide_eq_true_eq]
              intro hsub_y
              have hy_eq : tetFinset y = tetFinset t₀ := by
                rw [hAll y (List.mem_cons_of_mem _ hy) hsub_y, hEq₀]
              exact hN.1 (hy_eq ▸ List.mem_map_of_mem hy)
            rw [List.filter_cons, if_pos (decide_eq_true hsub₀), hEmpty]
            rfl
          · have hx_not : ¬ (T₀ ⊆ tetFinset x) := by
              intro hsub_x
              have hx_eq : tetFinset t₀ = tetFinset x := by
                rw [hEq₀, hAll x List.mem_cons_self hsub_x]
              exact hN.1 (hx_eq ▸ List.mem_map_of_mem hMem_rest)
            rw [List.filter_cons, if_neg (by simpa only [decide_eq_true_eq] using hx_not)]
            exact ih hN.2 (fun y hy => hAll y (List.mem_cons_of_mem _ hy)) hMem_rest
      exact hAux K.tets hTets_nodup
        (fun t ht hsub => (Finset.eq_of_subset_of_card_le hsub (by rw [hTetCard4 t ht, hcard4])).symm)
        ht₀
    have hFace_F0 : ∀ (f' : Finset (Fin (K.n + 1))),
        a.castSucc ∈ f' ∧ b.castSucc ∈ f' →
        (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 0 := by
      intro f' hab'
      have hnil : K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t')) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t' ht'
        simp only [decide_eq_true_eq]
        intro hsub
        rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_em⟩
        exact (hEmit_props t t' ht'_em).2.1 ⟨hsub hab'.1, hsub hab'.2⟩
      rw [hnil]; rfl
    have hFace_F1 : ∀ (f₀ : Finset (Fin K.n)), f₀.card = 3 → ¬ (a ∈ f₀ ∧ b ∈ f₀) →
        (K'.tets.filter (fun t' => decide (f₀.image Fin.castSucc ⊆ tetFinset t'))).length =
          (K.tets.filter (fun t => decide (f₀ ⊆ tetFinset t))).length := by
      intro f₀ hcard3 hnot_ab
      let f' := f₀.image Fin.castSucc
      have h1 := hFlatFilterLen K.tets (stellarBisectEmitTet a b)
        (fun t' => decide (f' ⊆ tetFinset t'))
        (fun t => decide (f₀ ⊆ tetFinset t)) 1 ?_
      · simpa only [one_mul] using h1
      · intro t ht
        by_cases hsub : f₀ ⊆ tetFinset t
        · rw [if_pos (decide_eq_true hsub)]
          by_cases hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t
          · rw [hEmit_split t hsp]
            have ha_or_hb : a ∈ f₀ ∨ b ∈ f₀ := by
              by_contra hneither
              push_neg at hneither
              have h5 : (insert a (insert b f₀)).card = 5 := by
                have hb_not : b ∉ f₀ := hneither.2
                have ha_not : a ∉ insert b f₀ := by
                  simp only [Finset.mem_insert, not_or]; exact ⟨hab, hneither.1⟩
                rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not, hcard3]
              have hsub5 : insert a (insert b f₀) ⊆ tetFinset t := by
                intro x hx
                simp only [Finset.mem_insert] at hx
                rcases hx with rfl | rfl | hx₀
                · exact hsp.1
                · exact hsp.2
                · exact hsub hx₀
              have hle := Finset.card_le_card hsub5
              rw [h5, hTetCard4 t ht] at hle
              omega
            rcases ha_or_hb with ha₀ | hb₀
            · have hb₀ : b ∉ f₀ := fun hb => hnot_ab ⟨ha₀, hb⟩
              have h_ta : f' ⊆ tetFinset (mapTet4 (phiBisect b) t) := by
                intro u hu
                rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
                exact (hmem_phi b t).2 i |>.mpr ⟨hsub hi, fun heq => hb₀ (heq ▸ hi)⟩
              have h_tb : ¬ (f' ⊆ tetFinset (mapTet4 (phiBisect a) t)) := by
                intro h_tb
                have ha' : a.castSucc ∈ tetFinset (mapTet4 (phiBisect a) t) :=
                  h_tb (Finset.mem_image_of_mem _ ha₀)
                exact ((hmem_phi a t).2 a |>.mp ha').2 rfl
              simp only [List.filter_cons, List.filter_nil, decide_eq_true h_ta,
                show decide (f' ⊆ tetFinset (mapTet4 (phiBisect a) t)) = false from
                  decide_eq_false h_tb]
              rfl
            · have ha₀ : a ∉ f₀ := fun ha => hnot_ab ⟨ha, hb₀⟩
              have h_ta : ¬ (f' ⊆ tetFinset (mapTet4 (phiBisect b) t)) := by
                intro h_ta
                have hb' : b.castSucc ∈ tetFinset (mapTet4 (phiBisect b) t) :=
                  h_ta (Finset.mem_image_of_mem _ hb₀)
                exact ((hmem_phi b t).2 b |>.mp hb').2 rfl
              have h_tb : f' ⊆ tetFinset (mapTet4 (phiBisect a) t) := by
                intro u hu
                rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
                exact (hmem_phi a t).2 i |>.mpr ⟨hsub hi, fun heq => ha₀ (heq ▸ hi)⟩
              simp only [List.filter_cons, List.filter_nil,
                show decide (f' ⊆ tetFinset (mapTet4 (phiBisect b) t)) = false from
                  decide_eq_false h_ta,
                decide_eq_true h_tb]
              rfl
          · rw [hEmit_unsplit t hsp]
            have h_tc : f' ⊆ tetFinset (mapTet4 Fin.castSucc t) := by
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
              exact (hmem_cast t).2 i |>.mpr (hsub hi)
            simp only [List.filter_cons, List.filter_nil, decide_eq_true h_tc]
            rfl
        · rw [if_neg (by simpa only [decide_eq_true_eq] using hsub)]
          have hnil : (stellarBisectEmitTet a b t).filter
              (fun t' => decide (f' ⊆ tetFinset t')) = [] := by
            rw [List.filter_eq_nil_iff]
            intro t' ht'
            simp only [decide_eq_true_eq]
            intro hsub'
            apply hsub
            intro i hi
            exact (hEmit_props t t' ht').1 i (hsub' (Finset.mem_image_of_mem _ hi))
          rw [hnil]; rfl
    have hFace_F2 : ∀ (S₀ : Finset (Fin K.n)), S₀.card = 2 → a ∉ S₀ → b ∉ S₀ →
        let f' := insert m (S₀.image Fin.castSucc)
        let T₀ := insert a (insert b S₀)
        (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
          2 * (K.tets.filter (fun t => decide (T₀ ⊆ tetFinset t))).length := by
      intro S₀ _ ha_not hb_not f' T₀
      refine hFlatFilterLen K.tets (stellarBisectEmitTet a b)
        (fun t' => decide (f' ⊆ tetFinset t'))
        (fun t => decide (T₀ ⊆ tetFinset t)) 2 ?_
      intro t _
      by_cases hsub : T₀ ⊆ tetFinset t
      · rw [if_pos (decide_eq_true hsub)]
        have ha_t : a ∈ tetFinset t := hsub (Finset.mem_insert_self _ _)
        have hb_t : b ∈ tetFinset t := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
        rw [hEmit_split t hsp]
        have h_ta : f' ⊆ tetFinset (mapTet4 (phiBisect b) t) := by
          intro u hu
          simp only [f', Finset.mem_insert, Finset.mem_image] at hu
          rcases hu with rfl | ⟨i, hi, rfl⟩
          · exact (hmem_phi b t).1.mpr hb_t
          · exact (hmem_phi b t).2 i |>.mpr
              ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)),
               fun heq => hb_not (heq ▸ hi)⟩
        have h_tb : f' ⊆ tetFinset (mapTet4 (phiBisect a) t) := by
          intro u hu
          simp only [f', Finset.mem_insert, Finset.mem_image] at hu
          rcases hu with rfl | ⟨i, hi, rfl⟩
          · exact (hmem_phi a t).1.mpr ha_t
          · exact (hmem_phi a t).2 i |>.mpr
              ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)),
               fun heq => ha_not (heq ▸ hi)⟩
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h_ta, decide_eq_true h_tb]
        rfl
      · rw [if_neg (by simpa only [decide_eq_true_eq] using hsub)]
        have hnil : (stellarBisectEmitTet a b t).filter
            (fun t' => decide (f' ⊆ tetFinset t')) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t' ht'
          simp only [decide_eq_true_eq]
          intro hsub'
          apply hsub
          obtain ⟨h1, _, h3⟩ := hEmit_props t t' ht'
          obtain ⟨ha_t, hb_t⟩ := h3 (hsub' (Finset.mem_insert_self _ _))
          intro x hx
          simp only [T₀, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx₀
          · exact ha_t
          · exact hb_t
          · exact h1 x (hsub' (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx₀)))
        rw [hnil]; rfl
    have hFace_F3_phi : ∀ (p q : Fin K.n),
        ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) →
        ∀ (F₀ : Finset (Fin K.n)), F₀.card = 3 → a ∈ F₀ → b ∈ F₀ →
          (K'.tets.filter (fun t' => decide (F₀.image (phiBisect q) ⊆ tetFinset t'))).length =
            (K.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))).length := by
      intro p q hpq F₀ _ haF hbF
      let f' := F₀.image (phiBisect q)
      have h1 := hFlatFilterLen K.tets (stellarBisectEmitTet a b)
        (fun t' => decide (f' ⊆ tetFinset t'))
        (fun t => decide (F₀ ⊆ tetFinset t)) 1 ?_
      · simpa only [one_mul] using h1
      · intro t _
        by_cases hsub : F₀ ⊆ tetFinset t
        · rw [if_pos (decide_eq_true hsub)]
          have hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨hsub haF, hsub hbF⟩
          rw [hEmit_split t hsp]
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h_ta : f' ⊆ tetFinset (mapTet4 (phiBisect q) t) := by
              rw [htet_map]; exact Finset.image_subset_image hsub
            have h_tb : ¬ (f' ⊆ tetFinset (mapTet4 (phiBisect p) t)) := by
              intro h_tb
              have hp' : p.castSucc ∈ f' := by
                refine Finset.mem_image.mpr ⟨p, haF, ?_⟩
                simp [phiBisect, hab]
              exact ((hmem_phi p t).2 p |>.mp (h_tb hp')).2 rfl
            simp only [List.filter_cons, List.filter_nil, decide_eq_true h_ta,
              show decide (f' ⊆ tetFinset (mapTet4 (phiBisect p) t)) = false from
                decide_eq_false h_tb]
            rfl
          · have h_ta : ¬ (f' ⊆ tetFinset (mapTet4 (phiBisect p) t)) := by
              intro h_ta
              have hp' : p.castSucc ∈ f' := by
                refine Finset.mem_image.mpr ⟨p, hbF, ?_⟩
                simp [phiBisect, hab.symm]
              exact ((hmem_phi p t).2 p |>.mp (h_ta hp')).2 rfl
            have h_tb : f' ⊆ tetFinset (mapTet4 (phiBisect q) t) := by
              rw [htet_map]; exact Finset.image_subset_image hsub
            simp only [List.filter_cons, List.filter_nil,
              show decide (f' ⊆ tetFinset (mapTet4 (phiBisect p) t)) = false from
                decide_eq_false h_ta,
              decide_eq_true h_tb]
            rfl
        · rw [if_neg (by simpa only [decide_eq_true_eq] using hsub)]
          have hnil : (stellarBisectEmitTet a b t).filter
              (fun t' => decide (f' ⊆ tetFinset t')) = [] := by
            rw [List.filter_eq_nil_iff]
            intro t' ht'
            simp only [decide_eq_true_eq]
            intro hsub'
            apply hsub
            obtain ⟨h1, _, h3⟩ := hEmit_props t t' ht'
            have hqF : q ∈ F₀ := by rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
            have hm_in : m ∈ f' := Finset.mem_image.mpr ⟨q, hqF, by simp [phiBisect, m]⟩
            obtain ⟨ha_t, hb_t⟩ := h3 (hsub' hm_in)
            intro i hiF
            by_cases hiq : i = q
            · subst i; rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
            · have hi' : i.castSucc ∈ f' :=
                Finset.mem_image.mpr ⟨i, hiF, by simp [phiBisect, hiq]⟩
              exact h1 i (hsub' hi')
          rw [hnil]; rfl
    have hDecomp3 : ∀ (f' : Finset (Fin (K.n + 1))),
        f'.card = 3 → ¬ (a.castSucc ∈ f' ∧ b.castSucc ∈ f') →
        (∃ f₀ : Finset (Fin K.n), f₀.card = 3 ∧ ¬ (a ∈ f₀ ∧ b ∈ f₀) ∧
          f' = f₀.image Fin.castSucc) ∨
        (∃ S₀ : Finset (Fin K.n), S₀.card = 2 ∧ a ∉ S₀ ∧ b ∉ S₀ ∧
          f' = insert m (S₀.image Fin.castSucc)) ∨
        (∃ F₀ : Finset (Fin K.n), F₀.card = 3 ∧ a ∈ F₀ ∧ b ∈ F₀ ∧
          f' = F₀.image (phiBisect b)) ∨
        (∃ F₀ : Finset (Fin K.n), F₀.card = 3 ∧ a ∈ F₀ ∧ b ∈ F₀ ∧
          f' = F₀.image (phiBisect a)) := by
      intro f' hcard3 hnot_ab'
      let S₀ : Finset (Fin K.n) := Finset.univ.filter (fun i : Fin K.n => i.castSucc ∈ f')
      have hIm_eq : S₀.image Fin.castSucc = f'.erase m := by
        ext u
        simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        refine Fin.lastCases ?_ ?_ u
        · constructor
          · rintro ⟨i, _, hi⟩; exact absurd hi (Fin.castSucc_ne_last i)
          · rintro ⟨hne, _⟩; exact absurd rfl hne
        · intro i
          constructor
          · rintro ⟨j, hj, hji⟩
            have hij := Fin.castSucc_injective K.n hji
            subst j
            exact ⟨Fin.castSucc_ne_last i, hj⟩
          · rintro ⟨_, hi⟩
            exact ⟨i, hi, rfl⟩
      by_cases hm_in : m ∈ f'
      · have hf'_eq : f' = insert m (S₀.image Fin.castSucc) := by
          rw [hIm_eq, Finset.insert_erase hm_in]
        have hScard : S₀.card = 2 := by
          have h1 : (S₀.image Fin.castSucc).card = 2 := by
            rw [hIm_eq, Finset.card_erase_of_mem hm_in, hcard3]
          rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at h1
        by_cases haS : a ∈ S₀
        · have hbS : b ∉ S₀ := by
            intro hbS
            simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS
            exact hnot_ab' ⟨haS, hbS⟩
          right; right; left
          refine ⟨insert b S₀, ?_, Finset.mem_insert_of_mem haS, Finset.mem_insert_self _ _, ?_⟩
          · rw [Finset.card_insert_of_notMem hbS, hScard]
          · rw [Finset.image_insert, hf'_eq]
            have hpb : phiBisect b b = m := by simp [phiBisect, m]
            have hrest : S₀.image (phiBisect b) = S₀.image Fin.castSucc := by
              refine Finset.image_congr fun i hi => ?_
              have hib : i ≠ b := fun heq => hbS (heq ▸ hi)
              simp [phiBisect, hib]
            rw [hpb, hrest]
        · by_cases hbS : b ∈ S₀
          · right; right; right
            refine ⟨insert a S₀, ?_, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hbS, ?_⟩
            · rw [Finset.card_insert_of_notMem haS, hScard]
            · rw [Finset.image_insert, hf'_eq]
              have hpa : phiBisect a a = m := by simp [phiBisect, m]
              have hrest : S₀.image (phiBisect a) = S₀.image Fin.castSucc := by
                refine Finset.image_congr fun i hi => ?_
                have hia : i ≠ a := fun heq => haS (heq ▸ hi)
                simp [phiBisect, hia]
              rw [hpa, hrest]
          · right; left
            exact ⟨S₀, hScard, haS, hbS, hf'_eq⟩
      · left
        have hf'_eq : f' = S₀.image Fin.castSucc := by
          rw [hIm_eq, Finset.erase_eq_of_notMem hm_in]
        have hScard : S₀.card = 3 := by
          have h1 : (S₀.image Fin.castSucc).card = 3 := by rw [← hf'_eq, hcard3]
          rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at h1
        have hnot_ab : ¬ (a ∈ S₀ ∧ b ∈ S₀) := by
          rintro ⟨haS, hbS⟩
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS
          exact hnot_ab' ⟨haS, hbS⟩
        exact ⟨S₀, hScard, hnot_ab, hf'_eq⟩
    have hV6 : ∀ f' : Finset (Fin K'.n), f'.card = 3 → K'.isSimplexOf f' →
        (K'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 1 ∨
        (K'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 2 := by
      intro f' hcard3 hSimp'
      have hnot_ab' : ¬ (a.castSucc ∈ f' ∧ b.castSucc ∈ f') := by
        intro hab'
        obtain ⟨_, t', ht', hsub'⟩ := hSimp'
        rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_em⟩
        exact (hEmit_props t t' ht'_em).2.1 ⟨hsub' hab'.1, hsub' hab'.2⟩
      rcases hDecomp3 f' hcard3 hnot_ab' with
        ⟨f₀, hc3, hnab, rfl⟩ | ⟨S₀, hc2, haS, hbS, rfl⟩ |
        ⟨F₀, hc3, haF, hbF, rfl⟩ | ⟨F₀, hc3, haF, hbF, rfl⟩
      · rw [hFace_F1 f₀ hc3 hnab]
        obtain ⟨_, t', ht', hsub'⟩ := hSimp'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        have hSimp₀ : K.isSimplexOf f₀ := by
          refine ⟨Finset.card_pos.mp (by omega), t, ht, ?_⟩
          intro i hi
          exact (hEmit_props t t' ht'_em).1 i (hsub' (Finset.mem_image_of_mem _ hi))
        exact hFace_deg f₀ hc3 hSimp₀
      · rw [hFace_F2 S₀ hc2 haS hbS]
        let T₀ := insert a (insert b S₀)
        have hc4 : T₀.card = 4 := by
          have ha_not : a ∉ insert b S₀ := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hab, haS⟩
          rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hbS, hc2]
        obtain ⟨_, t', ht', hsub'⟩ := hSimp'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        obtain ⟨h1, _, h3⟩ := hEmit_props t t' ht'_em
        obtain ⟨ha_t, hb_t⟩ := h3 (hsub' (Finset.mem_insert_self _ _))
        have hSimpT : K.isSimplexOf T₀ := by
          refine ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩
          intro x hx
          simp only [T₀, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx₀
          · exact ha_t
          · exact hb_t
          · exact h1 x (hsub' (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx₀)))
        right
        rw [hNodupSingle4 T₀ hc4 hSimpT]
      · rw [hFace_F3_phi a b (Or.inl ⟨rfl, rfl⟩) F₀ hc3 haF hbF]
        obtain ⟨_, t', ht', hsub'⟩ := hSimp'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        obtain ⟨h1, _, h3⟩ := hEmit_props t t' ht'_em
        have hm_in : m ∈ F₀.image (phiBisect b) :=
          Finset.mem_image.mpr ⟨b, hbF, by simp [phiBisect, m]⟩
        obtain ⟨_, hb_t⟩ := h3 (hsub' hm_in)
        have hSimpF : K.isSimplexOf F₀ := by
          refine ⟨Finset.card_pos.mp (by omega), t, ht, ?_⟩
          intro i hi
          by_cases hib : i = b
          · subst i; exact hb_t
          · exact h1 i (hsub' (Finset.mem_image.mpr ⟨i, hi, by simp [phiBisect, hib]⟩))
        exact hFace_deg F₀ hc3 hSimpF
      · rw [hFace_F3_phi b a (Or.inr ⟨rfl, rfl⟩) F₀ hc3 haF hbF]
        obtain ⟨_, t', ht', hsub'⟩ := hSimp'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        obtain ⟨h1, _, h3⟩ := hEmit_props t t' ht'_em
        have hm_in : m ∈ F₀.image (phiBisect a) :=
          Finset.mem_image.mpr ⟨a, haF, by simp [phiBisect, m]⟩
        obtain ⟨ha_t, _⟩ := h3 (hsub' hm_in)
        have hSimpF : K.isSimplexOf F₀ := by
          refine ⟨Finset.card_pos.mp (by omega), t, ht, ?_⟩
          intro i hi
          by_cases hia : i = a
          · subst i; exact ha_t
          · exact h1 i (hsub' (Finset.mem_image.mpr ⟨i, hi, by simp [phiBisect, hia]⟩))
        exact hFace_deg F₀ hc3 hSimpF
    have hBdryFace_iff : ∀ (f' : Finset (Fin K'.n)),
        K'.isBdryFace f' ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ ¬ (a ∈ f₀ ∧ b ∈ f₀) ∧
            f' = f₀.image Fin.castSucc) ∨
          (∃ F₀ : Finset (Fin K.n), K.isBdryFace F₀ ∧ a ∈ F₀ ∧ b ∈ F₀ ∧
            f' = F₀.image (phiBisect b)) ∨
          (∃ F₀ : Finset (Fin K.n), K.isBdryFace F₀ ∧ a ∈ F₀ ∧ b ∈ F₀ ∧
            f' = F₀.image (phiBisect a)) := by
      intro f'
      constructor
      · rintro ⟨hc3, hlen1⟩
        have hnot_ab' : ¬ (a.castSucc ∈ f' ∧ b.castSucc ∈ f') := by
          intro hab'
          rw [hFace_F0 f' hab'] at hlen1
          omega
        rcases hDecomp3 f' hc3 hnot_ab' with
          ⟨f₀, hcf, hnab, rfl⟩ | ⟨S₀, hc2, haS, hbS, rfl⟩ |
          ⟨F₀, hcF, haF, hbF, rfl⟩ | ⟨F₀, hcF, haF, hbF, rfl⟩
        · rw [hFace_F1 f₀ hcf hnab] at hlen1
          exact Or.inl ⟨f₀, ⟨hcf, hlen1⟩, hnab, rfl⟩
        · rw [hFace_F2 S₀ hc2 haS hbS] at hlen1
          omega
        · rw [hFace_F3_phi a b (Or.inl ⟨rfl, rfl⟩) F₀ hcF haF hbF] at hlen1
          exact Or.inr (Or.inl ⟨F₀, ⟨hcF, hlen1⟩, haF, hbF, rfl⟩)
        · rw [hFace_F3_phi b a (Or.inr ⟨rfl, rfl⟩) F₀ hcF haF hbF] at hlen1
          exact Or.inr (Or.inr ⟨F₀, ⟨hcF, hlen1⟩, haF, hbF, rfl⟩)
      · rintro (⟨f₀, ⟨hcf, hlen1⟩, hnab, rfl⟩ | ⟨F₀, ⟨hcF, hlen1⟩, haF, hbF, rfl⟩ |
          ⟨F₀, ⟨hcF, hlen1⟩, haF, hbF, rfl⟩)
        · refine ⟨by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hcf], ?_⟩
          rwa [hFace_F1 f₀ hcf hnab]
        · refine ⟨by rw [Finset.card_image_of_injective _ (hphi_inj b), hcF], ?_⟩
          rwa [hFace_F3_phi a b (Or.inl ⟨rfl, rfl⟩) F₀ hcF haF hbF]
        · refine ⟨by rw [Finset.card_image_of_injective _ (hphi_inj a), hcF], ?_⟩
          rwa [hFace_F3_phi b a (Or.inr ⟨rfl, rfl⟩) F₀ hcF haF hbF]
    have hBdryCarrier_iff : ∀ w ∈ K'.carrier, ι w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier := by
      let cCoeff : Fin K.n → ℝ := fun i => if i = a then lam else if i = b then 1 - lam else 0
      have hc_nonneg : ∀ i : Fin K.n, 0 ≤ cCoeff i := by
        intro i; dsimp only [cCoeff]; split_ifs <;> linarith
      have hc_sum : ∑ i : Fin K.n, cCoeff i = 1 := by
        have hc_sp : ∀ i : Fin K.n,
            cCoeff i = (if i = a then lam else 0) + (if i = b then 1 - lam else 0) := by
          intro i; dsimp only [cCoeff]
          by_cases hia : i = a
          · subst i; simp [hab]
          · by_cases hib : i = b
            · subst i; simp [hab.symm]
            · simp [hia, hib]
        simp_rw [hc_sp]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      intro w hw_car
      rcases hw_car with ⟨t', ht', hw⟩
      rcases List.mem_flatMap.mp ht' with ⟨t_p, _, ht'_em⟩
      have hno_ab' := (hEmit_props t_p t' ht'_em).2.1
      have hwa_or_wb : w a.castSucc = 0 ∨ w b.castSucc = 0 := by
        by_cases ha' : a.castSucc ∈ tetFinset t'
        · exact Or.inr (hw.2.2 b.castSucc fun hb' => hno_ab' ⟨ha', hb'⟩)
        · exact Or.inl (hw.2.2 a.castSucc ha')
      have hι_nonneg : ∀ i : Fin K.n, 0 ≤ ι w i := fun i =>
        add_nonneg (hw.1 i.castSucc) (mul_nonneg (hw.1 m) (hc_nonneg i))
      have hι_sum : ∑ i : Fin K.n, ι w i = 1 := by
        change ∑ i : Fin K.n, (w i.castSucc + w m * cCoeff i) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum, mul_one,
          ← Fin.sum_univ_castSucc]
        exact hw.2.1
      constructor
      · rintro ⟨f₀, hBf₀, hιf₀⟩
        by_cases hab_f₀ : a ∈ f₀ ∧ b ∈ f₀
        · rcases hwa_or_wb with hwa0 | hwb0
          · refine ⟨f₀.image (phiBisect a),
              (hBdryFace_iff _).mpr (Or.inr (Or.inr ⟨f₀, hBf₀, hab_f₀.1, hab_f₀.2, rfl⟩)),
              hw.1, hw.2.1, ?_⟩
            intro u
            refine Fin.lastCases ?_ ?_ u
            · intro hm_not
              exact absurd (Finset.mem_image.mpr ⟨a, hab_f₀.1, by simp [phiBisect]⟩) hm_not
            · intro i hi_not
              by_cases hia : i = a
              · subst i; exact hwa0
              · have hi_not₀ : i ∉ f₀ := fun hi₀ =>
                  hi_not (Finset.mem_image.mpr ⟨i, hi₀, by simp [phiBisect, hia]⟩)
                have h0 := hιf₀.2.2 i hi_not₀
                change w i.castSucc + w m * cCoeff i = 0 at h0
                linarith [hw.1 i.castSucc, mul_nonneg (hw.1 m) (hc_nonneg i)]
          · refine ⟨f₀.image (phiBisect b),
              (hBdryFace_iff _).mpr (Or.inr (Or.inl ⟨f₀, hBf₀, hab_f₀.1, hab_f₀.2, rfl⟩)),
              hw.1, hw.2.1, ?_⟩
            intro u
            refine Fin.lastCases ?_ ?_ u
            · intro hm_not
              exact absurd (Finset.mem_image.mpr ⟨b, hab_f₀.2, by simp [phiBisect]⟩) hm_not
            · intro i hi_not
              by_cases hib : i = b
              · subst i; exact hwb0
              · have hi_not₀ : i ∉ f₀ := fun hi₀ =>
                  hi_not (Finset.mem_image.mpr ⟨i, hi₀, by simp [phiBisect, hib]⟩)
                have h0 := hιf₀.2.2 i hi_not₀
                change w i.castSucc + w m * cCoeff i = 0 at h0
                linarith [hw.1 i.castSucc, mul_nonneg (hw.1 m) (hc_nonneg i)]
        · have hwm0 : w m = 0 := by
            by_cases ha_in : a ∈ f₀
            · have hb_not : b ∉ f₀ := fun hb_in => hab_f₀ ⟨ha_in, hb_in⟩
              have h0 := hιf₀.2.2 b hb_not
              change w b.castSucc + w m * cCoeff b = 0 at h0
              have hcb : cCoeff b = 1 - lam := by simp [cCoeff, hab.symm]
              rw [hcb] at h0
              nlinarith [hw.1 b.castSucc, hw.1 m]
            · have h0 := hιf₀.2.2 a ha_in
              change w a.castSucc + w m * cCoeff a = 0 at h0
              have hca : cCoeff a = lam := by simp [cCoeff]
              rw [hca] at h0
              nlinarith [hw.1 a.castSucc, hw.1 m]
          refine ⟨f₀.image Fin.castSucc,
            (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hBf₀, hab_f₀, rfl⟩),
            hw.1, hw.2.1, ?_⟩
          intro u
          refine Fin.lastCases ?_ ?_ u
          · intro _; exact hwm0
          · intro i hi_not
            have hi_not₀ : i ∉ f₀ := fun hi₀ => hi_not (Finset.mem_image_of_mem _ hi₀)
            have h0 := hιf₀.2.2 i hi_not₀
            change w i.castSucc + w m * cCoeff i = 0 at h0
            rw [hwm0, zero_mul, add_zero] at h0
            exact h0
      · rintro ⟨f', hBf', hwf'⟩
        rcases (hBdryFace_iff f').mp hBf' with
          ⟨f₀, hBf₀, _, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, rfl⟩
        · refine ⟨f₀, hBf₀, hι_nonneg, hι_sum, ?_⟩
          intro i hi_not
          have hm_not : m ∉ f₀.image Fin.castSucc := by
            intro hm_in
            rcases Finset.mem_image.mp hm_in with ⟨j, _, hj⟩
            exact Fin.castSucc_ne_last j hj
          have hi'_not : i.castSucc ∉ f₀.image Fin.castSucc := by
            intro hi_in
            rcases Finset.mem_image.mp hi_in with ⟨j, hj, hji⟩
            exact hi_not (Fin.castSucc_injective K.n hji ▸ hj)
          change w i.castSucc + w m * cCoeff i = 0
          rw [hwf'.2.2 i.castSucc hi'_not, hwf'.2.2 m hm_not, zero_mul, add_zero]
        · refine ⟨F₀, hBF₀, hι_nonneg, hι_sum, ?_⟩
          intro i hi_not
          have hia : i ≠ a := fun heq => hi_not (heq ▸ haF)
          have hib : i ≠ b := fun heq => hi_not (heq ▸ hbF)
          have hi'_not : i.castSucc ∉ F₀.image (phiBisect b) := by
            intro hi_in
            rcases Finset.mem_image.mp hi_in with ⟨j, hj, hji⟩
            dsimp only [phiBisect] at hji
            by_cases hjb : j = b
            · simp only [hjb, ↓reduceIte] at hji
              exact Fin.castSucc_ne_last i hji.symm
            · simp only [hjb, ↓reduceIte] at hji
              exact hi_not (Fin.castSucc_injective K.n hji ▸ hj)
          change w i.castSucc + w m * cCoeff i = 0
          rw [hwf'.2.2 i.castSucc hi'_not]
          dsimp only [cCoeff]
          simp [hia, hib]
        · refine ⟨F₀, hBF₀, hι_nonneg, hι_sum, ?_⟩
          intro i hi_not
          have hia : i ≠ a := fun heq => hi_not (heq ▸ haF)
          have hib : i ≠ b := fun heq => hi_not (heq ▸ hbF)
          have hi'_not : i.castSucc ∉ F₀.image (phiBisect a) := by
            intro hi_in
            rcases Finset.mem_image.mp hi_in with ⟨j, hj, hji⟩
            dsimp only [phiBisect] at hji
            by_cases hja : j = a
            · simp only [hja, ↓reduceIte] at hji
              exact Fin.castSucc_ne_last i hji.symm
            · simp only [hja, ↓reduceIte] at hji
              exact hi_not (Fin.castSucc_injective K.n hji ▸ hj)
          change w i.castSucc + w m * cCoeff i = 0
          rw [hwf'.2.2 i.castSucc hi'_not]
          dsimp only [cCoeff]
          simp [hia, hib]
    have hTransportEdgeLk : ∀ (e₀ : Finset (Fin K.n)) (e' : Finset (Fin K'.n))
        (φ : Fin K.n → Fin K'.n),
        Function.Injective φ →
        e₀.card = 2 → K.isSimplexOf e₀ →
        let L₀ := (K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
        let L' := (K'.tets.filter (fun t => decide (e' ⊆ tetFinset t))).map (fun t => tetFinset t \ e')
        let V' := Finset.univ.filter (fun u => ∃ s ∈ L', u ∈ s)
        L' = L₀.map (Finset.image φ) →
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ e' ⊆ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ e₀ ⊆ f₀)) →
        IsSimpleGraphConn V' L' ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e' ⊆ f) →
          (V'.filter (fun u => (L'.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ V', (L'.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (L'.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e' ⊆ f) →
          ∀ u ∈ V', (L'.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro e₀ e' φ hφ hc2 hSimp₀ L₀ L' V' hL_eq hB_iff
      obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hEdge_lk e₀ hc2 hSimp₀
      let V₀ := Finset.univ.filter (fun u : Fin K.n => ∃ s ∈ L₀, u ∈ s)
      have hV_eq : V' = V₀.image φ := by
        ext u'
        simp only [V', V₀, hL_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, hmem⟩
          rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
        · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
          exact ⟨s.image φ, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hu⟩
      have hDeg_eq : ∀ (u : Fin K.n),
          (L'.filter (fun s' => decide (φ u ∈ s'))).length =
            (L₀.filter (fun s => decide (u ∈ s))).length := by
        intro u
        rw [hL_eq]
        have hAux : ∀ (L : List (Finset (Fin K.n))),
            ((L.map (Finset.image φ)).filter (fun s' => decide (φ u ∈ s'))).length =
              (L.filter (fun s => decide (u ∈ s))).length := by
          intro L
          induction L with
          | nil => simp
          | cons s rest ih =>
            have hiff : (φ u ∈ s.image φ) ↔ (u ∈ s) := by
              simp only [Finset.mem_image]
              exact ⟨fun ⟨v, hv, hvu⟩ => hφ hvu ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
            rw [List.map_cons, List.filter_cons, List.filter_cons]
            by_cases hu : u ∈ s
            · rw [if_pos (decide_eq_true (hiff.mpr hu)), if_pos (decide_eq_true hu),
                List.length_cons, List.length_cons, ih]
            · rw [if_neg (by simpa only [decide_eq_true_eq, hiff] using hu),
                if_neg (by simpa only [decide_eq_true_eq] using hu), ih]
        exact hAux L₀
      have hConn' : IsSimpleGraphConn V' L' := by
        have hLift : ∀ (u v : Fin K.n),
            Relation.ReflTransGen (fun a b => ∃ c ∈ L₀, a ∈ c ∧ b ∈ c) u v →
            Relation.ReflTransGen (fun a b => ∃ c ∈ L', a ∈ c ∧ b ∈ c) (φ u) (φ v) := by
          intro u v hWalk
          induction hWalk using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | head hstep _ ih =>
            rcases hstep with ⟨s, hs, ha_s, hb_s⟩
            refine Relation.ReflTransGen.head ?_ ih
            rw [hL_eq]
            exact ⟨s.image φ, List.mem_map_of_mem hs,
              Finset.mem_image_of_mem _ ha_s, Finset.mem_image_of_mem _ hb_s⟩
        refine ⟨by rw [hV_eq]; exact hConn₀.1.image _, ?_⟩
        intro u' hu' v' hv'
        rw [hV_eq] at hu' hv'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        exact hLift u v (hConn₀.2 u hu v hv)
      refine ⟨hConn', ?_, ?_⟩
      · intro hB'
        obtain ⟨hCard2, hDeg12⟩ := hBdry₀ (hB_iff.mp hB')
        refine ⟨?_, ?_⟩
        · have hFiltEq :
              V'.filter (fun u' => (L'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                (V₀.filter (fun u => (L₀.filter (fun s => decide (u ∈ s))).length = 1)).image φ := by
            ext u'
            simp only [hV_eq, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hdeg1⟩
              rw [hDeg_eq u] at hdeg1
              exact ⟨u, ⟨hu, hdeg1⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hdeg1⟩, rfl⟩
              rw [← hDeg_eq u] at hdeg1
              exact ⟨⟨u, hu, rfl⟩, hdeg1⟩
          rw [hFiltEq, Finset.card_image_of_injective _ hφ, hCard2]
        · intro u' hu'
          rw [hV_eq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDeg_eq u]
          exact hDeg12 u hu
      · intro hnB' u' hu'
        have hnB₀ : ¬ ∃ f₀, K.isBdryFace f₀ ∧ e₀ ⊆ f₀ := fun h => hnB' (hB_iff.mpr h)
        rw [hV_eq] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hDeg_eq u]
        exact hInt₀ hnB₀ u hu
    have hLkStepEq : ∀ (e' : Finset (Fin K'.n)),
        (K'.tets.filter (fun t' => decide (e' ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e') =
          K.tets.flatMap (fun t =>
            ((stellarBisectEmitTet a b t).filter (fun t' => decide (e' ⊆ tetFinset t'))).map
              (fun t' => tetFinset t' \ e')) := by
      intro e'
      change ((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _ = _
      rw [List.filter_flatMap, List.map_flatMap]
    have hFlatSingleMap : ∀ {α β γ : Type} (L : List α) (step : α → List γ)
        (p : α → Bool) (f : α → β) (g : β → γ),
        (∀ x ∈ L, step x = if p x then [g (f x)] else []) →
        L.flatMap step = ((L.filter p).map f).map g := by
      intro α β γ L step p f g hst
      induction L with
      | nil => simp
      | cons x rest ih =>
        rw [List.flatMap_cons, hst x List.mem_cons_self,
          ih (fun y hy => hst y (List.mem_cons_of_mem _ hy)), List.filter_cons]
        by_cases hpx : p x = true
        · simp [hpx]
        · simp [hpx]
    have hV7 : ∀ e' : Finset (Fin K'.n), e'.card = 2 → K'.isSimplexOf e' →
        let lkEdges := (K'.tets.filter (fun t => decide (e' ⊆ tetFinset t))).map (fun t => tetFinset t \ e')
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e' ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e' ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro e' hcard2 hSimp'
      have hnot_ab' : ¬ (a.castSucc ∈ e' ∧ b.castSucc ∈ e') := by
        intro hab'
        obtain ⟨_, t', ht', hsub'⟩ := hSimp'
        rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_em⟩
        exact (hEmit_props t t' ht'_em).2.1 ⟨hsub' hab'.1, hsub' hab'.2⟩
      have hc2_ab : ({a, b} : Finset (Fin K.n)).card = 2 := Finset.card_pair hab
      by_cases hm_in : m ∈ e'
      · have he'_erase : (e'.erase m).card = 1 := by
          rw [Finset.card_erase_of_mem hm_in, hcard2]
        obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp he'_erase
        have hu₀_ne : u₀ ≠ m := by
          have hmem : u₀ ∈ e'.erase m := hu₀ ▸ Finset.mem_singleton_self u₀
          exact (Finset.mem_erase.mp hmem).1
        obtain ⟨x, hx_cast⟩ : ∃ x : Fin K.n, x.castSucc = u₀ :=
          ⟨u₀.castPred hu₀_ne, Fin.castSucc_castPred u₀ hu₀_ne⟩
        have he'_eq : e' = {x.castSucc, m} := by
          have h1 : insert m (e'.erase m) = e' := Finset.insert_erase hm_in
          rw [hu₀, ← hx_cast] at h1
          rw [← h1, Finset.pair_comm]
        by_cases hxa : x = a
        · subst x
          dsimp only
          rw [he'_eq]
          refine hTransportEdgeLk {a, b} {a.castSucc, m} Fin.castSucc
            (Fin.castSucc_injective K.n) hc2_ab hEdge ?_ ?_
          · rw [hLkStepEq]
            refine hFlatSingleMap K.tets _ _ (fun t => tetFinset t \ {a, b})
              (Finset.image Fin.castSucc) ?_
            intro t _
            by_cases hsp : ({a, b} : Finset (Fin K.n)) ⊆ tetFinset t
            · rw [if_pos (decide_eq_true hsp)]
              have hsp' : a ∈ tetFinset t ∧ b ∈ tetFinset t :=
                ⟨hsp (Finset.mem_insert_self _ _),
                 hsp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
              rw [hEmit_split t hsp']
              have h_ta : ({a.castSucc, m} : Finset (Fin K'.n)) ⊆
                  tetFinset (mapTet4 (phiBisect b) t) := by
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact (hmem_phi b t).2 a |>.mpr ⟨hsp'.1, hab⟩
                · exact (hmem_phi b t).1.mpr hsp'.2
              have h_tb : ¬ (({a.castSucc, m} : Finset (Fin K'.n)) ⊆
                  tetFinset (mapTet4 (phiBisect a) t)) := by
                intro hsub
                exact ((hmem_phi a t).2 a |>.mp (hsub (Finset.mem_insert_self _ _))).2 rfl
              simp only [List.filter_cons, List.filter_nil, decide_eq_true h_ta,
                decide_eq_false h_tb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
              congr 1
              ext v
              refine Fin.lastCases ?_ ?_ v
              · simp only [m, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                  or_true, not_true_eq_false, and_false, Finset.mem_image, false_iff,
                  not_exists, not_and]
                intro j _; exact Fin.castSucc_ne_last j
              · intro i
                have him : i.castSucc ≠ m := Fin.castSucc_ne_last i
                simp only [Finset.mem_sdiff, (hmem_phi b t).2 i, Finset.mem_insert,
                  Finset.mem_singleton, Fin.castSucc_inj, him, or_false,
                  Finset.mem_image]
                constructor
                · rintro ⟨⟨hi_t, hib⟩, hia⟩
                  exact ⟨i, ⟨hi_t, not_or.mpr ⟨hia, hib⟩⟩, rfl⟩
                · rintro ⟨j, ⟨hj_t, hnot⟩, rfl⟩
                  exact ⟨⟨hj_t, (not_or.mp hnot).2⟩, (not_or.mp hnot).1⟩
            · rw [if_neg (by simpa only [decide_eq_true_eq] using hsp)]
              have hsp' : ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) := by
                rintro ⟨ha_t, hb_t⟩
                apply hsp; intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              rw [hEmit_unsplit t hsp']
              have h_tc : ¬ (({a.castSucc, m} : Finset (Fin K'.n)) ⊆
                  tetFinset (mapTet4 Fin.castSucc t)) := by
                intro hsub
                exact (hmem_cast t).1 (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              simp [decide_eq_false h_tc]
          · constructor
            · rintro ⟨f', hBf', hsub'⟩
              rcases (hBdryFace_iff f').mp hBf' with
                ⟨f₀, _, _, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, _⟩ | ⟨F₀, _, _, _, rfl⟩
              · exfalso
                have hm_f : m ∈ f₀.image Fin.castSucc :=
                  hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                rcases Finset.mem_image.mp hm_f with ⟨j, _, hj⟩
                exact Fin.castSucc_ne_last j hj
              · refine ⟨F₀, hBF₀, ?_⟩
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              · exfalso
                have ha_f : a.castSucc ∈ F₀.image (phiBisect a) :=
                  hsub' (Finset.mem_insert_self _ _)
                rcases Finset.mem_image.mp ha_f with ⟨j, _, hj⟩
                dsimp only [phiBisect] at hj
                by_cases hja : j = a
                · simp only [hja, ↓reduceIte] at hj
                  exact Fin.castSucc_ne_last a hj.symm
                · simp only [hja, ↓reduceIte] at hj
                  exact hja (Fin.castSucc_injective K.n hj)
            · rintro ⟨F₀, hBF₀, hsub₀⟩
              have haF : a ∈ F₀ := hsub₀ (Finset.mem_insert_self _ _)
              have hbF : b ∈ F₀ := hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              refine ⟨F₀.image (phiBisect b),
                (hBdryFace_iff _).mpr (Or.inr (Or.inl ⟨F₀, hBF₀, haF, hbF, rfl⟩)), ?_⟩
              intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_image.mpr ⟨a, haF, by simp [phiBisect, hab]⟩
              · exact Finset.mem_image.mpr ⟨b, hbF, by simp [phiBisect, m]⟩
        · by_cases hxb : x = b
          · subst x
            dsimp only
            rw [he'_eq]
            refine hTransportEdgeLk {a, b} {b.castSucc, m} Fin.castSucc
              (Fin.castSucc_injective K.n) hc2_ab hEdge ?_ ?_
            · rw [hLkStepEq]
              refine hFlatSingleMap K.tets _ _ (fun t => tetFinset t \ {a, b})
                (Finset.image Fin.castSucc) ?_
              intro t _
              by_cases hsp : ({a, b} : Finset (Fin K.n)) ⊆ tetFinset t
              · rw [if_pos (decide_eq_true hsp)]
                have hsp' : a ∈ tetFinset t ∧ b ∈ tetFinset t :=
                  ⟨hsp (Finset.mem_insert_self _ _),
                   hsp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
                rw [hEmit_split t hsp']
                have h_ta : ¬ (({b.castSucc, m} : Finset (Fin K'.n)) ⊆
                    tetFinset (mapTet4 (phiBisect b) t)) := by
                  intro hsub
                  exact ((hmem_phi b t).2 b |>.mp (hsub (Finset.mem_insert_self _ _))).2 rfl
                have h_tb : ({b.castSucc, m} : Finset (Fin K'.n)) ⊆
                    tetFinset (mapTet4 (phiBisect a) t) := by
                  intro v hv
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl
                  · exact (hmem_phi a t).2 b |>.mpr ⟨hsp'.2, hab.symm⟩
                  · exact (hmem_phi a t).1.mpr hsp'.1
                simp only [List.filter_cons, List.filter_nil, decide_eq_false h_ta,
                  decide_eq_true h_tb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
                congr 1
                ext v
                refine Fin.lastCases ?_ ?_ v
                · simp only [m, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                    or_true, not_true_eq_false, and_false, Finset.mem_image, false_iff,
                    not_exists, not_and]
                  intro j _; exact Fin.castSucc_ne_last j
                · intro i
                  have him : i.castSucc ≠ m := Fin.castSucc_ne_last i
                  simp only [Finset.mem_sdiff, (hmem_phi a t).2 i, Finset.mem_insert,
                    Finset.mem_singleton, Fin.castSucc_inj, him, or_false,
                    Finset.mem_image]
                  constructor
                  · rintro ⟨⟨hi_t, hia⟩, hib⟩
                    exact ⟨i, ⟨hi_t, not_or.mpr ⟨hia, hib⟩⟩, rfl⟩
                  · rintro ⟨j, ⟨hj_t, hnot⟩, rfl⟩
                    exact ⟨⟨hj_t, (not_or.mp hnot).1⟩, (not_or.mp hnot).2⟩
              · rw [if_neg (by simpa only [decide_eq_true_eq] using hsp)]
                have hsp' : ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) := by
                  rintro ⟨ha_t, hb_t⟩
                  apply hsp; intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                rw [hEmit_unsplit t hsp']
                have h_tc : ¬ (({b.castSucc, m} : Finset (Fin K'.n)) ⊆
                    tetFinset (mapTet4 Fin.castSucc t)) := by
                  intro hsub
                  exact (hmem_cast t).1 (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                simp [decide_eq_false h_tc]
            · constructor
              · rintro ⟨f', hBf', hsub'⟩
                rcases (hBdryFace_iff f').mp hBf' with
                  ⟨f₀, _, _, rfl⟩ | ⟨F₀, _, _, _, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, _⟩
                · exfalso
                  have hm_f : m ∈ f₀.image Fin.castSucc :=
                    hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                  rcases Finset.mem_image.mp hm_f with ⟨j, _, hj⟩
                  exact Fin.castSucc_ne_last j hj
                · exfalso
                  have hb_f : b.castSucc ∈ F₀.image (phiBisect b) :=
                    hsub' (Finset.mem_insert_self _ _)
                  rcases Finset.mem_image.mp hb_f with ⟨j, _, hj⟩
                  dsimp only [phiBisect] at hj
                  by_cases hjb : j = b
                  · simp only [hjb, ↓reduceIte] at hj
                    exact Fin.castSucc_ne_last b hj.symm
                  · simp only [hjb, ↓reduceIte] at hj
                    exact hjb (Fin.castSucc_injective K.n hj)
                · refine ⟨F₀, hBF₀, ?_⟩
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
              · rintro ⟨F₀, hBF₀, hsub₀⟩
                have haF : a ∈ F₀ := hsub₀ (Finset.mem_insert_self _ _)
                have hbF : b ∈ F₀ := hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                refine ⟨F₀.image (phiBisect a),
                  (hBdryFace_iff _).mpr (Or.inr (Or.inr ⟨F₀, hBF₀, haF, hbF, rfl⟩)), ?_⟩
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_image.mpr ⟨b, hbF, by simp [phiBisect, hab.symm]⟩
                · exact Finset.mem_image.mpr ⟨a, haF, by simp [phiBisect, m]⟩
          · rw [he'_eq]
            let F₀ : Finset (Fin K.n) := {a, b, x}
            have hcF₀ : F₀.card = 3 := by
              have ha_not : a ∉ ({b, x} : Finset (Fin K.n)) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hab, Ne.symm hxa⟩
              rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair (Ne.symm hxb)]
            have hSimpF₀ : K.isSimplexOf F₀ := by
              obtain ⟨_, t', ht', hsub'⟩ := hSimp'
              rw [he'_eq] at hsub'
              rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
              obtain ⟨h1, _, h3⟩ := hEmit_props t t' ht'_em
              obtain ⟨ha_t, hb_t⟩ := h3 (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              have hx_t : x ∈ tetFinset t := h1 x (hsub' (Finset.mem_insert_self _ _))
              refine ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩
              intro z hz
              simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            let M₀ := K.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))
            have hBdry_E2 : (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ {x.castSucc, m} ⊆ f') ↔
                K.isBdryFace F₀ := by
              constructor
              · rintro ⟨f', hBf', hsub'⟩
                rcases (hBdryFace_iff f').mp hBf' with
                  ⟨f₀, _, _, rfl⟩ | ⟨G₀, hBG₀, haG, hbG, rfl⟩ | ⟨G₀, hBG₀, haG, hbG, rfl⟩
                · exfalso
                  have hm_f : m ∈ f₀.image Fin.castSucc :=
                    hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                  rcases Finset.mem_image.mp hm_f with ⟨j, _, hj⟩
                  exact Fin.castSucc_ne_last j hj
                · have hx_f := hsub' (Finset.mem_insert_self _ _)
                  rcases Finset.mem_image.mp hx_f with ⟨j, hjG, hj_eq⟩
                  dsimp only [phiBisect] at hj_eq
                  have hjb : j ≠ b := fun he => by
                    simp only [he, ↓reduceIte] at hj_eq
                    exact Fin.castSucc_ne_last x hj_eq.symm
                  simp only [hjb, ↓reduceIte] at hj_eq
                  have hxG : x ∈ G₀ := Fin.castSucc_injective K.n hj_eq ▸ hjG
                  have hFG : F₀ = G₀ := by
                    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hBG₀.1, hcF₀])
                    intro z hz
                    simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl <;> assumption
                  rwa [hFG]
                · have hx_f := hsub' (Finset.mem_insert_self _ _)
                  rcases Finset.mem_image.mp hx_f with ⟨j, hjG, hj_eq⟩
                  dsimp only [phiBisect] at hj_eq
                  have hja : j ≠ a := fun he => by
                    simp only [he, ↓reduceIte] at hj_eq
                    exact Fin.castSucc_ne_last x hj_eq.symm
                  simp only [hja, ↓reduceIte] at hj_eq
                  have hxG : x ∈ G₀ := Fin.castSucc_injective K.n hj_eq ▸ hjG
                  have hFG : F₀ = G₀ := by
                    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hBG₀.1, hcF₀])
                    intro z hz
                    simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl <;> assumption
                  rwa [hFG]
              · intro hBF₀
                refine ⟨F₀.image (phiBisect b),
                  (hBdryFace_iff _).mpr (Or.inr (Or.inl ⟨F₀, hBF₀,
                    Finset.mem_insert_self _ _,
                    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩)), ?_⟩
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · refine Finset.mem_image.mpr ⟨x,
                    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
                  simp [phiBisect, hxb]
                · exact Finset.mem_image.mpr ⟨b,
                    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [phiBisect, m]⟩
            have hStep_E2 : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
                L.flatMap (fun t =>
                  ((stellarBisectEmitTet a b t).filter
                    (fun t' => decide (({x.castSucc, m} : Finset (Fin K'.n)) ⊆ tetFinset t'))).map
                    (fun t' => tetFinset t' \ {x.castSucc, m})) =
                (L.filter (fun t => decide (F₀ ⊆ tetFinset t))).flatMap (fun t =>
                  [insert a.castSucc ((tetFinset t \ F₀).image Fin.castSucc),
                   insert b.castSucc ((tetFinset t \ F₀).image Fin.castSucc)]) := by
              intro L
              induction L with
              | nil => simp
              | cons t rest ih =>
                rw [List.flatMap_cons, ih, List.filter_cons]
                by_cases hsub : F₀ ⊆ tetFinset t
                · rw [if_pos (decide_eq_true hsub), List.flatMap_cons]
                  have ha_t : a ∈ tetFinset t := hsub (Finset.mem_insert_self _ _)
                  have hb_t : b ∈ tetFinset t :=
                    hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  have hx_t : x ∈ tetFinset t :=
                    hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                  rw [hEmit_split t ⟨ha_t, hb_t⟩]
                  have h_ta : ({x.castSucc, m} : Finset (Fin K'.n)) ⊆
                      tetFinset (mapTet4 (phiBisect b) t) := by
                    intro v hv
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact (hmem_phi b t).2 x |>.mpr ⟨hx_t, hxb⟩
                    · exact (hmem_phi b t).1.mpr hb_t
                  have h_tb : ({x.castSucc, m} : Finset (Fin K'.n)) ⊆
                      tetFinset (mapTet4 (phiBisect a) t) := by
                    intro v hv
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact (hmem_phi a t).2 x |>.mpr ⟨hx_t, hxa⟩
                    · exact (hmem_phi a t).1.mpr ha_t
                  simp only [List.filter_cons, List.filter_nil, decide_eq_true h_ta,
                    decide_eq_true h_tb, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append,
                    List.nil_append]
                  congr 1
                  · ext v
                    refine Fin.lastCases ?_ ?_ v
                    · simp only [m, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                        or_true, not_true_eq_false, and_false, Finset.mem_image, false_iff,
                        not_or, not_exists, not_and]
                      exact ⟨(Fin.castSucc_ne_last a).symm, fun j _ hj => Fin.castSucc_ne_last j hj⟩
                    · intro i
                      have him : i.castSucc ≠ m := Fin.castSucc_ne_last i
                      simp only [Finset.mem_sdiff, (hmem_phi b t).2 i, Finset.mem_insert,
                        Finset.mem_singleton, Fin.castSucc_inj, him, or_false,
                        Finset.mem_image, F₀]
                      constructor
                      · rintro ⟨⟨hi_t, hib⟩, hix⟩
                        by_cases hia : i = a
                        · exact Or.inl hia
                        · exact Or.inr ⟨i, ⟨hi_t, by simp [hia, hib, hix]⟩, rfl⟩
                      · rintro (rfl | ⟨j, ⟨hj_t, hj_not⟩, rfl⟩)
                        · exact ⟨⟨ha_t, hab⟩, Ne.symm hxa⟩
                        · simp only [ not_or ] at hj_not
                          exact ⟨⟨hj_t, hj_not.2.1⟩, hj_not.2.2⟩
                  · congr 1
                    ext v
                    refine Fin.lastCases ?_ ?_ v
                    · simp only [m, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                        or_true, not_true_eq_false, and_false, Finset.mem_image, false_iff,
                        not_or, not_exists, not_and]
                      exact ⟨(Fin.castSucc_ne_last b).symm, fun j _ hj => Fin.castSucc_ne_last j hj⟩
                    · intro i
                      have him : i.castSucc ≠ m := Fin.castSucc_ne_last i
                      simp only [Finset.mem_sdiff, (hmem_phi a t).2 i, Finset.mem_insert,
                        Finset.mem_singleton, Fin.castSucc_inj, him, or_false,
                        Finset.mem_image, F₀]
                      constructor
                      · rintro ⟨⟨hi_t, hia⟩, hix⟩
                        by_cases hib : i = b
                        · exact Or.inl hib
                        · exact Or.inr ⟨i, ⟨hi_t, by simp [hia, hib, hix]⟩, rfl⟩
                      · rintro (rfl | ⟨j, ⟨hj_t, hj_not⟩, rfl⟩)
                        · exact ⟨⟨hb_t, hab.symm⟩, Ne.symm hxb⟩
                        · simp only [ not_or ] at hj_not
                          exact ⟨⟨hj_t, hj_not.1⟩, hj_not.2.2⟩
                · rw [if_neg (by simpa only [decide_eq_true_eq] using hsub)]
                  have hnil : (stellarBisectEmitTet a b t).filter
                      (fun t' => decide (({x.castSucc, m} : Finset (Fin K'.n)) ⊆ tetFinset t')) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro t' ht'
                    simp only [decide_eq_true_eq]
                    intro hsub'
                    apply hsub
                    obtain ⟨h1, _, h3⟩ := hEmit_props t t' ht'
                    obtain ⟨ha_t, hb_t⟩ := h3 (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                    have hx_t : x ∈ tetFinset t := h1 x (hsub' (Finset.mem_insert_self _ _))
                    intro z hz
                    simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl <;> assumption
                  rw [hnil, List.map_nil, List.nil_append]
            have hFourth : ∀ t ∈ K.tets, F₀ ⊆ tetFinset t →
                ∃ y : Fin K.n, y ∉ F₀ ∧ tetFinset t \ F₀ = {y} ∧ tetFinset t = insert y F₀ := by
              intro t ht hsub
              have hcs : (tetFinset t \ F₀).card = 1 := by
                rw [Finset.card_sdiff_of_subset hsub, hTetCard4 t ht, hcF₀]
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcs
              have hy_mem : y ∈ tetFinset t \ F₀ := hy ▸ Finset.mem_singleton_self y
              refine ⟨y, (Finset.mem_sdiff.mp hy_mem).2, hy, ?_⟩
              ext z
              simp only [Finset.mem_insert]
              constructor
              · intro hz
                by_cases hzF : z ∈ F₀
                · exact Or.inr hzF
                · have hzs : z ∈ tetFinset t \ F₀ := Finset.mem_sdiff.mpr ⟨hz, hzF⟩
                  rw [hy, Finset.mem_singleton] at hzs
                  exact Or.inl hzs
              · rintro (rfl | hzF)
                · exact (Finset.mem_sdiff.mp hy_mem).1
                · exact hsub hzF
            dsimp only
            rw [hLkStepEq, hStep_E2 K.tets]
            rcases hFace_deg F₀ hcF₀ hSimpF₀ with hLen1 | hLen2
            · have hLen1' : M₀.length = 1 := hLen1
              obtain ⟨t₁, ht₁_eq⟩ := List.length_eq_one_iff.mp hLen1'
              have ht₁_mem : t₁ ∈ M₀ := by rw [ht₁_eq]; exact List.mem_singleton.mpr rfl
              have ht₁_K : t₁ ∈ K.tets := (List.mem_filter.mp ht₁_mem).1
              have ht₁_sub : F₀ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁_mem).2
              obtain ⟨y₁, hy₁_not, hy₁_sdiff, _⟩ := hFourth t₁ ht₁_K ht₁_sub
              have hya₁ : y₁ ≠ a := fun he => hy₁_not (he ▸ Finset.mem_insert_self _ _)
              have hyb₁ : y₁ ≠ b := fun he =>
                hy₁_not (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              have ha'b' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective K.n h)
              have hy₁'a' : y₁.castSucc ≠ a.castSucc := fun h => hya₁ (Fin.castSucc_injective K.n h)
              have hy₁'b' : y₁.castSucc ≠ b.castSucc := fun h => hyb₁ (Fin.castSucc_injective K.n h)
              have ht₁_eq' : K.tets.filter (fun t => decide (F₀ ⊆ tetFinset t)) = [t₁] := ht₁_eq
              rw [ht₁_eq']
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hy₁_sdiff,
                Finset.image_singleton]
              let L_e := ([{a.castSucc, y₁.castSucc}, {b.castSucc, y₁.castSucc}] :
                List (Finset (Fin K'.n)))
              let V_e : Finset (Fin K'.n) := Finset.univ.filter (fun u => ∃ s ∈ L_e, u ∈ s)
              change IsSimpleGraphConn V_e L_e ∧
                ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ {x.castSucc, m} ⊆ f) →
                  (V_e.filter (fun u => (L_e.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
                  ∀ u ∈ V_e, (L_e.filter (fun s => decide (u ∈ s))).length = 1 ∨
                    (L_e.filter (fun s => decide (u ∈ s))).length = 2) ∧
                ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ {x.castSucc, m} ⊆ f) →
                  ∀ u ∈ V_e, (L_e.filter (fun s => decide (u ∈ s))).length = 2)
              have hVe_eq : V_e = {a.castSucc, b.castSucc, y₁.castSucc} := by
                ext u
                simp only [V_e, L_e, Finset.mem_filter, Finset.mem_univ, true_and,
                  List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ((rfl | rfl) | (rfl | rfl))
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · rintro (rfl | rfl | rfl)
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl (Or.inr rfl)
              have hStepAY : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                  a.castSucc y₁.castSucc :=
                Relation.ReflTransGen.single ⟨{a.castSucc, y₁.castSucc}, List.mem_cons_self,
                  by simp, by simp⟩
              have hStepYA : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                  y₁.castSucc a.castSucc :=
                Relation.ReflTransGen.single ⟨{a.castSucc, y₁.castSucc}, List.mem_cons_self,
                  by simp, by simp⟩
              have hStepBY : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                  b.castSucc y₁.castSucc :=
                Relation.ReflTransGen.single ⟨{b.castSucc, y₁.castSucc},
                  List.mem_cons_of_mem _ List.mem_cons_self, by simp, by simp⟩
              have hStepYB : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                  y₁.castSucc b.castSucc :=
                Relation.ReflTransGen.single ⟨{b.castSucc, y₁.castSucc},
                  List.mem_cons_of_mem _ List.mem_cons_self, by simp, by simp⟩
              have hToY : ∀ u ∈ V_e,
                  Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s) u y₁.castSucc ∧
                  Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s) y₁.castSucc u := by
                intro u hu
                rw [hVe_eq] at hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · exact ⟨hStepAY, hStepYA⟩
                · exact ⟨hStepBY, hStepYB⟩
                · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
              have hDegA : (L_e.filter (fun s => decide (a.castSucc ∈ s))).length = 1 := by
                simp [L_e, ha'b', hy₁'a'.symm]
              have hDegB : (L_e.filter (fun s => decide (b.castSucc ∈ s))).length = 1 := by
                simp [L_e, ha'b'.symm, hy₁'b'.symm]
              have hDegY : (L_e.filter (fun s => decide (y₁.castSucc ∈ s))).length = 2 := by
                simp [L_e]
              refine ⟨⟨by rw [hVe_eq]; exact Finset.insert_nonempty _ _,
                fun u hu v hv => (hToY u hu).1.trans (hToY v hv).2⟩, ?_, ?_⟩
              · intro _
                refine ⟨?_, ?_⟩
                · have hFilt : V_e.filter (fun u =>
                      (L_e.filter (fun s => decide (u ∈ s))).length = 1) =
                      {a.castSucc, b.castSucc} := by
                    ext u
                    rw [hVe_eq]
                    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl | rfl, h1⟩
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                      · rw [hDegY] at h1; omega
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inl rfl, hDegA⟩
                      · exact ⟨Or.inr (Or.inl rfl), hDegB⟩
                  rw [hFilt, Finset.card_pair ha'b']
                · intro u hu
                  rw [hVe_eq] at hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl
                  · left; exact hDegA
                  · left; exact hDegB
                  · right; exact hDegY
              · intro hnB
                exact absurd (hBdry_E2.mpr ⟨hcF₀, hLen1⟩) hnB
            · have hLen2' : M₀.length = 2 := hLen2
              have hM2 : ∃ t₁ t₂, M₀ = [t₁, t₂] := by
                cases hM : M₀ with
                | nil => rw [hM] at hLen2'; simp at hLen2'
                | cons t₁ r₁ =>
                  cases hr₁ : r₁ with
                  | nil => rw [hM, hr₁] at hLen2'; simp at hLen2'
                  | cons t₂ r₂ =>
                    cases hr₂ : r₂ with
                    | nil => exact ⟨t₁, t₂, rfl⟩
                    | cons _ _ =>
                      rw [hM, hr₁, hr₂] at hLen2'
                      simp at hLen2'
              obtain ⟨t₁, t₂, ht12_eq⟩ := hM2
              have ht₁_mem : t₁ ∈ M₀ := by rw [ht12_eq]; exact List.mem_cons_self
              have ht₂_mem : t₂ ∈ M₀ := by
                rw [ht12_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
              have ht₁_K : t₁ ∈ K.tets := (List.mem_filter.mp ht₁_mem).1
              have ht₂_K : t₂ ∈ K.tets := (List.mem_filter.mp ht₂_mem).1
              have ht₁_sub : F₀ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁_mem).2
              have ht₂_sub : F₀ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂_mem).2
              obtain ⟨y₁, hy₁_not, hy₁_sdiff, ht₁_ins⟩ := hFourth t₁ ht₁_K ht₁_sub
              obtain ⟨y₂, hy₂_not, hy₂_sdiff, ht₂_ins⟩ := hFourth t₂ ht₂_K ht₂_sub
              have hMNodup : (M₀.map tetFinset).Nodup :=
                hTets_nodup.sublist ((List.filter_sublist).map tetFinset)
              rw [ht12_eq, List.map_cons, List.map_cons, List.map_nil, List.nodup_cons,
                List.mem_singleton] at hMNodup
              have hy12 : y₁ ≠ y₂ := by
                intro heq
                apply hMNodup.1
                rw [ht₁_ins, ht₂_ins, heq]
              have hya₁ : y₁ ≠ a := fun he => hy₁_not (he ▸ Finset.mem_insert_self _ _)
              have hyb₁ : y₁ ≠ b := fun he =>
                hy₁_not (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              have hya₂ : y₂ ≠ a := fun he => hy₂_not (he ▸ Finset.mem_insert_self _ _)
              have hyb₂ : y₂ ≠ b := fun he =>
                hy₂_not (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              have ha'b' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective K.n h)
              have hy₁'a' : y₁.castSucc ≠ a.castSucc := fun h => hya₁ (Fin.castSucc_injective K.n h)
              have hy₁'b' : y₁.castSucc ≠ b.castSucc := fun h => hyb₁ (Fin.castSucc_injective K.n h)
              have hy₂'a' : y₂.castSucc ≠ a.castSucc := fun h => hya₂ (Fin.castSucc_injective K.n h)
              have hy₂'b' : y₂.castSucc ≠ b.castSucc := fun h => hyb₂ (Fin.castSucc_injective K.n h)
              have hy₁'y₂' : y₁.castSucc ≠ y₂.castSucc := fun h => hy12 (Fin.castSucc_injective K.n h)
              have ht12_eq' : K.tets.filter (fun t => decide (F₀ ⊆ tetFinset t)) = [t₁, t₂] := ht12_eq
              rw [ht12_eq']
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.cons_append, List.nil_append, hy₁_sdiff, hy₂_sdiff, Finset.image_singleton]
              let L_e := ([{a.castSucc, y₁.castSucc}, {b.castSucc, y₁.castSucc},
                {a.castSucc, y₂.castSucc}, {b.castSucc, y₂.castSucc}] :
                List (Finset (Fin K'.n)))
              let V_e : Finset (Fin K'.n) := Finset.univ.filter (fun u => ∃ s ∈ L_e, u ∈ s)
              change IsSimpleGraphConn V_e L_e ∧
                ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ {x.castSucc, m} ⊆ f) →
                  (V_e.filter (fun u => (L_e.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
                  ∀ u ∈ V_e, (L_e.filter (fun s => decide (u ∈ s))).length = 1 ∨
                    (L_e.filter (fun s => decide (u ∈ s))).length = 2) ∧
                ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ {x.castSucc, m} ⊆ f) →
                  ∀ u ∈ V_e, (L_e.filter (fun s => decide (u ∈ s))).length = 2)
              have hVe_eq : V_e = {a.castSucc, b.castSucc, y₁.castSucc, y₂.castSucc} := by
                ext u
                simp only [V_e, L_e, Finset.mem_filter, Finset.mem_univ, true_and,
                  List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl))
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr rfl))
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inr rfl))
                · rintro (rfl | rfl | rfl | rfl)
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr (Or.inl (Or.inl rfl))
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
              have hToA : ∀ u ∈ V_e,
                  Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s) u a.castSucc ∧
                  Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s) a.castSucc u := by
                have hAY1 : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                    a.castSucc y₁.castSucc :=
                  Relation.ReflTransGen.single ⟨{a.castSucc, y₁.castSucc}, List.mem_cons_self,
                    by simp, by simp⟩
                have hY1A : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                    y₁.castSucc a.castSucc :=
                  Relation.ReflTransGen.single ⟨{a.castSucc, y₁.castSucc}, List.mem_cons_self,
                    by simp, by simp⟩
                have hBY1 : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                    b.castSucc y₁.castSucc :=
                  Relation.ReflTransGen.single ⟨{b.castSucc, y₁.castSucc},
                    List.mem_cons_of_mem _ List.mem_cons_self, by simp, by simp⟩
                have hY1B : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                    y₁.castSucc b.castSucc :=
                  Relation.ReflTransGen.single ⟨{b.castSucc, y₁.castSucc},
                    List.mem_cons_of_mem _ List.mem_cons_self, by simp, by simp⟩
                have hAY2 : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                    a.castSucc y₂.castSucc :=
                  Relation.ReflTransGen.single ⟨{a.castSucc, y₂.castSucc},
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                    by simp, by simp⟩
                have hY2A : Relation.ReflTransGen (fun p q => ∃ s ∈ L_e, p ∈ s ∧ q ∈ s)
                    y₂.castSucc a.castSucc :=
                  Relation.ReflTransGen.single ⟨{a.castSucc, y₂.castSucc},
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                    by simp, by simp⟩
                intro u hu
                rw [hVe_eq] at hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl
                · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
                · exact ⟨hBY1.trans hY1A, hAY1.trans hY1B⟩
                · exact ⟨hY1A, hAY1⟩
                · exact ⟨hY2A, hAY2⟩
              refine ⟨⟨by rw [hVe_eq]; exact Finset.insert_nonempty _ _,
                fun u hu v hv => (hToA u hu).1.trans (hToA v hv).2⟩, ?_, ?_⟩
              · intro hB
                have hBF₀ := hBdry_E2.mp hB
                have hl1 : M₀.length = 1 := hBF₀.2
                rw [hLen2] at hl1
                omega
              · intro _ u hu
                rw [hVe_eq] at hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl
                · simp [L_e, ha'b', hy₁'a'.symm, hy₂'a'.symm]
                · simp [L_e, ha'b'.symm, hy₁'b'.symm, hy₂'b'.symm]
                · simp [L_e, hy₁'a', hy₁'b', hy₁'y₂']
                · simp [L_e, hy₂'a', hy₂'b', hy₁'y₂'.symm]
      · obtain ⟨u₁, u₂, hu12, he'_pair⟩ := Finset.card_eq_two.mp hcard2
        have hu₁_ne : u₁ ≠ m := fun he => hm_in (he ▸ he'_pair ▸ Finset.mem_insert_self _ _)
        have hu₂_ne : u₂ ≠ m := fun he =>
          hm_in (he ▸ he'_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨x, hx_cast⟩ : ∃ x : Fin K.n, x.castSucc = u₁ :=
          ⟨u₁.castPred hu₁_ne, Fin.castSucc_castPred u₁ hu₁_ne⟩
        obtain ⟨y, hy_cast⟩ : ∃ y : Fin K.n, y.castSucc = u₂ :=
          ⟨u₂.castPred hu₂_ne, Fin.castSucc_castPred u₂ hu₂_ne⟩
        have hxy : x ≠ y := fun he => hu12 (hx_cast ▸ hy_cast ▸ congrArg Fin.castSucc he)
        have he'_eq : e' = {x.castSucc, y.castSucc} := by rw [he'_pair, ← hx_cast, ← hy_cast]
        have hnot_ab_xy : ¬ (a ∈ ({x, y} : Finset (Fin K.n)) ∧ b ∈ ({x, y} : Finset (Fin K.n))) := by
          rintro ⟨ha_xy, hb_xy⟩
          apply hnot_ab'
          rw [he'_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_xy hb_xy ⊢
          refine ⟨?_, ?_⟩
          · rcases ha_xy with ha_x | ha_y
            · simp [ha_x]
            · simp [ha_y]
          · rcases hb_xy with hb_x | hb_y
            · simp [hb_x]
            · simp [hb_y]
        have hSimp_xy : K.isSimplexOf {x, y} := by
          obtain ⟨_, t', ht', hsub'⟩ := hSimp'
          rw [he'_eq] at hsub'
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          obtain ⟨h1, _, _⟩ := hEmit_props t t' ht'_em
          refine ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzx | hzy
          · rw [hzx]; exact h1 x (hsub' (Finset.mem_insert_self _ _))
          · rw [hzy]; exact h1 y (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hCaseE4 : ∀ (p q z : Fin K.n),
            ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) →
            z ≠ a → z ≠ b →
            K.isSimplexOf {p, z} →
            let e₁ : Finset (Fin K'.n) := {p.castSucc, z.castSucc}
            let lkEdges := (K'.tets.filter (fun t => decide (e₁ ⊆ tetFinset t))).map
              (fun t => tetFinset t \ e₁)
            let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
            IsSimpleGraphConn lkVerts lkEdges ∧
            ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e₁ ⊆ f) →
              (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
            ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e₁ ⊆ f) →
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
          intro p q z hpq hza hzb hSimp_pz
          have hpz : p ≠ z := by rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hza.symm; exact hzb.symm]
          have hpq_ne : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
          have hzq_ne : z ≠ q := by rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
          have he₁_im : ({p, z} : Finset (Fin K.n)).image (phiBisect q) = {p.castSucc, z.castSucc} := by
            simp [phiBisect, hpq_ne, hzq_ne]
          refine hTransportEdgeLk {p, z} {p.castSucc, z.castSucc} (phiBisect q)
            (hphi_inj q) (Finset.card_pair hpz) hSimp_pz ?_ ?_
          · rw [hLkStepEq]
            refine hFlatSingleMap K.tets _ _ (fun t => tetFinset t \ {p, z})
              (Finset.image (phiBisect q)) ?_
            intro t _
            by_cases hsub : ({p, z} : Finset (Fin K.n)) ⊆ tetFinset t
            · rw [if_pos (decide_eq_true hsub)]
              have hp_t : p ∈ tetFinset t := hsub (Finset.mem_insert_self _ _)
              have hz_t : z ∈ tetFinset t :=
                hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              by_cases hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t
              · rw [hEmit_split t hsp]
                rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have h_ta : ({p.castSucc, z.castSucc} : Finset (Fin K'.n)) ⊆
                      tetFinset (mapTet4 (phiBisect q) t) := by
                    rw [← he₁_im, htet_map]; exact Finset.image_subset_image hsub
                  have h_tb : ¬ (({p.castSucc, z.castSucc} : Finset (Fin K'.n)) ⊆
                      tetFinset (mapTet4 (phiBisect p) t)) := by
                    intro hs
                    exact ((hmem_phi p t).2 p |>.mp (hs (Finset.mem_insert_self _ _))).2 rfl
                  simp only [List.filter_cons, List.filter_nil, decide_eq_true h_ta,
                    decide_eq_false h_tb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
                  congr 1
                  rw [htet_map, ← he₁_im, Finset.image_sdiff _ _ (hphi_inj q)]
                · have h_ta : ¬ (({p.castSucc, z.castSucc} : Finset (Fin K'.n)) ⊆
                      tetFinset (mapTet4 (phiBisect p) t)) := by
                    intro hs
                    exact ((hmem_phi p t).2 p |>.mp (hs (Finset.mem_insert_self _ _))).2 rfl
                  have h_tb : ({p.castSucc, z.castSucc} : Finset (Fin K'.n)) ⊆
                      tetFinset (mapTet4 (phiBisect q) t) := by
                    rw [← he₁_im, htet_map]; exact Finset.image_subset_image hsub
                  simp only [List.filter_cons, List.filter_nil, decide_eq_false h_ta,
                    decide_eq_true h_tb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
                  congr 1
                  rw [htet_map, ← he₁_im, Finset.image_sdiff _ _ (hphi_inj q)]
              · rw [hEmit_unsplit t hsp]
                have hq_not : q ∉ tetFinset t := by
                  intro hq_t
                  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hsp ⟨hp_t, hq_t⟩
                  · exact hsp ⟨hq_t, hp_t⟩
                have h_tc : ({p.castSucc, z.castSucc} : Finset (Fin K'.n)) ⊆
                    tetFinset (mapTet4 Fin.castSucc t) := by
                  intro v hv
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl
                  · exact (hmem_cast t).2 p |>.mpr hp_t
                  · exact (hmem_cast t).2 z |>.mpr hz_t
                simp only [List.filter_cons, List.filter_nil, decide_eq_true h_tc, ↓reduceIte,
                  List.map_cons, List.map_nil]
                congr 1
                have hIm_eq : (tetFinset t).image Fin.castSucc = (tetFinset t).image (phiBisect q) := by
                  refine Finset.image_congr fun i hi => ?_
                  have hiq : i ≠ q := fun he => hq_not (he ▸ hi)
                  simp [phiBisect, hiq]
                rw [htet_map, hIm_eq, ← he₁_im, Finset.image_sdiff _ _ (hphi_inj q)]
            · rw [if_neg (by simpa only [decide_eq_true_eq] using hsub)]
              have hnil : (stellarBisectEmitTet a b t).filter
                  (fun t' => decide (({p.castSucc, z.castSucc} : Finset (Fin K'.n)) ⊆
                    tetFinset t')) = [] := by
                rw [List.filter_eq_nil_iff]
                intro t' ht'
                simp only [decide_eq_true_eq]
                intro hs
                apply hsub
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · exact (hEmit_props t t' ht').1 u (hs (Finset.mem_insert_self _ _))
                · exact (hEmit_props t t' ht').1 u
                    (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              rw [hnil, List.map_nil]
          · constructor
            · rintro ⟨f', hBf', hsub'⟩
              rcases (hBdryFace_iff f').mp hBf' with
                ⟨f₀, hBf₀, _, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, rfl⟩
              · refine ⟨f₀, hBf₀, ?_⟩
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · rcases Finset.mem_image.mp (hsub' (Finset.mem_insert_self _ _)) with ⟨j, hj, hje⟩
                  exact Fin.castSucc_injective K.n hje ▸ hj
                · rcases Finset.mem_image.mp
                    (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨j, hj, hje⟩
                  exact Fin.castSucc_injective K.n hje ▸ hj
              · refine ⟨F₀, hBF₀, ?_⟩
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
                · rcases Finset.mem_image.mp
                    (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨j, hj, hje⟩
                  dsimp only [phiBisect] at hje
                  by_cases hjb : j = b
                  · simp only [hjb, ↓reduceIte] at hje
                    exact absurd hje.symm (Fin.castSucc_ne_last u)
                  · simp only [hjb, ↓reduceIte] at hje
                    exact Fin.castSucc_injective K.n hje ▸ hj
              · refine ⟨F₀, hBF₀, ?_⟩
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
                · rcases Finset.mem_image.mp
                    (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨j, hj, hje⟩
                  dsimp only [phiBisect] at hje
                  by_cases hja : j = a
                  · simp only [hja, ↓reduceIte] at hje
                    exact absurd hje.symm (Fin.castSucc_ne_last u)
                  · simp only [hja, ↓reduceIte] at hje
                    exact Fin.castSucc_injective K.n hje ▸ hj
            · rintro ⟨f₀, hBf₀, hsub₀⟩
              by_cases hab_f₀ : a ∈ f₀ ∧ b ∈ f₀
              · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · refine ⟨f₀.image (phiBisect q),
                    (hBdryFace_iff _).mpr (Or.inr (Or.inl ⟨f₀, hBf₀, hab_f₀.1, hab_f₀.2, rfl⟩)), ?_⟩
                  rw [← he₁_im]; exact Finset.image_subset_image hsub₀
                · refine ⟨f₀.image (phiBisect q),
                    (hBdryFace_iff _).mpr (Or.inr (Or.inr ⟨f₀, hBf₀, hab_f₀.1, hab_f₀.2, rfl⟩)), ?_⟩
                  rw [← he₁_im]; exact Finset.image_subset_image hsub₀
              · refine ⟨f₀.image Fin.castSucc,
                  (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hBf₀, hab_f₀, rfl⟩), ?_⟩
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_image_of_mem _ (hsub₀ (Finset.mem_insert_self _ _))
                · exact Finset.mem_image_of_mem _
                    (hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        by_cases hxa : x = a
        · subst x
          have hyb : y ≠ b := fun he => hnot_ab_xy ⟨by simp, by simp [he]⟩
          dsimp only
          rw [he'_eq]
          exact hCaseE4 a b y (Or.inl ⟨rfl, rfl⟩) (Ne.symm hxy) hyb hSimp_xy
        · by_cases hxb : x = b
          · subst x
            have hya : y ≠ a := fun he => hnot_ab_xy ⟨by simp [he], by simp⟩
            dsimp only
            rw [he'_eq]
            exact hCaseE4 b a y (Or.inr ⟨rfl, rfl⟩) hya (Ne.symm hxy) hSimp_xy
          · by_cases hya : y = a
            · subst y
              have he'_comm : ({x.castSucc, a.castSucc} : Finset (Fin K'.n)) =
                  {a.castSucc, x.castSucc} := Finset.pair_comm _ _
              dsimp only
              rw [he'_eq, he'_comm]
              have hSimp_ax : K.isSimplexOf {a, x} := by rwa [Finset.pair_comm] at hSimp_xy
              exact hCaseE4 a b x (Or.inl ⟨rfl, rfl⟩) hxa hxb hSimp_ax
            · by_cases hyb : y = b
              · subst y
                have he'_comm : ({x.castSucc, b.castSucc} : Finset (Fin K'.n)) =
                    {b.castSucc, x.castSucc} := Finset.pair_comm _ _
                dsimp only
                rw [he'_eq, he'_comm]
                have hSimp_bx : K.isSimplexOf {b, x} := by rwa [Finset.pair_comm] at hSimp_xy
                exact hCaseE4 b a x (Or.inr ⟨rfl, rfl⟩) hxa hxb hSimp_bx
              · rw [he'_eq]
                let e₀ : Finset (Fin K.n) := {x, y}
                let e₁ : Finset (Fin K'.n) := {x.castSucc, y.castSucc}
                have hc2_xy : e₀.card = 2 := Finset.card_pair hxy
                have hBdry_E3 : (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ e₁ ⊆ f') ↔
                    (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ e₀ ⊆ f₀) := by
                  constructor
                  · rintro ⟨f', hBf', hsub'⟩
                    rcases (hBdryFace_iff f').mp hBf' with
                      ⟨f₀, hBf₀, _, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, rfl⟩
                    · refine ⟨f₀, hBf₀, ?_⟩
                      intro u hu
                      simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl
                      · rcases Finset.mem_image.mp (hsub' (Finset.mem_insert_self _ _)) with ⟨j, hj, hje⟩
                        exact Fin.castSucc_injective K.n hje ▸ hj
                      · rcases Finset.mem_image.mp
                          (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨j, hj, hje⟩
                        exact Fin.castSucc_injective K.n hje ▸ hj
                    · exfalso
                      have hxF : x ∈ F₀ := by
                        rcases Finset.mem_image.mp (hsub' (Finset.mem_insert_self _ _)) with ⟨j, hj, hje⟩
                        dsimp only [phiBisect] at hje
                        by_cases hjb : j = b
                        · simp only [hjb, ↓reduceIte] at hje
                          exact absurd hje.symm (Fin.castSucc_ne_last x)
                        · simp only [hjb, ↓reduceIte] at hje
                          exact Fin.castSucc_injective K.n hje ▸ hj
                      have hyF : y ∈ F₀ := by
                        rcases Finset.mem_image.mp
                          (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨j, hj, hje⟩
                        dsimp only [phiBisect] at hje
                        by_cases hjb : j = b
                        · simp only [hjb, ↓reduceIte] at hje
                          exact absurd hje.symm (Fin.castSucc_ne_last y)
                        · simp only [hjb, ↓reduceIte] at hje
                          exact Fin.castSucc_injective K.n hje ▸ hj
                      have h4 : ({a, b, x, y} : Finset (Fin K.n)).card = 4 := by
                        have h1 : a ∉ ({b, x, y} : Finset (Fin K.n)) := by
                          simp [hab, Ne.symm hxa, Ne.symm hya]
                        have h2 : b ∉ ({x, y} : Finset (Fin K.n)) := by
                          simp [Ne.symm hxb, Ne.symm hyb]
                        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                          Finset.card_pair hxy]
                      have hsub4 : ({a, b, x, y} : Finset (Fin K.n)) ⊆ F₀ := by
                        intro z hz
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl | rfl | rfl <;> assumption
                      have hle := Finset.card_le_card hsub4
                      rw [h4, hBF₀.1] at hle
                      omega
                    · exfalso
                      have hxF : x ∈ F₀ := by
                        rcases Finset.mem_image.mp (hsub' (Finset.mem_insert_self _ _)) with ⟨j, hj, hje⟩
                        dsimp only [phiBisect] at hje
                        by_cases hja : j = a
                        · simp only [hja, ↓reduceIte] at hje
                          exact absurd hje.symm (Fin.castSucc_ne_last x)
                        · simp only [hja, ↓reduceIte] at hje
                          exact Fin.castSucc_injective K.n hje ▸ hj
                      have hyF : y ∈ F₀ := by
                        rcases Finset.mem_image.mp
                          (hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨j, hj, hje⟩
                        dsimp only [phiBisect] at hje
                        by_cases hja : j = a
                        · simp only [hja, ↓reduceIte] at hje
                          exact absurd hje.symm (Fin.castSucc_ne_last y)
                        · simp only [hja, ↓reduceIte] at hje
                          exact Fin.castSucc_injective K.n hje ▸ hj
                      have h4 : ({a, b, x, y} : Finset (Fin K.n)).card = 4 := by
                        have h1 : a ∉ ({b, x, y} : Finset (Fin K.n)) := by
                          simp [hab, Ne.symm hxa, Ne.symm hya]
                        have h2 : b ∉ ({x, y} : Finset (Fin K.n)) := by
                          simp [Ne.symm hxb, Ne.symm hyb]
                        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                          Finset.card_pair hxy]
                      have hsub4 : ({a, b, x, y} : Finset (Fin K.n)) ⊆ F₀ := by
                        intro z hz
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl | rfl | rfl <;> assumption
                      have hle := Finset.card_le_card hsub4
                      rw [h4, hBF₀.1] at hle
                      omega
                  · rintro ⟨f₀, hBf₀, hsub₀⟩
                    have hnot_ab_f₀ : ¬ (a ∈ f₀ ∧ b ∈ f₀) := by
                      rintro ⟨haF, hbF⟩
                      have hxF : x ∈ f₀ := hsub₀ (Finset.mem_insert_self _ _)
                      have hyF : y ∈ f₀ := hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                      have h4 : ({a, b, x, y} : Finset (Fin K.n)).card = 4 := by
                        have h1 : a ∉ ({b, x, y} : Finset (Fin K.n)) := by
                          simp [hab, Ne.symm hxa, Ne.symm hya]
                        have h2 : b ∉ ({x, y} : Finset (Fin K.n)) := by
                          simp [Ne.symm hxb, Ne.symm hyb]
                        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                          Finset.card_pair hxy]
                      have hsub4 : ({a, b, x, y} : Finset (Fin K.n)) ⊆ f₀ := by
                        intro z hz
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl | rfl | rfl <;> assumption
                      have hle := Finset.card_le_card hsub4
                      rw [h4, hBf₀.1] at hle
                      omega
                    refine ⟨f₀.image Fin.castSucc,
                      (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hBf₀, hnot_ab_f₀, rfl⟩), ?_⟩
                    intro v hv
                    simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact Finset.mem_image_of_mem _ (hsub₀ (Finset.mem_insert_self _ _))
                    · exact Finset.mem_image_of_mem _
                        (hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                let L₀ := (K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map
                  (fun t => tetFinset t \ e₀)
                let subFn : Finset (Fin K.n) → List (Finset (Fin K'.n)) := fun s =>
                  if decide (s = {a, b}) then [{a.castSucc, m}, {b.castSucc, m}]
                  else [s.image Fin.castSucc]
                have hL'_E3 :
                    (K'.tets.filter (fun t' => decide (e₁ ⊆ tetFinset t'))).map
                      (fun t' => tetFinset t' \ e₁) =
                    L₀.flatMap subFn := by
                  rw [hLkStepEq]
                  have hAux : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
                      (∀ t ∈ L, t ∈ K.tets) →
                      L.flatMap (fun t =>
                        ((stellarBisectEmitTet a b t).filter
                          (fun t' => decide (e₁ ⊆ tetFinset t'))).map
                          (fun t' => tetFinset t' \ e₁)) =
                      ((L.filter (fun t => decide (e₀ ⊆ tetFinset t))).map
                        (fun t => tetFinset t \ e₀)).flatMap subFn := by
                    intro L hLK
                    induction L with
                    | nil => simp
                    | cons t rest ih =>
                      rw [List.flatMap_cons, ih (fun z hz => hLK z (List.mem_cons_of_mem _ hz)),
                        List.filter_cons]
                      have htK := hLK t List.mem_cons_self
                      by_cases hsub : e₀ ⊆ tetFinset t
                      · rw [if_pos (decide_eq_true hsub), List.map_cons, List.flatMap_cons]
                        have hx_t : x ∈ tetFinset t := hsub (Finset.mem_insert_self _ _)
                        have hy_t : y ∈ tetFinset t :=
                          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                        by_cases hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t
                        · have hs_eq : tetFinset t \ e₀ = {a, b} := by
                            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                            · intro z hz
                              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                              rcases hz with rfl | rfl
                              · exact Finset.mem_sdiff.mpr ⟨hsp.1, by simp [e₀, Ne.symm hxa, Ne.symm hya]⟩
                              · exact Finset.mem_sdiff.mpr ⟨hsp.2, by simp [e₀, Ne.symm hxb, Ne.symm hyb]⟩
                            · rw [Finset.card_sdiff_of_subset hsub, hTetCard4 t htK, hc2_xy, hc2_ab]
                          have htet_eq : tetFinset t = {a, b, x, y} := by
                            ext z
                            constructor
                            · intro hz
                              by_cases hze : z ∈ e₀
                              · simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hze
                                rcases hze with rfl | rfl <;> simp
                              · have hzs : z ∈ tetFinset t \ e₀ := Finset.mem_sdiff.mpr ⟨hz, hze⟩
                                rw [hs_eq] at hzs
                                simp only [Finset.mem_insert, Finset.mem_singleton] at hzs
                                rcases hzs with rfl | rfl <;> simp
                            · intro hz
                              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                              rcases hz with rfl | rfl | rfl | rfl
                              · exact hsp.1
                              · exact hsp.2
                              · exact hx_t
                              · exact hy_t
                          rw [hEmit_split t hsp]
                          have h_ta : e₁ ⊆ tetFinset (mapTet4 (phiBisect b) t) := by
                            intro v hv
                            simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hv
                            rcases hv with rfl | rfl
                            · exact (hmem_phi b t).2 x |>.mpr ⟨hx_t, hxb⟩
                            · exact (hmem_phi b t).2 y |>.mpr ⟨hy_t, hyb⟩
                          have h_tb : e₁ ⊆ tetFinset (mapTet4 (phiBisect a) t) := by
                            intro v hv
                            simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hv
                            rcases hv with rfl | rfl
                            · exact (hmem_phi a t).2 x |>.mpr ⟨hx_t, hxa⟩
                            · exact (hmem_phi a t).2 y |>.mpr ⟨hy_t, hya⟩
                          simp only [List.filter_cons, List.filter_nil, decide_eq_true h_ta,
                            decide_eq_true h_tb, ↓reduceIte, List.map_cons, List.map_nil, subFn,
                            hs_eq, decide_true, List.cons_append, List.nil_append]
                          congr 1
                          · ext v
                            refine Fin.lastCases ?_ ?_ v
                            · simp only [m, Finset.mem_sdiff, (hmem_phi b t).1, e₁,
                                Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
                              exact ⟨hsp.2, not_or.mpr
                                ⟨(Fin.castSucc_ne_last x).symm, (Fin.castSucc_ne_last y).symm⟩⟩
                            · intro i
                              simp only [m, Finset.mem_sdiff, (hmem_phi b t).2 i, htet_eq, e₁,
                                Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj,
                                Fin.castSucc_ne_last, or_false]
                              constructor
                              · rintro ⟨⟨rfl | rfl | rfl | rfl, hib⟩, hxy_not⟩
                                · rfl
                                · exact absurd rfl hib
                                · exact absurd (Or.inl rfl) hxy_not
                                · exact absurd (Or.inr rfl) hxy_not
                              · rintro rfl
                                exact ⟨⟨Or.inl rfl, hab⟩, not_or.mpr ⟨Ne.symm hxa, Ne.symm hya⟩⟩
                          · congr 1
                            ext v
                            refine Fin.lastCases ?_ ?_ v
                            · simp only [m, Finset.mem_sdiff, (hmem_phi a t).1, e₁,
                                Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
                              exact ⟨hsp.1, not_or.mpr
                                ⟨(Fin.castSucc_ne_last x).symm, (Fin.castSucc_ne_last y).symm⟩⟩
                            · intro i
                              simp only [m, Finset.mem_sdiff, (hmem_phi a t).2 i, htet_eq, e₁,
                                Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj,
                                Fin.castSucc_ne_last, or_false]
                              constructor
                              · rintro ⟨⟨rfl | rfl | rfl | rfl, hia⟩, hxy_not⟩
                                · exact absurd rfl hia
                                · rfl
                                · exact absurd (Or.inl rfl) hxy_not
                                · exact absurd (Or.inr rfl) hxy_not
                              · rintro rfl
                                exact ⟨⟨Or.inr (Or.inl rfl), hab.symm⟩,
                                  not_or.mpr ⟨Ne.symm hxb, Ne.symm hyb⟩⟩
                        · have hs_ne : tetFinset t \ e₀ ≠ {a, b} := by
                            intro heq
                            apply hsp
                            have ha_s : a ∈ tetFinset t \ e₀ := heq ▸ Finset.mem_insert_self _ _
                            have hb_s : b ∈ tetFinset t \ e₀ :=
                              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                            exact ⟨(Finset.mem_sdiff.mp ha_s).1, (Finset.mem_sdiff.mp hb_s).1⟩
                          rw [hEmit_unsplit t hsp]
                          have h_tc : e₁ ⊆ tetFinset (mapTet4 Fin.castSucc t) := by
                            intro v hv
                            simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hv
                            rcases hv with rfl | rfl
                            · exact (hmem_cast t).2 x |>.mpr hx_t
                            · exact (hmem_cast t).2 y |>.mpr hy_t
                          have he₁_im : e₀.image Fin.castSucc = e₁ := by simp [e₀, e₁]
                          simp only [List.filter_cons, List.filter_nil, decide_eq_true h_tc,
                            ↓reduceIte, List.map_cons, List.map_nil, subFn,
                            decide_eq_false hs_ne, Bool.false_eq_true, List.cons_append,
                            List.nil_append]
                          congr 1
                          rw [htet_map, ← he₁_im, Finset.image_sdiff _ _ (Fin.castSucc_injective K.n)]
                      · rw [if_neg (by simpa only [decide_eq_true_eq] using hsub)]
                        have hnil : (stellarBisectEmitTet a b t).filter
                            (fun t' => decide (e₁ ⊆ tetFinset t')) = [] := by
                          rw [List.filter_eq_nil_iff]
                          intro t' ht'
                          simp only [decide_eq_true_eq]
                          intro hs
                          apply hsub
                          intro z hz
                          simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with hzx | hzy
                          · rw [hzx]; exact (hEmit_props t t' ht').1 x (hs (Finset.mem_insert_self _ _))
                          · rw [hzy]; exact (hEmit_props t t' ht').1 y
                              (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                        rw [hnil, List.map_nil, List.nil_append]
                  exact hAux K.tets (fun _ h => h)
                by_cases hab_L₀ : ({a, b} : Finset (Fin K.n)) ∈ L₀
                · obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hEdge_lk e₀ hc2_xy hSimp_xy
                  let V₀ := Finset.univ.filter (fun u : Fin K.n => ∃ s ∈ L₀, u ∈ s)
                  let L' := L₀.flatMap subFn
                  let V' := Finset.univ.filter (fun u : Fin K'.n => ∃ s' ∈ L', u ∈ s')
                  dsimp only
                  rw [hL'_E3]
                  have hL₀_nodup : L₀.Nodup := by
                    have hFN : ((K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map
                        tetFinset).Nodup :=
                      hTets_nodup.sublist ((List.filter_sublist).map tetFinset)
                    have hFiltN : (K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).Nodup :=
                      List.Nodup.of_map tetFinset hFN
                    rw [List.nodup_map_iff_inj_on hFiltN]
                    rw [List.nodup_map_iff_inj_on hFiltN] at hFN
                    intro t₁ ht₁ t₂ ht₂ heq_s
                    refine hFN t₁ ht₁ t₂ ht₂ ?_
                    have hs₁ : e₀ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
                    have hs₂ : e₀ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
                    rw [← Finset.sdiff_union_of_subset hs₁, ← Finset.sdiff_union_of_subset hs₂, heq_s]
                  have hCount_ab : (L₀.filter (fun s => decide (s = {a, b}))).length = 1 := by
                    have hAux : ∀ (L : List (Finset (Fin K.n))), L.Nodup →
                        ({a, b} : Finset (Fin K.n)) ∈ L →
                        (L.filter (fun s => decide (s = {a, b}))).length = 1 := by
                      intro L hN hM
                      induction L with
                      | nil => simp at hM
                      | cons s rest ih =>
                        rw [List.nodup_cons] at hN
                        rw [List.mem_cons] at hM
                        rcases hM with rfl | hM_r
                        · have hE : rest.filter (fun t => decide (t = {a, b})) = [] := by
                            rw [List.filter_eq_nil_iff]
                            intro t ht
                            simp only [decide_eq_true_eq]
                            intro he; subst t; exact hN.1 ht
                          rw [List.filter_cons, if_pos (decide_eq_true rfl), hE]; rfl
                        · have hs_ne : s ≠ {a, b} := fun he => hN.1 (he ▸ hM_r)
                          rw [List.filter_cons, if_neg (by simpa only [decide_eq_true_eq] using hs_ne)]
                          exact ih hN.2 hM_r
                    exact hAux L₀ hL₀_nodup hab_L₀
                  have hDeg_cast : ∀ (i : Fin K.n),
                      (L'.filter (fun s' => decide (i.castSucc ∈ s'))).length =
                        (L₀.filter (fun s => decide (i ∈ s))).length := by
                    intro i
                    have h1 := hFlatFilterLen L₀ subFn
                      (fun s' => decide (i.castSucc ∈ s'))
                      (fun s => decide (i ∈ s)) 1 ?_
                    · simpa only [one_mul] using h1
                    · intro s _
                      dsimp only [subFn]
                      by_cases hs : s = {a, b}
                      · subst s
                        simp only [decide_true, ↓reduceIte]
                        by_cases hia : i = a
                        · subst i
                          have ha'b' : a.castSucc ≠ b.castSucc :=
                            fun h => hab (Fin.castSucc_injective K.n h)
                          simp [m, ha'b']
                        · by_cases hib : i = b
                          · subst i
                            have hb'a' : b.castSucc ≠ a.castSucc :=
                              fun h => hab.symm (Fin.castSucc_injective K.n h)
                            simp [m, hb'a']
                          · simp [m, hia, hib]
                      · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte,
                          List.filter_cons, List.filter_nil]
                        by_cases hi : i ∈ s
                        · have hi' : i.castSucc ∈ s.image Fin.castSucc :=
                            Finset.mem_image_of_mem _ hi
                          simp [hi, hi']
                        · have hi' : i.castSucc ∉ s.image Fin.castSucc := by
                            intro h; rcases Finset.mem_image.mp h with ⟨j, hj, hje⟩
                            exact hi (Fin.castSucc_injective K.n hje ▸ hj)
                          simp [hi, hi']
                  have hDeg_m : (L'.filter (fun s' => decide (m ∈ s'))).length = 2 := by
                    have h1 := hFlatFilterLen L₀ subFn
                      (fun s' => decide (m ∈ s'))
                      (fun s => decide (s = {a, b})) 2 ?_
                    · rw [h1, hCount_ab]
                    · intro s _
                      dsimp only [subFn]
                      by_cases hs : s = {a, b}
                      · subst s; simp [m]
                      · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte,
                          List.filter_cons, List.filter_nil]
                        have hm_not : m ∉ s.image Fin.castSucc := by
                          intro h; rcases Finset.mem_image.mp h with ⟨j, _, hje⟩
                          exact Fin.castSucc_ne_last j hje
                        simp [hm_not]
                  have hV'_eq : V' = insert m (V₀.image Fin.castSucc) := by
                    ext u'
                    refine Fin.lastCases ?_ ?_ u'
                    · simp only [m, V', L', Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_insert, true_or, iff_true, List.mem_flatMap]
                      refine ⟨{a.castSucc, m}, ⟨{a, b}, hab_L₀, ?_⟩, by simp [m]⟩
                      simp [subFn]
                    · intro i
                      have him : i.castSucc ≠ m := Fin.castSucc_ne_last i
                      simp only [V', V₀, L', Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_insert, him, false_or, Finset.mem_image,
                        Fin.castSucc_inj, exists_eq_right, List.mem_flatMap]
                      constructor
                      · rintro ⟨s', ⟨s, hs, hs'⟩, hi'⟩
                        refine ⟨s, hs, ?_⟩
                        dsimp only [subFn] at hs'
                        by_cases hs_ab : s = {a, b}
                        · subst s
                          simp only [decide_true, ↓reduceIte, List.mem_cons,
                            List.not_mem_nil, or_false] at hs'
                          rcases hs' with rfl | rfl
                          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj,
                              him, or_false] at hi'
                            simp [hi']
                          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj,
                              him, or_false] at hi'
                            simp [hi']
                        · simp only [decide_eq_false hs_ab, Bool.false_eq_true, ↓reduceIte,
                            List.mem_singleton] at hs'
                          subst s'
                          rcases Finset.mem_image.mp hi' with ⟨j, hj, hje⟩
                          exact Fin.castSucc_injective K.n hje ▸ hj
                      · rintro ⟨s, hs, hi⟩
                        by_cases hs_ab : s = {a, b}
                        · subst s
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                          rcases hi with hia | hib
                          · rw [hia]
                            exact ⟨{a.castSucc, m}, ⟨{a, b}, hs, by simp [subFn]⟩, by simp⟩
                          · rw [hib]
                            exact ⟨{b.castSucc, m}, ⟨{a, b}, hs, by simp [subFn]⟩, by simp⟩
                        · exact ⟨s.image Fin.castSucc, ⟨s, hs, by simp [subFn, hs_ab]⟩,
                            Finset.mem_image_of_mem _ hi⟩
                  have hStepAM : Relation.ReflTransGen (fun p q => ∃ s' ∈ L', p ∈ s' ∧ q ∈ s')
                      a.castSucc m :=
                    Relation.ReflTransGen.single ⟨{a.castSucc, m},
                      List.mem_flatMap.mpr ⟨{a, b}, hab_L₀, by simp [subFn]⟩, by simp, by simp⟩
                  have hStepMA : Relation.ReflTransGen (fun p q => ∃ s' ∈ L', p ∈ s' ∧ q ∈ s')
                      m a.castSucc :=
                    Relation.ReflTransGen.single ⟨{a.castSucc, m},
                      List.mem_flatMap.mpr ⟨{a, b}, hab_L₀, by simp [subFn]⟩, by simp, by simp⟩
                  have hStepBM : Relation.ReflTransGen (fun p q => ∃ s' ∈ L', p ∈ s' ∧ q ∈ s')
                      b.castSucc m :=
                    Relation.ReflTransGen.single ⟨{b.castSucc, m},
                      List.mem_flatMap.mpr ⟨{a, b}, hab_L₀, by simp [subFn]⟩, by simp, by simp⟩
                  have hStepMB : Relation.ReflTransGen (fun p q => ∃ s' ∈ L', p ∈ s' ∧ q ∈ s')
                      m b.castSucc :=
                    Relation.ReflTransGen.single ⟨{b.castSucc, m},
                      List.mem_flatMap.mpr ⟨{a, b}, hab_L₀, by simp [subFn]⟩, by simp, by simp⟩
                  have hLiftWalk : ∀ (u v : Fin K.n),
                      Relation.ReflTransGen (fun p q => ∃ s ∈ L₀, p ∈ s ∧ q ∈ s) u v →
                      Relation.ReflTransGen (fun p q => ∃ s' ∈ L', p ∈ s' ∧ q ∈ s')
                        u.castSucc v.castSucc := by
                    intro u v hW
                    induction hW using Relation.ReflTransGen.head_induction_on with
                    | refl => exact Relation.ReflTransGen.refl
                    | head hst _ ih =>
                      rcases hst with ⟨s, hs, hp_s, hq_s⟩
                      by_cases hs_ab : s = {a, b}
                      · subst s
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_s hq_s
                        refine Relation.ReflTransGen.trans ?_ ih
                        rcases hp_s with hp_a | hp_b <;> rcases hq_s with hq_a | hq_b
                        · rw [hp_a, hq_a]
                        · rw [hp_a, hq_b]; exact hStepAM.trans hStepMB
                        · rw [hp_b, hq_a]; exact hStepBM.trans hStepMA
                        · rw [hp_b, hq_b]
                      · refine Relation.ReflTransGen.head ?_ ih
                        exact ⟨s.image Fin.castSucc,
                          List.mem_flatMap.mpr ⟨s, hs, by simp [subFn, hs_ab]⟩,
                          Finset.mem_image_of_mem _ hp_s, Finset.mem_image_of_mem _ hq_s⟩
                  have ha_V₀ : a ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    {a, b}, hab_L₀, Finset.mem_insert_self _ _⟩
                  have hToA' : ∀ u' ∈ V',
                      Relation.ReflTransGen (fun p q => ∃ s' ∈ L', p ∈ s' ∧ q ∈ s') u' a.castSucc ∧
                      Relation.ReflTransGen (fun p q => ∃ s' ∈ L', p ∈ s' ∧ q ∈ s') a.castSucc u' := by
                    intro u' hu'
                    rw [hV'_eq] at hu'
                    simp only [Finset.mem_insert, Finset.mem_image] at hu'
                    rcases hu' with rfl | ⟨i, hi, rfl⟩
                    · exact ⟨hStepMA, hStepAM⟩
                    · exact ⟨hLiftWalk i a (hConn₀.2 i hi a ha_V₀),
                        hLiftWalk a i (hConn₀.2 a ha_V₀ i hi)⟩
                  refine ⟨⟨by change V'.Nonempty; rw [hV'_eq]; exact Finset.insert_nonempty _ _,
                    fun u' hu' v' hv' => (hToA' u' hu').1.trans (hToA' v' hv').2⟩, ?_, ?_⟩
                  · intro hB'
                    obtain ⟨hCard2, hDeg12⟩ := hBdry₀ (hBdry_E3.mp hB')
                    refine ⟨?_, ?_⟩
                    · have hFiltEq :
                          V'.filter (fun u' => (L'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                            (V₀.filter (fun i =>
                              (L₀.filter (fun s => decide (i ∈ s))).length = 1)).image Fin.castSucc := by
                        ext u'
                        refine Fin.lastCases ?_ ?_ u'
                        · simp only [m, Finset.mem_filter, hDeg_m, OfNat.ofNat_ne_one, and_false,
                            Finset.mem_image, Fin.castSucc_ne_last, exists_false]
                        · intro i
                          have him : i.castSucc ≠ m := Fin.castSucc_ne_last i
                          simp only [hV'_eq, Finset.mem_filter, Finset.mem_insert,
                            him, false_or, Finset.mem_image, Fin.castSucc_inj,
                            exists_eq_right, hDeg_cast i]
                      rw [hFiltEq, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n),
                        hCard2]
                    · intro u' hu'
                      change u' ∈ V' at hu'
                      rw [hV'_eq] at hu'
                      simp only [Finset.mem_insert, Finset.mem_image] at hu'
                      rcases hu' with rfl | ⟨i, hi, rfl⟩
                      · right; exact hDeg_m
                      · rw [hDeg_cast i]; exact hDeg12 i hi
                  · intro hnB' u' hu'
                    have hnB₀ : ¬ ∃ f₀, K.isBdryFace f₀ ∧ e₀ ⊆ f₀ := fun h => hnB' (hBdry_E3.mpr h)
                    change u' ∈ V' at hu'
                    rw [hV'_eq] at hu'
                    simp only [Finset.mem_insert, Finset.mem_image] at hu'
                    rcases hu' with rfl | ⟨i, hi, rfl⟩
                    · exact hDeg_m
                    · rw [hDeg_cast i]; exact hInt₀ hnB₀ i hi
                · refine hTransportEdgeLk e₀ e₁ Fin.castSucc
                    (Fin.castSucc_injective K.n) hc2_xy hSimp_xy ?_ hBdry_E3
                  rw [hL'_E3]
                  have hAux : ∀ (L : List (Finset (Fin K.n))),
                      ({a, b} : Finset (Fin K.n)) ∉ L →
                      L.flatMap subFn = L.map (Finset.image Fin.castSucc) := by
                    intro L hnot
                    induction L with
                    | nil => simp
                    | cons s rest ih =>
                      rw [List.mem_cons, not_or] at hnot
                      have hs_ne : s ≠ {a, b} := Ne.symm hnot.1
                      rw [List.flatMap_cons, List.map_cons, ih hnot.2]
                      simp [subFn, hs_ne]
                  exact hAux L₀ hab_L₀
    exact ⟨hV6, hV7, hBdryCarrier_iff, hTetCard4, hBdryFace_iff⟩
  have h_part3 : ∀ (M : Set R3) (K : CombMan3)
      (hValid : IsValidCombMan3 M K)
      (a b : Fin K.n) (lam : ℝ)
      (hab : a ≠ b) (hEdge : K.isSimplexOf {a, b})
      (hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4)
      (hBdryFace_iff : ∀ (f' : Finset (Fin (K.n + 1))),
        (stellarBisectMan K a b lam).isBdryFace f' ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ ¬ (a ∈ f₀ ∧ b ∈ f₀) ∧
            f' = f₀.image Fin.castSucc) ∨
          (∃ F₀ : Finset (Fin K.n), K.isBdryFace F₀ ∧ a ∈ F₀ ∧ b ∈ F₀ ∧
            f' = F₀.image (phiBisect b)) ∨
          (∃ F₀ : Finset (Fin K.n), K.isBdryFace F₀ ∧ a ∈ F₀ ∧ b ∈ F₀ ∧
            f' = F₀.image (phiBisect a))),
      let K' := stellarBisectMan K a b lam
      ∀ v : Fin K'.n,
        let lkTris := (K'.tets.filter (fun t => decide (v ∈ tetFinset t))).map
          (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K'.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
    clear h_part1 h_part2
    intro M K hValid a b lam hab hEdge hTetCard4 hBdryFace_iff K'
    rcases hValid with ⟨_, hTets_nodup, _, _, _, _, hEdge_lk, hVert_lk, _, _, _⟩
    let m : Fin (K.n + 1) := Fin.last K.n
    have htet_map : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
        (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
        tetFinset (mapTet4 φ t) = (tetFinset t).image φ := by
      intro n₁ n₂ φ t
      simp only [tetFinset, mapTet4, Finset.image_insert, Finset.image_singleton]
    have hphi_inj : ∀ (oldV : Fin K.n), Function.Injective (phiBisect oldV) := by
      intro oldV u v huv
      dsimp only [phiBisect] at huv
      by_cases hu : u = oldV <;> by_cases hv : v = oldV
      · rw [hu, hv]
      · simp only [hu, hv, ↓reduceIte] at huv
        exact absurd huv.symm (Fin.castSucc_ne_last v)
      · simp only [hu, hv, ↓reduceIte] at huv
        exact absurd huv (Fin.castSucc_ne_last u)
      · simp only [hu, hv, ↓reduceIte] at huv
        exact Fin.castSucc_injective K.n huv
    have hmem_cast : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        m ∉ tetFinset (mapTet4 Fin.castSucc t) ∧
        ∀ i : Fin K.n, i.castSucc ∈ tetFinset (mapTet4 Fin.castSucc t) ↔ i ∈ tetFinset t := by
      intro t
      rw [htet_map]
      refine ⟨?_, ?_⟩
      · intro h
        rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
        exact Fin.castSucc_ne_last u hu
      · intro i
        exact ⟨fun h => by
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          rwa [← Fin.castSucc_injective K.n heq],
          fun h => Finset.mem_image_of_mem _ h⟩
    have hmem_phi : ∀ (oldV : Fin K.n) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        (m ∈ tetFinset (mapTet4 (phiBisect oldV) t) ↔ oldV ∈ tetFinset t) ∧
        ∀ i : Fin K.n,
          i.castSucc ∈ tetFinset (mapTet4 (phiBisect oldV) t) ↔ (i ∈ tetFinset t ∧ i ≠ oldV) := by
      intro oldV t
      rw [htet_map]
      refine ⟨?_, ?_⟩
      · constructor
        · intro h
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          dsimp only [phiBisect] at heq
          by_cases huo : u = oldV
          · rwa [← huo]
          · simp only [huo, ↓reduceIte] at heq
            exact absurd heq (Fin.castSucc_ne_last u)
        · intro h
          refine Finset.mem_image.mpr ⟨oldV, h, ?_⟩
          simp [phiBisect, m]
      · intro i
        constructor
        · intro h
          rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
          dsimp only [phiBisect] at heq
          by_cases huo : u = oldV
          · simp only [huo, ↓reduceIte] at heq
            exact absurd heq.symm (Fin.castSucc_ne_last i)
          · simp only [huo, ↓reduceIte] at heq
            have hiu : u = i := Fin.castSucc_injective K.n heq
            subst u
            exact ⟨hu, huo⟩
        · rintro ⟨hi, hne⟩
          refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
          simp [phiBisect, hne]
    have hEmit_split : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        a ∈ tetFinset t ∧ b ∈ tetFinset t →
        stellarBisectEmitTet a b t = [mapTet4 (phiBisect b) t, mapTet4 (phiBisect a) t] := by
      intro t h
      unfold stellarBisectEmitTet
      rw [ite_eq_left_iff.mpr fun hn => absurd (decide_eq_true h) hn]
    have hEmit_unsplit : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) →
        stellarBisectEmitTet a b t = [mapTet4 Fin.castSucc t] := by
      intro t h
      unfold stellarBisectEmitTet
      rw [ite_eq_right_iff.mpr fun hp => absurd (of_decide_eq_true hp) h]
    have hEmit_props : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
        t' ∈ stellarBisectEmitTet a b t →
        (∀ i : Fin K.n, i.castSucc ∈ tetFinset t' → i ∈ tetFinset t) ∧
        ¬ (a.castSucc ∈ tetFinset t' ∧ b.castSucc ∈ tetFinset t') ∧
        (m ∈ tetFinset t' → a ∈ tetFinset t ∧ b ∈ tetFinset t) := by
      intro t t' ht'
      by_cases hsplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · rw [hEmit_split t hsplit, List.mem_cons, List.mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · refine ⟨fun i hi => ((hmem_phi b t).2 i |>.mp hi).1, ?_, fun _ => hsplit⟩
          rintro ⟨_, hb'⟩
          exact ((hmem_phi b t).2 b |>.mp hb').2 rfl
        · refine ⟨fun i hi => ((hmem_phi a t).2 i |>.mp hi).1, ?_, fun _ => hsplit⟩
          rintro ⟨ha', _⟩
          exact ((hmem_phi a t).2 a |>.mp ha').2 rfl
      · rw [hEmit_unsplit t hsplit, List.mem_singleton] at ht'
        rcases ht' with rfl
        refine ⟨fun i hi => (hmem_cast t).2 i |>.mp hi, ?_, ?_⟩
        · rintro ⟨ha', hb'⟩
          exact hsplit ⟨(hmem_cast t).2 a |>.mp ha', (hmem_cast t).2 b |>.mp hb'⟩
        · intro hm
          exact absurd hm (hmem_cast t).1
    have hBdry_m : (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ m ∈ f') ↔
        (∃ F₀ : Finset (Fin K.n), K.isBdryFace F₀ ∧ {a, b} ⊆ F₀) := by
      constructor
      · rintro ⟨f', hBf', hm_f⟩
        rcases (hBdryFace_iff f').mp hBf' with
          ⟨f₀, _, _, rfl⟩ | ⟨F₀, hBF₀, haF, hbF, _⟩ | ⟨F₀, hBF₀, haF, hbF, _⟩
        · exfalso
          rcases Finset.mem_image.mp hm_f with ⟨j, _, hj⟩
          exact Fin.castSucc_ne_last j hj
        · refine ⟨F₀, hBF₀, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · refine ⟨F₀, hBF₀, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
      · rintro ⟨F₀, hBF₀, hsub₀⟩
        have haF : a ∈ F₀ := hsub₀ (Finset.mem_insert_self _ _)
        have hbF : b ∈ F₀ := hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact ⟨F₀.image (phiBisect b),
          (hBdryFace_iff _).mpr (Or.inr (Or.inl ⟨F₀, hBF₀, haF, hbF, rfl⟩)),
          Finset.mem_image.mpr ⟨b, hbF, by simp [phiBisect, m]⟩⟩
    have hBdry_cast : ∀ (i : Fin K.n),
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ i.castSucc ∈ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ i ∈ f₀) := by
      intro i
      constructor
      · rintro ⟨f', hBf', hi_f⟩
        rcases (hBdryFace_iff f').mp hBf' with
          ⟨f₀, hBf₀, _, rfl⟩ | ⟨F₀, hBF₀, _, _, rfl⟩ | ⟨F₀, hBF₀, _, _, rfl⟩
        · rcases Finset.mem_image.mp hi_f with ⟨j, hj, hje⟩
          exact ⟨f₀, hBf₀, Fin.castSucc_injective K.n hje ▸ hj⟩
        · rcases Finset.mem_image.mp hi_f with ⟨j, hj, hje⟩
          dsimp only [phiBisect] at hje
          by_cases hjb : j = b
          · simp only [hjb, ↓reduceIte] at hje
            exact absurd hje.symm (Fin.castSucc_ne_last i)
          · simp only [hjb, ↓reduceIte] at hje
            exact ⟨F₀, hBF₀, Fin.castSucc_injective K.n hje ▸ hj⟩
        · rcases Finset.mem_image.mp hi_f with ⟨j, hj, hje⟩
          dsimp only [phiBisect] at hje
          by_cases hja : j = a
          · simp only [hja, ↓reduceIte] at hje
            exact absurd hje.symm (Fin.castSucc_ne_last i)
          · simp only [hja, ↓reduceIte] at hje
            exact ⟨F₀, hBF₀, Fin.castSucc_injective K.n hje ▸ hj⟩
      · rintro ⟨f₀, hBf₀, hi_f₀⟩
        by_cases hab_f₀ : a ∈ f₀ ∧ b ∈ f₀
        · by_cases hib : i = b
          · subst i
            exact ⟨f₀.image (phiBisect a),
              (hBdryFace_iff _).mpr (Or.inr (Or.inr ⟨f₀, hBf₀, hab_f₀.1, hab_f₀.2, rfl⟩)),
              Finset.mem_image.mpr ⟨b, hi_f₀, by simp [phiBisect, hab.symm]⟩⟩
          · exact ⟨f₀.image (phiBisect b),
              (hBdryFace_iff _).mpr (Or.inr (Or.inl ⟨f₀, hBf₀, hab_f₀.1, hab_f₀.2, rfl⟩)),
              Finset.mem_image.mpr ⟨i, hi_f₀, by simp [phiBisect, hib]⟩⟩
        · exact ⟨f₀.image Fin.castSucc,
            (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hBf₀, hab_f₀, rfl⟩),
            Finset.mem_image_of_mem _ hi_f₀⟩
    have hTransportVertLk : ∀ (v₀ : Fin K.n) (v' : Fin K'.n) (φ : Fin K.n → Fin K'.n),
        Function.Injective φ →
        let T₀ := (K.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map
          (fun t => tetFinset t \ {v₀})
        let T' := (K'.tets.filter (fun t => decide (v' ∈ tetFinset t))).map
          (fun t => tetFinset t \ {v'})
        let E' := (Finset.univ : Finset (Finset (Fin K'.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ T', s ⊆ f)
        let V' := Finset.univ.filter (fun u => ∃ f ∈ T', u ∈ f)
        T' = T₀.map (Finset.image φ) →
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ v₀ ∈ f₀)) →
        IsSimpleGraphConn V' T' ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v' ∈ f) →
          (V'.card : ℤ) - (E'.card : ℤ) + (T'.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v' ∈ f) →
          (V'.card : ℤ) - (E'.card : ℤ) + (T'.length : ℤ) = 2) := by
      intro v₀ v' φ hφ T₀ T' E' V' hT_eq hB_iff
      obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hVert_lk v₀
      let E₀ := (Finset.univ : Finset (Finset (Fin K.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ T₀, s ⊆ f)
      let V₀ := Finset.univ.filter (fun u : Fin K.n => ∃ f ∈ T₀, u ∈ f)
      have hV_eq : V' = V₀.image φ := by
        ext u'
        simp only [V', V₀, hT_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨f, hf, rfl⟩, hmem⟩
          rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
        · rintro ⟨u, ⟨f, hf, hu⟩, rfl⟩
          exact ⟨f.image φ, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem _ hu⟩
      have hE_eq : E' = E₀.image (Finset.image φ) := by
        ext s'
        simp only [E', E₀, hT_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨hc2, _, ⟨f, hf, rfl⟩, hsub⟩
          let s := f.filter (fun u => φ u ∈ s')
          have hs_im : s.image φ = s' := by
            ext w
            simp only [s, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨u, ⟨_, hw⟩, rfl⟩; exact hw
            · intro hw
              rcases Finset.mem_image.mp (hsub hw) with ⟨u, hu, rfl⟩
              exact ⟨u, ⟨hu, hw⟩, rfl⟩
          have hs_card : s.card = 2 := by
            rw [← Finset.card_image_of_injective s hφ, hs_im, hc2]
          exact ⟨s, ⟨hs_card, ⟨f, hf, Finset.filter_subset _ _⟩⟩, hs_im⟩
        · rintro ⟨s, ⟨hc2, ⟨f, hf, hsub⟩⟩, rfl⟩
          refine ⟨by rw [Finset.card_image_of_injective s hφ, hc2],
            ⟨f.image φ, ⟨f, hf, rfl⟩, Finset.image_subset_image hsub⟩⟩
      have hCardV : V'.card = V₀.card := by
        rw [hV_eq, Finset.card_image_of_injective _ hφ]
      have hCardE : E'.card = E₀.card := by
        rw [hE_eq, Finset.card_image_of_injective _ (Finset.image_injective hφ)]
      have hLenT : T'.length = T₀.length := by rw [hT_eq, List.length_map]
      have hConn' : IsSimpleGraphConn V' T' := by
        have hLift : ∀ (u w : Fin K.n),
            Relation.ReflTransGen (fun a b => ∃ c ∈ T₀, a ∈ c ∧ b ∈ c) u w →
            Relation.ReflTransGen (fun a b => ∃ c ∈ T', a ∈ c ∧ b ∈ c) (φ u) (φ w) := by
          intro u w hWalk
          induction hWalk using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | head hstep _ ih =>
            rcases hstep with ⟨f, hf, ha_f, hb_f⟩
            refine Relation.ReflTransGen.head ?_ ih
            rw [hT_eq]
            exact ⟨f.image φ, List.mem_map_of_mem hf,
              Finset.mem_image_of_mem _ ha_f, Finset.mem_image_of_mem _ hb_f⟩
        refine ⟨by rw [hV_eq]; exact hConn₀.1.image _, ?_⟩
        intro u' hu' w' hw'
        rw [hV_eq] at hu' hw'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
        exact hLift u w (hConn₀.2 u hu w hw)
      refine ⟨hConn', ?_, ?_⟩
      · intro hB'
        rw [hCardV, hCardE, hLenT]
        exact hBdry₀ (hB_iff.mp hB')
      · intro hnB'
        rw [hCardV, hCardE, hLenT]
        exact hInt₀ (fun h => hnB' (hB_iff.mpr h))
    have hLkTriStepEq : ∀ (v' : Fin K'.n),
        (K'.tets.filter (fun t' => decide (v' ∈ tetFinset t'))).map (fun t' => tetFinset t' \ {v'}) =
          K.tets.flatMap (fun t =>
            ((stellarBisectEmitTet a b t).filter (fun t' => decide (v' ∈ tetFinset t'))).map
              (fun t' => tetFinset t' \ {v'})) := by
      intro v'
      change ((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _ = _
      rw [List.filter_flatMap, List.map_flatMap]
    have hCaseV1 : ∀ (p q : Fin K.n),
        ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) →
        let lkTris := (K'.tets.filter (fun t => decide (p.castSucc ∈ tetFinset t))).map
          (fun t => tetFinset t \ {p.castSucc})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K'.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ p.castSucc ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ p.castSucc ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
      intro p q hpq
      have hpq_ne : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
      have hp_im : ({p} : Finset (Fin K.n)).image (phiBisect q) = {p.castSucc} := by
        simp [phiBisect, hpq_ne]
      refine hTransportVertLk p p.castSucc (phiBisect q) (hphi_inj q) ?_ (hBdry_cast p)
      rw [hLkTriStepEq]
      have hAux : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
          L.flatMap (fun t =>
            ((stellarBisectEmitTet a b t).filter (fun t' => decide (p.castSucc ∈ tetFinset t'))).map
              (fun t' => tetFinset t' \ {p.castSucc})) =
          ((L.filter (fun t => decide (p ∈ tetFinset t))).map
            (fun t => tetFinset t \ {p})).map (Finset.image (phiBisect q)) := by
        intro L
        induction L with
        | nil => simp
        | cons t rest ih =>
          rw [List.flatMap_cons, ih, List.filter_cons]
          by_cases hp_t : p ∈ tetFinset t
          · rw [if_pos (decide_eq_true hp_t), List.map_cons, List.map_cons]
            by_cases hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t
            · rw [hEmit_split t hsp]
              rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have h_ta : p.castSucc ∈ tetFinset (mapTet4 (phiBisect q) t) :=
                  (hmem_phi q t).2 p |>.mpr ⟨hp_t, hpq_ne⟩
                have h_tb : p.castSucc ∉ tetFinset (mapTet4 (phiBisect p) t) :=
                  fun h => ((hmem_phi p t).2 p |>.mp h).2 rfl
                simp only [List.filter_cons, List.filter_nil, decide_eq_true h_ta,
                  decide_eq_false h_tb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
                  List.singleton_append]
                congr 1
                rw [htet_map, ← hp_im, Finset.image_sdiff _ _ (hphi_inj q)]
              · have h_ta : p.castSucc ∉ tetFinset (mapTet4 (phiBisect p) t) :=
                  fun h => ((hmem_phi p t).2 p |>.mp h).2 rfl
                have h_tb : p.castSucc ∈ tetFinset (mapTet4 (phiBisect q) t) :=
                  (hmem_phi q t).2 p |>.mpr ⟨hp_t, hpq_ne⟩
                simp only [List.filter_cons, List.filter_nil, decide_eq_false h_ta,
                  decide_eq_true h_tb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
                  List.singleton_append]
                congr 1
                rw [htet_map, ← hp_im, Finset.image_sdiff _ _ (hphi_inj q)]
            · rw [hEmit_unsplit t hsp]
              have hq_not : q ∉ tetFinset t := by
                intro hq_t
                rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hsp ⟨hp_t, hq_t⟩
                · exact hsp ⟨hq_t, hp_t⟩
              have h_tc : p.castSucc ∈ tetFinset (mapTet4 Fin.castSucc t) :=
                (hmem_cast t).2 p |>.mpr hp_t
              simp only [List.filter_cons, List.filter_nil, decide_eq_true h_tc, ↓reduceIte,
                List.map_cons, List.map_nil, List.singleton_append]
              congr 1
              have hIm_eq : (tetFinset t).image Fin.castSucc = (tetFinset t).image (phiBisect q) := by
                refine Finset.image_congr fun i hi => ?_
                have hiq : i ≠ q := fun he => hq_not (he ▸ hi)
                simp [phiBisect, hiq]
              rw [htet_map, hIm_eq, ← hp_im, Finset.image_sdiff _ _ (hphi_inj q)]
          · rw [if_neg (by simpa only [decide_eq_true_eq] using hp_t)]
            have hnil : (stellarBisectEmitTet a b t).filter
                (fun t' => decide (p.castSucc ∈ tetFinset t')) = [] := by
              rw [List.filter_eq_nil_iff]
              intro t' ht'
              simp only [decide_eq_true_eq]
              exact fun hp' => hp_t ((hEmit_props t t' ht').1 p hp')
            rw [hnil, List.map_nil, List.nil_append]
      exact hAux K.tets
    intro v
    refine Fin.lastCases ?_ ?_ v
    · let e_ab : Finset (Fin K.n) := {a, b}
      have hc2_ab : e_ab.card = 2 := Finset.card_pair hab
      obtain ⟨_, hBdry_ab, hInt_ab⟩ := hEdge_lk e_ab hc2_ab hEdge
      let L_E := (K.tets.filter (fun t => decide (e_ab ⊆ tetFinset t))).map
        (fun t => tetFinset t \ e_ab)
      let L_V := Finset.univ.filter (fun u : Fin K.n => ∃ s ∈ L_E, u ∈ s)
      let suspStep : Finset (Fin K.n) → List (Finset (Fin K'.n)) := fun s =>
        [insert a.castSucc (s.image Fin.castSucc), insert b.castSucc (s.image Fin.castSucc)]
      have hTris_m :
          (K'.tets.filter (fun t' => decide (m ∈ tetFinset t'))).map
            (fun t' => tetFinset t' \ {m}) =
          L_E.flatMap suspStep := by
        rw [hLkTriStepEq]
        have hAux : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
            L.flatMap (fun t =>
              ((stellarBisectEmitTet a b t).filter (fun t' => decide (m ∈ tetFinset t'))).map
                (fun t' => tetFinset t' \ {m})) =
            ((L.filter (fun t => decide (e_ab ⊆ tetFinset t))).map
              (fun t => tetFinset t \ e_ab)).flatMap suspStep := by
          intro L
          induction L with
          | nil => simp
          | cons t rest ih =>
            rw [List.flatMap_cons, ih, List.filter_cons]
            by_cases hsub : e_ab ⊆ tetFinset t
            · rw [if_pos (decide_eq_true hsub), List.map_cons, List.flatMap_cons]
              have ha_t : a ∈ tetFinset t := hsub (Finset.mem_insert_self _ _)
              have hb_t : b ∈ tetFinset t :=
                hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              rw [hEmit_split t ⟨ha_t, hb_t⟩]
              have hm_ta : m ∈ tetFinset (mapTet4 (phiBisect b) t) := (hmem_phi b t).1.mpr hb_t
              have hm_tb : m ∈ tetFinset (mapTet4 (phiBisect a) t) := (hmem_phi a t).1.mpr ha_t
              simp only [List.filter_cons, List.filter_nil, decide_eq_true hm_ta,
                decide_eq_true hm_tb, ↓reduceIte, List.map_cons, List.map_nil, suspStep,
                List.cons_append, List.nil_append]
              congr 1
              · ext u'
                refine Fin.lastCases ?_ ?_ u'
                · simp only [m, Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false,
                    and_false, Finset.mem_insert, Finset.mem_image, false_iff, not_or, not_exists,
                    not_and]
                  exact ⟨(Fin.castSucc_ne_last a).symm, fun j _ hj => Fin.castSucc_ne_last j hj⟩
                · intro i
                  simp only [m, Finset.mem_sdiff, (hmem_phi b t).2 i, Finset.mem_singleton,
                    Fin.castSucc_ne_last, not_false_eq_true, and_true, Finset.mem_insert,
                    Fin.castSucc_inj, Finset.mem_image, exists_eq_right, e_ab]
                  constructor
                  · rintro ⟨hi_t, hib⟩
                    by_cases hia : i = a
                    · exact Or.inl hia
                    · exact Or.inr ⟨hi_t, not_or.mpr ⟨hia, hib⟩⟩
                  · rintro (rfl | ⟨hi_t, hnot⟩)
                    · exact ⟨ha_t, hab⟩
                    · exact ⟨hi_t, (not_or.mp hnot).2⟩
              · congr 1
                ext u'
                refine Fin.lastCases ?_ ?_ u'
                · simp only [m, Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false,
                    and_false, Finset.mem_insert, Finset.mem_image, false_iff, not_or, not_exists,
                    not_and]
                  exact ⟨(Fin.castSucc_ne_last b).symm, fun j _ hj => Fin.castSucc_ne_last j hj⟩
                · intro i
                  simp only [m, Finset.mem_sdiff, (hmem_phi a t).2 i, Finset.mem_singleton,
                    Fin.castSucc_ne_last, not_false_eq_true, and_true, Finset.mem_insert,
                    Fin.castSucc_inj, Finset.mem_image, exists_eq_right, e_ab]
                  constructor
                  · rintro ⟨hi_t, hia⟩
                    by_cases hib : i = b
                    · exact Or.inl hib
                    · exact Or.inr ⟨hi_t, not_or.mpr ⟨hia, hib⟩⟩
                  · rintro (rfl | ⟨hi_t, hnot⟩)
                    · exact ⟨hb_t, hab.symm⟩
                    · exact ⟨hi_t, (not_or.mp hnot).1⟩
            · rw [if_neg (by simpa only [decide_eq_true_eq] using hsub)]
              have hsp : ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) := by
                rintro ⟨ha_t, hb_t⟩
                apply hsub; intro z hz
                simp only [e_ab, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              rw [hEmit_unsplit t hsp]
              have hm_tc : m ∉ tetFinset (mapTet4 Fin.castSucc t) := (hmem_cast t).1
              simp [decide_eq_false hm_tc]
        exact hAux K.tets
      have hLE_ne : L_E ≠ [] := by
        obtain ⟨_, t₀, ht₀, hsub₀⟩ := hEdge
        intro hnil
        have hmem : tetFinset t₀ \ e_ab ∈ L_E :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨ht₀, decide_eq_true hsub₀⟩)
        rw [hnil] at hmem
        simp at hmem
      have hLE_nodup : L_E.Nodup := by
        have hFN : ((K.tets.filter (fun t => decide (e_ab ⊆ tetFinset t))).map tetFinset).Nodup :=
          hTets_nodup.sublist ((List.filter_sublist).map tetFinset)
        have hFiltN : (K.tets.filter (fun t => decide (e_ab ⊆ tetFinset t))).Nodup :=
          List.Nodup.of_map tetFinset hFN
        rw [List.nodup_map_iff_inj_on hFiltN]
        intro t₁ ht₁ t₂ ht₂ heq_s
        rw [List.nodup_map_iff_inj_on hFiltN] at hFN
        refine hFN t₁ ht₁ t₂ ht₂ ?_
        have hs₁ : e_ab ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hs₂ : e_ab ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        rw [← Finset.sdiff_union_of_subset hs₁, ← Finset.sdiff_union_of_subset hs₂, heq_s]
      have hLE_props : ∀ s ∈ L_E, s.card = 2 ∧ a ∉ s ∧ b ∉ s ∧ s ⊆ L_V := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht_f, rfl⟩
        have htK : t ∈ K.tets := (List.mem_filter.mp ht_f).1
        have hsub : e_ab ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_f).2
        refine ⟨by rw [Finset.card_sdiff_of_subset hsub, hTetCard4 t htK, hc2_ab],
          fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _),
          fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ e_ab, hs, hu⟩⟩
      have ha_not_LV : a ∉ L_V := by
        intro h; rcases (Finset.mem_filter.mp h).2 with ⟨s, hs, ha_s⟩
        exact (hLE_props s hs).2.1 ha_s
      have hb_not_LV : b ∉ L_V := by
        intro h; rcases (Finset.mem_filter.mp h).2 with ⟨s, hs, hb_s⟩
        exact (hLE_props s hs).2.2.1 hb_s
      dsimp only
      change (let lkTris := ((K'.tets.filter (fun t => decide (m ∈ tetFinset t))).map
        (fun t => tetFinset t \ {m})); _)
      rw [hTris_m]
      let T_m := L_E.flatMap suspStep
      let E_m := (Finset.univ : Finset (Finset (Fin K'.n))).filter
        (fun s' => s'.card = 2 ∧ ∃ f' ∈ T_m, s' ⊆ f')
      let V_m := Finset.univ.filter (fun u' : Fin K'.n => ∃ f' ∈ T_m, u' ∈ f')
      have hFm_len : T_m.length = 2 * L_E.length := by
        have hAux : ∀ (L : List (Finset (Fin K.n))), (L.flatMap suspStep).length = 2 * L.length := by
          intro L
          induction L with
          | nil => simp
          | cons s rest ih =>
            rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
            change ([insert a.castSucc (s.image Fin.castSucc),
              insert b.castSucc (s.image Fin.castSucc)]).length + _ = _
            simp only [List.length_cons, List.length_nil]
            omega
        exact hAux L_E
      obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil L_E hLE_ne
      have hVm_eq : V_m = insert a.castSucc (insert b.castSucc (L_V.image Fin.castSucc)) := by
        ext u'
        refine Fin.lastCases ?_ ?_ u'
        · simp only [V_m, T_m, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_image, List.mem_flatMap]
          constructor
          · rintro ⟨f', ⟨s, _, hf'⟩, hm_f'⟩
            simp only [suspStep, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl
            · simp only [Finset.mem_insert, Finset.mem_image] at hm_f'
              rcases hm_f' with heq | ⟨j, _, hj⟩
              · exact absurd heq.symm (Fin.castSucc_ne_last a)
              · exact absurd hj (Fin.castSucc_ne_last j)
            · simp only [Finset.mem_insert, Finset.mem_image] at hm_f'
              rcases hm_f' with heq | ⟨j, _, hj⟩
              · exact absurd heq.symm (Fin.castSucc_ne_last b)
              · exact absurd hj (Fin.castSucc_ne_last j)
          · rintro (heq | heq | ⟨j, _, hj⟩)
            · exact absurd heq.symm (Fin.castSucc_ne_last a)
            · exact absurd heq.symm (Fin.castSucc_ne_last b)
            · exact absurd hj (Fin.castSucc_ne_last j)
        · intro i
          simp only [V_m, T_m, L_V, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.castSucc_inj, Finset.mem_image, exists_eq_right,
            List.mem_flatMap]
          constructor
          · rintro ⟨f', ⟨s, hs, hf'⟩, hi_f'⟩
            simp only [suspStep, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl
            · simp only [Finset.mem_insert, Fin.castSucc_inj, Finset.mem_image,
                exists_eq_right] at hi_f'
              rcases hi_f' with rfl | hi_s
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨s, hs, hi_s⟩)
            · simp only [Finset.mem_insert, Fin.castSucc_inj, Finset.mem_image,
                exists_eq_right] at hi_f'
              rcases hi_f' with rfl | hi_s
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨s, hs, hi_s⟩)
          · rintro (hia | hib | ⟨s, hs, hi_s⟩)
            · rw [hia]
              exact ⟨insert a.castSucc (s₀.image Fin.castSucc),
                ⟨s₀, hs₀, by simp [suspStep]⟩, Finset.mem_insert_self _ _⟩
            · rw [hib]
              exact ⟨insert b.castSucc (s₀.image Fin.castSucc),
                ⟨s₀, hs₀, by simp [suspStep]⟩, Finset.mem_insert_self _ _⟩
            · exact ⟨insert a.castSucc (s.image Fin.castSucc),
                ⟨s, hs, by simp [suspStep]⟩,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi_s)⟩
      have hVm_card : V_m.card = 2 + L_V.card := by
        have hb_not_im : b.castSucc ∉ L_V.image Fin.castSucc := by
          intro h; rcases Finset.mem_image.mp h with ⟨j, hj, hje⟩
          exact hb_not_LV (Fin.castSucc_injective K.n hje ▸ hj)
        have ha_not_ins : a.castSucc ∉ insert b.castSucc (L_V.image Fin.castSucc) := by
          simp only [Finset.mem_insert, Fin.castSucc_inj, not_or]
          refine ⟨hab, fun h => ?_⟩
          rcases Finset.mem_image.mp h with ⟨j, hj, hje⟩
          exact ha_not_LV (Fin.castSucc_injective K.n hje ▸ hj)
        rw [hVm_eq, Finset.card_insert_of_notMem ha_not_ins,
          Finset.card_insert_of_notMem hb_not_im,
          Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]
        omega
      have hConn_m : IsSimpleGraphConn V_m T_m := by
        have hs₀_ne : s₀.Nonempty := Finset.card_pos.mp (by rw [(hLE_props s₀ hs₀).1]; omega)
        obtain ⟨x₀, hx₀_s₀⟩ := hs₀_ne
        have hAx₀ : Relation.ReflTransGen (fun p q => ∃ f' ∈ T_m, p ∈ f' ∧ q ∈ f')
            a.castSucc x₀.castSucc :=
          Relation.ReflTransGen.single ⟨insert a.castSucc (s₀.image Fin.castSucc),
            List.mem_flatMap.mpr ⟨s₀, hs₀, by simp [suspStep]⟩,
            Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx₀_s₀)⟩
        have hx₀A : Relation.ReflTransGen (fun p q => ∃ f' ∈ T_m, p ∈ f' ∧ q ∈ f')
            x₀.castSucc a.castSucc :=
          Relation.ReflTransGen.single ⟨insert a.castSucc (s₀.image Fin.castSucc),
            List.mem_flatMap.mpr ⟨s₀, hs₀, by simp [suspStep]⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx₀_s₀),
            Finset.mem_insert_self _ _⟩
        have hBx₀ : Relation.ReflTransGen (fun p q => ∃ f' ∈ T_m, p ∈ f' ∧ q ∈ f')
            b.castSucc x₀.castSucc :=
          Relation.ReflTransGen.single ⟨insert b.castSucc (s₀.image Fin.castSucc),
            List.mem_flatMap.mpr ⟨s₀, hs₀, by simp [suspStep]⟩,
            Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx₀_s₀)⟩
        have hx₀B : Relation.ReflTransGen (fun p q => ∃ f' ∈ T_m, p ∈ f' ∧ q ∈ f')
            x₀.castSucc b.castSucc :=
          Relation.ReflTransGen.single ⟨insert b.castSucc (s₀.image Fin.castSucc),
            List.mem_flatMap.mpr ⟨s₀, hs₀, by simp [suspStep]⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx₀_s₀),
            Finset.mem_insert_self _ _⟩
        have hToA : ∀ u' ∈ V_m,
            Relation.ReflTransGen (fun p q => ∃ f' ∈ T_m, p ∈ f' ∧ q ∈ f') u' a.castSucc ∧
            Relation.ReflTransGen (fun p q => ∃ f' ∈ T_m, p ∈ f' ∧ q ∈ f') a.castSucc u' := by
          intro u' hu'
          rw [hVm_eq] at hu'
          simp only [Finset.mem_insert, Finset.mem_image] at hu'
          rcases hu' with rfl | rfl | ⟨i, hi_V, rfl⟩
          · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
          · exact ⟨hBx₀.trans hx₀A, hAx₀.trans hx₀B⟩
          · rcases (Finset.mem_filter.mp hi_V).2 with ⟨s, hs, hi_s⟩
            exact ⟨Relation.ReflTransGen.single ⟨insert a.castSucc (s.image Fin.castSucc),
                List.mem_flatMap.mpr ⟨s, hs, by simp [suspStep]⟩,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi_s),
                Finset.mem_insert_self _ _⟩,
              Relation.ReflTransGen.single ⟨insert a.castSucc (s.image Fin.castSucc),
                List.mem_flatMap.mpr ⟨s, hs, by simp [suspStep]⟩,
                Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi_s)⟩⟩
        exact ⟨by rw [hVm_eq]; exact Finset.insert_nonempty _ _,
          fun u' hu' w' hw' => (hToA u' hu').1.trans (hToA w' hw').2⟩
      let E_eq := L_E.toFinset.image (Finset.image Fin.castSucc)
      let E_north := L_V.image (fun u => ({a.castSucc, u.castSucc} : Finset (Fin K'.n)))
      let E_south := L_V.image (fun u => ({b.castSucc, u.castSucc} : Finset (Fin K'.n)))
      have hEm_eq : E_m = E_eq ∪ (E_north ∪ E_south) := by
        ext s'
        simp only [E_m, E_eq, E_north, E_south, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨hc2, f', hf', hsub⟩
          rcases List.mem_flatMap.mp hf' with ⟨s, hs, hf'_s⟩
          obtain ⟨hs_c2, ha_ns, hb_ns, hs_LV⟩ := hLE_props s hs
          simp only [suspStep, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf'_s
          rcases hf'_s with rfl | rfl
          · by_cases ha' : a.castSucc ∈ s'
            · have hc1 : (s'.erase a.castSucc).card = 1 := by
                rw [Finset.card_erase_of_mem ha', hc2]
              obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp hc1
              have hw'_mem : w' ∈ s'.erase a.castSucc := hw' ▸ Finset.mem_singleton_self w'
              have hw'_in_f := hsub (Finset.erase_subset _ _ hw'_mem)
              simp only [Finset.mem_insert, (Finset.mem_erase.mp hw'_mem).1, false_or] at hw'_in_f
              rcases Finset.mem_image.mp hw'_in_f with ⟨u, hu_s, rfl⟩
              have hs'_pair : s' = {a.castSucc, u.castSucc} := by
                rw [← Finset.insert_erase ha', hw']
              exact Or.inr (Or.inl ⟨u, hs_LV hu_s, hs'_pair.symm⟩)
            · have hsub_im : s' ⊆ s.image Fin.castSucc := by
                intro w' hw'
                have h1 := hsub hw'
                simp only [Finset.mem_insert] at h1
                rcases h1 with rfl | h_im
                · exact absurd hw' ha'
                · exact h_im
              have hs'_eq : s' = s.image Fin.castSucc :=
                Finset.eq_of_subset_of_card_le hsub_im
                  (by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hs_c2, hc2])
              exact Or.inl ⟨s, hs, hs'_eq.symm⟩
          · by_cases hb' : b.castSucc ∈ s'
            · have hc1 : (s'.erase b.castSucc).card = 1 := by
                rw [Finset.card_erase_of_mem hb', hc2]
              obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp hc1
              have hw'_mem : w' ∈ s'.erase b.castSucc := hw' ▸ Finset.mem_singleton_self w'
              have hw'_in_f := hsub (Finset.erase_subset _ _ hw'_mem)
              simp only [Finset.mem_insert, (Finset.mem_erase.mp hw'_mem).1, false_or] at hw'_in_f
              rcases Finset.mem_image.mp hw'_in_f with ⟨u, hu_s, rfl⟩
              have hs'_pair : s' = {b.castSucc, u.castSucc} := by
                rw [← Finset.insert_erase hb', hw']
              exact Or.inr (Or.inr ⟨u, hs_LV hu_s, hs'_pair.symm⟩)
            · have hsub_im : s' ⊆ s.image Fin.castSucc := by
                intro w' hw'
                have h1 := hsub hw'
                simp only [Finset.mem_insert] at h1
                rcases h1 with rfl | h_im
                · exact absurd hw' hb'
                · exact h_im
              have hs'_eq : s' = s.image Fin.castSucc :=
                Finset.eq_of_subset_of_card_le hsub_im
                  (by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hs_c2, hc2])
              exact Or.inl ⟨s, hs, hs'_eq.symm⟩
        · rintro (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
          · refine ⟨by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n),
              (hLE_props s hs).1],
              insert a.castSucc (s.image Fin.castSucc),
              List.mem_flatMap.mpr ⟨s, hs, by simp [suspStep]⟩,
              Finset.subset_insert _ _⟩
          · have hua : a.castSucc ≠ u.castSucc :=
              fun h => ha_not_LV (Fin.castSucc_injective K.n h ▸ hu)
            rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
            refine ⟨Finset.card_pair hua, insert a.castSucc (s.image Fin.castSucc),
              List.mem_flatMap.mpr ⟨s, hs, by simp [suspStep]⟩, ?_⟩
            intro w' hw'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
            rcases hw' with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_s)
          · have hub : b.castSucc ≠ u.castSucc :=
              fun h => hb_not_LV (Fin.castSucc_injective K.n h ▸ hu)
            rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
            refine ⟨Finset.card_pair hub, insert b.castSucc (s.image Fin.castSucc),
              List.mem_flatMap.mpr ⟨s, hs, by simp [suspStep]⟩, ?_⟩
            intro w' hw'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
            rcases hw' with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_s)
      have hDisj_NS : Disjoint E_north E_south := by
        rw [Finset.disjoint_left]
        intro s' hN hS
        rcases Finset.mem_image.mp hN with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hS with ⟨w, hw, heq⟩
        have ha_in : a.castSucc ∈ ({b.castSucc, w.castSucc} : Finset (Fin K'.n)) :=
          heq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at ha_in
        rcases ha_in with rfl | rfl
        · exact hab rfl
        · exact ha_not_LV hw
      have hDisj_Eq : Disjoint E_eq (E_north ∪ E_south) := by
        rw [Finset.disjoint_left]
        intro s' hEq hNS
        rcases Finset.mem_image.mp hEq with ⟨s, hs_tf, rfl⟩
        have hs := List.mem_toFinset.mp hs_tf
        obtain ⟨_, ha_ns, hb_ns, _⟩ := hLE_props s hs
        rcases Finset.mem_union.mp hNS with hN | hS
        · rcases Finset.mem_image.mp hN with ⟨u, _, heq⟩
          have ha_im : a.castSucc ∈ s.image Fin.castSucc :=
            heq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_image.mp ha_im with ⟨j, hj, hja⟩
          exact ha_ns (Fin.castSucc_injective K.n hja ▸ hj)
        · rcases Finset.mem_image.mp hS with ⟨u, _, heq⟩
          have hb_im : b.castSucc ∈ s.image Fin.castSucc :=
            heq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_image.mp hb_im with ⟨j, hj, hjb⟩
          exact hb_ns (Fin.castSucc_injective K.n hjb ▸ hj)
      have hCard_Eq : E_eq.card = L_E.length := by
        rw [Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective K.n)),
          List.toFinset_card_of_nodup hLE_nodup]
      have hCard_N : E_north.card = L_V.card := by
        refine Finset.card_image_of_injOn ?_
        intro u₁ hu₁ u₂ _ heq
        dsimp only at heq
        have h1 : u₁.castSucc ∈ ({a.castSucc, u₂.castSucc} : Finset (Fin K'.n)) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at h1
        rcases h1 with rfl | rfl
        · exact absurd hu₁ ha_not_LV
        · rfl
      have hCard_S : E_south.card = L_V.card := by
        refine Finset.card_image_of_injOn ?_
        intro u₁ hu₁ u₂ _ heq
        dsimp only at heq
        have h1 : u₁.castSucc ∈ ({b.castSucc, u₂.castSucc} : Finset (Fin K'.n)) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at h1
        rcases h1 with rfl | rfl
        · exact absurd hu₁ hb_not_LV
        · rfl
      have hEm_card : E_m.card = L_E.length + 2 * L_V.card := by
        rw [hEm_eq, Finset.card_union_of_disjoint hDisj_Eq,
          Finset.card_union_of_disjoint hDisj_NS, hCard_Eq, hCard_N, hCard_S]
        omega
      let deg₀ : Fin K.n → ℕ := fun u => (L_E.filter (fun s => decide (u ∈ s))).length
      have hDoubleCount : ∑ u ∈ L_V, deg₀ u = 2 * L_E.length := by
        have hLHS : ∀ u ∈ L_V,
            deg₀ u = ∑ s ∈ L_E.toFinset, (if u ∈ s then (1 : ℕ) else 0) := by
          intro u _
          rw [Finset.sum_boole, Nat.cast_id]
          have htf : (L_E.filter (fun s => decide (u ∈ s))).toFinset =
              L_E.toFinset.filter (fun s => u ∈ s) := by
            ext s
            simp [List.mem_toFinset]
          rw [← htf, List.toFinset_card_of_nodup (hLE_nodup.filter _)]
        have hRHS : ∀ s ∈ L_E.toFinset,
            (∑ u ∈ L_V, (if u ∈ s then (1 : ℕ) else 0)) = 2 := by
          intro s hs_tf
          have hs := List.mem_toFinset.mp hs_tf
          obtain ⟨hc2_s, _, _, hsub_LV⟩ := hLE_props s hs
          rw [Finset.sum_boole, Nat.cast_id]
          have hfil : L_V.filter (fun u => u ∈ s) = s := by
            ext u
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hu => ⟨hsub_LV hu, hu⟩⟩
          rw [hfil, hc2_s]
        calc ∑ u ∈ L_V, deg₀ u
            = ∑ u ∈ L_V, ∑ s ∈ L_E.toFinset, (if u ∈ s then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl hLHS
          _ = ∑ s ∈ L_E.toFinset, ∑ u ∈ L_V, (if u ∈ s then (1 : ℕ) else 0) :=
              Finset.sum_comm
          _ = ∑ _s ∈ L_E.toFinset, 2 := Finset.sum_congr rfl hRHS
          _ = L_E.toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * L_E.length := by rw [List.toFinset_card_of_nodup hLE_nodup, mul_comm]
      refine ⟨hConn_m, ?_, ?_⟩
      · intro hBm
        obtain ⟨hCardDeg1, hDeg12⟩ := hBdry_ab (hBdry_m.mp hBm)
        let V₁ := L_V.filter (fun u => deg₀ u = 1)
        let V₂ := L_V.filter (fun u => ¬ (deg₀ u = 1))
        have hSumSplit : (∑ u ∈ V₁, deg₀ u) + (∑ u ∈ V₂, deg₀ u) = ∑ u ∈ L_V, deg₀ u :=
          Finset.sum_filter_add_sum_filter_not L_V (fun u => deg₀ u = 1) deg₀
        have hCardSplit : V₁.card + V₂.card = L_V.card :=
          Finset.card_filter_add_card_filter_not (fun u => deg₀ u = 1)
        have hSum1 : (∑ u ∈ V₁, deg₀ u) = V₁.card := by
          have : ∀ u ∈ V₁, deg₀ u = 1 := fun u hu => (Finset.mem_filter.mp hu).2
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        have hSum2 : (∑ u ∈ V₂, deg₀ u) = 2 * V₂.card := by
          have : ∀ u ∈ V₂, deg₀ u = 2 := by
            intro u hu
            obtain ⟨hu_V, hne1⟩ := Finset.mem_filter.mp hu
            rcases hDeg12 u hu_V with h1 | h2
            · exact absurd h1 hne1
            · exact h2
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
        have hV1_card : V₁.card = 2 := hCardDeg1
        rw [hSum1, hSum2, hDoubleCount] at hSumSplit
        rw [hVm_card, hEm_card, hFm_len]
        omega
      · intro hnBm
        have hnB₀ : ¬ ∃ F₀, K.isBdryFace F₀ ∧ e_ab ⊆ F₀ := fun h => hnBm (hBdry_m.mpr h)
        have hAll2 : ∀ u ∈ L_V, deg₀ u = 2 := hInt_ab hnB₀
        have hSum2 : (∑ u ∈ L_V, deg₀ u) = 2 * L_V.card := by
          rw [Finset.sum_congr rfl hAll2, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hSum2] at hDoubleCount
        rw [hVm_card, hEm_card, hFm_len]
        omega
    · intro z
      by_cases hza : z = a
      · subst z; exact hCaseV1 a b (Or.inl ⟨rfl, rfl⟩)
      · by_cases hzb : z = b
        · subst z; exact hCaseV1 b a (Or.inr ⟨rfl, rfl⟩)
        · let T₀ := (K.tets.filter (fun t => decide (z ∈ tetFinset t))).map
            (fun t => tetFinset t \ {z})
          let V₀ := Finset.univ.filter (fun u : Fin K.n => ∃ f ∈ T₀, u ∈ f)
          let E₀ := (Finset.univ : Finset (Finset (Fin K.n))).filter
            (fun s => s.card = 2 ∧ ∃ f ∈ T₀, s ⊆ f)
          let triSubFn : Finset (Fin K.n) → List (Finset (Fin K'.n)) := fun f =>
            if decide (({a, b} : Finset (Fin K.n)) ⊆ f) then
              [f.image (phiBisect b), f.image (phiBisect a)]
            else
              [f.image Fin.castSucc]
          have hTris_z :
              (K'.tets.filter (fun t' => decide (z.castSucc ∈ tetFinset t'))).map
                (fun t' => tetFinset t' \ {z.castSucc}) =
              T₀.flatMap triSubFn := by
            rw [hLkTriStepEq]
            have hAux : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
                L.flatMap (fun t =>
                  ((stellarBisectEmitTet a b t).filter
                    (fun t' => decide (z.castSucc ∈ tetFinset t'))).map
                    (fun t' => tetFinset t' \ {z.castSucc})) =
                ((L.filter (fun t => decide (z ∈ tetFinset t))).map
                  (fun t => tetFinset t \ {z})).flatMap triSubFn := by
              intro L
              induction L with
              | nil => simp
              | cons t rest ih =>
                rw [List.flatMap_cons, ih, List.filter_cons]
                by_cases hz_t : z ∈ tetFinset t
                · rw [if_pos (decide_eq_true hz_t), List.map_cons, List.flatMap_cons]
                  by_cases hsp : a ∈ tetFinset t ∧ b ∈ tetFinset t
                  · have hab_sub : ({a, b} : Finset (Fin K.n)) ⊆ tetFinset t \ {z} := by
                      intro u hu
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl
                      · exact Finset.mem_sdiff.mpr ⟨hsp.1, by simp [Ne.symm hza]⟩
                      · exact Finset.mem_sdiff.mpr ⟨hsp.2, by simp [Ne.symm hzb]⟩
                    rw [hEmit_split t hsp]
                    have hz_ta : z.castSucc ∈ tetFinset (mapTet4 (phiBisect b) t) :=
                      (hmem_phi b t).2 z |>.mpr ⟨hz_t, hzb⟩
                    have hz_tb : z.castSucc ∈ tetFinset (mapTet4 (phiBisect a) t) :=
                      (hmem_phi a t).2 z |>.mpr ⟨hz_t, hza⟩
                    have hz_im_b : ({z} : Finset (Fin K.n)).image (phiBisect b) = {z.castSucc} := by
                      simp [phiBisect, hzb]
                    have hz_im_a : ({z} : Finset (Fin K.n)).image (phiBisect a) = {z.castSucc} := by
                      simp [phiBisect, hza]
                    simp only [List.filter_cons, List.filter_nil, decide_eq_true hz_ta,
                      decide_eq_true hz_tb, ↓reduceIte, List.map_cons, List.map_nil, triSubFn,
                      decide_eq_true hab_sub, List.cons_append, List.nil_append]
                    congr 1
                    · rw [htet_map, ← hz_im_b, Finset.image_sdiff _ _ (hphi_inj b)]
                    · congr 1
                      rw [htet_map, ← hz_im_a, Finset.image_sdiff _ _ (hphi_inj a)]
                  · have hab_not : ¬ (({a, b} : Finset (Fin K.n)) ⊆ tetFinset t \ {z}) := by
                      intro hsub
                      exact hsp
                        ⟨(Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self _ _))).1,
                         (Finset.mem_sdiff.mp
                           (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1⟩
                    rw [hEmit_unsplit t hsp]
                    have hz_tc : z.castSucc ∈ tetFinset (mapTet4 Fin.castSucc t) :=
                      (hmem_cast t).2 z |>.mpr hz_t
                    have hz_im_c : ({z} : Finset (Fin K.n)).image Fin.castSucc = {z.castSucc} := by
                      simp
                    simp only [List.filter_cons, List.filter_nil, decide_eq_true hz_tc, ↓reduceIte,
                      List.map_cons, List.map_nil, triSubFn, decide_eq_false hab_not,
                      Bool.false_eq_true, List.cons_append, List.nil_append]
                    rw [htet_map, ← hz_im_c, Finset.image_sdiff _ _ (Fin.castSucc_injective K.n)]
                · rw [if_neg (by simpa only [decide_eq_true_eq] using hz_t)]
                  have hnil : (stellarBisectEmitTet a b t).filter
                      (fun t' => decide (z.castSucc ∈ tetFinset t')) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro t' ht'
                    simp only [decide_eq_true_eq]
                    exact fun hz' => hz_t ((hEmit_props t t' ht').1 z hz')
                  rw [hnil, List.map_nil, List.nil_append]
            exact hAux K.tets
          let S_ab := T₀.filter (fun f => decide (({a, b} : Finset (Fin K.n)) ⊆ f))
          by_cases hSab_nil : S_ab = []
          · refine hTransportVertLk z z.castSucc Fin.castSucc (Fin.castSucc_injective K.n)
              ?_ (hBdry_cast z)
            rw [hTris_z]
            have hNo_ab : ∀ f ∈ T₀, ¬ (({a, b} : Finset (Fin K.n)) ⊆ f) := by
              intro f hf hsub
              have hmem : f ∈ S_ab := List.mem_filter.mpr ⟨hf, decide_eq_true hsub⟩
              rw [hSab_nil] at hmem
              simp at hmem
            have hAux : ∀ (L : List (Finset (Fin K.n))),
                (∀ f ∈ L, ¬ (({a, b} : Finset (Fin K.n)) ⊆ f)) →
                L.flatMap triSubFn = L.map (Finset.image Fin.castSucc) := by
              intro L hN
              induction L with
              | nil => simp
              | cons f rest ih =>
                rw [List.flatMap_cons, List.map_cons,
                  ih (fun g hg => hN g (List.mem_cons_of_mem _ hg))]
                have hnf := hN f List.mem_cons_self
                simp [triSubFn, hnf]
            exact hAux T₀ hNo_ab
          · obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hVert_lk z
            obtain ⟨f_ab, hf_ab_mem⟩ := List.exists_mem_of_ne_nil S_ab hSab_nil
            have hf_ab_T₀ : f_ab ∈ T₀ := (List.mem_filter.mp hf_ab_mem).1
            have hf_ab_sub : ({a, b} : Finset (Fin K.n)) ⊆ f_ab :=
              of_decide_eq_true (List.mem_filter.mp hf_ab_mem).2
            have ha_fab : a ∈ f_ab := hf_ab_sub (Finset.mem_insert_self _ _)
            have hb_fab : b ∈ f_ab :=
              hf_ab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hT₀_nodup : T₀.Nodup := by
              have hFN : ((K.tets.filter (fun t => decide (z ∈ tetFinset t))).map tetFinset).Nodup :=
                hTets_nodup.sublist ((List.filter_sublist).map tetFinset)
              have hFiltN : (K.tets.filter (fun t => decide (z ∈ tetFinset t))).Nodup :=
                List.Nodup.of_map tetFinset hFN
              rw [List.nodup_map_iff_inj_on hFiltN]
              rw [List.nodup_map_iff_inj_on hFiltN] at hFN
              intro t₁ ht₁ t₂ ht₂ heq_f
              refine hFN t₁ ht₁ t₂ ht₂ ?_
              have hs₁ : ({z} : Finset (Fin K.n)) ⊆ tetFinset t₁ := by
                intro u hu; rw [Finset.mem_singleton.mp hu]
                exact of_decide_eq_true (List.mem_filter.mp ht₁).2
              have hs₂ : ({z} : Finset (Fin K.n)) ⊆ tetFinset t₂ := by
                intro u hu; rw [Finset.mem_singleton.mp hu]
                exact of_decide_eq_true (List.mem_filter.mp ht₂).2
              rw [← Finset.sdiff_union_of_subset hs₁, ← Finset.sdiff_union_of_subset hs₂, heq_f]
            have hT₀_card3 : ∀ f ∈ T₀, f.card = 3 ∧ z ∉ f := by
              intro f hf
              rcases List.mem_map.mp hf with ⟨t, ht_f, rfl⟩
              have htK : t ∈ K.tets := (List.mem_filter.mp ht_f).1
              have hz_t : z ∈ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_f).2
              have hsub : ({z} : Finset (Fin K.n)) ⊆ tetFinset t := by
                intro u hu; rw [Finset.mem_singleton.mp hu]; exact hz_t
              refine ⟨by rw [Finset.card_sdiff_of_subset hsub, hTetCard4 t htK, Finset.card_singleton],
                fun hz_in => (Finset.mem_sdiff.mp hz_in).2 (Finset.mem_singleton_self _)⟩
            dsimp only
            change (let lkTris := ((K'.tets.filter (fun t => decide (z.castSucc ∈ tetFinset t))).map
              (fun t => tetFinset t \ {z.castSucc})); _)
            rw [hTris_z]
            let T' := T₀.flatMap triSubFn
            let E' := (Finset.univ : Finset (Finset (Fin K'.n))).filter
              (fun s' => s'.card = 2 ∧ ∃ f' ∈ T', s' ⊆ f')
            let V' := Finset.univ.filter (fun u' : Fin K'.n => ∃ f' ∈ T', u' ∈ f')
            have hF'_len : T'.length = T₀.length + S_ab.length := by
              have hAux : ∀ (L : List (Finset (Fin K.n))),
                  (L.flatMap triSubFn).length =
                    L.length + (L.filter (fun f => decide (({a, b} : Finset (Fin K.n)) ⊆ f))).length := by
                intro L
                induction L with
                | nil => simp
                | cons f rest ih =>
                  rw [List.flatMap_cons, List.length_append, ih, List.filter_cons, List.length_cons]
                  dsimp only [triSubFn]
                  by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                  · simp only [decide_eq_true hsub, ↓reduceIte, List.length_cons, List.length_nil]
                    omega
                  · simp only [decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte,
                      List.length_cons, List.length_nil]
                    omega
              exact hAux T₀
            have hV'_eq : V' = insert m (V₀.image Fin.castSucc) := by
              ext u'
              refine Fin.lastCases ?_ ?_ u'
              · simp only [V', T', Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, List.mem_flatMap]
                have hm_eq : Fin.last K.n = m := rfl
                rw [hm_eq]
                simp only [true_or, iff_true]
                refine ⟨f_ab.image (phiBisect b),
                  ⟨f_ab, hf_ab_T₀, by simp [triSubFn, hf_ab_sub]⟩, ?_⟩
                exact Finset.mem_image.mpr ⟨b, hb_fab, by simp [phiBisect, m]⟩
              · intro i
                have him : i.castSucc ≠ m := Fin.castSucc_ne_last i
                simp only [V', V₀, T', Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, him, false_or, Finset.mem_image,
                  Fin.castSucc_inj, exists_eq_right, List.mem_flatMap]
                constructor
                · rintro ⟨f', ⟨f, hf, hf'⟩, hi_f'⟩
                  refine ⟨f, hf, ?_⟩
                  dsimp only [triSubFn] at hf'
                  by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                  · simp only [decide_eq_true hsub, ↓reduceIte, List.mem_cons,
                      List.mem_singleton, List.not_mem_nil, or_false] at hf'
                    rcases hf' with rfl | rfl
                    · rcases Finset.mem_image.mp hi_f' with ⟨j, hj, hje⟩
                      dsimp only [phiBisect] at hje
                      by_cases hjb : j = b
                      · simp only [hjb, ↓reduceIte] at hje
                        exact absurd hje.symm (Fin.castSucc_ne_last i)
                      · simp only [hjb, ↓reduceIte] at hje
                        exact Fin.castSucc_injective K.n hje ▸ hj
                    · rcases Finset.mem_image.mp hi_f' with ⟨j, hj, hje⟩
                      dsimp only [phiBisect] at hje
                      by_cases hja : j = a
                      · simp only [hja, ↓reduceIte] at hje
                        exact absurd hje.symm (Fin.castSucc_ne_last i)
                      · simp only [hja, ↓reduceIte] at hje
                        exact Fin.castSucc_injective K.n hje ▸ hj
                  · simp only [decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte,
                      List.mem_singleton] at hf'
                    subst f'
                    rcases Finset.mem_image.mp hi_f' with ⟨j, hj, hje⟩
                    exact Fin.castSucc_injective K.n hje ▸ hj
                · rintro ⟨f, hf, hi_f⟩
                  by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                  · by_cases hib : i = b
                    · subst i
                      exact ⟨f.image (phiBisect a),
                        ⟨f, hf, by simp [triSubFn, hsub]⟩,
                        Finset.mem_image.mpr ⟨b, hi_f, by simp [phiBisect, hab.symm]⟩⟩
                    · exact ⟨f.image (phiBisect b),
                        ⟨f, hf, by simp [triSubFn, hsub]⟩,
                        Finset.mem_image.mpr ⟨i, hi_f, by simp [phiBisect, hib]⟩⟩
                  · exact ⟨f.image Fin.castSucc,
                      ⟨f, hf, by simp [triSubFn, hsub]⟩,
                      Finset.mem_image_of_mem _ hi_f⟩
            have hV'_card : V'.card = V₀.card + 1 := by
              have hm_not : m ∉ V₀.image Fin.castSucc := by
                intro h; rcases Finset.mem_image.mp h with ⟨j, _, hje⟩
                exact Fin.castSucc_ne_last j hje
              rw [hV'_eq, Finset.card_insert_of_notMem hm_not,
                Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]
            have hab_E₀ : ({a, b} : Finset (Fin K.n)) ∈ E₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab,
                f_ab, hf_ab_T₀, hf_ab_sub⟩
            have hE₀_ge1 : 1 ≤ E₀.card := Finset.card_pos.mpr ⟨{a, b}, hab_E₀⟩
            let E'_noM := E'.filter (fun s' => m ∉ s')
            let E'_hasM := E'.filter (fun s' => m ∈ s')
            have hE'_split : E'_hasM.card + E'_noM.card = E'.card :=
              Finset.card_filter_add_card_filter_not (fun s' => m ∈ s')
            have hE'_noM_eq : E'_noM = (E₀.erase {a, b}).image (Finset.image Fin.castSucc) := by
              ext s'
              simp only [E'_noM, E', E₀, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hc2, f', hf', hsub'⟩, hm_not⟩
                let s := Finset.univ.filter (fun i : Fin K.n => i.castSucc ∈ s')
                have hs_im : s.image Fin.castSucc = s' := by
                  ext u'
                  simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine Fin.lastCases ?_ ?_ u'
                  · constructor
                    · rintro ⟨j, _, hj⟩; exact absurd hj (Fin.castSucc_ne_last j)
                    · intro hm_in; exact absurd hm_in hm_not
                  · intro i; simp [Fin.castSucc_inj]
                have hs_c2 : s.card = 2 := by
                  rw [← Finset.card_image_of_injective s (Fin.castSucc_injective K.n), hs_im, hc2]
                rcases List.mem_flatMap.mp hf' with ⟨f, hf, hf'_em⟩
                have hs_sub_f : s ⊆ f ∧ s ≠ {a, b} := by
                  dsimp only [triSubFn] at hf'_em
                  by_cases hab_f : ({a, b} : Finset (Fin K.n)) ⊆ f
                  · simp only [decide_eq_true hab_f, ↓reduceIte, List.mem_cons,
                      List.mem_singleton, List.not_mem_nil, or_false] at hf'_em
                    rcases hf'_em with rfl | rfl
                    · refine ⟨?_, ?_⟩
                      · intro i hi
                        have hi' : i.castSucc ∈ f.image (phiBisect b) :=
                          hsub' ((Finset.mem_filter.mp hi).2)
                        rcases Finset.mem_image.mp hi' with ⟨j, hj, hje⟩
                        dsimp only [phiBisect] at hje
                        by_cases hjb : j = b
                        · simp only [hjb, ↓reduceIte] at hje
                          exact absurd hje.symm (Fin.castSucc_ne_last i)
                        · simp only [hjb, ↓reduceIte] at hje
                          exact Fin.castSucc_injective K.n hje ▸ hj
                      · intro hs_eq
                        have hb_s : b ∈ s := hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                        have hb' : b.castSucc ∈ f.image (phiBisect b) :=
                          hsub' ((Finset.mem_filter.mp hb_s).2)
                        rcases Finset.mem_image.mp hb' with ⟨j, _, hje⟩
                        dsimp only [phiBisect] at hje
                        by_cases hjb : j = b
                        · simp only [hjb, ↓reduceIte] at hje
                          exact Fin.castSucc_ne_last b hje.symm
                        · simp only [hjb, ↓reduceIte] at hje
                          exact hjb (Fin.castSucc_injective K.n hje)
                    · refine ⟨?_, ?_⟩
                      · intro i hi
                        have hi' : i.castSucc ∈ f.image (phiBisect a) :=
                          hsub' ((Finset.mem_filter.mp hi).2)
                        rcases Finset.mem_image.mp hi' with ⟨j, hj, hje⟩
                        dsimp only [phiBisect] at hje
                        by_cases hja : j = a
                        · simp only [hja, ↓reduceIte] at hje
                          exact absurd hje.symm (Fin.castSucc_ne_last i)
                        · simp only [hja, ↓reduceIte] at hje
                          exact Fin.castSucc_injective K.n hje ▸ hj
                      · intro hs_eq
                        have ha_s : a ∈ s := hs_eq ▸ Finset.mem_insert_self _ _
                        have ha' : a.castSucc ∈ f.image (phiBisect a) :=
                          hsub' ((Finset.mem_filter.mp ha_s).2)
                        rcases Finset.mem_image.mp ha' with ⟨j, _, hje⟩
                        dsimp only [phiBisect] at hje
                        by_cases hja : j = a
                        · simp only [hja, ↓reduceIte] at hje
                          exact Fin.castSucc_ne_last a hje.symm
                        · simp only [hja, ↓reduceIte] at hje
                          exact hja (Fin.castSucc_injective K.n hje)
                  · simp only [decide_eq_false hab_f, Bool.false_eq_true, ↓reduceIte,
                      List.mem_singleton] at hf'_em
                    subst f'
                    have hs_f : s ⊆ f := by
                      intro i hi
                      have hi' := hsub' ((Finset.mem_filter.mp hi).2)
                      rcases Finset.mem_image.mp hi' with ⟨j, hj, hje⟩
                      exact Fin.castSucc_injective K.n hje ▸ hj
                    exact ⟨hs_f, fun heq => hab_f (heq ▸ hs_f)⟩
                exact ⟨s, ⟨hs_sub_f.2, hs_c2, f, hf, hs_sub_f.1⟩, hs_im⟩
              · rintro ⟨s, ⟨hs_ne, hc2, f, hf, hs_f⟩, rfl⟩
                have hm_not : m ∉ s.image Fin.castSucc := by
                  intro h; rcases Finset.mem_image.mp h with ⟨j, _, hje⟩
                  exact Fin.castSucc_ne_last j hje
                refine ⟨⟨by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hc2],
                  ?_⟩, hm_not⟩
                by_cases hab_f : ({a, b} : Finset (Fin K.n)) ⊆ f
                · have hnot_ab_s : ¬ (({a, b} : Finset (Fin K.n)) ⊆ s) := by
                    intro hsub_s
                    exact hs_ne (Finset.eq_of_subset_of_card_le hsub_s
                      (by rw [hc2, Finset.card_pair hab])).symm
                  by_cases hb_s : b ∈ s
                  · have ha_ns : a ∉ s := fun ha_s => hnot_ab_s (by
                      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl <;> assumption)
                    refine ⟨f.image (phiBisect a),
                      List.mem_flatMap.mpr ⟨f, hf, by simp [triSubFn, hab_f]⟩, ?_⟩
                    intro u' hu'
                    rcases Finset.mem_image.mp hu' with ⟨i, hi_s, rfl⟩
                    have hia : i ≠ a := fun he => ha_ns (he ▸ hi_s)
                    exact Finset.mem_image.mpr ⟨i, hs_f hi_s, by simp [phiBisect, hia]⟩
                  · refine ⟨f.image (phiBisect b),
                      List.mem_flatMap.mpr ⟨f, hf, by simp [triSubFn, hab_f]⟩, ?_⟩
                    intro u' hu'
                    rcases Finset.mem_image.mp hu' with ⟨i, hi_s, rfl⟩
                    have hib : i ≠ b := fun he => hb_s (he ▸ hi_s)
                    exact Finset.mem_image.mpr ⟨i, hs_f hi_s, by simp [phiBisect, hib]⟩
                · exact ⟨f.image Fin.castSucc,
                    List.mem_flatMap.mpr ⟨f, hf, by simp [triSubFn, hab_f]⟩,
                    Finset.image_subset_image hs_f⟩
            have hE'_noM_card : E'_noM.card = E₀.card - 1 := by
              rw [hE'_noM_eq,
                Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective K.n)),
                Finset.card_erase_of_mem hab_E₀]
            let X_z := Finset.univ.filter
              (fun x : Fin K.n => x ≠ a ∧ x ≠ b ∧ ({a, b, x} : Finset (Fin K.n)) ∈ T₀)
            have hSab_third : ∀ f ∈ T₀, ({a, b} : Finset (Fin K.n)) ⊆ f →
                ∃ x ∈ X_z, f = {a, b, x} := by
              intro f hf hsub
              have hc1 : (f \ {a, b}).card = 1 := by
                rw [Finset.card_sdiff_of_subset hsub, (hT₀_card3 f hf).1, Finset.card_pair hab]
              obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
              have hx_mem : x ∈ f \ {a, b} := hx ▸ Finset.mem_singleton_self x
              have hxa : x ≠ a := fun he => (Finset.mem_sdiff.mp hx_mem).2 (he ▸ Finset.mem_insert_self _ _)
              have hxb : x ≠ b := fun he =>
                (Finset.mem_sdiff.mp hx_mem).2 (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              have hf_eq : f = {a, b, x} := by
                ext u
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hu
                  by_cases hu_ab : u ∈ ({a, b} : Finset (Fin K.n))
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_ab
                    rcases hu_ab with rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                  · have hus : u ∈ f \ {a, b} := Finset.mem_sdiff.mpr ⟨hu, hu_ab⟩
                    rw [hx, Finset.mem_singleton] at hus
                    exact Or.inr (Or.inr hus)
                · rintro (rfl | rfl | rfl)
                  · exact hsub (Finset.mem_insert_self _ _)
                  · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                  · exact (Finset.mem_sdiff.mp hx_mem).1
              exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa, hxb, hf_eq ▸ hf⟩, hf_eq⟩
            have hXz_card : X_z.card = S_ab.length := by
              have hIm : X_z.image (fun x => ({a, b, x} : Finset (Fin K.n))) = S_ab.toFinset := by
                ext f
                simp only [Finset.mem_image, List.mem_toFinset, S_ab, List.mem_filter,
                  decide_eq_true_eq]
                constructor
                · rintro ⟨x, hx, rfl⟩
                  refine ⟨(Finset.mem_filter.mp hx).2.2.2, ?_⟩
                  intro u hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl <;> simp
                · rintro ⟨hf, hsub⟩
                  obtain ⟨x, hx, rfl⟩ := hSab_third f hf hsub
                  exact ⟨x, hx, rfl⟩
              have hInjX : Set.InjOn (fun x : Fin K.n => ({a, b, x} : Finset (Fin K.n))) X_z := by
                intro x₁ hx₁ x₂ _ heq
                dsimp only at heq
                obtain ⟨hx₁a, hx₁b, _⟩ := (Finset.mem_filter.mp hx₁).2
                have hmem : x₁ ∈ ({a, b, x₂} : Finset (Fin K.n)) := by
                  rw [← heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl
                · exact absurd rfl hx₁a
                · exact absurd rfl hx₁b
                · rfl
              rw [← Finset.card_image_of_injOn hInjX, hIm,
                List.toFinset_card_of_nodup (hT₀_nodup.filter _)]
            have hE'_hasM_eq : E'_hasM =
                (insert a (insert b X_z)).image (fun u => ({u.castSucc, m} : Finset (Fin K'.n))) := by
              ext s'
              simp only [E'_hasM, E', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨⟨hc2, f', hf', hsub'⟩, hm_s'⟩
                have hc1 : (s'.erase m).card = 1 := by
                  rw [Finset.card_erase_of_mem hm_s', hc2]
                obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp hc1
                have hw'_er : w' ∈ s'.erase m := hw' ▸ Finset.mem_singleton_self w'
                have hw'_ne : w' ≠ m := (Finset.mem_erase.mp hw'_er).1
                obtain ⟨u, hu_cast⟩ : ∃ u : Fin K.n, u.castSucc = w' :=
                  ⟨w'.castPred hw'_ne, Fin.castSucc_castPred w' hw'_ne⟩
                have hs'_pair : s' = {u.castSucc, m} := by
                  rw [← Finset.insert_erase hm_s', hw', ← hu_cast, Finset.pair_comm]
                rcases List.mem_flatMap.mp hf' with ⟨f, hf, hf'_em⟩
                dsimp only [triSubFn] at hf'_em
                by_cases hab_f : ({a, b} : Finset (Fin K.n)) ⊆ f
                · obtain ⟨x, hx_X, rfl⟩ := hSab_third f hf hab_f
                  have hu_in_f : u ∈ ({a, b, x} : Finset (Fin K.n)) := by
                    have hw'_in_f' : u.castSucc ∈ f' :=
                      hu_cast.symm ▸ hsub' (Finset.erase_subset _ _ hw'_er)
                    simp only [decide_eq_true hab_f, ↓reduceIte, List.mem_cons,
                      List.mem_singleton, List.not_mem_nil, or_false] at hf'_em
                    rcases hf'_em with rfl | rfl
                    · rcases Finset.mem_image.mp hw'_in_f' with ⟨j, hj, hje⟩
                      dsimp only [phiBisect] at hje
                      by_cases hjb : j = b
                      · simp only [hjb, ↓reduceIte] at hje
                        exact absurd hje.symm (Fin.castSucc_ne_last u)
                      · simp only [hjb, ↓reduceIte] at hje
                        exact Fin.castSucc_injective K.n hje ▸ hj
                    · rcases Finset.mem_image.mp hw'_in_f' with ⟨j, hj, hje⟩
                      dsimp only [phiBisect] at hje
                      by_cases hja : j = a
                      · simp only [hja, ↓reduceIte] at hje
                        exact absurd hje.symm (Fin.castSucc_ne_last u)
                      · simp only [hja, ↓reduceIte] at hje
                        exact Fin.castSucc_injective K.n hje ▸ hj
                  refine ⟨u, ?_, hs'_pair.symm⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_f ⊢
                  rcases hu_in_f with hu_a | hu_b | hu_x
                  · exact Or.inl hu_a
                  · exact Or.inr (Or.inl hu_b)
                  · exact Or.inr (Or.inr (hu_x ▸ hx_X))
                · exfalso
                  simp only [decide_eq_false hab_f, Bool.false_eq_true, ↓reduceIte,
                    List.mem_singleton] at hf'_em
                  subst f'
                  rcases Finset.mem_image.mp (hsub' hm_s') with ⟨j, _, hje⟩
                  exact Fin.castSucc_ne_last j hje
              · rintro ⟨u, hu_ins, rfl⟩
                have hc2 : ({u.castSucc, m} : Finset (Fin K'.n)).card = 2 :=
                  Finset.card_pair (Fin.castSucc_ne_last u)
                refine ⟨⟨hc2, ?_⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                simp only [Finset.mem_insert] at hu_ins
                rcases hu_ins with rfl | rfl | hu_X
                · refine ⟨f_ab.image (phiBisect b),
                    List.mem_flatMap.mpr ⟨f_ab, hf_ab_T₀, by simp [triSubFn, hf_ab_sub]⟩,
                    ?_⟩
                  intro v' hv'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
                  rcases hv' with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨u, ha_fab, by simp [phiBisect, hab]⟩
                  · exact Finset.mem_image.mpr ⟨b, hb_fab, by simp [phiBisect, m]⟩
                · refine ⟨f_ab.image (phiBisect a),
                    List.mem_flatMap.mpr ⟨f_ab, hf_ab_T₀, by simp [triSubFn, hf_ab_sub]⟩,
                    ?_⟩
                  intro v' hv'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
                  rcases hv' with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨u, hb_fab, by simp [phiBisect, hab.symm]⟩
                  · exact Finset.mem_image.mpr ⟨a, ha_fab, by simp [phiBisect, m]⟩
                · obtain ⟨hua, hub, hf_u⟩ := (Finset.mem_filter.mp hu_X).2
                  have hab_fu : ({a, b} : Finset (Fin K.n)) ⊆ {a, b, u} := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> simp
                  refine ⟨({a, b, u} : Finset (Fin K.n)).image (phiBisect b),
                    List.mem_flatMap.mpr ⟨{a, b, u}, hf_u,
                      by simp [triSubFn, hab_fu]⟩, ?_⟩
                  intro v' hv'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
                  rcases hv' with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨u, by simp, by simp [phiBisect, hub]⟩
                  · exact Finset.mem_image.mpr ⟨b, by simp, by simp [phiBisect, m]⟩
            have hPairM_inj : Function.Injective
                (fun u : Fin K.n => ({u.castSucc, m} : Finset (Fin K'.n))) := by
              intro u₁ u₂ heq
              dsimp only at heq
              have h1 : u₁.castSucc ∈ ({u₂.castSucc, m} : Finset (Fin K'.n)) := by
                rw [← heq]; exact Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at h1
              rcases h1 with h12 | h1m
              · exact h12
              · exact absurd h1m (Fin.castSucc_ne_last u₁)
            have hE'_hasM_card : E'_hasM.card = 2 + S_ab.length := by
              have hb_not_X : b ∉ X_z := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
              have ha_not_ins : a ∉ insert b X_z := by
                simp only [Finset.mem_insert, not_or]
                exact ⟨hab, fun h => (Finset.mem_filter.mp h).2.1 rfl⟩
              rw [hE'_hasM_eq, Finset.card_image_of_injective _ hPairM_inj,
                Finset.card_insert_of_notMem ha_not_ins, Finset.card_insert_of_notMem hb_not_X,
                hXz_card]
              omega
            have hConn_z : IsSimpleGraphConn V' T' := by
              have hAM : Relation.ReflTransGen (fun p q => ∃ f' ∈ T', p ∈ f' ∧ q ∈ f')
                  a.castSucc m :=
                Relation.ReflTransGen.single ⟨f_ab.image (phiBisect b),
                  List.mem_flatMap.mpr ⟨f_ab, hf_ab_T₀, by simp [triSubFn, hf_ab_sub]⟩,
                  Finset.mem_image.mpr ⟨a, ha_fab, by simp [phiBisect, hab]⟩,
                  Finset.mem_image.mpr ⟨b, hb_fab, by simp [phiBisect, m]⟩⟩
              have hMA : Relation.ReflTransGen (fun p q => ∃ f' ∈ T', p ∈ f' ∧ q ∈ f')
                  m a.castSucc :=
                Relation.ReflTransGen.single ⟨f_ab.image (phiBisect b),
                  List.mem_flatMap.mpr ⟨f_ab, hf_ab_T₀, by simp [triSubFn, hf_ab_sub]⟩,
                  Finset.mem_image.mpr ⟨b, hb_fab, by simp [phiBisect, m]⟩,
                  Finset.mem_image.mpr ⟨a, ha_fab, by simp [phiBisect, hab]⟩⟩
              have hBM : Relation.ReflTransGen (fun p q => ∃ f' ∈ T', p ∈ f' ∧ q ∈ f')
                  b.castSucc m :=
                Relation.ReflTransGen.single ⟨f_ab.image (phiBisect a),
                  List.mem_flatMap.mpr ⟨f_ab, hf_ab_T₀, by simp [triSubFn, hf_ab_sub]⟩,
                  Finset.mem_image.mpr ⟨b, hb_fab, by simp [phiBisect, hab.symm]⟩,
                  Finset.mem_image.mpr ⟨a, ha_fab, by simp [phiBisect, m]⟩⟩
              have hMB : Relation.ReflTransGen (fun p q => ∃ f' ∈ T', p ∈ f' ∧ q ∈ f')
                  m b.castSucc :=
                Relation.ReflTransGen.single ⟨f_ab.image (phiBisect a),
                  List.mem_flatMap.mpr ⟨f_ab, hf_ab_T₀, by simp [triSubFn, hf_ab_sub]⟩,
                  Finset.mem_image.mpr ⟨a, ha_fab, by simp [phiBisect, m]⟩,
                  Finset.mem_image.mpr ⟨b, hb_fab, by simp [phiBisect, hab.symm]⟩⟩
              have hStepLift : ∀ (x₁ x₂ : Fin K.n) (f : Finset (Fin K.n)),
                  f ∈ T₀ → x₁ ∈ f → x₂ ∈ f →
                  Relation.ReflTransGen (fun p q => ∃ f' ∈ T', p ∈ f' ∧ q ∈ f')
                    x₁.castSucc x₂.castSucc := by
                intro x₁ x₂ f hf hp_f hq_f
                by_cases hab_f : ({a, b} : Finset (Fin K.n)) ⊆ f
                · by_cases hpb : x₁ = b
                  · subst x₁
                    by_cases hqa : x₂ = a
                    · subst x₂; exact hBM.trans hMA
                    · exact Relation.ReflTransGen.single ⟨f.image (phiBisect a),
                        List.mem_flatMap.mpr ⟨f, hf, by simp [triSubFn, hab_f]⟩,
                        Finset.mem_image.mpr ⟨b, hp_f, by simp [phiBisect, hab.symm]⟩,
                        Finset.mem_image.mpr ⟨x₂, hq_f, by simp [phiBisect, hqa]⟩⟩
                  · by_cases hqb : x₂ = b
                    · subst x₂
                      by_cases hpa : x₁ = a
                      · subst x₁; exact hAM.trans hMB
                      · exact (Relation.ReflTransGen.single ⟨f.image (phiBisect b),
                          List.mem_flatMap.mpr ⟨f, hf, by simp [triSubFn, hab_f]⟩,
                          Finset.mem_image.mpr ⟨x₁, hp_f, by simp [phiBisect, hpb]⟩,
                          Finset.mem_image.mpr ⟨b,
                            hab_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                            by simp [phiBisect, m]⟩⟩).trans hMB
                    · exact Relation.ReflTransGen.single ⟨f.image (phiBisect b),
                        List.mem_flatMap.mpr ⟨f, hf, by simp [triSubFn, hab_f]⟩,
                        Finset.mem_image.mpr ⟨x₁, hp_f, by simp [phiBisect, hpb]⟩,
                        Finset.mem_image.mpr ⟨x₂, hq_f, by simp [phiBisect, hqb]⟩⟩
                · exact Relation.ReflTransGen.single ⟨f.image Fin.castSucc,
                    List.mem_flatMap.mpr ⟨f, hf, by simp [triSubFn, hab_f]⟩,
                    Finset.mem_image_of_mem _ hp_f, Finset.mem_image_of_mem _ hq_f⟩
              have hLiftW : ∀ (u w : Fin K.n),
                  Relation.ReflTransGen (fun p q => ∃ f ∈ T₀, p ∈ f ∧ q ∈ f) u w →
                  Relation.ReflTransGen (fun p q => ∃ f' ∈ T', p ∈ f' ∧ q ∈ f')
                    u.castSucc w.castSucc := by
                intro u w hW
                induction hW using Relation.ReflTransGen.head_induction_on with
                | refl => exact Relation.ReflTransGen.refl
                | head hst _ ih =>
                  rcases hst with ⟨f, hf, hp_f, hq_f⟩
                  exact (hStepLift _ _ f hf hp_f hq_f).trans ih
              have ha_V₀ : a ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_ab, hf_ab_T₀, ha_fab⟩
              have hToA' : ∀ u' ∈ V',
                  Relation.ReflTransGen (fun p q => ∃ f' ∈ T', p ∈ f' ∧ q ∈ f') u' a.castSucc ∧
                  Relation.ReflTransGen (fun p q => ∃ f' ∈ T', p ∈ f' ∧ q ∈ f') a.castSucc u' := by
                intro u' hu'
                rw [hV'_eq] at hu'
                simp only [Finset.mem_insert, Finset.mem_image] at hu'
                rcases hu' with rfl | ⟨i, hi, rfl⟩
                · exact ⟨hMA, hAM⟩
                · exact ⟨hLiftW i a (hConn₀.2 i hi a ha_V₀),
                    hLiftW a i (hConn₀.2 a ha_V₀ i hi)⟩
              exact ⟨by rw [hV'_eq]; exact Finset.insert_nonempty _ _,
                fun u' hu' w' hw' => (hToA' u' hu').1.trans (hToA' w' hw').2⟩
            have hEuler_eq :
                (V'.card : ℤ) - (E'.card : ℤ) + (T'.length : ℤ) =
                  (V₀.card : ℤ) - (E₀.card : ℤ) + (T₀.length : ℤ) := by
              have hE'_tot : E'.card = (2 + S_ab.length) + (E₀.card - 1) := by
                rw [← hE'_split, hE'_hasM_card, hE'_noM_card]
              rw [hV'_card, hE'_tot, hF'_len]
              omega
            refine ⟨hConn_z, ?_, ?_⟩
            · intro hBz
              rw [hEuler_eq]
              exact hBdry₀ ((hBdry_cast z).mp hBz)
            · intro hnBz
              rw [hEuler_eq]
              exact hInt₀ (fun h => hnBz ((hBdry_cast z).mpr h))
  intro M
  have hBisect : ∀ (K₀ : CombMan3), IsValidCombMan3 M K₀ →
      ∀ (a b : Fin K₀.n) (lam : ℝ),
        a ≠ b → K₀.isSimplexOf {a, b} → 0 < lam → lam < 1 →
        let K' := stellarBisectMan K₀ a b lam
        let ι := stellarBisectIncl K₀ a b lam
        let Ψ := stellarBisectInv K₀ a b lam
        IsCarrierManifoldRefinement M K₀ K' ι Ψ ∧
        (∀ i : Fin K₀.n, ι (Pi.single i.castSucc 1) = Pi.single i 1) ∧
        ι (Pi.single (Fin.last K₀.n) 1) = lam • Pi.single a 1 + (1 - lam) • Pi.single b 1 ∧
        ¬ K'.isSimplexOf {a.castSucc, b.castSucc} ∧
        (∀ u v : Fin K₀.n, K'.isSimplexOf {u.castSucc, v.castSucc} → K₀.isSimplexOf {u, v}) := by
    intro K₀ hValid a b lam hab hEdge hlam0 hlam1 K' ι Ψ
    obtain ⟨hK'_ne, hK'_nodup, hK'_cov, hK'_det, hK'_star, hK'_preconn, hMaps_geom',
      hMaps_ι, hMaps_Ψ, hLeft_inv, hRight_inv, hGeom_eq, hSimp_inc,
      hBas_cast, hBas_last, hNo_ab, hLift_uv⟩ :=
      h_part1 M K₀ hValid a b lam hab hEdge hlam0 hlam1
    obtain ⟨hV6, hV7, hBdryCarrier_iff, hTetCard4, hBdryFace_iff⟩ :=
      h_part2 M K₀ hValid a b lam hab hEdge hlam0 hlam1
    have hV8 := h_part3 M K₀ hValid a b lam hab hEdge hTetCard4 hBdryFace_iff
    have hOldBdry : ∀ f ∈ K'.oldBdry,
        K'.isBdryFace f ∧ K'.geomMap '' (simplexCarrier K'.n f) ⊆ M \ interior M := by
      rintro f ⟨⟩
    have hValid' : IsValidCombMan3 M K' :=
      ⟨hK'_ne, hK'_nodup, hK'_cov, hK'_det, hK'_star, hV6, hV7, hV8,
       hK'_preconn, hMaps_geom', hOldBdry⟩
    have hRef' : IsCarrierManifoldRefinement M K₀ K' ι Ψ :=
      ⟨hValid', hMaps_ι, hMaps_Ψ, hLeft_inv, hRight_inv, hGeom_eq, hSimp_inc, hBdryCarrier_iff⟩
    exact ⟨hRef', hBas_cast, hBas_last, hNo_ab, hLift_uv⟩
  clear h_part1 h_part2 h_part3
  have hRefId : ∀ {K₀ : CombMan3}, IsValidCombMan3 M K₀ →
      IsCarrierManifoldRefinement M K₀ K₀ LinearMap.id id := by
    intro K₀ hV
    refine ⟨hV, fun _ hw => hw, fun _ hz => hz, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => rfl, ?_, fun _ _ => Iff.rfl⟩
    intro t ht
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hRefComp : ∀ {K₀ K₁ K₂ : CombMan3}
      {ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)} {Ψ₁ : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ)}
      {ι₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)} {Ψ₂ : (Fin K₁.n → ℝ) → (Fin K₂.n → ℝ)},
      IsCarrierManifoldRefinement M K₀ K₁ ι₁ Ψ₁ →
      IsCarrierManifoldRefinement M K₁ K₂ ι₂ Ψ₂ →
      IsCarrierManifoldRefinement M K₀ K₂ (ι₁.comp ι₂) (Ψ₂ ∘ Ψ₁) := by
    intro K₀ K₁ K₂ ι₁ Ψ₁ ι₂ Ψ₂ h1 h2
    rcases h1 with ⟨_, hMι1, hMΨ1, hL1, hR1, hG1, hS1, hB1⟩
    rcases h2 with ⟨hV2, hMι2, hMΨ2, hL2, hR2, hG2, hS2, hB2⟩
    refine ⟨hV2, hMι1.comp hMι2, hMΨ2.comp hMΨ1, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      change Ψ₂ (Ψ₁ (ι₁ (ι₂ w))) = w
      rw [hL1 (ι₂ w) (hMι2 hw), hL2 w hw]
    · intro z hz
      change ι₁ (ι₂ (Ψ₂ (Ψ₁ z))) = z
      rw [hR2 (Ψ₁ z) (hMΨ1 hz), hR1 z hz]
    · intro w
      exact (hG1 (ι₂ w)).trans (hG2 w)
    · intro t₂ ht₂
      obtain ⟨t₁, ht₁, hSub₂⟩ := hS2 t₂ ht₂
      obtain ⟨t₀, ht₀, hSub₁⟩ := hS1 t₁ ht₁
      refine ⟨t₀, ht₀, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hSub₁ (Set.mem_image_of_mem _ (hSub₂ (Set.mem_image_of_mem _ hw)))
    · intro w hw
      exact (hB1 (ι₂ w) (hMι2 hw)).trans (hB2 w hw)
  have hLinPull : ∀ {m₁ m₂ : ℕ} (L : (Fin m₂ → ℝ) →ₗ[ℝ] (Fin m₁ → ℝ))
      (β : Fin m₁ → ℝ) (w : Fin m₂ → ℝ),
      ∑ i : Fin m₁, β i * (L w i) =
        ∑ u : Fin m₂, (∑ i : Fin m₁, β i * L (Pi.single u 1) i) * w u := by
    intro m₁ m₂ L β w
    have hw_eq : w = ∑ u : Fin m₂, w u • Pi.single u (1 : ℝ) := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hw_eq, map_sum]
    have hpt : ∀ i : Fin m₁,
        (∑ u : Fin m₂, L (w u • Pi.single u 1)) i =
          ∑ u : Fin m₂, w u * L (Pi.single u 1) i := by
      intro i
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hSinglePlane : ∀ (K₀ : CombMan3), IsValidCombMan3 M K₀ →
      ∀ (β : Fin K₀.n → ℝ),
        ∃ (K₁ : CombMan3) (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
          (Ψ₁ : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ)),
          IsCarrierManifoldRefinement M K₀ K₁ ι₁ Ψ₁ ∧
          IsSignDefiniteOnPlanes K₀ K₁ ι₁ [β] := by
    let activePairs : ∀ (K₀ : CombMan3), (Fin K₀.n → ℝ) → Finset (Fin K₀.n × Fin K₀.n) :=
      fun K₀ β => @Finset.filter _
        (fun p : Fin K₀.n × Fin K₀.n =>
          β p.1 < 0 ∧ 0 < β p.2 ∧ ∃ t ∈ K₀.tets, p.1 ∈ tetFinset t ∧ p.2 ∈ tetFinset t)
        (Classical.decPred _) Finset.univ
    have hStrong : ∀ c : ℕ, ∀ (K₀ : CombMan3), IsValidCombMan3 M K₀ →
        ∀ (β : Fin K₀.n → ℝ), (activePairs K₀ β).card = c →
          ∃ (K₁ : CombMan3) (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
            (Ψ₁ : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ)),
            IsCarrierManifoldRefinement M K₀ K₁ ι₁ Ψ₁ ∧
            IsSignDefiniteOnPlanes K₀ K₁ ι₁ [β] := by
      intro c
      refine Nat.strongRecOn c ?_
      intro c ih K₀ hV₀ β hc
      by_cases hNe : (activePairs K₀ β).Nonempty
      · obtain ⟨⟨a, b⟩, hab_mem⟩ := hNe
        have hab_prop : β a < 0 ∧ 0 < β b ∧ ∃ t ∈ K₀.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t := by
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hab_mem |>.2
        rcases hab_prop with ⟨hβa, hβb, t₀, ht₀, ha_t₀, hb_t₀⟩
        have hab : a ≠ b := by
          intro heq; subst heq; linarith
        have hEdge : K₀.isSimplexOf {a, b} := by
          refine ⟨Finset.insert_nonempty _ _, t₀, ht₀, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hdiff_pos : 0 < β b - β a := by linarith
        let lam : ℝ := β b / (β b - β a)
        have hlam0 : 0 < lam := div_pos hβb hdiff_pos
        have hlam1 : lam < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
        obtain ⟨hRef_s, hBas_cast, hBas_last, hNoAB, hLiftEdge⟩ :=
          hBisect K₀ hV₀ a b lam hab hEdge hlam0 hlam1
        let ι_s := stellarBisectIncl K₀ a b lam
        let Ψ_s := stellarBisectInv K₀ a b lam
        let β' : Fin (K₀.n + 1) → ℝ := fun u => ∑ i : Fin K₀.n, β i * ι_s (Pi.single u 1) i
        have hβ'_cast : ∀ i : Fin K₀.n, β' i.castSucc = β i := by
          intro i
          dsimp only [β']
          rw [hBas_cast i]
          simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hβ'_last : β' (Fin.last K₀.n) = 0 := by
          dsimp only [β']
          rw [hBas_last]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hne_diff : β b - β a ≠ 0 := ne_of_gt hdiff_pos
          dsimp only [lam]
          field_simp [hne_diff]
          ring
        let desc : Fin (K₀.n + 1) × Fin (K₀.n + 1) → Fin K₀.n × Fin K₀.n := fun p' =>
          (if h1 : p'.1 ≠ Fin.last K₀.n then p'.1.castPred h1 else a,
           if h2 : p'.2 ≠ Fin.last K₀.n then p'.2.castPred h2 else a)
        let S' : Finset (Fin (K₀.n + 1) × Fin (K₀.n + 1)) :=
          activePairs (stellarBisectMan K₀ a b lam) β'
        have hDesc_cast : ∀ p' ∈ S',
            (desc p').1.castSucc = p'.1 ∧ (desc p').2.castSucc = p'.2 := by
          intro p' hp'
          have hp'_prop := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp' |>.2
          have h1 : p'.1 ≠ Fin.last K₀.n := by
            intro heq; rw [heq, hβ'_last] at hp'_prop; linarith [hp'_prop.1]
          have h2 : p'.2 ≠ Fin.last K₀.n := by
            intro heq; rw [heq, hβ'_last] at hp'_prop; linarith [hp'_prop.2.1]
          dsimp only [desc]
          rw [dif_pos h1, dif_pos h2, Fin.castSucc_castPred, Fin.castSucc_castPred]
          exact ⟨rfl, rfl⟩
        have hDesc_inj : Set.InjOn desc S' := by
          intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨h1a, h1b⟩ := hDesc_cast p₁ hp₁
          obtain ⟨h2a, h2b⟩ := hDesc_cast p₂ hp₂
          ext
          · rw [← h1a, ← h2a, congrArg Prod.fst heq]
          · rw [← h1b, ← h2b, congrArg Prod.snd heq]
        have hDesc_sub : S'.image desc ⊆ (activePairs K₀ β).erase (a, b) := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
          obtain ⟨hc1, hc2⟩ := hDesc_cast p' hp'
          have hp'_prop := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp' |>.2
          rcases hp'_prop with ⟨hlt1, hlt2, t', ht', hm1, hm2⟩
          have hEdge' :
              (stellarBisectMan K₀ a b lam).isSimplexOf
                {(desc p').1.castSucc, (desc p').2.castSucc} := by
            refine ⟨Finset.insert_nonempty _ _, t', ht', ?_⟩
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · change (desc p').1.castSucc ∈ tetFinset t'; rw [hc1]; exact hm1
            · change (desc p').2.castSucc ∈ tetFinset t'; rw [hc2]; exact hm2
          have hne_ab : desc p' ≠ (a, b) := by
            intro heq_ab
            have hda : (desc p').1 = a := congrArg Prod.fst heq_ab
            have hdb : (desc p').2 = b := congrArg Prod.snd heq_ab
            rw [hda, hdb] at hEdge'
            exact hNoAB hEdge'
          obtain ⟨_, t_p, ht_p, hsub_p⟩ := hLiftEdge (desc p').1 (desc p').2 hEdge'
          rw [Finset.mem_erase]
          refine ⟨hne_ab, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩⟩
          refine ⟨?_, ?_, t_p, ht_p,
            hsub_p (Finset.mem_insert_self _ _),
            hsub_p (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
          · rw [← hβ'_cast (desc p').1, hc1]; exact hlt1
          · rw [← hβ'_cast (desc p').2, hc2]; exact hlt2
        have hCard_lt : (activePairs (stellarBisectMan K₀ a b lam) β').card < c := by
          change S'.card < c
          rw [← hc, ← Finset.card_image_of_injOn hDesc_inj]
          exact lt_of_le_of_lt (Finset.card_le_card hDesc_sub) (Finset.card_erase_lt_of_mem hab_mem)
        obtain ⟨K₁, ι_r, Ψ_r, hRef_r, hSign_r⟩ :=
          ih (activePairs (stellarBisectMan K₀ a b lam) β').card hCard_lt
            (stellarBisectMan K₀ a b lam) hRef_s.1 β' rfl
        refine ⟨K₁, ι_s.comp ι_r, Ψ_r ∘ Ψ_s, hRefComp hRef_s hRef_r, ?_⟩
        intro α hα t₁ ht₁
        rcases List.mem_singleton.mp hα with rfl
        have hEqSum : ∀ w : Fin K₁.n → ℝ,
            ∑ i : Fin K₀.n, α i * ((ι_s.comp ι_r) w i) =
              ∑ u : Fin (K₀.n + 1), β' u * (ι_r w u) := by
          intro w
          exact hLinPull ι_s α (ι_r w)
        rcases hSign_r β' (List.mem_singleton.mpr rfl) t₁ ht₁ with hLe | hGe
        · left; intro w hw; rw [hEqSum w]; exact hLe w hw
        · right; intro w hw; rw [hEqSum w]; exact hGe w hw
      · refine ⟨K₀, LinearMap.id, id, hRefId hV₀, ?_⟩
        intro α hα t ht
        rcases List.mem_singleton.mp hα with rfl
        by_cases hNeg : ∃ a ∈ tetFinset t, α a < 0
        · left
          obtain ⟨a, ha_t, hβa⟩ := hNeg
          intro w hw
          refine Finset.sum_nonpos fun i _ => ?_
          by_cases hi : i ∈ tetFinset t
          · have hβi : α i ≤ 0 := by
              by_contra hpos
              have hβi_pos : 0 < α i := not_le.mp hpos
              have hmem : (a, i) ∈ activePairs K₀ α :=
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                  ⟨Finset.mem_univ _, hβa, hβi_pos, t, ht, ha_t, hi⟩
              exact hNe ⟨(a, i), hmem⟩
            exact mul_nonpos_of_nonpos_of_nonneg hβi (hw.1 i)
          · change α i * w i ≤ 0
            rw [hw.2.2 i hi, mul_zero]
        · right
          intro w hw
          refine Finset.sum_nonneg fun i _ => ?_
          by_cases hi : i ∈ tetFinset t
          · have hβi : 0 ≤ α i := not_lt.mp fun hlt => hNeg ⟨i, hi, hlt⟩
            exact mul_nonneg hβi (hw.1 i)
          · change 0 ≤ α i * w i
            rw [hw.2.2 i hi, mul_zero]
    intro K₀ hV₀ β
    exact hStrong (activePairs K₀ β).card K₀ hV₀ β rfl
  have hMulti : ∀ (k : ℕ) (K : CombMan3), IsValidCombMan3 M K →
      ∀ (planes : List (Fin K.n → ℝ)), planes.length = k →
        ∃ (K_cut : CombMan3)
          (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
          (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
          IsCarrierManifoldRefinement M K K_cut ι_cut Ψ_cut ∧
          IsSignDefiniteOnPlanes K K_cut ι_cut planes := by
    intro k
    induction k with
    | zero =>
      intro K hValid planes hlen
      have hnil : planes = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact ⟨K, LinearMap.id, id, hRefId hValid, fun _ h => False.elim (List.not_mem_nil h)⟩
    | succ k ih =>
      intro K hValid planes hlen
      cases planes with
      | nil => simp at hlen
      | cons α rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨K₁, ι₁, Ψ₁, hRef₁, hSign₁⟩ := hSinglePlane K hValid α
        let pull : (Fin K.n → ℝ) → (Fin K₁.n → ℝ) :=
          fun β u => ∑ i : Fin K.n, β i * ι₁ (Pi.single u 1) i
        obtain ⟨K₂, ι₂, Ψ₂, hRef₂, hSign₂⟩ :=
          ih K₁ hRef₁.1 (rest.map pull) (by rw [List.length_map, hlen])
        refine ⟨K₂, ι₁.comp ι₂, Ψ₂ ∘ Ψ₁, hRefComp hRef₁ hRef₂, ?_⟩
        intro β hβ t₂ ht₂
        rcases List.mem_cons.mp hβ with rfl | hβ_rest
        · obtain ⟨t₁, ht₁, hSub₂⟩ := hRef₂.2.2.2.2.2.2.1 t₂ ht₂
          rcases hSign₁ β (List.mem_singleton.mpr rfl) t₁ ht₁ with hLe | hGe
          · left
            intro w hw
            exact hLe (ι₂ w) (hSub₂ (Set.mem_image_of_mem _ hw))
          · right
            intro w hw
            exact hGe (ι₂ w) (hSub₂ (Set.mem_image_of_mem _ hw))
        · have hPullMem : pull β ∈ rest.map pull := List.mem_map.mpr ⟨β, hβ_rest, rfl⟩
          rcases hSign₂ (pull β) hPullMem t₂ ht₂ with hLe | hGe
          · left
            intro w hw
            change ∑ i : Fin K.n, β i * (ι₁ (ι₂ w) i) ≤ 0
            rw [hLinPull ι₁ β (ι₂ w)]
            exact hLe w hw
          · right
            intro w hw
            change 0 ≤ ∑ i : Fin K.n, β i * (ι₁ (ι₂ w) i)
            rw [hLinPull ι₁ β (ι₂ w)]
            exact hGe w hw
  intro K hValid planes
  exact hMulti planes.length K hValid planes rfl


theorem sd_order_complex_flag_and_orientation : ∀ (M : Set R3) (K₀ : CombMan3),
      IsValidCombMan3 M K₀ →
      let K₁ := sdCombMan K₀
      K₁.tets ≠ [] ∧
      (K₁.tets.map tetFinset).Nodup ∧
      (∀ u : Fin K₁.n, ∃ q ∈ K₁.tets, u ∈ tetFinset q) ∧
      (∀ q ∈ K₁.tets,
        0 < det3Vec (K₁.pos q.2.1 - K₁.pos q.1)
              (K₁.pos q.2.2.1 - K₁.pos q.1)
              (K₁.pos q.2.2.2 - K₁.pos q.1)) ∧
      IsBarycentricFlagSubdiv K₀ K₁ (sdSimplexDef K₀) (sdInclusion K₀) :=
by
  intro M K₀ hValid₀
  dsimp only
  have hTetsNe₀ : K₀.tets ≠ [] := hValid₀.1
  have hNodup₀ : (K₀.tets.map tetFinset).Nodup := hValid₀.2.1
  have hDetPos₀ : ∀ t ∈ K₀.tets,
      0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
            (K₀.pos t.2.2.1 - K₀.pos t.1)
            (K₀.pos t.2.2.2 - K₀.pos t.1) := hValid₀.2.2.2.1

  
  have hTetDistinct : ∀ t ∈ K₀.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hD := hDetPos₀ t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq <;>
      (have hZero : det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
          (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by
         rw [hEq]
         simp only [det3Vec, PiLp.sub_apply]
         ring
       linarith)

  have hCardsOfDistinct4 : ∀ {x₀ x₁ x₂ x₃ : Fin K₀.n},
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      ({x₀} : Finset (Fin K₀.n)).card = 1 ∧
      ({x₀, x₁} : Finset (Fin K₀.n)).card = 2 ∧
      ({x₀, x₁, x₂} : Finset (Fin K₀.n)).card = 3 ∧
      ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)).card = 4 := by
    intro x₀ x₁ x₂ x₃ h01 h02 h03 h12 h13 h23
    have h0_not_12 : x₀ ∉ ({x₁, x₂} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, h02⟩
    have h0_not_123 : x₀ ∉ ({x₁, x₂, x₃} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, h02, h03⟩
    have h1_not_23 : x₁ ∉ ({x₂, x₃} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h13⟩
    refine ⟨Finset.card_singleton x₀, Finset.card_pair h01, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h0_not_12, Finset.card_pair h12]
    · rw [Finset.card_insert_of_notMem h0_not_123,
          Finset.card_insert_of_notMem h1_not_23,
          Finset.card_pair h23]

  have hTetCard4 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := by
    intro t ht
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTetDistinct t ht
    exact (hCardsOfDistinct4 h01 h02 h03 h12 h13 h23).2.2.2

  have hSimplex_mk : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (ht : t ∈ K₀.tets) (s : Finset (Fin K₀.n)),
      s.Nonempty → s ⊆ tetFinset t →
      sdSimplexDef K₀ (sdMkInTet K₀ t ht s) = s := by
    intro t ht s hs_ne hs_sub
    have hs_mem : s ∈ sdVertFinset K₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht, hs_sub⟩
    unfold sdMkInTet sdSimplexDef
    rw [dif_pos hs_mem, (sdVertEquiv K₀).symm_apply_apply]

  
  have hF1 : Function.Injective (sdSimplexDef K₀) := by
    intro u₁ u₂ h
    exact (sdVertEquiv K₀).symm.injective (Subtype.ext h)

  have hF2 : ∀ u : Fin (sdVertCard K₀), K₀.isSimplexOf (sdSimplexDef K₀ u) := by
    intro u
    exact (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2

  have hF3 : ∀ s : Finset (Fin K₀.n), K₀.isSimplexOf s →
      ∃ u : Fin (sdVertCard K₀), sdSimplexDef K₀ u = s := by
    intro s hs
    have hs_mem : s ∈ sdVertFinset K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
    refine ⟨sdVertEquiv K₀ ⟨s, hs_mem⟩, ?_⟩
    unfold sdSimplexDef
    rw [(sdVertEquiv K₀).symm_apply_apply]

  have hF4 : ∀ u : Fin (sdCombMan K₀).n,
      sdInclusion K₀ (simpBarycenter (sdCombMan K₀).n {u}) =
        simpBarycenter K₀.n (sdSimplexDef K₀ u) := by
    intro u
    funext i
    change ∑ v : Fin (sdCombMan K₀).n,
        simpBarycenter (sdCombMan K₀).n {u} v * simpBarycenter K₀.n (sdSimplexDef K₀ v) i =
      simpBarycenter K₀.n (sdSimplexDef K₀ u) i
    rw [Finset.sum_eq_single u]
    · simp only [simpBarycenter, Finset.mem_singleton_self, ↓reduceIte,
        Finset.card_singleton, Nat.cast_one, div_one, one_mul]
    · intro v _ hvu
      simp only [simpBarycenter, Finset.mem_singleton, hvu, ↓reduceIte, zero_mul]
    · intro hu_abs
      exact absurd (Finset.mem_univ u) hu_abs

  
  have hV1 : sdTets K₀ ≠ [] := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K₀.tets hTetsNe₀
    let mk₀ := sdMkInTet K₀ t₀ ht₀
    let q₀ := (mk₀ {t₀.1}, mk₀ {t₀.1, t₀.2.1}, mk₀ {t₀.1, t₀.2.1, t₀.2.2.1},
               mk₀ {t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2})
    have hq₀ : q₀ ∈ sdTets K₀ :=
      List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, List.mem_cons_self⟩
    intro hNil
    rw [hNil] at hq₀
    cases hq₀

  let evPerm4 : ∀ {α : Type}, α → α → α → α → List (α × α × α × α) :=
    fun a b c d =>
      [(a, b, c, d), (a, c, d, b), (a, d, b, c),
       (b, a, d, c), (b, c, a, d), (b, d, c, a),
       (c, a, b, d), (c, b, d, a), (c, d, a, b),
       (d, a, c, b), (d, b, a, c), (d, c, b, a)]
  let odPerm4 : ∀ {α : Type}, α → α → α → α → List (α × α × α × α) :=
    fun a b c d =>
      [(a, b, d, c), (a, d, c, b), (a, c, b, d),
       (b, a, c, d), (b, d, a, c), (b, c, d, a),
       (c, a, d, b), (c, d, b, a), (c, b, a, d),
       (d, a, b, c), (d, c, a, b), (d, b, c, a)]
  let perm4 : ∀ {α : Type}, α → α → α → α → List (α × α × α × α) :=
    fun a b c d => evPerm4 a b c d ++ odPerm4 a b c d
  let chainFinset (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) : Finset (Fin (sdVertCard K₀)) :=
    let mk := sdMkInTet K₀ t ht
    {mk {p.1}, mk {p.1, p.2.1}, mk {p.1, p.2.1, p.2.2.1}, mk {p.1, p.2.1, p.2.2.1, p.2.2.2}}

  have hEmitEq : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
      let mk := sdMkInTet K₀ t ht
      sdTetEmit K₀ t ht =
        (evPerm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map
          (fun p => (mk {p.1}, mk {p.1, p.2.1}, mk {p.1, p.2.1, p.2.2.1},
                     mk {p.1, p.2.1, p.2.2.1, p.2.2.2})) ++
        (odPerm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map
          (fun p => (mk {p.1}, mk {p.1, p.2.1}, mk {p.1, p.2.1, p.2.2.1, p.2.2.2},
                     mk {p.1, p.2.1, p.2.2.1})) := by
    intro t ht
    rfl

  have hMapTetFinsetEmit : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
      (sdTetEmit K₀ t ht).map tetFinset =
        (perm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map (chainFinset t ht) := by
    intro t ht
    rw [hEmitEq t ht, List.map_append, List.map_map, List.map_map]
    dsimp only [perm4]
    rw [List.map_append]
    congr 1
    congr 1
    funext p
    simp only [Function.comp_apply, tetFinset, chainFinset, Finset.pair_comm]

  have hPerm4Props : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
       p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2) ∧
      ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) = tetFinset t := by
    intro t ht p hp
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDistinct t ht
    have hba := hab.symm; have hca := hac.symm; have hda := had.symm
    have hcb := hbc.symm; have hdb := hbd.symm; have hdc := hcd.symm
    simp only [perm4, evPerm4, odPerm4, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨⟨by assumption, by assumption, by assumption,
               by assumption, by assumption, by assumption⟩,
              by ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] <;> tauto⟩

  
  have hGeomBary : ∀ s : Finset (Fin K₀.n),
      K₀.geomMap (simpBarycenter K₀.n s) = ((1 : ℝ) / (s.card : ℝ)) • ∑ i ∈ s, K₀.pos i := by
    intro s
    unfold CombMan3.geomMap simpBarycenter
    simp only [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.smul_sum]

  have hPosPrefixes : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      let mk := sdMkInTet K₀ t ht
      sdPos K₀ (mk {p.1}) = K₀.pos p.1 ∧
      sdPos K₀ (mk {p.1, p.2.1}) = ((1 : ℝ) / 2) • (K₀.pos p.1 + K₀.pos p.2.1) ∧
      sdPos K₀ (mk {p.1, p.2.1, p.2.2.1}) =
        ((1 : ℝ) / 3) • (K₀.pos p.1 + (K₀.pos p.2.1 + K₀.pos p.2.2.1)) ∧
      sdPos K₀ (mk {p.1, p.2.1, p.2.2.1, p.2.2.2}) =
        ((1 : ℝ) / 4) • (K₀.pos p.1 + (K₀.pos p.2.1 + (K₀.pos p.2.2.1 + K₀.pos p.2.2.2))) := by
    intro t ht p hp
    obtain ⟨⟨h01, h02, h03, h12, h13, h23⟩, hSet4⟩ := hPerm4Props t ht p hp
    obtain ⟨c1, c2, c3, c4⟩ := hCardsOfDistinct4 h01 h02 h03 h12 h13 h23
    have hSub1 : ({p.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hSet4]; intro z hz; simp only [Finset.mem_singleton] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton, hz, true_or]
    have hSub2 : ({p.1, p.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hSet4]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hSub3 : ({p.1, p.2.1, p.2.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hSet4]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hSub4 : ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [hSet4]
    have h0_not_12 : p.1 ∉ ({p.2.1, p.2.2.1} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
    have h0_not_123 : p.1 ∉ ({p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02, h03⟩
    have h1_not_23 : p.2.1 ∉ ({p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
    dsimp only
    unfold sdPos
    rw [hSimplex_mk t ht {p.1} (Finset.singleton_nonempty _) hSub1,
        hSimplex_mk t ht {p.1, p.2.1} (Finset.insert_nonempty _ _) hSub2,
        hSimplex_mk t ht {p.1, p.2.1, p.2.2.1} (Finset.insert_nonempty _ _) hSub3,
        hSimplex_mk t ht {p.1, p.2.1, p.2.2.1, p.2.2.2} (Finset.insert_nonempty _ _) hSub4,
        hGeomBary, hGeomBary, hGeomBary, hGeomBary, c1, c2, c3, c4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_singleton]; norm_num
    · rw [Finset.sum_pair h01]; norm_num
    · rw [Finset.sum_insert h0_not_12, Finset.sum_pair h12]; norm_num
    · rw [Finset.sum_insert h0_not_123, Finset.sum_insert h1_not_23, Finset.sum_pair h23]; norm_num

  have hDetChainEv : ∀ p₀ p₁ p₂ p₃ : R3,
      det3Vec (((1 : ℝ) / 2) • (p₀ + p₁) - p₀)
        (((1 : ℝ) / 3) • (p₀ + (p₁ + p₂)) - p₀)
        (((1 : ℝ) / 4) • (p₀ + (p₁ + (p₂ + p₃))) - p₀) =
        ((1 : ℝ) / 24) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
    intro p₀ p₁ p₂ p₃
    simp only [det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetChainOd : ∀ p₀ p₁ p₂ p₃ : R3,
      det3Vec (((1 : ℝ) / 2) • (p₀ + p₁) - p₀)
        (((1 : ℝ) / 4) • (p₀ + (p₁ + (p₂ + p₃))) - p₀)
        (((1 : ℝ) / 3) • (p₀ + (p₁ + p₂)) - p₀) =
        -((1 : ℝ) / 24) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
    intro p₀ p₁ p₂ p₃
    simp only [det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hEvPermDet : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ evPerm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      det3Vec (K₀.pos p.2.1 - K₀.pos p.1) (K₀.pos p.2.2.1 - K₀.pos p.1)
        (K₀.pos p.2.2.2 - K₀.pos p.1) =
      det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.2 - K₀.pos t.1) := by
    intro t p hp
    simp only [evPerm4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [det3Vec, PiLp.sub_apply] <;> ring

  have hOdPermDet : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ odPerm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      det3Vec (K₀.pos p.2.1 - K₀.pos p.1) (K₀.pos p.2.2.1 - K₀.pos p.1)
        (K₀.pos p.2.2.2 - K₀.pos p.1) =
      -det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.2 - K₀.pos t.1) := by
    intro t p hp
    simp only [odPerm4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [det3Vec, PiLp.sub_apply] <;> ring

  have hV4 : ∀ q ∈ sdTets K₀,
      0 < det3Vec (sdPos K₀ q.2.1 - sdPos K₀ q.1)
            (sdPos K₀ q.2.2.1 - sdPos K₀ q.1)
            (sdPos K₀ q.2.2.2 - sdPos K₀ q.1) := by
    intro q hq
    obtain ⟨⟨t, ht⟩, _, hq_emit⟩ := List.mem_flatMap.mp hq
    dsimp only at hq_emit
    have hD := hDetPos₀ t ht
    rw [hEmitEq t ht, List.mem_append] at hq_emit
    rcases hq_emit with hq_ev | hq_od
    · obtain ⟨p, hp_ev, hq_eq⟩ := List.mem_map.mp hq_ev
      have hp : p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 := List.mem_append_left _ hp_ev
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hPosPrefixes t ht p hp
      rw [← hq_eq]
      dsimp only
      rw [hp1, hp2, hp3, hp4, hDetChainEv, hEvPermDet t p hp_ev]
      exact mul_pos (by norm_num) hD
    · obtain ⟨p, hp_od, hq_eq⟩ := List.mem_map.mp hq_od
      have hp : p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 := List.mem_append_right _ hp_od
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hPosPrefixes t ht p hp
      rw [← hq_eq]
      dsimp only
      rw [hp1, hp2, hp3, hp4, hDetChainOd, hOdPermDet t p hp_od]
      have hMul : -((1 : ℝ) / 24) *
          (-det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
            (K₀.pos t.2.2.2 - K₀.pos t.1)) =
          ((1 : ℝ) / 24) *
          det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
            (K₀.pos t.2.2.2 - K₀.pos t.1) := by ring
      rw [hMul]
      exact mul_pos (by norm_num) hD

  
  have hChainImage : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      (chainFinset t ht p).image (sdSimplexDef K₀) =
        ({{p.1}, {p.1, p.2.1}, {p.1, p.2.1, p.2.2.1}, {p.1, p.2.1, p.2.2.1, p.2.2.2}} :
          Finset (Finset (Fin K₀.n))) := by
    intro t ht p hp
    obtain ⟨_, hSet4⟩ := hPerm4Props t ht p hp
    have hSub1 : ({p.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hSet4]; intro z hz; simp only [Finset.mem_singleton] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton, hz, true_or]
    have hSub2 : ({p.1, p.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hSet4]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hSub3 : ({p.1, p.2.1, p.2.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [← hSet4]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hSub4 : ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      rw [hSet4]
    dsimp only [chainFinset]
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        hSimplex_mk t ht {p.1} (Finset.singleton_nonempty _) hSub1,
        hSimplex_mk t ht {p.1, p.2.1} (Finset.insert_nonempty _ _) hSub2,
        hSimplex_mk t ht {p.1, p.2.1, p.2.2.1} (Finset.insert_nonempty _ _) hSub3,
        hSimplex_mk t ht {p.1, p.2.1, p.2.2.1, p.2.2.2} (Finset.insert_nonempty _ _) hSub4]

  have hChainCardSelect : ∀ {y₀ y₁ y₂ y₃ : Fin K₀.n},
      y₀ ≠ y₁ → y₀ ≠ y₂ → y₀ ≠ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∀ c ∈ ({{y₀}, {y₀, y₁}, {y₀, y₁, y₂}, {y₀, y₁, y₂, y₃}} : Finset (Finset (Fin K₀.n))),
      (c.card = 1 → c = {y₀}) ∧
      (c.card = 2 → c = {y₀, y₁}) ∧
      (c.card = 3 → c = {y₀, y₁, y₂}) ∧
      (c.card = 4 → c = {y₀, y₁, y₂, y₃}) := by
    intro y₀ y₁ y₂ y₃ h01 h02 h03 h12 h13 h23 c hc
    obtain ⟨c1, c2, c3, c4⟩ := hCardsOfDistinct4 h01 h02 h03 h12 h13 h23
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      refine ⟨fun h => by first | rfl | omega,
              fun h => by first | rfl | omega,
              fun h => by first | rfl | omega,
              fun h => by first | rfl | omega⟩

  have hV2 : ((sdTets K₀).map tetFinset).Nodup := by
    unfold sdTets
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩ _
      rw [hMapTetFinsetEmit t ht]
      refine List.Nodup.map_on ?_ ?_
      · intro p hp p' hp' hEq
        obtain ⟨⟨hx01, hx02, hx03, hx12, hx13, hx23⟩, _⟩ := hPerm4Props t ht p hp
        obtain ⟨⟨hy01, hy02, hy03, hy12, hy13, hy23⟩, _⟩ := hPerm4Props t ht p' hp'
        obtain ⟨cx1, cx2, cx3, cx4⟩ := hCardsOfDistinct4 hx01 hx02 hx03 hx12 hx13 hx23
        have hImgEq : (chainFinset t ht p).image (sdSimplexDef K₀) =
            (chainFinset t ht p').image (sdSimplexDef K₀) := congrArg _ hEq
        rw [hChainImage t ht p hp, hChainImage t ht p' hp'] at hImgEq
        have hm1 : ({p.1} : Finset (Fin K₀.n)) ∈
            ({{p'.1}, {p'.1, p'.2.1}, {p'.1, p'.2.1, p'.2.2.1},
              {p'.1, p'.2.1, p'.2.2.1, p'.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
          rw [← hImgEq]; simp
        have hm2 : ({p.1, p.2.1} : Finset (Fin K₀.n)) ∈
            ({{p'.1}, {p'.1, p'.2.1}, {p'.1, p'.2.1, p'.2.2.1},
              {p'.1, p'.2.1, p'.2.2.1, p'.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
          rw [← hImgEq]; simp
        have hm3 : ({p.1, p.2.1, p.2.2.1} : Finset (Fin K₀.n)) ∈
            ({{p'.1}, {p'.1, p'.2.1}, {p'.1, p'.2.1, p'.2.2.1},
              {p'.1, p'.2.1, p'.2.2.1, p'.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
          rw [← hImgEq]; simp
        have hm4 : ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) ∈
            ({{p'.1}, {p'.1, p'.2.1}, {p'.1, p'.2.1, p'.2.2.1},
              {p'.1, p'.2.1, p'.2.2.1, p'.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
          rw [← hImgEq]; simp
        have he1 := (hChainCardSelect hy01 hy02 hy03 hy12 hy13 hy23 _ hm1).1 cx1
        have he2 := (hChainCardSelect hy01 hy02 hy03 hy12 hy13 hy23 _ hm2).2.1 cx2
        have he3 := (hChainCardSelect hy01 hy02 hy03 hy12 hy13 hy23 _ hm3).2.2.1 cx3
        have he4 := (hChainCardSelect hy01 hy02 hy03 hy12 hy13 hy23 _ hm4).2.2.2 cx4
        have hEq0 : p.1 = p'.1 := Finset.singleton_inj.mp he1
        have hEq1 : p.2.1 = p'.2.1 := by
          have hmem : p.2.1 ∈ ({p'.1, p'.2.1} : Finset (Fin K₀.n)) := by
            rw [← he2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, ← hEq0] at hmem
          rcases hmem with h | h
          · exact absurd h.symm hx01
          · exact h
        have hEq2 : p.2.2.1 = p'.2.2.1 := by
          have hmem : p.2.2.1 ∈ ({p'.1, p'.2.1, p'.2.2.1} : Finset (Fin K₀.n)) := by
            rw [← he3]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, ← hEq0, ← hEq1] at hmem
          rcases hmem with h | h | h
          · exact absurd h.symm hx02
          · exact absurd h.symm hx12
          · exact h
        have hEq3 : p.2.2.2 = p'.2.2.2 := by
          have hmem : p.2.2.2 ∈ ({p'.1, p'.2.1, p'.2.2.1, p'.2.2.2} : Finset (Fin K₀.n)) := by
            rw [← he4]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, ← hEq0, ← hEq1, ← hEq2] at hmem
          rcases hmem with h | h | h | h
          · exact absurd h.symm hx03
          · exact absurd h.symm hx13
          · exact absurd h.symm hx23
          · exact h
        exact Prod.ext hEq0 (Prod.ext hEq1 (Prod.ext hEq2 hEq3))
      · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDistinct t ht
        simp only [perm4, evPerm4, odPerm4, List.append_assoc, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, Prod.mk.injEq,
          hab, hac, had, hbc, hbd, hcd,
          hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
          and_false, false_and, or_false, false_or, not_false_eq_true, and_self]
    · have hTetsNodup₀ : K₀.tets.Nodup := List.Nodup.of_map tetFinset hNodup₀
      have hInjTet₀ := (List.nodup_map_iff_inj_on hTetsNodup₀).mp hNodup₀
      have hPairNe : List.Pairwise (· ≠ ·) K₀.tets.attach :=
        List.nodup_iff_pairwise_ne.mp (List.nodup_attach.mpr hTetsNodup₀)
      refine List.Pairwise.imp ?_ hPairNe
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hne
      rw [Function.onFun, List.disjoint_left]
      intro S hS₁ hS₂
      rw [hMapTetFinsetEmit t₁ ht₁] at hS₁
      rw [hMapTetFinsetEmit t₂ ht₂] at hS₂
      obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨p₂, hp₂, hChainEq⟩ := List.mem_map.mp hS₂
      obtain ⟨⟨hx01, hx02, hx03, hx12, hx13, hx23⟩, hSet₁⟩ := hPerm4Props t₁ ht₁ p₁ hp₁
      obtain ⟨_, hSet₂⟩ := hPerm4Props t₂ ht₂ p₂ hp₂
      have hImgEq : (chainFinset t₂ ht₂ p₂).image (sdSimplexDef K₀) =
          (chainFinset t₁ ht₁ p₁).image (sdSimplexDef K₀) := congrArg _ hChainEq
      rw [hChainImage t₂ ht₂ p₂ hp₂, hChainImage t₁ ht₁ p₁ hp₁] at hImgEq
      have hMem4 : tetFinset t₂ ∈
          ({{p₁.1}, {p₁.1, p₁.2.1}, {p₁.1, p₁.2.1, p₁.2.2.1},
            {p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
        rw [← hImgEq, ← hSet₂]; simp
      have hTetEq : tetFinset t₂ = tetFinset t₁ := by
        rw [← hSet₁]
        exact (hChainCardSelect hx01 hx02 hx03 hx12 hx13 hx23 _ hMem4).2.2.2 (hTetCard4 t₂ ht₂)
      exact hne (Subtype.ext (hInjTet₀ t₁ ht₁ t₂ ht₂ hTetEq.symm))

  
  have hMemPerm3 : ∀ {u v w y₁ y₂ y₃ : Fin K₀.n},
      (y₁ = u ∨ y₁ = v ∨ y₁ = w) →
      (y₂ = u ∨ y₂ = v ∨ y₂ = w) →
      (y₃ = u ∨ y₃ = v ∨ y₃ = w) →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      (y₁, y₂, y₃) ∈ [(u, v, w), (u, w, v), (v, u, w), (v, w, u), (w, u, v), (w, v, u)] := by
    intro u v w y₁ y₂ y₃ hy₁ hy₂ hy₃ h12 h13 h23
    rcases hy₁ with rfl | rfl | rfl <;>
      rcases hy₂ with rfl | rfl | rfl <;>
      rcases hy₃ with rfl | rfl | rfl <;>
      first
      | exact absurd rfl h12
      | exact absurd rfl h13
      | exact absurd rfl h23
      | simp

  have hMemPerm4 : ∀ {a b c d x₀ x₁ x₂ x₃ : Fin K₀.n},
      x₀ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) →
      x₁ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) →
      x₂ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) →
      x₃ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) →
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      (x₀, x₁, x₂, x₃) ∈ perm4 a b c d := by
    intro a b c d x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ h01 h02 h03 h12 h13 h23
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀ hx₁ hx₂ hx₃
    rcases hx₀ with rfl | rfl | rfl | rfl
    · have hy₁ : x₁ = b ∨ x₁ = c ∨ x₁ = d := by
        rcases hx₁ with h | h | h | h; exact absurd h.symm h01; exact Or.inl h
        exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      have hy₂ : x₂ = b ∨ x₂ = c ∨ x₂ = d := by
        rcases hx₂ with h | h | h | h; exact absurd h.symm h02; exact Or.inl h
        exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      have hy₃ : x₃ = b ∨ x₃ = c ∨ x₃ = d := by
        rcases hx₃ with h | h | h | h; exact absurd h.symm h03; exact Or.inl h
        exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      have hm := hMemPerm3 hy₁ hy₂ hy₃ h12 h13 h23
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [perm4, evPerm4, odPerm4]
    · have hy₁ : x₁ = a ∨ x₁ = c ∨ x₁ = d := by
        rcases hx₁ with h | h | h | h; exact Or.inl h; exact absurd h.symm h01
        exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      have hy₂ : x₂ = a ∨ x₂ = c ∨ x₂ = d := by
        rcases hx₂ with h | h | h | h; exact Or.inl h; exact absurd h.symm h02
        exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      have hy₃ : x₃ = a ∨ x₃ = c ∨ x₃ = d := by
        rcases hx₃ with h | h | h | h; exact Or.inl h; exact absurd h.symm h03
        exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      have hm := hMemPerm3 hy₁ hy₂ hy₃ h12 h13 h23
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [perm4, evPerm4, odPerm4]
    · have hy₁ : x₁ = a ∨ x₁ = b ∨ x₁ = d := by
        rcases hx₁ with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        exact absurd h.symm h01; exact Or.inr (Or.inr h)
      have hy₂ : x₂ = a ∨ x₂ = b ∨ x₂ = d := by
        rcases hx₂ with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        exact absurd h.symm h02; exact Or.inr (Or.inr h)
      have hy₃ : x₃ = a ∨ x₃ = b ∨ x₃ = d := by
        rcases hx₃ with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        exact absurd h.symm h03; exact Or.inr (Or.inr h)
      have hm := hMemPerm3 hy₁ hy₂ hy₃ h12 h13 h23
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [perm4, evPerm4, odPerm4]
    · have hy₁ : x₁ = a ∨ x₁ = b ∨ x₁ = c := by
        rcases hx₁ with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        exact Or.inr (Or.inr h); exact absurd h.symm h01
      have hy₂ : x₂ = a ∨ x₂ = b ∨ x₂ = c := by
        rcases hx₂ with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        exact Or.inr (Or.inr h); exact absurd h.symm h02
      have hy₃ : x₃ = a ∨ x₃ = b ∨ x₃ = c := by
        rcases hx₃ with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        exact Or.inr (Or.inr h); exact absurd h.symm h03
      have hm := hMemPerm3 hy₁ hy₂ hy₃ h12 h13 h23
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [perm4, evPerm4, odPerm4]

  have hF5 : ∀ σ : Finset (Fin (sdVertCard K₀)),
      (σ.Nonempty ∧ ∃ q ∈ sdTets K₀, σ ⊆ tetFinset q) ↔
        (σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ,
          sdSimplexDef K₀ a ⊆ sdSimplexDef K₀ b ∨ sdSimplexDef K₀ b ⊆ sdSimplexDef K₀ a) := by
    intro σ
    constructor
    · rintro ⟨hσ_ne, q, hq, hσ_sub⟩
      refine ⟨hσ_ne, ?_⟩
      obtain ⟨⟨t, ht⟩, _, hq_emit⟩ := List.mem_flatMap.mp hq
      have hq_map : tetFinset q ∈ (sdTetEmit K₀ t ht).map tetFinset :=
        List.mem_map.mpr ⟨q, hq_emit, rfl⟩
      rw [hMapTetFinsetEmit t ht] at hq_map
      obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hq_map
      obtain ⟨_, hSet4⟩ := hPerm4Props t ht p hp
      let c₁ : Finset (Fin K₀.n) := {p.1}
      let c₂ : Finset (Fin K₀.n) := {p.1, p.2.1}
      let c₃ : Finset (Fin K₀.n) := {p.1, p.2.1, p.2.2.1}
      let c₄ : Finset (Fin K₀.n) := {p.1, p.2.1, p.2.2.1, p.2.2.2}
      have hc12 : c₁ ⊆ c₂ := by
        intro z hz; simp only [c₁, c₂, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hc23 : c₂ ⊆ c₃ := by
        intro z hz; simp only [c₂, c₃, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hc34 : c₃ ⊆ c₄ := by
        intro z hz; simp only [c₃, c₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hc13 : c₁ ⊆ c₃ := Finset.Subset.trans hc12 hc23
      have hc14 : c₁ ⊆ c₄ := Finset.Subset.trans hc13 hc34
      have hc24 : c₂ ⊆ c₄ := Finset.Subset.trans hc23 hc34
      have hc4_tet : c₄ ⊆ tetFinset t := le_of_eq hSet4
      have hValInChain : ∀ u ∈ σ,
          sdSimplexDef K₀ u = c₁ ∨ sdSimplexDef K₀ u = c₂ ∨
          sdSimplexDef K₀ u = c₃ ∨ sdSimplexDef K₀ u = c₄ := by
        intro u hu
        have hu_q : u ∈ chainFinset t ht p := by rw [hp_eq]; exact hσ_sub hu
        simp only [chainFinset, Finset.mem_insert, Finset.mem_singleton] at hu_q
        rcases hu_q with hu_eq | hu_eq | hu_eq | hu_eq
        · rw [hu_eq]
          exact Or.inl (hSimplex_mk t ht c₁ (Finset.singleton_nonempty _) (Finset.Subset.trans hc14 hc4_tet))
        · rw [hu_eq]
          exact Or.inr (Or.inl (hSimplex_mk t ht c₂ (Finset.insert_nonempty _ _) (Finset.Subset.trans hc24 hc4_tet)))
        · rw [hu_eq]
          exact Or.inr (Or.inr (Or.inl (hSimplex_mk t ht c₃ (Finset.insert_nonempty _ _) (Finset.Subset.trans hc34 hc4_tet))))
        · rw [hu_eq]
          exact Or.inr (Or.inr (Or.inr (hSimplex_mk t ht c₄ (Finset.insert_nonempty _ _) hc4_tet)))
      intro a ha b hb
      rcases hValInChain a ha with ha_eq | ha_eq | ha_eq | ha_eq <;>
        rcases hValInChain b hb with hb_eq | hb_eq | hb_eq | hb_eq <;>
        rw [ha_eq, hb_eq]
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl hc12
      · exact Or.inl hc13
      · exact Or.inl hc14
      · exact Or.inr hc12
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl hc23
      · exact Or.inl hc24
      · exact Or.inr hc13
      · exact Or.inr hc23
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl hc34
      · exact Or.inr hc14
      · exact Or.inr hc24
      · exact Or.inr hc34
      · exact Or.inl Finset.Subset.rfl
    · rintro ⟨hσ_ne, hComp⟩
      have hSubOfCardLe : ∀ a ∈ σ, ∀ b ∈ σ,
          (sdSimplexDef K₀ a).card ≤ (sdSimplexDef K₀ b).card →
          sdSimplexDef K₀ a ⊆ sdSimplexDef K₀ b := by
        intro a ha b hb hle
        rcases hComp a ha b hb with hab | hba
        · exact hab
        · rw [Finset.eq_of_subset_of_card_le hba hle]
      obtain ⟨u_max, hu_max, hMaxCard⟩ :=
        Finset.exists_max_image σ (fun u => (sdSimplexDef K₀ u).card) hσ_ne
      obtain ⟨_, t, ht, hMaxSub⟩ := hF2 u_max
      have hAllSub : ∀ a ∈ σ, sdSimplexDef K₀ a ⊆ tetFinset t := fun a ha =>
        Finset.Subset.trans (hSubOfCardLe a ha u_max hu_max (hMaxCard a ha)) hMaxSub
      have hCardBounds : ∀ a ∈ σ,
          1 ≤ (sdSimplexDef K₀ a).card ∧ (sdSimplexDef K₀ a).card ≤ 4 := by
        intro a ha
        refine ⟨Finset.card_pos.mpr (hF2 a).1, ?_⟩
        rw [← hTetCard4 t ht]
        exact Finset.card_le_card (hAllSub a ha)
      have hPeelStep : ∀ (r' : ℕ), 1 ≤ r' → ∀ (S : Finset (Fin K₀.n)),
          S.card = r' + 1 →
          (∀ a ∈ σ, (sdSimplexDef K₀ a).card ≤ r' + 1 → sdSimplexDef K₀ a ⊆ S) →
          ∃ (x : Fin K₀.n) (S' : Finset (Fin K₀.n)),
            S'.card = r' ∧ x ∉ S' ∧ insert x S' = S ∧
            (∀ a ∈ σ, (sdSimplexDef K₀ a).card ≤ r' → sdSimplexDef K₀ a ⊆ S') := by
        intro r' hr' S hS_card hInv
        let σ_le := σ.filter (fun a => (sdSimplexDef K₀ a).card ≤ r')
        by_cases hNe : σ_le.Nonempty
        · obtain ⟨u_s, hu_s, hMax_s⟩ :=
            Finset.exists_max_image σ_le (fun a => (sdSimplexDef K₀ a).card) hNe
          obtain ⟨hu_s_mem, hu_s_le⟩ := Finset.mem_filter.mp hu_s
          let M_set := sdSimplexDef K₀ u_s
          have hM_sub : M_set ⊆ S := hInv u_s hu_s_mem (by omega)
          have hNotSub : ¬ (S ⊆ M_set) := by
            intro hSM
            have hle := Finset.card_le_card hSM
            have hM_le : M_set.card ≤ r' := hu_s_le
            omega
          obtain ⟨x, hxS, hxNotM⟩ := Finset.not_subset.mp hNotSub
          refine ⟨x, S.erase x, ?_, Finset.notMem_erase x S, Finset.insert_erase hxS, ?_⟩
          · rw [Finset.card_erase_of_mem hxS, hS_card]; omega
          · intro a ha ha_le
            have ha_mem : a ∈ σ_le := Finset.mem_filter.mpr ⟨ha, ha_le⟩
            have ha_sub_M : sdSimplexDef K₀ a ⊆ M_set :=
              hSubOfCardLe a ha u_s hu_s_mem (hMax_s a ha_mem)
            exact Finset.Subset.trans ha_sub_M (Finset.subset_erase.mpr ⟨hM_sub, hxNotM⟩)
        · have hS_pos : 0 < S.card := by omega
          obtain ⟨x, hxS⟩ := Finset.card_pos.mp hS_pos
          refine ⟨x, S.erase x, ?_, Finset.notMem_erase x S, Finset.insert_erase hxS, ?_⟩
          · rw [Finset.card_erase_of_mem hxS, hS_card]; omega
          · intro a ha ha_le
            exact False.elim (hNe ⟨a, Finset.mem_filter.mpr ⟨ha, ha_le⟩⟩)
      let S₄ : Finset (Fin K₀.n) := tetFinset t
      have hCard₄ : S₄.card = 4 := hTetCard4 t ht
      have hInv₄ : ∀ a ∈ σ, (sdSimplexDef K₀ a).card ≤ 4 → sdSimplexDef K₀ a ⊆ S₄ :=
        fun a ha _ => hAllSub a ha
      obtain ⟨x₃, S₃, hCard₃, hx₃_not, hIns₃, hInv₃⟩ :=
        hPeelStep 3 (by omega) S₄ hCard₄ hInv₄
      obtain ⟨x₂, S₂, hCard₂, hx₂_not, hIns₂, hInv₂⟩ :=
        hPeelStep 2 (by omega) S₃ hCard₃ hInv₃
      obtain ⟨x₁, S₁, hCard₁, hx₁_not, hIns₁, hInv₁⟩ :=
        hPeelStep 1 (by omega) S₂ hCard₂ hInv₂
      obtain ⟨x₀, hS₁_eq⟩ := Finset.card_eq_one.mp hCard₁
      have hS₂_eq : S₂ = {x₀, x₁} := by
        ext z; simp only [← hIns₁, hS₁_eq, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hS₃_eq : S₃ = {x₀, x₁, x₂} := by
        ext z; simp only [← hIns₂, hS₂_eq, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hS₄_eq : S₄ = {x₀, x₁, x₂, x₃} := by
        ext z; simp only [← hIns₃, hS₃_eq, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hx01 : x₀ ≠ x₁ := by
        intro h; apply hx₁_not; rw [hS₁_eq, Finset.mem_singleton, h]
      have hx02 : x₀ ≠ x₂ := by
        intro h; apply hx₂_not; rw [hS₂_eq, Finset.mem_insert, h]; exact Or.inl rfl
      have hx12 : x₁ ≠ x₂ := by
        intro h; apply hx₂_not; rw [hS₂_eq, Finset.mem_insert, Finset.mem_singleton, h]
        exact Or.inr rfl
      have hx03 : x₀ ≠ x₃ := by
        intro h; apply hx₃_not; rw [hS₃_eq, Finset.mem_insert, h]; exact Or.inl rfl
      have hx13 : x₁ ≠ x₃ := by
        intro h; apply hx₃_not; rw [hS₃_eq, Finset.mem_insert, Finset.mem_insert, h]
        exact Or.inr (Or.inl rfl)
      have hx23 : x₂ ≠ x₃ := by
        intro h; apply hx₃_not
        rw [hS₃_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, h]
        exact Or.inr (Or.inr rfl)
      have hx0_mem : x₀ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
        change x₀ ∈ S₄; rw [hS₄_eq]; simp
      have hx1_mem : x₁ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
        change x₁ ∈ S₄; rw [hS₄_eq]; simp
      have hx2_mem : x₂ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
        change x₂ ∈ S₄; rw [hS₄_eq]; simp
      have hx3_mem : x₃ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
        change x₃ ∈ S₄; rw [hS₄_eq]; simp
      have hp_perm : (x₀, x₁, x₂, x₃) ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 :=
        hMemPerm4 hx0_mem hx1_mem hx2_mem hx3_mem hx01 hx02 hx03 hx12 hx13 hx23
      have hChainInMap : chainFinset t ht (x₀, x₁, x₂, x₃) ∈ (sdTetEmit K₀ t ht).map tetFinset := by
        rw [hMapTetFinsetEmit t ht]
        exact List.mem_map.mpr ⟨(x₀, x₁, x₂, x₃), hp_perm, rfl⟩
      obtain ⟨q, hq_emit, hq_finset⟩ := List.mem_map.mp hChainInMap
      have hq_tets : q ∈ sdTets K₀ :=
        List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, hq_emit⟩
      refine ⟨hσ_ne, q, hq_tets, ?_⟩
      intro a ha
      rw [hq_finset]
      dsimp only [chainFinset]
      rw [← hS₁_eq, ← hS₂_eq, ← hS₃_eq, ← hS₄_eq]
      have hS₁_sub : S₁ ⊆ tetFinset t := by
        change S₁ ⊆ S₄; rw [hS₁_eq, hS₄_eq]; intro z hz; simp at hz ⊢; tauto
      have hS₂_sub : S₂ ⊆ tetFinset t := by
        change S₂ ⊆ S₄; rw [hS₂_eq, hS₄_eq]; intro z hz; simp at hz ⊢; tauto
      have hS₃_sub : S₃ ⊆ tetFinset t := by
        change S₃ ⊆ S₄; rw [hS₃_eq, hS₄_eq]; intro z hz; simp at hz ⊢; tauto
      obtain ⟨hc_lo, hc_hi⟩ := hCardBounds a ha
      have hCases : (sdSimplexDef K₀ a).card = 1 ∨ (sdSimplexDef K₀ a).card = 2 ∨
          (sdSimplexDef K₀ a).card = 3 ∨ (sdSimplexDef K₀ a).card = 4 := by omega
      rcases hCases with hc1 | hc2 | hc3 | hc4
      · have hEqS : sdSimplexDef K₀ a = S₁ :=
          Finset.eq_of_subset_of_card_le (hInv₁ a ha (by omega)) (by omega)
        have ha_eq : a = sdMkInTet K₀ t ht S₁ := hF1 (by
          rw [hEqS, hSimplex_mk t ht S₁ (hS₁_eq ▸ Finset.singleton_nonempty _) hS₁_sub])
        rw [ha_eq]; simp
      · have hEqS : sdSimplexDef K₀ a = S₂ :=
          Finset.eq_of_subset_of_card_le (hInv₂ a ha (by omega)) (by omega)
        have ha_eq : a = sdMkInTet K₀ t ht S₂ := hF1 (by
          rw [hEqS, hSimplex_mk t ht S₂ (hS₂_eq ▸ Finset.insert_nonempty _ _) hS₂_sub])
        rw [ha_eq]; simp
      · have hEqS : sdSimplexDef K₀ a = S₃ :=
          Finset.eq_of_subset_of_card_le (hInv₃ a ha (by omega)) (by omega)
        have ha_eq : a = sdMkInTet K₀ t ht S₃ := hF1 (by
          rw [hEqS, hSimplex_mk t ht S₃ (hS₃_eq ▸ Finset.insert_nonempty _ _) hS₃_sub])
        rw [ha_eq]; simp
      · have hEqS : sdSimplexDef K₀ a = S₄ :=
          Finset.eq_of_subset_of_card_le (hInv₄ a ha (by omega)) (by omega)
        have ha_eq : a = sdMkInTet K₀ t ht S₄ := hF1 (by
          rw [hEqS, hSimplex_mk t ht S₄ (hS₄_eq ▸ Finset.insert_nonempty _ _) Finset.Subset.rfl])
        rw [ha_eq]; simp

  have hV3 : ∀ u : Fin (sdVertCard K₀), ∃ q ∈ sdTets K₀, u ∈ tetFinset q := by
    intro u
    have hSimp : ({u} : Finset (Fin (sdVertCard K₀))).Nonempty ∧
        ∃ q ∈ sdTets K₀, ({u} : Finset (Fin (sdVertCard K₀))) ⊆ tetFinset q := by
      rw [hF5]
      refine ⟨Finset.singleton_nonempty u, ?_⟩
      intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact Or.inl Finset.Subset.rfl
    obtain ⟨_, q, hq, hSub⟩ := hSimp
    exact ⟨q, hq, Finset.singleton_subset_iff.mp hSub⟩

  exact ⟨hV1, hV2, hV3, hV4, ⟨hF1, hF2, hF3, hF4, hF5⟩⟩

